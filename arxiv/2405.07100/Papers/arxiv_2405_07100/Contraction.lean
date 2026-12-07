module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basil M. Idrees, Shivangi Dubey Sharma,
   Ketan Rajawat, "Analysis of Decentralized Stochastic Successive Convex Approximation for
   composite non-convex problems", arXiv:2405.07100 (v2), https://arxiv.org/abs/2405.07100.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07100.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Contraction Lemmas and Consensus / Gradient-Variance Recursions (`Lemmas 1–3, 6`)

Formalizes Lemma 1 (`lem:basic_decentralized_result`, parts a–d), Lemma 2 (`lem:consnss_bound`),
Lemma 3 (`lem: error_in_grad_esti`, equations `(22)`–`(23)`), and Lemma 6 (`lem:sum_cnsnss_cmutatv`)
for *Analysis of Decentralized Stochastic Successive Convex Approximation for composite non-convex
problems* (`arXiv:2405.07100v2`).

## Main declarations

* `basic_decentralized_result_1`, `basic_decentralized_result_2`, `basic_decentralized_result_3`,
  `basic_decentralized_result_4`: Lemma 1 (`lem:basic_decentralized_result`).
* `consensus_error_bound`, `thetaSeq_zero`: Lemma 2 (`lem:consnss_bound`) and initial zero.
* `phiSeq_step_le`, `upsilonSeq_step_le`: Lemma 3 (`lem: error_in_grad_esti`).
* `sum_thetaSeq_sq_pointwise_le`, `sum_thetaSeq_sq_le`: Lemma 6 (`lem:sum_cnsnss_cmutatv`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_07100

section ContractionLemmas

/-! ### Helper Inequalities and Trajectory API -/

theorem norm_sq_add2_le {E : Type*} [NormedAddCommGroup E] (a b : E) {η : ℝ} (hη : 0 < η) :
    ‖a + b‖ ^ 2 ≤ (1 + η) * ‖a‖ ^ 2 + (1 + η⁻¹) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  have h2 : 2 * ‖a‖ * ‖b‖ ≤ η * ‖a‖ ^ 2 + η⁻¹ * ‖b‖ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt η * ‖a‖ - (Real.sqrt η)⁻¹ * ‖b‖) ^ 2 := sq_nonneg _
    have hs : Real.sqrt η * (Real.sqrt η)⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hη)
    have hr : Real.sqrt η * ‖a‖ * ((Real.sqrt η)⁻¹ * ‖b‖) = ‖a‖ * ‖b‖ := by
      calc Real.sqrt η * ‖a‖ * ((Real.sqrt η)⁻¹ * ‖b‖)
          = (Real.sqrt η * (Real.sqrt η)⁻¹) * (‖a‖ * ‖b‖) := by ring
        _ = ‖a‖ * ‖b‖ := by rw [hs, one_mul]
    nlinarith [Real.sq_sqrt hη.le, show ((Real.sqrt η)⁻¹) ^ 2 = η⁻¹ by
      rw [inv_pow, Real.sq_sqrt hη.le]]
  nlinarith

theorem norm_sq_add3_le {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h1 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

theorem norm_sq_sum_eq_add_cross {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) [DecidableEq ι] (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 = (∑ i ∈ s, ‖v i‖ ^ 2) +
      ∑ p ∈ (s.product s).filter (fun p ↦ p.1 ≠ p.2), ⟪v p.1, v p.2⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum]
  rw [← Finset.sum_product']
  have hsplit : s ×ˢ s = (s ×ˢ s).filter (fun p ↦ p.1 = p.2) ∪
      (s ×ˢ s).filter (fun p ↦ p.1 ≠ p.2) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint ((s ×ˢ s).filter (fun p ↦ p.1 = p.2))
      ((s ×ˢ s).filter (fun p ↦ p.1 ≠ p.2)) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  have hmap : (s ×ˢ s).filter (fun p ↦ p.1 = p.2) =
      s.map ⟨fun i ↦ (i, i), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map]
    constructor
    · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl⟩
    · rintro ⟨i, hi, h⟩; cases h; exact ⟨⟨hi, hi⟩, rfl⟩
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (v i)

/-! ### Lemma 1 (`lem:basic_decentralized_result`) -/

/-- Lemma 1(a) (`eq:sub:lem:basic_decentralized_result_1`):
`‖(W ⊗ I_d) x - (1/n)(1_n 1_nᵀ ⊗ I_d) x‖ ≤ λ_W ‖x - (1/n)(1_n 1_nᵀ ⊗ I_d) x‖`. -/
theorem basic_decentralized_result_1 {n d : ℕ} {G : SimpleGraph (Fin n)}
    {W : Matrix (Fin n) (Fin n) ℝ} (hNet : IsCommunicationNetwork G W)
    (x : NetworkSpace n d) :
    ‖Matrix.kronIdMap W x - Matrix.kronIdMap (Matrix.completeConsensus (Fin n)) x‖ ≤
      rhoW W * ‖x - Matrix.kronIdMap (Matrix.completeConsensus (Fin n)) x‖ := by
  simpa only [kronIdMap_completeConsensus] using
    norm_kronIdMap_sub_consensusLift_le hNet.doublyStochastic hNet.isSymm x

/-- Lemma 1(b) (`eq:sub:lem:basic_decentralized_result_2`):
`‖∇u(\bar{x}^t) - (1/n) ∑ ∇u_i(x_i^t)‖^2 ≤ (L^2 / n) ‖x^t - (1/n)(1_n ⊗ I_d)\bar{x}^t‖^2`. -/
theorem basic_decentralized_result_2 {n d : ℕ} [NeZero n] {L : ℝ}
    {u : Fin n → StateSpace d → ℝ} {gradU : Fin n → StateSpace d → StateSpace d}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (u i) (gradU i)) (x : NetworkSpace n d) :
    ‖globalSmoothGrad gradU (networkAvg x) - networkAvg (stackedGrad gradU x)‖ ^ 2 ≤
      L ^ 2 / n * ‖x - consensusLift (networkAvg x)‖ ^ 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hL : 0 ≤ L := (hLip 0).nonneg
  have hdiff : globalSmoothGrad gradU (networkAvg x) - networkAvg (stackedGrad gradU x) =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (gradU i (networkAvg x) - gradU i (x i)) := by
    change (n : ℝ)⁻¹ • ∑ i : Fin n, gradU i (networkAvg x) -
        (n : ℝ)⁻¹ • ∑ i : Fin n, gradU i (x i) = _
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  have hnorm_sum : ‖∑ i : Fin n, (gradU i (networkAvg x) - gradU i (x i))‖ ≤
      ∑ i : Fin n, (1 : ℝ) * (L * ‖networkAvg x - x i‖) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [one_mul]; exact (hLip i).lipschitz _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
    (fun i ↦ L * ‖networkAvg x - x i‖)
  have hsum_sq : (∑ i : Fin n, (1 : ℝ) * (L * ‖networkAvg x - x i‖)) ^ 2 ≤
      (n : ℝ) * (L ^ 2 * ‖x - consensusLift (networkAvg x)‖ ^ 2) := by
    have hL2 : ∑ i : Fin n, (L * ‖networkAvg x - x i‖) ^ 2 =
        L ^ 2 * ‖x - consensusLift (networkAvg x)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.sub_apply, consensusLift_apply, norm_sub_rev (x i)]; ring
    simpa [Finset.sum_const, nsmul_eq_mul, hL2] using hcs
  have hsum_norm_sq : ‖∑ i : Fin n, (gradU i (networkAvg x) - gradU i (x i))‖ ^ 2 ≤
      (n : ℝ) * (L ^ 2 * ‖x - consensusLift (networkAvg x)‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2).trans hsum_sq
  calc ‖globalSmoothGrad gradU (networkAvg x) - networkAvg (stackedGrad gradU x)‖ ^ 2
      = ((n : ℝ)⁻¹) ^ 2 * ‖∑ i : Fin n, (gradU i (networkAvg x) - gradU i (x i))‖ ^ 2 := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * (L ^ 2 * ‖x - consensusLift (networkAvg x)‖ ^ 2)) := by
          gcongr
    _ = L ^ 2 / n * ‖x - consensusLift (networkAvg x)‖ ^ 2 := by field_simp [hn.ne']

/-- Lemma 1(c) (`eq:sub:lem:basic_decentralized_result_3`):
`\bar{y}^t = \bar{z}^t` for all `t ≥ 1` (`k ≥ 0`). -/
theorem basic_decentralized_result_3 {Ω Ξ : Type*} {n d b₀ : ℕ}
    (cfg : DMsscaMethod Ω Ξ n d b₀) (hW : cfg.W ∈ doublyStochastic ℝ (Fin n))
    (k : ℕ) (ω : Ω) :
    networkAvg (yIter cfg k ω) = networkAvg (zIter cfg k ω) := by
  induction k with
  | zero => simp [yIter_zero]
  | succ k ih =>
    rw [yIter_succ, networkAvg_kronIdMap_of_doublyStochastic hW, networkAvg_sub,
      networkAvg_add, ih, add_sub_cancel_left]

/-- Lemma 1(d) (`eq:sub:lem:basic_decentralized_result_4`):
`‖\bar{x} - \bar{y}‖^2 ≤ (1/n) ‖x - y‖^2`. -/
theorem basic_decentralized_result_4 {n d : ℕ} [NeZero n] (x y : NetworkSpace n d) :
    ‖networkAvg x - networkAvg y‖ ^ 2 ≤ (n : ℝ)⁻¹ * ‖x - y‖ ^ 2 := by
  rw [← networkAvg_sub]; exact norm_sq_networkAvg_le (x - y)

/-! ### Lemma 2 (`lem:consnss_bound`) and Lemma 6 (`lem:sum_cnsnss_cmutatv`) -/

/-- Lemma 2 (`lem:consnss_bound`):
`(θ^{t})^2 ≤ (1 + η_1) λ_W^2 (θ^{t-1})^2 + (1 + 1/η_1) α^2 λ_W^2 ‖δ^{t-1}‖^2`. -/
theorem consensus_error_bound {Ω Ξ : Type*} {n d b₀ : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} (cfg : DMsscaMethod Ω Ξ n d b₀)
    (hNet : IsCommunicationNetwork G cfg.W) {η₁ : ℝ} (hη₁ : 0 < η₁)
    (k : ℕ) (ω : Ω) :
    thetaSeq cfg (k + 1) ω ^ 2 ≤
      (1 + η₁) * rhoW cfg.W ^ 2 * thetaSeq cfg k ω ^ 2 +
        (1 + η₁⁻¹) * cfg.α ^ 2 * rhoW cfg.W ^ 2 * ‖deltaVec cfg k ω‖ ^ 2 := by
  have hW := hNet.doublyStochastic
  let xk := xIter cfg k ω
  let δk := deltaVec cfg k ω
  have hid : thetaSeq cfg (k + 1) ω =
      ‖(Matrix.kronIdMap cfg.W xk - consensusLift (networkAvg xk)) +
        cfg.α • (Matrix.kronIdMap cfg.W δk - consensusLift (networkAvg δk))‖ := by
    change ‖xIter cfg (k + 1) ω - consensusLift (networkAvg (xIter cfg (k + 1) ω))‖ = _
    have hdx : δk = xHatIter cfg k ω - xk := rfl
    rw [xIter_succ, networkAvg_kronIdMap_of_doublyStochastic hW, networkAvg_add,
      networkAvg_smul, consensusLift_add, consensusLift_smul, map_add, map_smul, ← hdx]
    congr 1; module
  have hbd1 : ‖Matrix.kronIdMap cfg.W xk - consensusLift (networkAvg xk)‖ ≤
      rhoW cfg.W * thetaSeq cfg k ω :=
    norm_kronIdMap_sub_consensusLift_le hW hNet.isSymm xk
  have hbd2 : ‖cfg.α • (Matrix.kronIdMap cfg.W δk - consensusLift (networkAvg δk))‖ ≤
      |cfg.α| * rhoW cfg.W * ‖δk‖ := by
    have h1 := norm_kronIdMap_sub_consensusLift_le hW hNet.isSymm δk
    have h2 : ‖δk - consensusLift (networkAvg δk)‖ ≤ ‖δk‖ := by
      have hsq := norm_sq_eq_consensus_add_disagreement δk
      have hnn : 0 ≤ (n : ℝ) * ‖networkAvg δk‖ ^ 2 := by positivity
      have hsq_le : ‖δk - consensusLift (networkAvg δk)‖ ^ 2 ≤ ‖δk‖ ^ 2 := by linarith
      exact le_of_sq_le_sq hsq_le (norm_nonneg _)
    rw [norm_smul, Real.norm_eq_abs]
    calc |cfg.α| * ‖Matrix.kronIdMap cfg.W δk - consensusLift (networkAvg δk)‖
        ≤ |cfg.α| * (rhoW cfg.W * ‖δk - consensusLift (networkAvg δk)‖) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ ≤ |cfg.α| * (rhoW cfg.W * ‖δk‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
            (rhoW_nonneg cfg.W)) (abs_nonneg _)
      _ = |cfg.α| * rhoW cfg.W * ‖δk‖ := by ring
  have hy := norm_sq_add2_le (Matrix.kronIdMap cfg.W xk - consensusLift (networkAvg xk))
    (cfg.α • (Matrix.kronIdMap cfg.W δk - consensusLift (networkAvg δk))) hη₁
  have hsq1 : ‖Matrix.kronIdMap cfg.W xk - consensusLift (networkAvg xk)‖ ^ 2 ≤
      rhoW cfg.W ^ 2 * thetaSeq cfg k ω ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hbd1 2).trans_eq (by ring)
  have hsq2 : ‖cfg.α • (Matrix.kronIdMap cfg.W δk - consensusLift (networkAvg δk))‖ ^ 2 ≤
      cfg.α ^ 2 * rhoW cfg.W ^ 2 * ‖δk‖ ^ 2 := by
    calc ‖cfg.α • (Matrix.kronIdMap cfg.W δk - consensusLift (networkAvg δk))‖ ^ 2
        ≤ (|cfg.α| * rhoW cfg.W * ‖δk‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbd2 2
      _ = cfg.α ^ 2 * rhoW cfg.W ^ 2 * ‖δk‖ ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  rw [hid]
  calc ‖(Matrix.kronIdMap cfg.W xk - consensusLift (networkAvg xk)) +
          cfg.α • (Matrix.kronIdMap cfg.W δk - consensusLift (networkAvg δk))‖ ^ 2
      ≤ (1 + η₁) * ‖Matrix.kronIdMap cfg.W xk - consensusLift (networkAvg xk)‖ ^ 2 +
          (1 + η₁⁻¹) * ‖cfg.α • (Matrix.kronIdMap cfg.W δk -
            consensusLift (networkAvg δk))‖ ^ 2 := hy
    _ ≤ (1 + η₁) * (rhoW cfg.W ^ 2 * thetaSeq cfg k ω ^ 2) +
          (1 + η₁⁻¹) * (cfg.α ^ 2 * rhoW cfg.W ^ 2 * ‖δk‖ ^ 2) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hsq1 (by positivity))
            (mul_le_mul_of_nonneg_left hsq2 (add_nonneg zero_le_one (inv_nonneg.mpr hη₁.le)))
    _ = (1 + η₁) * rhoW cfg.W ^ 2 * thetaSeq cfg k ω ^ 2 +
          (1 + η₁⁻¹) * cfg.α ^ 2 * rhoW cfg.W ^ 2 * ‖δk‖ ^ 2 := by ring

theorem thetaSeq_zero {Ω Ξ : Type*} {n d b₀ : ℕ} [NeZero n]
    (cfg : DMsscaMethod Ω Ξ n d b₀) (ω : Ω) : thetaSeq cfg 0 ω = 0 := by
  change ‖xIter cfg 0 ω - consensusLift (networkAvg (xIter cfg 0 ω))‖ = 0
  simp [xIter_zero]

/-- Lemma 6 (`lem:sum_cnsnss_cmutatv`):
`∑_{t=1}^T E[(θ^t)^2] ≤ (4 α^2 λ_W^2 / (1 - λ_W^2)^2) ∑_{t=1}^{T-1} E[‖δ^t‖^2]`. -/
theorem sum_thetaSeq_sq_pointwise_le {Ω Ξ : Type*} {n d b₀ : ℕ} [NeZero n]
    {G : SimpleGraph (Fin n)} (cfg : DMsscaMethod Ω Ξ n d b₀)
    (hNet : IsCommunicationNetwork G cfg.W) (T : ℕ) (hT : 1 ≤ T) (ω : Ω) :
    ∑ k ∈ Finset.range T, thetaSeq cfg k ω ^ 2 ≤
      4 * cfg.α ^ 2 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2 *
        ∑ k ∈ Finset.range (T - 1), ‖deltaVec cfg k ω‖ ^ 2 := by
  set lam := rhoW cfg.W
  have hlam0 : 0 ≤ lam := rhoW_nonneg cfg.W
  have hlam1 : lam < 1 := rhoW_lt_one hNet
  have hlamsq0 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hlamsq1 : lam ^ 2 < 1 := by nlinarith
  have h1m : 0 < 1 - lam ^ 2 := sub_pos.mpr hlamsq1
  rcases eq_or_lt_of_le hlam0 with hlamz | hlampos
  · have hstep : ∀ k, thetaSeq cfg (k + 1) ω ^ 2 ≤ 0 := fun k ↦ by
      have hc := consensus_error_bound cfg hNet zero_lt_one k ω
      simpa [lam, ← hlamz] using hc
    have hsum0 : ∑ k ∈ Finset.range T, thetaSeq cfg k ω ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      cases k with
      | zero => simp [thetaSeq_zero]
      | succ m => exact le_antisymm (hstep m) (sq_nonneg _)
    rw [hsum0, ← hlamz]; simp
  · have hlamsq_pos : 0 < lam ^ 2 := sq_pos_of_pos hlampos
    let η₁ : ℝ := (1 - lam ^ 2) / (2 * lam ^ 2)
    have hη₁ : 0 < η₁ := div_pos h1m (by positivity)
    have hq_eq : (1 + η₁) * lam ^ 2 = (1 + lam ^ 2) / 2 := by
      dsimp only [η₁]; field_simp [hlamsq_pos.ne']; ring
    have hQ_eq : (1 + η₁⁻¹) * cfg.α ^ 2 * lam ^ 2 =
        cfg.α ^ 2 * lam ^ 2 * (1 + lam ^ 2) / (1 - lam ^ 2) := by
      dsimp only [η₁]; field_simp [h1m.ne', hlamsq_pos.ne']; ring
    have hrec : ∀ k, thetaSeq cfg (k + 1) ω ^ 2 ≤ (1 + lam ^ 2) / 2 * thetaSeq cfg k ω ^ 2 +
        2 * cfg.α ^ 2 * lam ^ 2 / (1 - lam ^ 2) * ‖deltaVec cfg k ω‖ ^ 2 + 0 := fun k ↦ by
      have hc := consensus_error_bound cfg hNet hη₁ k ω
      rw [hq_eq, hQ_eq] at hc
      have h1add : 1 + lam ^ 2 ≤ 2 := by linarith
      have hle : cfg.α ^ 2 * lam ^ 2 * (1 + lam ^ 2) / (1 - lam ^ 2) * ‖deltaVec cfg k ω‖ ^ 2 ≤
          2 * cfg.α ^ 2 * lam ^ 2 / (1 - lam ^ 2) * ‖deltaVec cfg k ω‖ ^ 2 := by
        have hcoeff : cfg.α ^ 2 * lam ^ 2 * (1 + lam ^ 2) / (1 - lam ^ 2) ≤
            2 * cfg.α ^ 2 * lam ^ 2 / (1 - lam ^ 2) :=
          div_le_div_of_nonneg_right
            (by nlinarith [sq_nonneg (cfg.α * lam)]) h1m.le
        exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      linarith
    have hsb := seq_bnd_range (V := fun k ↦ thetaSeq cfg k ω ^ 2)
      (Q := fun k ↦ 2 * cfg.α ^ 2 * lam ^ 2 / (1 - lam ^ 2) * ‖deltaVec cfg k ω‖ ^ 2)
      (C := 0) (q := (1 + lam ^ 2) / 2) le_rfl (by positivity) (by linarith)
      (fun _ ↦ sq_nonneg _) (fun _ ↦ by positivity) hrec T hT
    have h1mq : 1 - (1 + lam ^ 2) / 2 = (1 - lam ^ 2) / 2 := by ring
    rw [thetaSeq_zero, zero_pow two_ne_zero, zero_div, zero_add, zero_mul, zero_div, add_zero,
      ← Finset.mul_sum, h1mq] at hsb
    refine hsb.trans_eq ?_
    field_simp [h1m.ne']; ring

/-- Expectation form of Lemma 6 (`lem:sum_cnsnss_cmutatv`). -/
theorem sum_thetaSeq_sq_le {Ω Ξ : Type*} [MeasurableSpace Ω] {n d b₀ : ℕ} [NeZero n]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : SimpleGraph (Fin n)}
    (cfg : DMsscaMethod Ω Ξ n d b₀) (hNet : IsCommunicationNetwork G cfg.W)
    (hThInt : ∀ k, Integrable (fun ω ↦ thetaSeq cfg k ω ^ 2) P)
    (hDlInt : ∀ k, Integrable (fun ω ↦ ‖deltaVec cfg k ω‖ ^ 2) P)
    (T : ℕ) (hT : 1 ≤ T) :
    ∑ k ∈ Finset.range T, ∫ ω, thetaSeq cfg k ω ^ 2 ∂P ≤
      4 * cfg.α ^ 2 * rhoW cfg.W ^ 2 / (1 - rhoW cfg.W ^ 2) ^ 2 *
        ∑ k ∈ Finset.range (T - 1), ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P := by
  have hint_sum : ∀ s : Finset ℕ, ∀ f : ℕ → Ω → ℝ, (∀ k ∈ s, Integrable (f k) P) →
      Integrable (fun ω ↦ ∑ k ∈ s, f k ω) P ∧
        ∫ ω, (∑ k ∈ s, f k ω) ∂P = ∑ k ∈ s, ∫ ω, f k ω ∂P := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have haI := hf a (Finset.mem_insert_self a s)
      have hsI := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      refine ⟨(haI.add hsI.1).congr (Eventually.of_forall fun ω ↦ by
        simp [Finset.sum_insert ha]), ?_⟩
      simp_rw [Finset.sum_insert ha]
      rw [integral_add haI hsI.1, hsI.2]
  have hL := hint_sum (Finset.range T) (fun k ω ↦ thetaSeq cfg k ω ^ 2) fun k _ ↦ hThInt k
  have hR := hint_sum (Finset.range (T - 1)) (fun k ω ↦ ‖deltaVec cfg k ω‖ ^ 2) fun k _ ↦ hDlInt k
  have hm := integral_mono hL.1 (hR.1.const_mul _) (sum_thetaSeq_sq_pointwise_le cfg hNet T hT)
  rw [hL.2, integral_const_mul, hR.2] at hm
  exact hm

/-! ### Lemma 3 (`lem: error_in_grad_esti`) -/

theorem integrable_norm_sq_sub_of_memLp {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → E} [NormedAddCommGroup E] (hf : MemLp f 2 P)
    (hg : MemLp g 2 P) : Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) P :=
  (hf.sub hg).norm.integrable_sq

theorem integrable_inner_of_memLp {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → E} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) : Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P :=
    hf.aestronglyMeasurable.inner hg.aestronglyMeasurable
  have hbd : Integrable (fun ω ↦ (‖f ω‖ ^ 2 + ‖g ω‖ ^ 2) / 2) P :=
    (hf.norm.integrable_sq.add hg.norm.integrable_sq).div_const 2
  refine hbd.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  have hcs : |⟪f ω, g ω⟫_ℝ| ≤ ‖f ω‖ * ‖g ω‖ := abs_real_inner_le_norm _ _
  have ham : 2 * (‖f ω‖ * ‖g ω‖) ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2 := by
    rw [← mul_assoc]; exact two_mul_le_add_sq _ _
  rw [Real.norm_eq_abs]; linarith

theorem measurable_eval_piLp_local {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {F : Ω → NetworkSpace n d} (hF : Measurable F) (i : Fin n) : Measurable fun ω ↦ F ω i :=
  (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hF)

theorem integrable_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ a ∈ s, Integrable (f a) P) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haI := hf a (Finset.mem_insert_self a s)
    have hsI := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    exact (haI.add hsI).congr (Eventually.of_forall fun ω ↦ by simp [Finset.sum_insert ha])

theorem integral_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ a ∈ s, Integrable (f a) P) :
    ∫ ω, (∑ a ∈ s, f a ω) ∂P = ∑ a ∈ s, ∫ ω, f a ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haI := hf a (Finset.mem_insert_self a s)
    have hsI := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hIs : Integrable (fun ω ↦ ∑ b ∈ s, f b ω) P :=
      integrable_finset_sum_local s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add haI hIs, hsI]

theorem memLp_finset_sum_local {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} (s : Finset ι) (f : ι → Ω → E) (hf : ∀ a ∈ s, MemLp (f a) 2 P) :
    MemLp (fun ω ↦ ∑ a ∈ s, f a ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    exact (show (fun ω ↦ ∑ b ∈ insert a s, f b ω) = fun ω ↦ f a ω + ∑ b ∈ s, f b ω
      from funext fun _ ↦ Finset.sum_insert ha) ▸
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

theorem memLp_stackedGrad {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin n → Measure Ξ}
    {cfg : DMsscaMethod Ω Ξ n d b₀} {gradU : Fin n → StateSpace d → StateSpace d} {L : ℝ}
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    {X : Ω → NetworkSpace n d} (hX_meas : Measurable X) (hX_Lp : MemLp X 2 P) :
    MemLp (fun ω ↦ stackedGrad gradU (X ω)) 2 P := by
  have := hOra.isProbabilityMeasure_marginal
  rw [memLp_piLp_iff]; intro i
  have hgu : Measurable (gradU i) := by
    have hm : Measurable fun x ↦ ∫ ξ, Function.uncurry (cfg.gradF i) (x, ξ) ∂(ν i) :=
      ((hGradMeas i).stronglyMeasurable.integral_prod_right).measurable
    exact (funext fun x ↦ hUnb.2 i x :
      (fun x ↦ ∫ ξ, Function.uncurry (cfg.gradF i) (x, ξ) ∂(ν i)) = gradU i) ▸ hm
  have hXi := memLp_piLp_iff.mp hX_Lp i
  have hXm := measurable_eval_piLp_local hX_meas i
  have hnorm : ∀ ω, ‖gradU i (X ω i)‖ ≤ L * ‖X ω i‖ + ‖gradU i 0‖ := fun ω ↦ by
    have h1 : ‖gradU i (X ω i) - gradU i 0‖ ≤ L * ‖X ω i‖ := by
      simpa [sub_zero] using hMSS.norm_gradU_sub_le hUnb i (X ω i) 0
    calc ‖gradU i (X ω i)‖ = ‖(gradU i (X ω i) - gradU i 0) + gradU i 0‖ := by abel_nf
      _ ≤ ‖gradU i (X ω i) - gradU i 0‖ + ‖gradU i 0‖ := norm_add_le _ _
      _ ≤ L * ‖X ω i‖ + ‖gradU i 0‖ := add_le_add h1 le_rfl
  exact ((hXi.norm.const_mul L).add (memLp_const ‖gradU i 0‖)).mono'
    (hgu.comp hXm).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by simpa using hnorm ω)

theorem memLp_stepGradDiff_coord {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin n → Measure Ξ}
    {cfg : DMsscaMethod Ω Ξ n d b₀} {gradU : Fin n → StateSpace d → StateSpace d} {L μ : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hW : cfg.W ∈ doublyStochastic ℝ (Fin n)) (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    (k : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
      cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω)) 2 P ∧
    MemLp (fun ω ↦ cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω) -
      gradU i (xIter cfg k ω i)) 2 P ∧
    MemLp (fun ω ↦ gradU i (xIter cfg (k + 1) ω i) - gradU i (xIter cfg k ω i)) 2 P ∧
    MemLp (fun ω ↦ zIter cfg k ω i - gradU i (xIter cfg k ω i)) 2 P := by
  have := hOra.isProbabilityMeasure_marginal
  have hmeas := dmsscaTraj_measurable hOra.measurable_init hOra.measurable_step
    hGradMeas hSurrMeas hDiff hSC hg hh hxInit
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hW hα0 hα1
  let ℋ := histFiltration cfg.ξInit cfg.ξStep hOra.measurable_init hOra.measurable_step
  have hxk_m : Measurable[ℋ k] (fun ω ↦ xIter cfg k ω i) :=
    @measurable_eval_piLp_local Ω (ℋ k) n d _ (hmeas k).1 i
  have hxk1_m : Measurable[ℋ k] (fun ω ↦ xIter cfg (k + 1) ω i) :=
    @measurable_eval_piLp_local Ω (ℋ k) n d _ (measurable_xIter_succ hOra.measurable_init
      hOra.measurable_step hGradMeas hSurrMeas hDiff hSC hg hh hxInit k) i
  have hg1 := memLp_two_gradF_comp_of_indep hOra hGradMeas hMSS (k := k) (i := i) hxk1_m
    (memLp_piLp_iff.mp (hLp (k + 1)).1 i)
  have hg0 := memLp_two_gradF_comp_of_indep hOra hGradMeas hMSS (k := k) (i := i) hxk_m
    (memLp_piLp_iff.mp (hLp k).1 i)
  have hstk0 := memLp_piLp_iff.mp (memLp_stackedGrad hGradMeas hUnb hMSS hOra
    ((hmeas k).1.mono (ℋ.le k) le_rfl) (hLp k).1) i
  have hstk1 := memLp_piLp_iff.mp (memLp_stackedGrad hGradMeas hUnb hMSS hOra
    ((hmeas (k + 1)).1.mono (ℋ.le (k + 1)) le_rfl) (hLp (k + 1)).1) i
  exact ⟨hg1.sub hg0, hg0.sub hstk0, hstk1.sub hstk0,
    (memLp_piLp_iff.mp (hLp k).2.1 i).sub hstk0⟩

theorem memLp_networkAvg {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {X : Ω → NetworkSpace n d} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ networkAvg (X ω)) 2 P :=
  (memLp_finset_sum_local Finset.univ (fun i ω ↦ X ω i) fun i _ ↦
    memLp_piLp_iff.mp hX i).const_smul (n : ℝ)⁻¹

theorem memLp_consensusLift {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {V : Ω → StateSpace d} (hV : MemLp V 2 P) :
    MemLp (fun ω ↦ consensusLift (n := n) (V ω)) 2 P := by
  rw [memLp_piLp_iff]; intro _; exact hV

theorem u_step_diff_norm_sq_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀} {L μ : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hW : cfg.W ∈ doublyStochastic ℝ (Fin n)) (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    (k : ℕ) :
    ∫ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ∂P ≤
      3 * ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
          (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 +
          thetaSeq cfg k ω ^ 2 ∂P := by
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hW hα0 hα1
  have hpt : ∀ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ≤
      3 * (thetaSeq cfg (k + 1) ω ^ 2 +
        (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 +
        thetaSeq cfg k ω ^ 2) := fun ω ↦ by
    have hsplit : xIter cfg (k + 1) ω - xIter cfg k ω =
        (xIter cfg (k + 1) ω - consensusLift (networkAvg (xIter cfg (k + 1) ω))) +
        (consensusLift (networkAvg (xIter cfg (k + 1) ω)) -
          consensusLift (networkAvg (xIter cfg k ω))) +
        (consensusLift (networkAvg (xIter cfg k ω)) - xIter cfg k ω) := by abel
    have havg : networkAvg (xIter cfg (k + 1) ω) - networkAvg (xIter cfg k ω) =
        cfg.α • networkAvg (deltaVec cfg k ω) := by
      rw [xIter_succ, networkAvg_kronIdMap_of_doublyStochastic hW, networkAvg_add,
        networkAvg_smul, add_sub_cancel_left]; rfl
    have hmid : ‖consensusLift (n := n) (networkAvg (xIter cfg (k + 1) ω)) -
          consensusLift (n := n) (networkAvg (xIter cfg k ω))‖ ^ 2 =
        (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 := by
      rw [← consensusLift_sub, havg, consensusLift_smul, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, norm_sq_consensusLift]; ring
    have hlast : ‖consensusLift (networkAvg (xIter cfg k ω)) - xIter cfg k ω‖ =
        thetaSeq cfg k ω := norm_sub_rev _ _
    calc ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2
        ≤ 3 * (thetaSeq cfg (k + 1) ω ^ 2 +
            ‖consensusLift (n := n) (networkAvg (xIter cfg (k + 1) ω)) -
              consensusLift (n := n) (networkAvg (xIter cfg k ω))‖ ^ 2 +
            ‖consensusLift (n := n) (networkAvg (xIter cfg k ω)) - xIter cfg k ω‖ ^ 2) := by
            rw [hsplit]; exact norm_sq_add3_le _ _ _
      _ = 3 * (thetaSeq cfg (k + 1) ω ^ 2 +
            (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 +
            thetaSeq cfg k ω ^ 2) := by rw [hmid, hlast]
  have hL_int : Integrable (fun ω ↦ ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2) P :=
    ((hLp (k + 1)).1.sub (hLp k).1).norm.integrable_sq
  have hTh : ∀ m, Integrable (fun ω ↦ thetaSeq cfg m ω ^ 2) P := fun m ↦
    ((hLp m).1.sub (memLp_consensusLift (memLp_networkAvg (hLp m).1))).norm.integrable_sq
  have hDl : Integrable (fun ω ↦ (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2) P :=
    ((memLp_networkAvg ((hLp k).2.2.2.1.sub (hLp k).1)).norm.integrable_sq).const_mul _
  have hR_int : Integrable (fun ω ↦ 3 * (thetaSeq cfg (k + 1) ω ^ 2 +
      (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 +
      thetaSeq cfg k ω ^ 2)) P := (((hTh (k + 1)).add hDl).add (hTh k)).const_mul 3
  exact (integral_mono hL_int hR_int hpt).trans_eq (integral_const_mul 3 _)

private lemma integral_step_var_coord_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    {gradU : Fin n → StateSpace d → StateSpace d} {σ : Fin n → ℝ} {L μ : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hW : cfg.W ∈ doublyStochastic ℝ (Fin n)) (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    {η : ℝ} (hη : 0 < η) (k : ℕ) (i : Fin n) :
    let e := fun ω ↦ zIter cfg (k + 1) ω i - gradU i (xIter cfg (k + 1) ω i)
    let e0 := fun ω ↦ zIter cfg k ω i - gradU i (xIter cfg k ω i)
    ∫ ω, ‖e ω‖ ^ 2 ∂P ≤ (1 - cfg.β) ^ 2 * ∫ ω, ‖e0 ω‖ ^ 2 ∂P +
      (1 - cfg.β) ^ 2 * (1 + η⁻¹) * L ^ 2 *
        ∫ ω, ‖xIter cfg (k + 1) ω i - xIter cfg k ω i‖ ^ 2 ∂P +
      (1 + η) * cfg.β ^ 2 * (σ i) ^ 2 ∧
    (∀ j : Fin n, i ≠ j →
      ∫ ω, ⟪e ω, zIter cfg (k + 1) ω j - gradU j (xIter cfg (k + 1) ω j)⟫_ℝ ∂P =
        (1 - cfg.β) ^ 2 * ∫ ω, ⟪e0 ω,
          zIter cfg k ω j - gradU j (xIter cfg k ω j)⟫_ℝ ∂P) := by
  have := hOra.isProbabilityMeasure_marginal
  have hmeas := dmsscaTraj_measurable hOra.measurable_init hOra.measurable_step
    hGradMeas hSurrMeas hDiff hSC hg hh hxInit
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hW hα0 hα1
  let ℋ := histFiltration cfg.ξInit cfg.ξStep hOra.measurable_init hOra.measurable_step
  have hmem := fun r ↦ memLp_stepGradDiff_coord hOra hGradMeas hUnb hMSS hSurrMeas hDiff hTan hSC
    hg hh hxInit hW hα0 hα1 k r
  have hxm : ∀ r, Measurable[ℋ k] (fun ω ↦ xIter cfg k ω r) := fun r ↦
    @measurable_eval_piLp_local Ω (ℋ k) n d _ (hmeas k).1 r
  have hxm1 : ∀ r, Measurable[ℋ k] (fun ω ↦ xIter cfg (k + 1) ω r) := fun r ↦
    @measurable_eval_piLp_local Ω (ℋ k) n d _ (measurable_xIter_succ hOra.measurable_init
      hOra.measurable_step hGradMeas hSurrMeas hDiff hSC hg hh hxInit k) r
  have hzm : ∀ r, Measurable[ℋ k] (fun ω ↦ zIter cfg k ω r) := fun r ↦
    @measurable_eval_piLp_local Ω (ℋ k) n d _ (hmeas k).2.1 r
  have hgu_meas : ∀ r, Measurable (gradU r) := fun r ↦ by
    have hm : Measurable fun x ↦ ∫ ξ, Function.uncurry (cfg.gradF r) (x, ξ) ∂(ν r) :=
      ((hGradMeas r).stronglyMeasurable.integral_prod_right).measurable
    exact (funext fun x ↦ hUnb.2 r x :
      (fun x ↦ ∫ ξ, Function.uncurry (cfg.gradF r) (x, ξ) ∂(ν r)) = gradU r) ▸ hm
  have hem : ∀ r, Measurable[ℋ k] (fun ω ↦ zIter cfg k ω r - gradU r (xIter cfg k ω r)) :=
    fun r ↦ (hzm r).sub ((hgu_meas r).comp (hxm r))
  have hgu_diff_m : ∀ r, Measurable[ℋ k]
      (fun ω ↦ gradU r (xIter cfg (k + 1) ω r) - gradU r (xIter cfg k ω r)) :=
    fun r ↦ ((hgu_meas r).comp (hxm1 r)).sub ((hgu_meas r).comp (hxm r))
  have he_eq : ∀ r ω, zIter cfg (k + 1) ω r - gradU r (xIter cfg (k + 1) ω r) =
      (1 - cfg.β) • (zIter cfg k ω r - gradU r (xIter cfg k ω r)) +
      ((1 - cfg.β) • ((cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω) -
          cfg.gradF r (xIter cfg k ω r) (cfg.ξStep k r ω)) -
        (gradU r (xIter cfg (k + 1) ω r) - gradU r (xIter cfg k ω r))) +
      cfg.β • (cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω) -
        gradU r (xIter cfg (k + 1) ω r))) := fun r ω ↦ by
    rw [zIter_succ]; module
  have hstk : ∀ m r, MemLp (fun ω ↦ gradU r (xIter cfg m ω r)) 2 P := fun m r ↦
    memLp_piLp_iff.mp (memLp_stackedGrad hGradMeas hUnb hMSS hOra
      ((hmeas m).1.mono (ℋ.le m) le_rfl) (hLp m).1) r
  have hg1_Lp : ∀ r, MemLp (fun ω ↦
      cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω)) 2 P := fun r ↦
    memLp_two_gradF_comp_of_indep hOra hGradMeas hMSS (k := k) (i := r) (hxm1 r)
      (memLp_piLp_iff.mp (hLp (k + 1)).1 r)
  have hD_Lp : ∀ r, MemLp (fun ω ↦
      (cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω) -
        cfg.gradF r (xIter cfg k ω r) (cfg.ξStep k r ω)) -
      (gradU r (xIter cfg (k + 1) ω r) - gradU r (xIter cfg k ω r))) 2 P := fun r ↦
    (hmem r).1.sub (hmem r).2.2.1
  have hN_Lp : ∀ r, MemLp (fun ω ↦
      cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω) -
        gradU r (xIter cfg (k + 1) ω r)) 2 P := fun r ↦
    (hg1_Lp r).sub (hstk (k + 1) r)
  have hR_Lp : ∀ r, MemLp (fun ω ↦
      (1 - cfg.β) • ((cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω) -
          cfg.gradF r (xIter cfg k ω r) (cfg.ξStep k r ω)) -
        (gradU r (xIter cfg (k + 1) ω r) - gradU r (xIter cfg k ω r))) +
      cfg.β • (cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω) -
        gradU r (xIter cfg (k + 1) ω r))) 2 P := fun r ↦
    ((hD_Lp r).const_smul (1 - cfg.β)).add ((hN_Lp r).const_smul cfg.β)
  let R : Fin n → Ω → StateSpace d := fun r ω ↦
    (1 - cfg.β) • ((cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω) -
        cfg.gradF r (xIter cfg k ω r) (cfg.ξStep k r ω)) -
      (gradU r (xIter cfg (k + 1) ω r) - gradU r (xIter cfg k ω r))) +
    cfg.β • (cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω) -
      gradU r (xIter cfg (k + 1) ω r))
  have hR_orth_past : ∀ r (A : Ω → StateSpace d),
      Measurable[ℋ k] A → MemLp A 2 P →
      ∫ ω, ⟪A ω, R r ω⟫_ℝ ∂P = 0 := fun r A hA_m hA_Lp ↦ by
    have hD1 := integral_inner_past_sub_gradU_eq_zero hOra hGradMeas hUnb hMSS (k := k) (i := r)
      hA_m (hxm1 r) hA_Lp (memLp_piLp_iff.mp (hLp (k + 1)).1 r)
    have hD0 := integral_inner_past_sub_gradU_eq_zero hOra hGradMeas hUnb hMSS (k := k) (i := r)
      hA_m (hxm r) hA_Lp (memLp_piLp_iff.mp (hLp k).1 r)
    have hI1 : Integrable (fun ω ↦ ⟪A ω, cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω) -
        gradU r (xIter cfg (k + 1) ω r)⟫_ℝ) P :=
      integrable_inner_of_memLp hA_Lp (hN_Lp r)
    have hI0 : Integrable (fun ω ↦ ⟪A ω, cfg.gradF r (xIter cfg k ω r) (cfg.ξStep k r ω) -
        gradU r (xIter cfg k ω r)⟫_ℝ) P :=
      integrable_inner_of_memLp hA_Lp (hmem r).2.1
    have hID : Integrable (fun ω ↦ ⟪A ω, (cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω) -
        cfg.gradF r (xIter cfg k ω r) (cfg.ξStep k r ω)) -
        (gradU r (xIter cfg (k + 1) ω r) - gradU r (xIter cfg k ω r))⟫_ℝ) P :=
      integrable_inner_of_memLp hA_Lp (hD_Lp r)
    have hD_zero : ∫ ω, ⟪A ω, (cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω) -
        cfg.gradF r (xIter cfg k ω r) (cfg.ξStep k r ω)) -
        (gradU r (xIter cfg (k + 1) ω r) - gradU r (xIter cfg k ω r))⟫_ℝ ∂P = 0 := by
      have hpt : (fun ω ↦ ⟪A ω, (cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω) -
          cfg.gradF r (xIter cfg k ω r) (cfg.ξStep k r ω)) -
          (gradU r (xIter cfg (k + 1) ω r) - gradU r (xIter cfg k ω r))⟫_ℝ) =
          fun ω ↦ ⟪A ω, cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω) -
            gradU r (xIter cfg (k + 1) ω r)⟫_ℝ -
          ⟪A ω, cfg.gradF r (xIter cfg k ω r) (cfg.ξStep k r ω) -
            gradU r (xIter cfg k ω r)⟫_ℝ := funext fun ω ↦ by
        rw [← inner_sub_right]; congr 1; abel
      rw [hpt, integral_sub hI1 hI0, hD1, hD0, sub_zero]
    have hptR : (fun ω ↦ ⟪A ω, R r ω⟫_ℝ) = fun ω ↦
        (1 - cfg.β) * ⟪A ω, (cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω) -
            cfg.gradF r (xIter cfg k ω r) (cfg.ξStep k r ω)) -
          (gradU r (xIter cfg (k + 1) ω r) - gradU r (xIter cfg k ω r))⟫_ℝ +
        cfg.β * ⟪A ω, cfg.gradF r (xIter cfg (k + 1) ω r) (cfg.ξStep k r ω) -
          gradU r (xIter cfg (k + 1) ω r)⟫_ℝ := funext fun ω ↦ by
      dsimp only [R]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [hptR, integral_add (hID.const_mul _) (hI1.const_mul _),
      integral_const_mul, integral_const_mul, hD_zero, hD1]; ring
  have hR_orth_cross : ∀ r s : Fin n, r ≠ s → ∫ ω, ⟪R r ω, R s ω⟫_ℝ ∂P = 0 := fun r s hrs ↦ by
    have hsplitR : ∀ q ω, R q ω =
        (cfg.gradF q (xIter cfg (k + 1) ω q) (cfg.ξStep k q ω) -
          gradU q (xIter cfg (k + 1) ω q)) -
        (1 - cfg.β) • (cfg.gradF q (xIter cfg k ω q) (cfg.ξStep k q ω) -
          gradU q (xIter cfg k ω q)) := fun q ω ↦ by dsimp only [R]; module
    let A₁ : Fin n → Ω → StateSpace d := fun q ω ↦
      cfg.gradF q (xIter cfg (k + 1) ω q) (cfg.ξStep k q ω) - gradU q (xIter cfg (k + 1) ω q)
    let A₀ : Fin n → Ω → StateSpace d := fun q ω ↦
      cfg.gradF q (xIter cfg k ω q) (cfg.ξStep k q ω) - gradU q (xIter cfg k ω q)
    have h11 := integral_inner_cross_step_eq_zero hOra hGradMeas hUnb hMSS hrs (hxm1 r) (hxm1 s)
      (memLp_piLp_iff.mp (hLp (k + 1)).1 r) (memLp_piLp_iff.mp (hLp (k + 1)).1 s)
    have h10 := integral_inner_cross_step_eq_zero hOra hGradMeas hUnb hMSS hrs (hxm1 r) (hxm s)
      (memLp_piLp_iff.mp (hLp (k + 1)).1 r) (memLp_piLp_iff.mp (hLp k).1 s)
    have h01 := integral_inner_cross_step_eq_zero hOra hGradMeas hUnb hMSS hrs (hxm r) (hxm1 s)
      (memLp_piLp_iff.mp (hLp k).1 r) (memLp_piLp_iff.mp (hLp (k + 1)).1 s)
    have h00 := integral_inner_cross_step_eq_zero hOra hGradMeas hUnb hMSS hrs (hxm r) (hxm s)
      (memLp_piLp_iff.mp (hLp k).1 r) (memLp_piLp_iff.mp (hLp k).1 s)
    have hI11 : Integrable (fun ω ↦ ⟪A₁ r ω, A₁ s ω⟫_ℝ) P :=
      integrable_inner_of_memLp (hN_Lp r) (hN_Lp s)
    have hI10 : Integrable (fun ω ↦ ⟪A₁ r ω, A₀ s ω⟫_ℝ) P :=
      integrable_inner_of_memLp (hN_Lp r) (hmem s).2.1
    have hI01 : Integrable (fun ω ↦ ⟪A₀ r ω, A₁ s ω⟫_ℝ) P :=
      integrable_inner_of_memLp (hmem r).2.1 (hN_Lp s)
    have hI00 : Integrable (fun ω ↦ ⟪A₀ r ω, A₀ s ω⟫_ℝ) P :=
      integrable_inner_of_memLp (hmem r).2.1 (hmem s).2.1
    have hpt : (fun ω ↦ ⟪R r ω, R s ω⟫_ℝ) = fun ω ↦ ⟪A₁ r ω, A₁ s ω⟫_ℝ -
        (1 - cfg.β) * ⟪A₁ r ω, A₀ s ω⟫_ℝ - (1 - cfg.β) * ⟪A₀ r ω, A₁ s ω⟫_ℝ +
        (1 - cfg.β) * ((1 - cfg.β) * ⟪A₀ r ω, A₀ s ω⟫_ℝ) := funext fun ω ↦ by
      rw [hsplitR r ω, hsplitR s ω]
      change ⟪A₁ r ω - (1 - cfg.β) • A₀ r ω, A₁ s ω - (1 - cfg.β) • A₀ s ω⟫_ℝ = _
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      ring
    have hI10m : Integrable (fun ω ↦ (1 - cfg.β) * ⟪A₁ r ω, A₀ s ω⟫_ℝ) P := hI10.const_mul _
    have hI01m : Integrable (fun ω ↦ (1 - cfg.β) * ⟪A₀ r ω, A₁ s ω⟫_ℝ) P := hI01.const_mul _
    have hI00m : Integrable (fun ω ↦ (1 - cfg.β) * ((1 - cfg.β) * ⟪A₀ r ω, A₀ s ω⟫_ℝ)) P :=
      (hI00.const_mul _).const_mul _
    rw [hpt]
    have h12 : ∫ ω, (⟪A₁ r ω, A₁ s ω⟫_ℝ - (1 - cfg.β) * ⟪A₁ r ω, A₀ s ω⟫_ℝ) ∂P = 0 := by
      have h := integral_sub hI11 hI10m
      rw [integral_const_mul, h11, h10, mul_zero, sub_zero] at h; exact h
    have h123 : ∫ ω, ((⟪A₁ r ω, A₁ s ω⟫_ℝ - (1 - cfg.β) * ⟪A₁ r ω, A₀ s ω⟫_ℝ) -
        (1 - cfg.β) * ⟪A₀ r ω, A₁ s ω⟫_ℝ) ∂P = 0 := by
      have h := integral_sub (hI11.sub hI10m) hI01m
      have h' : ∫ ω, ((fun ω ↦ ⟪A₁ r ω, A₁ s ω⟫_ℝ) -
          (fun ω ↦ (1 - cfg.β) * ⟪A₁ r ω, A₀ s ω⟫_ℝ)) ω ∂P = 0 := h12
      rw [h', integral_const_mul, h01, mul_zero, sub_zero] at h; exact h
    have h1234 := integral_add ((hI11.sub hI10m).sub hI01m) hI00m
    have h' : ∫ ω, (((fun ω ↦ ⟪A₁ r ω, A₁ s ω⟫_ℝ) -
        (fun ω ↦ (1 - cfg.β) * ⟪A₁ r ω, A₀ s ω⟫_ℝ)) -
        (fun ω ↦ (1 - cfg.β) * ⟪A₀ r ω, A₁ s ω⟫_ℝ)) ω ∂P = 0 := h123
    rw [h'] at h1234
    have h4 : ∫ ω, (1 - cfg.β) * ((1 - cfg.β) * ⟪A₀ r ω, A₀ s ω⟫_ℝ) ∂P = 0 := by
      rw [integral_const_mul, integral_const_mul, h00, mul_zero, mul_zero]
    rw [h4, add_zero] at h1234
    exact h1234
  refine ⟨?_, ?_⟩
  · have hsplit_e : ∀ ω, zIter cfg (k + 1) ω i - gradU i (xIter cfg (k + 1) ω i) =
        (1 - cfg.β) • (zIter cfg k ω i - gradU i (xIter cfg k ω i)) + R i ω :=
      fun ω ↦ by dsimp only [R]; exact he_eq i ω
    have he0_Lp : MemLp (fun ω ↦ zIter cfg k ω i - gradU i (xIter cfg k ω i)) 2 P :=
      (hmem i).2.2.2
    have hI_sq0 := he0_Lp.norm.integrable_sq.const_mul ((1 - cfg.β) ^ 2)
    have hI_in := integrable_inner_of_memLp (he0_Lp.const_smul (1 - cfg.β)) (hR_Lp i)
    have hI_R := (hR_Lp i).norm.integrable_sq
    have hnorm_eq : (fun ω ↦ ‖zIter cfg (k + 1) ω i - gradU i (xIter cfg (k + 1) ω i)‖ ^ 2) =
        fun ω ↦ (1 - cfg.β) ^ 2 * ‖zIter cfg k ω i - gradU i (xIter cfg k ω i)‖ ^ 2 +
          2 * ⟪(1 - cfg.β) • (zIter cfg k ω i - gradU i (xIter cfg k ω i)), R i ω⟫_ℝ +
          ‖R i ω‖ ^ 2 := funext fun ω ↦ by
      rw [hsplit_e ω, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hcross0 : ∫ ω, ⟪(1 - cfg.β) • (zIter cfg k ω i - gradU i (xIter cfg k ω i)),
        R i ω⟫_ℝ ∂P = 0 := by
      have h1 : ∫ ω, ⟪zIter cfg k ω i - gradU i (xIter cfg k ω i), R i ω⟫_ℝ ∂P = 0 :=
        hR_orth_past i _ (hem i) he0_Lp
      have hpt : (fun ω ↦ ⟪(1 - cfg.β) • (zIter cfg k ω i - gradU i (xIter cfg k ω i)),
          R i ω⟫_ℝ) = fun ω ↦ (1 - cfg.β) *
            ⟪zIter cfg k ω i - gradU i (xIter cfg k ω i), R i ω⟫_ℝ :=
        funext fun ω ↦ real_inner_smul_left _ _ _
      rw [hpt, integral_const_mul, h1, mul_zero]
    have hR_le : ∫ ω, ‖R i ω‖ ^ 2 ∂P ≤
        (1 - cfg.β) ^ 2 * (1 + η⁻¹) * L ^ 2 *
          ∫ ω, ‖xIter cfg (k + 1) ω i - xIter cfg k ω i‖ ^ 2 ∂P +
        (1 + η) * cfg.β ^ 2 * (σ i) ^ 2 := by
      have hptR : ∀ ω, ‖R i ω‖ ^ 2 ≤
          (1 + η⁻¹) * (1 - cfg.β) ^ 2 *
            ‖(cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
                cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω)) -
              (gradU i (xIter cfg (k + 1) ω i) - gradU i (xIter cfg k ω i))‖ ^ 2 +
          (1 + η) * cfg.β ^ 2 *
            ‖cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
              gradU i (xIter cfg (k + 1) ω i)‖ ^ 2 := fun ω ↦ by
        have hny := norm_sq_add2_le
          ((1 - cfg.β) • ((cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
              cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω)) -
            (gradU i (xIter cfg (k + 1) ω i) - gradU i (xIter cfg k ω i))))
          (cfg.β • (cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
            gradU i (xIter cfg (k + 1) ω i))) (inv_pos.mpr hη)
        rw [inv_inv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
          sq_abs, sq_abs] at hny
        refine hny.trans_eq (by ring)
      have hID_sq : Integrable (fun ω ↦
          ‖(cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
              cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω)) -
            (gradU i (xIter cfg (k + 1) ω i) - gradU i (xIter cfg k ω i))‖ ^ 2) P :=
        (hD_Lp i).norm.integrable_sq
      have hIN_sq : Integrable (fun ω ↦
          ‖cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
            gradU i (xIter cfg (k + 1) ω i)‖ ^ 2) P :=
        (hN_Lp i).norm.integrable_sq
      have hmR := integral_mono hI_R
        ((hID_sq.const_mul _).add (hIN_sq.const_mul _)) hptR
      have hmR' : ∫ ω, ‖R i ω‖ ^ 2 ∂P ≤
          (1 + η⁻¹) * (1 - cfg.β) ^ 2 *
            ∫ ω, ‖(cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
                cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω)) -
              (gradU i (xIter cfg (k + 1) ω i) - gradU i (xIter cfg k ω i))‖ ^ 2 ∂P +
          (1 + η) * cfg.β ^ 2 *
            ∫ ω, ‖cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
              gradU i (xIter cfg (k + 1) ω i)‖ ^ 2 ∂P := by
        have h := integral_add (hID_sq.const_mul ((1 + η⁻¹) * (1 - cfg.β) ^ 2))
          (hIN_sq.const_mul ((1 + η) * cfg.β ^ 2))
        rw [integral_const_mul, integral_const_mul] at h
        exact hmR.trans_eq h
      have hvar_D : ∫ ω, ‖(cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
          cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω)) -
          (gradU i (xIter cfg (k + 1) ω i) - gradU i (xIter cfg k ω i))‖ ^ 2 ∂P ≤
          L ^ 2 * ∫ ω, ‖xIter cfg (k + 1) ω i - xIter cfg k ω i‖ ^ 2 ∂P := by
        let Xd : Ω → StateSpace d := fun ω ↦
          cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
            cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω)
        let Ed : Ω → StateSpace d := fun ω ↦
          gradU i (xIter cfg (k + 1) ω i) - gradU i (xIter cfg k ω i)
        have hcr : ∫ ω, ⟪Ed ω, Xd ω - Ed ω⟫_ℝ ∂P = 0 := by
          have h1 := integral_inner_past_sub_gradU_eq_zero hOra hGradMeas hUnb hMSS (k := k)
            (i := i) (hgu_diff_m i) (hxm1 i) (hmem i).2.2.1
            (memLp_piLp_iff.mp (hLp (k + 1)).1 i)
          have h0 := integral_inner_past_sub_gradU_eq_zero hOra hGradMeas hUnb hMSS (k := k)
            (i := i) (hgu_diff_m i) (hxm i) (hmem i).2.2.1 (memLp_piLp_iff.mp (hLp k).1 i)
          have hi1 := integrable_inner_of_memLp (hmem i).2.2.1 (hN_Lp i)
          have hi0 := integrable_inner_of_memLp (hmem i).2.2.1 (hmem i).2.1
          have hptE : (fun ω ↦ ⟪Ed ω, Xd ω - Ed ω⟫_ℝ) = fun ω ↦
              ⟪Ed ω, cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
                gradU i (xIter cfg (k + 1) ω i)⟫_ℝ -
              ⟪Ed ω, cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω) -
                gradU i (xIter cfg k ω i)⟫_ℝ := funext fun ω ↦ by
            rw [← inner_sub_right]; congr 1; dsimp [Xd, Ed]; abel
          rw [hptE, integral_sub hi1 hi0, h1, h0, sub_zero]
        have hsplitX : (fun ω ↦ ‖Xd ω‖ ^ 2) = fun ω ↦
            ‖Xd ω - Ed ω‖ ^ 2 + 2 * ⟪Ed ω, Xd ω - Ed ω⟫_ℝ + ‖Ed ω‖ ^ 2 := funext fun ω ↦ by
          have := norm_add_sq_real (Xd ω - Ed ω) (Ed ω)
          rw [sub_add_cancel, real_inner_comm] at this; linarith
        have hI_X : Integrable (fun ω ↦ ‖Xd ω‖ ^ 2) P := (hmem i).1.norm.integrable_sq
        have hI_Ed : Integrable (fun ω ↦ ‖Ed ω‖ ^ 2) P := (hmem i).2.2.1.norm.integrable_sq
        have hI_in : Integrable (fun ω ↦ ⟪Ed ω, Xd ω - Ed ω⟫_ℝ) P :=
          integrable_inner_of_memLp (hmem i).2.2.1 (hD_Lp i)
        have hEq_int : ∫ ω, ‖Xd ω‖ ^ 2 ∂P =
            ∫ ω, ‖Xd ω - Ed ω‖ ^ 2 ∂P + ∫ ω, ‖Ed ω‖ ^ 2 ∂P := by
          have ha1 := integral_add (hID_sq.add (hI_in.const_mul 2)) hI_Ed
          have ha2 := integral_add hID_sq (hI_in.const_mul 2)
          rw [integral_const_mul, hcr, mul_zero, add_zero] at ha2
          rw [hsplitX]; exact ha1.trans (congrArg (· + _) ha2)
        have hMSS_i := integral_norm_sq_gradF_sub_le hOra hGradMeas hMSS (k := k) (i := i)
          (hxm1 i) (hxm i) (memLp_piLp_iff.mp (hLp (k + 1)).1 i)
          (memLp_piLp_iff.mp (hLp k).1 i)
        have hEd_nn : 0 ≤ ∫ ω, ‖Ed ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
        linarith
      have hvar_N : ∫ ω, ‖cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
          gradU i (xIter cfg (k + 1) ω i)‖ ^ 2 ∂P ≤ (σ i) ^ 2 :=
        integral_norm_sq_gradF_sub_gradU_le hOra hGradMeas hUnb hVar (k := k) (i := i) (hxm1 i)
      calc ∫ ω, ‖R i ω‖ ^ 2 ∂P
          ≤ (1 + η⁻¹) * (1 - cfg.β) ^ 2 *
              ∫ ω, ‖(cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
                  cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω)) -
                (gradU i (xIter cfg (k + 1) ω i) - gradU i (xIter cfg k ω i))‖ ^ 2 ∂P +
            (1 + η) * cfg.β ^ 2 *
              ∫ ω, ‖cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) -
                gradU i (xIter cfg (k + 1) ω i)‖ ^ 2 ∂P := hmR'
        _ ≤ (1 + η⁻¹) * (1 - cfg.β) ^ 2 *
              (L ^ 2 * ∫ ω, ‖xIter cfg (k + 1) ω i - xIter cfg k ω i‖ ^ 2 ∂P) +
            (1 + η) * cfg.β ^ 2 * (σ i) ^ 2 := by
            gcongr
        _ = (1 - cfg.β) ^ 2 * (1 + η⁻¹) * L ^ 2 *
              ∫ ω, ‖xIter cfg (k + 1) ω i - xIter cfg k ω i‖ ^ 2 ∂P +
            (1 + η) * cfg.β ^ 2 * (σ i) ^ 2 := by ring
    have hleft : ∫ ω, ‖zIter cfg (k + 1) ω i - gradU i (xIter cfg (k + 1) ω i)‖ ^ 2 ∂P =
        (1 - cfg.β) ^ 2 * ∫ ω, ‖zIter cfg k ω i - gradU i (xIter cfg k ω i)‖ ^ 2 ∂P +
          ∫ ω, ‖R i ω‖ ^ 2 ∂P := by
      have ha1 := integral_add (hI_sq0.add (hI_in.const_mul 2)) hI_R
      have ha2 := integral_add hI_sq0 (hI_in.const_mul 2)
      simp only [Pi.add_apply, Pi.smul_apply] at ha1 ha2
      have h2m : ∫ ω, 2 * ⟪(1 - cfg.β) • (zIter cfg k ω i - gradU i (xIter cfg k ω i)),
          R i ω⟫_ℝ ∂P = 0 := by
        rw [integral_const_mul, hcross0, mul_zero]
      have hsq0m : ∫ ω, (1 - cfg.β) ^ 2 *
          ‖zIter cfg k ω i - gradU i (xIter cfg k ω i)‖ ^ 2 ∂P =
          (1 - cfg.β) ^ 2 * ∫ ω, ‖zIter cfg k ω i - gradU i (xIter cfg k ω i)‖ ^ 2 ∂P :=
        integral_const_mul _ _
      rw [hsq0m, h2m, add_zero] at ha2
      rw [hnorm_eq]; exact ha1.trans (congrArg (· + _) ha2)
    linarith
  · intro j hij
    have hsplit_e : ∀ r ω, zIter cfg (k + 1) ω r - gradU r (xIter cfg (k + 1) ω r) =
        (1 - cfg.β) • (zIter cfg k ω r - gradU r (xIter cfg k ω r)) + R r ω :=
      fun r ω ↦ by dsimp only [R]; exact he_eq r ω
    have he0_Lp : ∀ r, MemLp (fun ω ↦ zIter cfg k ω r - gradU r (xIter cfg k ω r)) 2 P :=
      fun r ↦ (hmem r).2.2.2
    have h00 := integrable_inner_of_memLp (he0_Lp i) (he0_Lp j)
    have h0R := integrable_inner_of_memLp (he0_Lp i) (hR_Lp j)
    have hR0 := integrable_inner_of_memLp (hR_Lp i) (he0_Lp j)
    have hRR := integrable_inner_of_memLp (hR_Lp i) (hR_Lp j)
    have hpt : (fun ω ↦ ⟪zIter cfg (k + 1) ω i - gradU i (xIter cfg (k + 1) ω i),
          zIter cfg (k + 1) ω j - gradU j (xIter cfg (k + 1) ω j)⟫_ℝ) =
        fun ω ↦ (1 - cfg.β) ^ 2 *
            ⟪zIter cfg k ω i - gradU i (xIter cfg k ω i),
              zIter cfg k ω j - gradU j (xIter cfg k ω j)⟫_ℝ +
          (1 - cfg.β) * ⟪zIter cfg k ω i - gradU i (xIter cfg k ω i), R j ω⟫_ℝ +
          (1 - cfg.β) * ⟪zIter cfg k ω j - gradU j (xIter cfg k ω j), R i ω⟫_ℝ +
          ⟪R i ω, R j ω⟫_ℝ := funext fun ω ↦ by
      rw [hsplit_e i ω, hsplit_e j ω]
      have hid := fun (a b c d : StateSpace d) (t : ℝ) ↦
        show ⟪t • a + b, t • c + d⟫_ℝ =
            t ^ 2 * ⟪a, c⟫_ℝ + t * ⟪a, d⟫_ℝ + t * ⟪c, b⟫_ℝ + ⟪b, d⟫_ℝ by
          simp only [inner_add_left, inner_add_right, real_inner_smul_left,
            real_inner_smul_right]
          rw [real_inner_comm b c]; ring
      exact hid _ _ _ _ (1 - cfg.β)
    have hI00 : Integrable (fun ω ↦ (1 - cfg.β) ^ 2 *
        ⟪zIter cfg k ω i - gradU i (xIter cfg k ω i),
          zIter cfg k ω j - gradU j (xIter cfg k ω j)⟫_ℝ) P := h00.const_mul _
    have hI0R : Integrable (fun ω ↦ (1 - cfg.β) *
        ⟪zIter cfg k ω i - gradU i (xIter cfg k ω i), R j ω⟫_ℝ) P := h0R.const_mul _
    have hIR0 : Integrable (fun ω ↦ (1 - cfg.β) *
        ⟪zIter cfg k ω j - gradU j (xIter cfg k ω j), R i ω⟫_ℝ) P := by
      have hcomm : (fun ω ↦ (1 - cfg.β) * ⟪zIter cfg k ω j - gradU j (xIter cfg k ω j),
          R i ω⟫_ℝ) = fun ω ↦ (1 - cfg.β) * ⟪R i ω, zIter cfg k ω j -
            gradU j (xIter cfg k ω j)⟫_ℝ := funext fun ω ↦ by rw [real_inner_comm]
      rw [hcomm]; exact hR0.const_mul _
    have ha1 := integral_add ((hI00.add hI0R).add hIR0) hRR
    have ha2 := integral_add (hI00.add hI0R) hIR0
    have ha3 := integral_add hI00 hI0R
    simp only [Pi.add_apply] at ha1 ha2 ha3
    have hc1 : ∫ ω, (1 - cfg.β) ^ 2 * ⟪zIter cfg k ω i - gradU i (xIter cfg k ω i),
        zIter cfg k ω j - gradU j (xIter cfg k ω j)⟫_ℝ ∂P =
        (1 - cfg.β) ^ 2 * ∫ ω, ⟪zIter cfg k ω i - gradU i (xIter cfg k ω i),
          zIter cfg k ω j - gradU j (xIter cfg k ω j)⟫_ℝ ∂P := integral_const_mul _ _
    have hc2 : ∫ ω, (1 - cfg.β) *
        ⟪zIter cfg k ω i - gradU i (xIter cfg k ω i), R j ω⟫_ℝ ∂P = 0 := by
      rw [integral_const_mul, hR_orth_past j _ (hem i) (he0_Lp i), mul_zero]
    have hc3 : ∫ ω, (1 - cfg.β) *
        ⟪zIter cfg k ω j - gradU j (xIter cfg k ω j), R i ω⟫_ℝ ∂P = 0 := by
      rw [integral_const_mul, hR_orth_past i _ (hem j) (he0_Lp j), mul_zero]
    rw [hc1, hc2, add_zero] at ha3
    rw [ha3, hc3, add_zero] at ha2
    rw [ha2, hR_orth_cross i j hij, add_zero] at ha1
    rw [hpt]; exact ha1

/-- Lemma 3 (`lem: error_in_grad_esti`, equation `eq:lem:3re3`):
bound on `φ^{t+1}` (`phiSeq cfg (k+1)`). -/
theorem phiSeq_step_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero n] [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    {gradU : Fin n → StateSpace d → StateSpace d} {σ : Fin n → ℝ} {L μ : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hW : cfg.W ∈ doublyStochastic ℝ (Fin n)) (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    {η₂ : ℝ} (hη₂ : 0 < η₂) (k : ℕ) :
    phiSeq cfg gradU P (k + 1) ≤ (1 - cfg.β) ^ 2 * phiSeq cfg gradU P k +
      3 * L ^ 2 * (1 - cfg.β) ^ 2 / (n : ℝ) ^ 2 * (1 + η₂⁻¹) *
        ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
          (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 +
          thetaSeq cfg k ω ^ 2 ∂P +
      (1 + η₂) * cfg.β ^ 2 * sigmaBarSq σ / (n : ℝ) ^ 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hW hα0 hα1
  have hmem := fun i ↦ memLp_stepGradDiff_coord hOra hGradMeas hUnb hMSS hSurrMeas hDiff hTan hSC
    hg hh hxInit hW hα0 hα1 k i
  have hLp_next := fun i ↦ memLp_stepGradDiff_coord hOra hGradMeas hUnb hMSS hSurrMeas hDiff hTan
    hSC hg hh hxInit hW hα0 hα1 (k + 1) i
  have hcoord := fun i ↦ integral_step_var_coord_le hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff
    hTan hSC hg hh hxInit hW hα0 hα1 hη₂ k i
  have hphi_expand : ∀ (m : ℕ), (∀ i, MemLp (fun ω ↦ zIter cfg m ω i -
      gradU i (xIter cfg m ω i)) 2 P) →
      phiSeq cfg gradU P m = (n : ℝ)⁻¹ ^ 2 * ((∑ i : Fin n, ∫ ω, ‖zIter cfg m ω i -
        gradU i (xIter cfg m ω i)‖ ^ 2 ∂P) + ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), ∫ ω, ⟪zIter cfg m ω p.1 -
          gradU p.1 (xIter cfg m ω p.1), zIter cfg m ω p.2 -
          gradU p.2 (xIter cfg m ω p.2)⟫_ℝ ∂P) := fun m hm_Lp ↦ by
    change ∫ ω, ‖networkAvg (zIter cfg m ω) -
        networkAvg (stackedGrad gradU (xIter cfg m ω))‖ ^ 2 ∂P = _
    have havg_eq : ∀ ω, networkAvg (zIter cfg m ω) -
        networkAvg (stackedGrad gradU (xIter cfg m ω)) =
        (n : ℝ)⁻¹ • ∑ i : Fin n, (zIter cfg m ω i - gradU i (xIter cfg m ω i)) := fun ω ↦ by
      simp [networkAvg_def, stackedGrad_apply, Finset.sum_sub_distrib, smul_sub]
    have hpt : (fun ω ↦ ‖networkAvg (zIter cfg m ω) -
        networkAvg (stackedGrad gradU (xIter cfg m ω))‖ ^ 2) = fun ω ↦ (n : ℝ)⁻¹ ^ 2 *
        ((∑ i : Fin n, ‖zIter cfg m ω i - gradU i (xIter cfg m ω i)‖ ^ 2) +
          ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
            ⟪zIter cfg m ω p.1 - gradU p.1 (xIter cfg m ω p.1),
              zIter cfg m ω p.2 - gradU p.2 (xIter cfg m ω p.2)⟫_ℝ) := funext fun ω ↦ by
      rw [havg_eq ω, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      congr 1
      exact norm_sq_sum_eq_add_cross Finset.univ (fun i ↦ zIter cfg m ω i -
        gradU i (xIter cfg m ω i))
    have hI_sq : ∀ i ∈ Finset.univ, Integrable (fun ω ↦
        ‖zIter cfg m ω i - gradU i (xIter cfg m ω i)‖ ^ 2) P := fun i _ ↦
      (hm_Lp i).norm.integrable_sq
    have hI_cr : ∀ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
        Integrable (fun ω ↦ ⟪zIter cfg m ω p.1 - gradU p.1 (xIter cfg m ω p.1),
          zIter cfg m ω p.2 - gradU p.2 (xIter cfg m ω p.2)⟫_ℝ) P := fun p _ ↦
      integrable_inner_of_memLp (hm_Lp p.1) (hm_Lp p.2)
    have hadd_f : ∫ ω, ((∑ i : Fin n, ‖zIter cfg m ω i - gradU i (xIter cfg m ω i)‖ ^ 2) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          ⟪zIter cfg m ω p.1 - gradU p.1 (xIter cfg m ω p.1),
            zIter cfg m ω p.2 - gradU p.2 (xIter cfg m ω p.2)⟫_ℝ) ∂P =
        (∑ i : Fin n, ∫ ω, ‖zIter cfg m ω i - gradU i (xIter cfg m ω i)‖ ^ 2 ∂P) +
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2),
          ∫ ω, ⟪zIter cfg m ω p.1 - gradU p.1 (xIter cfg m ω p.1),
            zIter cfg m ω p.2 - gradU p.2 (xIter cfg m ω p.2)⟫_ℝ ∂P := by
      have ha := integral_add (integrable_finset_sum_local _ _ hI_sq)
        (integrable_finset_sum_local _ _ hI_cr)
      rw [integral_finset_sum_local _ _ hI_sq, integral_finset_sum_local _ _ hI_cr] at ha
      exact ha
    rw [hpt, integral_const_mul, hadd_f]
  rw [hphi_expand (k + 1) (fun i ↦ (hLp_next i).2.2.2),
    hphi_expand k (fun i ↦ (hmem i).2.2.2)]
  have hsum_sq_le : ∑ i : Fin n, ∫ ω, ‖zIter cfg (k + 1) ω i -
        gradU i (xIter cfg (k + 1) ω i)‖ ^ 2 ∂P ≤
      (1 - cfg.β) ^ 2 * (∑ i : Fin n, ∫ ω, ‖zIter cfg k ω i - gradU i (xIter cfg k ω i)‖ ^ 2 ∂P) +
      (1 - cfg.β) ^ 2 * (1 + η₂⁻¹) * L ^ 2 *
        ∫ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ∂P +
      (1 + η₂) * cfg.β ^ 2 * sigmaBarSq σ := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hcoord i).1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hnorm_sum : (∑ i : Fin n, ∫ ω, ‖xIter cfg (k + 1) ω i - xIter cfg k ω i‖ ^ 2 ∂P) =
        ∫ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ∂P := by
      have hI : ∀ i ∈ Finset.univ, Integrable
          (fun ω ↦ ‖xIter cfg (k + 1) ω i - xIter cfg k ω i‖ ^ 2) P := fun i _ ↦
        ((memLp_piLp_iff.mp (hLp (k + 1)).1 i).sub
          (memLp_piLp_iff.mp (hLp k).1 i)).norm.integrable_sq
      rw [← integral_finset_sum_local _ _ hI]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      exact (PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ StateSpace d)
        (xIter cfg (k + 1) ω - xIter cfg k ω)).symm
    have hsig : sigmaBarSq σ = ∑ i : Fin n, (σ i) ^ 2 := rfl
    rw [hnorm_sum, ← hsig] at h1; exact h1
  have hsum_cr_eq : ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), ∫ ω, ⟪zIter cfg (k + 1) ω p.1 -
          gradU p.1 (xIter cfg (k + 1) ω p.1), zIter cfg (k + 1) ω p.2 -
          gradU p.2 (xIter cfg (k + 1) ω p.2)⟫_ℝ ∂P =
      (1 - cfg.β) ^ 2 * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), ∫ ω, ⟪zIter cfg k ω p.1 -
          gradU p.1 (xIter cfg k ω p.1), zIter cfg k ω p.2 -
          gradU p.2 (xIter cfg k ω p.2)⟫_ℝ ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ (hcoord p.1).2 p.2 (Finset.mem_filter.mp hp).2
  have hx_diff := u_step_diff_norm_sq_le hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hW hα0 hα1 k
  have hcoeff_nn : 0 ≤ (1 - cfg.β) ^ 2 * (1 + η₂⁻¹) * L ^ 2 := by
    refine mul_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (inv_nonneg.mpr hη₂.le)))
      (sq_nonneg _)
  rw [hsum_cr_eq]
  have hcomb :
      (∑ i : Fin n, ∫ ω, ‖zIter cfg (k + 1) ω i - gradU i (xIter cfg (k + 1) ω i)‖ ^ 2 ∂P) +
      (1 - cfg.β) ^ 2 * ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), ∫ ω, ⟪zIter cfg k ω p.1 -
          gradU p.1 (xIter cfg k ω p.1), zIter cfg k ω p.2 -
          gradU p.2 (xIter cfg k ω p.2)⟫_ℝ ∂P ≤
      (1 - cfg.β) ^ 2 * ((∑ i : Fin n, ∫ ω, ‖zIter cfg k ω i -
          gradU i (xIter cfg k ω i)‖ ^ 2 ∂P) + ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), ∫ ω, ⟪zIter cfg k ω p.1 -
            gradU p.1 (xIter cfg k ω p.1), zIter cfg k ω p.2 -
            gradU p.2 (xIter cfg k ω p.2)⟫_ℝ ∂P) +
      3 * L ^ 2 * (1 - cfg.β) ^ 2 * (1 + η₂⁻¹) *
        ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
          (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 +
          thetaSeq cfg k ω ^ 2 ∂P +
      (1 + η₂) * cfg.β ^ 2 * sigmaBarSq σ := by
    have hmul := mul_le_mul_of_nonneg_left hx_diff hcoeff_nn
    linarith
  calc (n : ℝ)⁻¹ ^ 2 * _ ≤ (n : ℝ)⁻¹ ^ 2 * _ := mul_le_mul_of_nonneg_left hcomb (sq_nonneg _)
    _ = _ := by ring

/-- Lemma 3 (`lem: error_in_grad_esti`, equation `eq:lem:3re4`):
bound on `υ^{t+1}` (`upsilonSeq cfg (k+1)`). -/
theorem upsilonSeq_step_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Fin n → Measure Ξ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    {gradU : Fin n → StateSpace d → StateSpace d} {σ : Fin n → ℝ} {L μ : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hUnb : IsUnbiasedGrad cfg.gradF gradU ν) (hVar : IsBoundedVariance cfg.gradF gradU ν σ)
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hW : cfg.W ∈ doublyStochastic ℝ (Fin n)) (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    {η₃ : ℝ} (hη₃ : 0 < η₃) (k : ℕ) :
    upsilonSeq cfg gradU P (k + 1) ≤ (1 - cfg.β) ^ 2 * upsilonSeq cfg gradU P k +
      3 * L ^ 2 * (1 - cfg.β) ^ 2 * (1 + η₃⁻¹) *
        ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
          (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 +
          thetaSeq cfg k ω ^ 2 ∂P +
      (1 + η₃) * cfg.β ^ 2 * sigmaBarSq σ := by
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hW hα0 hα1
  have hmem := fun i ↦ memLp_stepGradDiff_coord hOra hGradMeas hUnb hMSS hSurrMeas hDiff hTan hSC
    hg hh hxInit hW hα0 hα1 k i
  have hLp_next := fun i ↦ memLp_stepGradDiff_coord hOra hGradMeas hUnb hMSS hSurrMeas hDiff hTan
    hSC hg hh hxInit hW hα0 hα1 (k + 1) i
  have hcoord := fun i ↦ integral_step_var_coord_le hOra hGradMeas hUnb hVar hMSS hSurrMeas hDiff
    hTan hSC hg hh hxInit hW hα0 hα1 hη₃ k i
  have hu_expand : ∀ (m : ℕ), (∀ i, MemLp (fun ω ↦ zIter cfg m ω i -
      gradU i (xIter cfg m ω i)) 2 P) →
      upsilonSeq cfg gradU P m = ∑ i : Fin n, ∫ ω, ‖zIter cfg m ω i -
        gradU i (xIter cfg m ω i)‖ ^ 2 ∂P := fun m hm_Lp ↦ by
    change ∫ ω, ‖zIter cfg m ω - stackedGrad gradU (xIter cfg m ω)‖ ^ 2 ∂P = _
    have hI : ∀ i ∈ Finset.univ, Integrable (fun ω ↦
        ‖zIter cfg m ω i - gradU i (xIter cfg m ω i)‖ ^ 2) P := fun i _ ↦
      (hm_Lp i).norm.integrable_sq
    rw [← integral_finset_sum_local _ _ hI]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    exact PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ StateSpace d)
      (zIter cfg m ω - stackedGrad gradU (xIter cfg m ω))
  rw [hu_expand (k + 1) (fun i ↦ (hLp_next i).2.2.2),
    hu_expand k (fun i ↦ (hmem i).2.2.2)]
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hcoord i).1
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  have hnorm_sum : (∑ i : Fin n, ∫ ω, ‖xIter cfg (k + 1) ω i - xIter cfg k ω i‖ ^ 2 ∂P) =
      ∫ ω, ‖xIter cfg (k + 1) ω - xIter cfg k ω‖ ^ 2 ∂P := by
    have hI : ∀ i ∈ Finset.univ, Integrable
        (fun ω ↦ ‖xIter cfg (k + 1) ω i - xIter cfg k ω i‖ ^ 2) P := fun i _ ↦
      ((memLp_piLp_iff.mp (hLp (k + 1)).1 i).sub
        (memLp_piLp_iff.mp (hLp k).1 i)).norm.integrable_sq
    rw [← integral_finset_sum_local _ _ hI]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    exact (PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ StateSpace d)
      (xIter cfg (k + 1) ω - xIter cfg k ω)).symm
  rw [hnorm_sum] at h1
  have hx_diff := u_step_diff_norm_sq_le hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hW hα0 hα1 k
  have hcoeff_nn : 0 ≤ (1 - cfg.β) ^ 2 * (1 + η₃⁻¹) * L ^ 2 := by
    refine mul_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one (inv_nonneg.mpr hη₃.le)))
      (sq_nonneg _)
  have hsig : sigmaBarSq σ = ∑ i : Fin n, (σ i) ^ 2 := rfl
  have h1' : ∑ i : Fin n, ∫ ω, ‖zIter cfg (k + 1) ω i - gradU i (xIter cfg (k + 1) ω i)‖ ^ 2 ∂P ≤
      (1 - cfg.β) ^ 2 * ∑ i : Fin n, ∫ ω, ‖zIter cfg k ω i - gradU i (xIter cfg k ω i)‖ ^ 2 ∂P +
      (1 - cfg.β) ^ 2 * (1 + η₃⁻¹) * L ^ 2 *
        (3 * ∫ ω, thetaSeq cfg (k + 1) ω ^ 2 +
          (n : ℝ) * cfg.α ^ 2 * ‖networkAvg (deltaVec cfg k ω)‖ ^ 2 +
          thetaSeq cfg k ω ^ 2 ∂P) +
      (1 + η₃) * cfg.β ^ 2 * sigmaBarSq σ := by
    have hmul := mul_le_mul_of_nonneg_left hx_diff hcoeff_nn
    rw [hsig]; linarith
  exact h1'.trans_eq (by ring)

end ContractionLemmas

end Papers.arxiv_2405_07100
