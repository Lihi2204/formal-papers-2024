module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ye Hu, Andi Gu, Swarnadeep Majumder,
   Hang Ren, Yipei Zhang, Derek S. Wang, Yi-Zhuang You, Zlatko Minev, Susanne F. Yelin, Alireza
   Seif, "Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows",
   arXiv:2402.17911 (v2), https://arxiv.org/abs/2402.17911, DOI:
   https://doi.org/10.1038/s41467-025-57349-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17911.TransferMatrix
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Data.Nat.Choose.Central

/-!
# Sample Complexity Bounds and Particle-Hole Transfer Matrix

Two-qubit Haar particle-hole transfer matrix (including its exact bridge from the two-qubit Haar
twirl), Catalan bulk relaxation, trajectory Pauli-weight Jensen bounds, and the canonical
two-trajectory `contiguousPauliWalk` ensemble under standard Lean axioms for `arXiv:2402.17911v2`.

## Main declarations
- `particleHoleTransfer`, `bulkHoleProb`, `bulkParticleDensity`,
  `bulkParticleDensity_gt_three_quarters`, `bulkParticleDensity_le`.
- `PauliWalkEnsemble`, `noiseless_pauliWeight_ge_rpow`, `noisyPauliWeightPost_ge_mul_noiseless`,
  `noisyPauliWeightPre_ge_exp_spreading`, `noisyPauliWeightPre_ge_exp_contiguous`,
  `shadowNormLog3Bound`, `shadowNormLog3PostBound`,
  `shadowNormLog3_inv_noisyPauliWeightPre_le`, `shadowNormLog3_sq_noisyPauliWeightPre_le`,
  `shadowNormLog3Post_inv_noisyPauliWeightPost_le`,
  `shadowNormLog3Post_sq_noisyPauliWeightPost_le`,
  `contiguousPauliWalk`, `contiguousPauliWalk_satisfies`, `contiguousPauliWalk_post_satisfies`.
- `twoQubitParticleHoleSector`, `haarTensorTwirl_two_sector_sum_eq_particleHoleTransfer`.

## Source correspondence
- Section 3.1, Theorem 1 (`\label{thm:optimal}`,
  `main.tex:225, 231–244`): `decayRateGamma`, `shadowNormLog3Bound`, `shadowNormLog3PostBound`,
  `shadowNormLog3_inv_noisyPauliWeightPre_le`, `shadowNormLog3_sq_noisyPauliWeightPre_le`,
  `shadowNormLog3Post_inv_noisyPauliWeightPost_le`,
  `shadowNormLog3Post_sq_noisyPauliWeightPost_le`.
- Appendix D (`\label{app:optimal-depth}`, `main.tex:762–792`): `noiseless_pauliWeight_ge_rpow`,
  `twoQubitParticleHoleSector`, `haarTensorTwirl_two_sector_sum_eq_particleHoleTransfer`,
  `particleHoleTransfer`, `particleHoleTransfer_nonneg`, `particleHoleTransfer_col_sum`,
  `particleHoleTransfer_stationary`, `particleHole_meanField_fixedPoint`.
- Appendix D.1 (`main.tex:794–823`, `\label{eq:omegat}` at `main.tex:807`,
  `postLayer_lightCone_sum_counterexample` at `main.tex:811`): `bulkHoleProb`,
  `bulkParticleDensity`, `bulkParticleDensity_gt_three_quarters`, `bulkParticleDensity_le`,
  `PauliWalkEnsemble`, `PauliWalkEnsemble.butterflyVelocity`, `preLayer_lightCone_sum_eq`,
  `preLayer_lightCone_sum_le`, `postLayer_lightCone_sum_eq`,
  `postLayer_lightCone_sum_counterexample`, `noisyPauliWeightPost_ge_mul_noiseless`,
  `noisyPauliWeightPre_ge_exp_spreading`, `noisyPauliWeightPre_ge_exp_contiguous`,
  `shadowNormLog3Post_inv_noisyPauliWeightPost_le`,
  `shadowNormLog3Post_sq_noisyPauliWeightPost_le`,
  `contiguousPauliWalk`, `contiguousPauliWalk_satisfies`, `contiguousPauliWalk_post_satisfies`.

## Formalization notes
- Section 3.1 (`\label{thm:optimal}`, `main.tex:234`) writes $t^{3/2}$
  in the denominator where the circuit depth is $d$; `shadowNormLog3Bound` uses `d ^ (3 / 2 : ℝ)`,
  matching the rest of Theorem 1 (`main.tex:231–241`) and Appendix D.1 (`main.tex:797, 819–820`).
- Section 3.1 (`main.tex:225`) bounds $\|P\|_{\mathrm{sh}}^2 \le \omega_\lambda(P)^{-1}$, whereas
  noisy shadow estimation scales by $\omega_\lambda(P)^{-1}$ (`main.tex:223, 767`), giving
  variance ratio $\omega_0(P) / \omega_\lambda(P)^2$; both bounds are proved
  (`shadowNormLog3_inv_noisyPauliWeightPre_le`, `shadowNormLog3_sq_noisyPauliWeightPre_le`, and
  their post-layer counterparts `shadowNormLog3Post_inv_noisyPauliWeightPost_le` and
  `shadowNormLog3Post_sq_noisyPauliWeightPost_le`).
- Appendix D.1 (`main.tex:811`) writes $\sum_{i=1}^t l_i \le \sum_{i=1}^t (k + 2i) \le k t + t^2$.
  For $t \ge 1$, $\sum_{i=1}^t (k + 2i) = k t + t(t + 1) > k t + t^2$, refuted at $k = 1, t = 1$
  by `postLayer_lightCone_sum_counterexample`; pre-layer indexing $i = 0, \dots, t - 1$ satisfies
  $\sum_{i=0}^{t-1} (k + 2i) \le k t + t^2$ (`preLayer_lightCone_sum_le`,
  `noisyPauliWeightPre_ge_exp_contiguous`), while post-layer indexing satisfies the sharp bound
  with $k t + t(t + 1) \le (k + t)(t + 1)$ (`0 ≤ k`) (`postLayer_lightCone_sum_eq`,
  `noisyPauliWeightPost_ge_mul_noiseless`), yielding the repaired post-layer Theorem 1 bounds
  `shadowNormLog3Post_inv_noisyPauliWeightPost_le` and
  `shadowNormLog3Post_sq_noisyPauliWeightPost_le` via `shadowNormLog3PostBound`.
-/
public section
namespace Papers.arxiv_2402_17911
open scoped BigOperators

/-! ### 1. Particle-Hole Markov Transfer Matrix and Catalan Bulk Relaxation -/
/-- Two-qubit Haar transfer matrix in the
$(\circ\circ, \bullet\circ, \circ\bullet, \bullet\bullet)$ particle-hole basis with $a = 1/5$. -/
noncomputable def particleHoleTransfer : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else 0)
    else match i with | 0 => 0 | 1 => 1 / 5 | 2 => 1 / 5 | 3 => 3 / 5
/-- Entrywise unfolding formula for `particleHoleTransfer`. -/
theorem particleHoleTransfer_def (i j : Fin 4) :
    particleHoleTransfer i j = (if j = 0 then (if i = 0 then 1 else 0)
      else match i with | 0 => 0 | 1 => 1 / 5 | 2 => 1 / 5 | 3 => 3 / 5) := by rfl
/-- Every entry of `particleHoleTransfer` is non-negative. -/
theorem particleHoleTransfer_nonneg (i j : Fin 4) : 0 ≤ particleHoleTransfer i j := by
  unfold particleHoleTransfer; fin_cases i <;> fin_cases j <;> norm_num
/-- Each column of `particleHoleTransfer` sums to $1$. -/
theorem particleHoleTransfer_col_sum (j : Fin 4) : ∑ i : Fin 4, particleHoleTransfer i j = 1 := by
  unfold particleHoleTransfer; fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num
/-- Stationary vector $(0, 1/5, 1/5, 3/5)^T$ of `particleHoleTransfer` on non-hole pairs. -/
theorem particleHoleTransfer_stationary :
    particleHoleTransfer.mulVec ![0, 1 / 5, 1 / 5, 3 / 5] = ![0, 1 / 5, 1 / 5, 3 / 5] := by
  ext i; unfold particleHoleTransfer
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
/-- Mean-field fixed points of $(1 - (1 - p)^2)(4/5) = p$: $p = 0$ and $p = 3/4$. -/
theorem particleHole_meanField_fixedPoint (p : ℝ) :
    (1 - (1 - p) ^ 2) * (4 / 5) = p ↔ p = 0 ∨ p = 3 / 4 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> norm_num⟩
  exact (mul_eq_zero.mp (show p * (4 * p - 3) = 0 by linarith)).imp id fun h4 ↦ by linarith
/-- Cumulative hole-formation probability $\frac{1}{5} \sum_{m=0}^{t-1} C_m (4/25)^m$. -/
noncomputable def bulkHoleProb (t : ℕ) : ℝ :=
  (1 / 5 : ℝ) * ∑ m ∈ Finset.range t, (catalan m : ℝ) * (4 / 25 : ℝ) ^ m
/-- Unfolding formula for `bulkHoleProb`. -/
theorem bulkHoleProb_def (t : ℕ) : bulkHoleProb t =
    (1 / 5 : ℝ) * ∑ m ∈ Finset.range t, (catalan m : ℝ) * (4 / 25 : ℝ) ^ m := by rfl
/-- Average bulk particle density $n(t) = 1 - \mathrm{bulkHoleProb}(t)$ after $t$ steps. -/
noncomputable def bulkParticleDensity (t : ℕ) : ℝ := 1 - bulkHoleProb t
/-- Unfolding formula for `bulkParticleDensity`. -/
theorem bulkParticleDensity_def (t : ℕ) : bulkParticleDensity t = 1 - bulkHoleProb t := by rfl
private lemma catalan_term_mul_le (m : ℕ) :
    (catalan m : ℝ) * (4 / 25 : ℝ) ^ m * (((m : ℝ) + 1) * √(2 * (m : ℝ) + 1)) ≤
      (16 / 25 : ℝ) ^ m := by
  have hcb : ((m : ℝ) + 1) * (catalan m : ℝ) = (m.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom m
  calc (catalan m : ℝ) * (4 / 25 : ℝ) ^ m * (((m : ℝ) + 1) * √(2 * (m : ℝ) + 1))
      = ((m.centralBinom : ℝ) * √(2 * (m : ℝ) + 1)) * (4 / 25 : ℝ) ^ m := by rw [← hcb]; ring
    _ ≤ (4 : ℝ) ^ m * (4 / 25 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right (Nat.centralBinom_mul_sqrt_le_four_pow m) (by positivity)
    _ = (16 / 25 : ℝ) ^ m := by rw [← mul_pow]; norm_num
private lemma catalan_term_le_geom (m : ℕ) :
    (catalan m : ℝ) * (4 / 25 : ℝ) ^ m ≤ (16 / 25 : ℝ) ^ m := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hs := Real.sqrt_one.symm.trans_le
    (Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * m + 1 by linarith))
  exact (le_mul_of_one_le_right (by positivity) (by nlinarith)).trans (catalan_term_mul_le m)
private lemma summable_catalan_four_twentyfifths :
    Summable fun m : ℕ ↦ (catalan m : ℝ) * (4 / 25 : ℝ) ^ m :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) catalan_term_le_geom
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
private lemma tsum_catalan_four_twentyfifths :
    (∑' m : ℕ, (catalan m : ℝ) * (4 / 25 : ℝ) ^ m) = 5 / 4 := by
  let f : ℕ → ℝ := fun m ↦ (catalan m : ℝ) * (4 / 25 : ℝ) ^ m
  have hf : Summable f := summable_catalan_four_twentyfifths
  have hfnorm := hf.congr fun m ↦ (Real.norm_of_nonneg (by dsimp [f]; positivity)).symm
  set S : ℝ := ∑' m : ℕ, f m
  have hS_ub : S ≤ 25 / 9 := (hf.tsum_le_tsum catalan_term_le_geom
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))).trans_eq
    ((tsum_geometric_of_lt_one (by norm_num) (by norm_num)).trans (by norm_num))
  have hstep : ∀ n : ℕ, f (n + 1) =
      (4 / 25 : ℝ) * ∑ ij ∈ Finset.antidiagonal n, f ij.1 * f ij.2 := fun n ↦ by
    dsimp only [f]; rw [catalan_succ' n, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hij, Nat.cast_mul, pow_add, pow_one]; ring
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfnorm hfnorm
  have hquad : S = 1 + (4 / 25 : ℝ) * (S * S) := hf.tsum_eq_zero_add.trans <| by
    simp only [f, catalan_zero, Nat.cast_one, pow_zero, mul_one, hstep]
    rw [tsum_mul_left, ← hcauchy]
  rcases mul_eq_zero.mp (show (4 * S - 5) * (S - 5) = 0 by linarith) with h1 | h2 <;> linarith
private lemma bulkParticleDensity_eq_add_tsum (t : ℕ) :
    bulkParticleDensity t =
      3 / 4 + (1 / 5 : ℝ) * ∑' k : ℕ, (catalan (k + t) : ℝ) * (4 / 25 : ℝ) ^ (k + t) := by
  have hsplit := summable_catalan_four_twentyfifths.sum_add_tsum_nat_add t
  rw [tsum_catalan_four_twentyfifths] at hsplit; unfold bulkParticleDensity bulkHoleProb; linarith

/-- Strict equilibrium lower bound on the bulk particle density: $3/4 < n(t)$ for all $t$. -/
theorem bulkParticleDensity_gt_three_quarters (t : ℕ) : 3 / 4 < bulkParticleDensity t := by
  rw [bulkParticleDensity_eq_add_tsum]
  have hcat : 0 < catalan t := by
    have hcb := Nat.centralBinom_pos t; have h1 := succ_mul_catalan_eq_centralBinom t
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at h1; omega
  have hft : 0 < (catalan (0 + t) : ℝ) * (4 / 25 : ℝ) ^ (0 + t) := by rw [zero_add]; positivity
  have htail : Summable fun k : ℕ ↦ (catalan (k + t) : ℝ) * (4 / 25 : ℝ) ^ (k + t) :=
    summable_catalan_four_twentyfifths.comp_injective (add_left_injective t)
  linarith [htail.le_tsum 0 fun _ _ ↦ by positivity]
/-- Unconditional Catalan upper bound $n(t) \le \frac{3}{4} + t^{-3/2} (4/5)^{2t}$ for
$t \ge 1$. -/
theorem bulkParticleDensity_le {t : ℕ} (ht : 1 ≤ t) :
    bulkParticleDensity t ≤ 3 / 4 + (t : ℝ) ^ (-3 / 2 : ℝ) * (4 / 5 : ℝ) ^ (2 * t) := by
  rw [bulkParticleDensity_eq_add_tsum]
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ht)
  have hrpow_pos : 0 < (t : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  have hrpow_inv : (t : ℝ) ^ (-3 / 2 : ℝ) = ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg (le_of_lt ht_pos)]
  have hterm : ∀ k : ℕ, (catalan (k + t) : ℝ) * (4 / 25 : ℝ) ^ (k + t) ≤
      (t : ℝ) ^ (-3 / 2 : ℝ) * (4 / 5 : ℝ) ^ (2 * t) * (16 / 25 : ℝ) ^ k := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have ht32_le : (t : ℝ) ^ (3 / 2 : ℝ) ≤
        (((k + t : ℕ) : ℝ) + 1) * √(2 * ((k + t : ℕ) : ℝ) + 1) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by ring, Real.rpow_add ht_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      exact mul_le_mul (by push_cast; linarith) (Real.sqrt_le_sqrt (by push_cast; linarith))
        (Real.sqrt_nonneg _) (by push_cast; linarith)
    have hmul : (catalan (k + t) : ℝ) * (4 / 25 : ℝ) ^ (k + t) * (t : ℝ) ^ (3 / 2 : ℝ) ≤
        (4 / 5 : ℝ) ^ (2 * t) * (16 / 25 : ℝ) ^ k :=
      (mul_le_mul_of_nonneg_left ht32_le (by positivity)).trans
        ((catalan_term_mul_le (k + t)).trans_eq (by rw [pow_add, mul_comm, pow_mul]; norm_num))
    rw [hrpow_inv]; exact ((le_div_iff₀ hrpow_pos).mpr hmul).trans_eq (by ring)
  have htail : Summable fun k : ℕ ↦ (catalan (k + t) : ℝ) * (4 / 25 : ℝ) ^ (k + t) :=
    summable_catalan_four_twentyfifths.comp_injective (add_left_injective t)
  have htsum_le : (∑' k : ℕ, (catalan (k + t) : ℝ) * (4 / 25 : ℝ) ^ (k + t)) ≤
      (t : ℝ) ^ (-3 / 2 : ℝ) * (4 / 5 : ℝ) ^ (2 * t) * (25 / 9) :=
    (htail.tsum_le_tsum hterm
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)).trans_eq
      (by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
  have hnonneg : 0 ≤ (t : ℝ) ^ (-3 / 2 : ℝ) * (4 / 5 : ℝ) ^ (2 * t) := by positivity
  linarith

/-! ### 2. Trajectory Random-Walk Ensemble and Sample-Complexity Bounds -/

/-- Finite trajectory ensemble for the Pauli-weight random walk across `d` circuit layers. -/
@[ext] structure PauliWalkEnsemble (d : ℕ) (Ω : Type*) where
  /-- Finite support of random-walk trajectories. -/
  trajs : Finset Ω
  /-- Probability mass assigned to each trajectory. -/
  prob : Ω → ℝ
  /-- Non-negativity of trajectory probabilities on the support. -/
  prob_nonneg : ∀ ω ∈ trajs, 0 ≤ prob ω
  /-- Normalization of trajectory probabilities over the support. -/
  prob_sum : ∑ ω ∈ trajs, prob ω = 1
  /-- Non-identity Pauli weight along each trajectory at the `d + 1` layer boundaries. -/
  stepWeight : Fin (d + 1) → Ω → ℝ
  /-- Non-negativity of Pauli step weights on the support. -/
  stepWeight_nonneg : ∀ i : Fin (d + 1), ∀ ω ∈ trajs, 0 ≤ stepWeight i ω

section WalkEnsemble
variable {d : ℕ} {Ω : Type*}
/-- Expected final Pauli operator weight $\mathbb{E}[l_d]$ at circuit output. -/
noncomputable def PauliWalkEnsemble.expectedFinalWeight (W : PauliWalkEnsemble d Ω) : ℝ :=
  ∑ ω ∈ W.trajs, W.prob ω * W.stepWeight (Fin.last d) ω
/-- Unfolding formula for `PauliWalkEnsemble.expectedFinalWeight`. -/
theorem PauliWalkEnsemble.expectedFinalWeight_def (W : PauliWalkEnsemble d Ω) :
    W.expectedFinalWeight = ∑ ω ∈ W.trajs, W.prob ω * W.stepWeight (Fin.last d) ω := by rfl
/-- Effective butterfly velocity solving $\mathbb{E}[l_d] = n(d)(k + 2 v_B d)$. -/
noncomputable def PauliWalkEnsemble.butterflyVelocity (W : PauliWalkEnsemble d Ω) (k : ℝ) : ℝ :=
  (W.expectedFinalWeight / bulkParticleDensity d - k) / (2 * (d : ℝ))
/-- Unfolding formula for `PauliWalkEnsemble.butterflyVelocity`. -/
theorem PauliWalkEnsemble.butterflyVelocity_def (W : PauliWalkEnsemble d Ω) (k : ℝ) :
    W.butterflyVelocity k = (W.expectedFinalWeight / bulkParticleDensity d - k) / (2 * (d : ℝ)) :=
  by rfl
/-- Noiseless Pauli weight $\mathbb{E}[(1/3)^{l_d}]$ of a trajectory ensemble. -/
noncomputable def PauliWalkEnsemble.noiselessPauliWeight (W : PauliWalkEnsemble d Ω) : ℝ :=
  ∑ ω ∈ W.trajs, W.prob ω * (1 / 3 : ℝ) ^ (W.stepWeight (Fin.last d) ω)
/-- Unfolding formula for `PauliWalkEnsemble.noiselessPauliWeight`. -/
theorem PauliWalkEnsemble.noiselessPauliWeight_def (W : PauliWalkEnsemble d Ω) :
    W.noiselessPauliWeight =
      ∑ ω ∈ W.trajs, W.prob ω * (1 / 3 : ℝ) ^ (W.stepWeight (Fin.last d) ω) := by rfl
/-- Noisy Pauli weight under pre-layer damping $\exp(-\lambda \sum_{i=0}^{d-1} l_i)$. -/
noncomputable def PauliWalkEnsemble.noisyPauliWeightPre
    (W : PauliWalkEnsemble d Ω) (lam : ℝ) : ℝ :=
  ∑ ω ∈ W.trajs, W.prob ω * ((1 / 3 : ℝ) ^ (W.stepWeight (Fin.last d) ω) *
    Real.exp (-lam * ∑ i : Fin d, W.stepWeight i.castSucc ω))
/-- Unfolding formula for `PauliWalkEnsemble.noisyPauliWeightPre`. -/
theorem PauliWalkEnsemble.noisyPauliWeightPre_def (W : PauliWalkEnsemble d Ω) (lam : ℝ) :
    W.noisyPauliWeightPre lam = ∑ ω ∈ W.trajs, W.prob ω *
      ((1 / 3 : ℝ) ^ (W.stepWeight (Fin.last d) ω) *
        Real.exp (-lam * ∑ i : Fin d, W.stepWeight i.castSucc ω)) := by rfl
/-- Noisy Pauli weight under post-layer damping $\exp(-\lambda \sum_{i=1}^{d} l_i)$. -/
noncomputable def PauliWalkEnsemble.noisyPauliWeightPost
    (W : PauliWalkEnsemble d Ω) (lam : ℝ) : ℝ :=
  ∑ ω ∈ W.trajs, W.prob ω * ((1 / 3 : ℝ) ^ (W.stepWeight (Fin.last d) ω) *
    Real.exp (-lam * ∑ i : Fin d, W.stepWeight i.succ ω))
/-- Unfolding formula for `PauliWalkEnsemble.noisyPauliWeightPost`. -/
theorem PauliWalkEnsemble.noisyPauliWeightPost_def (W : PauliWalkEnsemble d Ω) (lam : ℝ) :
    W.noisyPauliWeightPost lam = ∑ ω ∈ W.trajs, W.prob ω *
      ((1 / 3 : ℝ) ^ (W.stepWeight (Fin.last d) ω) *
        Real.exp (-lam * ∑ i : Fin d, W.stepWeight i.succ ω)) := by rfl
/-- Jensen lower bound $(1/3)^{\mathbb{E}[l_d]} \le \mathbb{E}[(1/3)^{l_d}]$. -/
theorem noiseless_pauliWeight_ge_rpow (W : PauliWalkEnsemble d Ω) :
    (1 / 3 : ℝ) ^ W.expectedFinalWeight ≤ W.noiselessPauliWeight := by
  have hconv : ConvexOn ℝ Set.univ fun x : ℝ ↦ (1 / 3 : ℝ) ^ x := by
    have hfun : (fun x : ℝ ↦ (1 / 3 : ℝ) ^ x) = Real.exp ∘ fun x ↦ Real.log (1 / 3) * x := by
      ext x; dsimp; rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [hfun]; exact ConvexOn.comp_linearMap convexOn_exp (LinearMap.mulLeft ℝ (Real.log (1 / 3)))
  simpa [smul_eq_mul, PauliWalkEnsemble.expectedFinalWeight,
    PauliWalkEnsemble.noiselessPauliWeight] using
    hconv.map_sum_le W.prob_nonneg W.prob_sum fun _ _ ↦ Set.mem_univ _
end WalkEnsemble

/-- Exact pre-layer light-cone sum identity $\sum_{i=0}^{d-1} (k + 2i) = k d + d(d - 1)$. -/
theorem preLayer_lightCone_sum_eq (k : ℝ) (d : ℕ) :
    ∑ i ∈ Finset.range d, (k + 2 * (i : ℝ)) = k * (d : ℝ) + (d : ℝ) * ((d : ℝ) - 1) := by
  induction d with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
/-- Pre-layer light-cone quadratic upper bound $\sum_{i=0}^{d-1} (k + 2i) \le k d + d^2$. -/
theorem preLayer_lightCone_sum_le (k : ℝ) (d : ℕ) :
    ∑ i ∈ Finset.range d, (k + 2 * (i : ℝ)) ≤ k * (d : ℝ) + (d : ℝ) ^ 2 := by
  rw [preLayer_lightCone_sum_eq]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
private lemma Icc_one_succ (m : ℕ) : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
/-- Exact post-layer light-cone sum identity $\sum_{i=1}^{d} (k + 2i) = k d + d(d + 1)$. -/
theorem postLayer_lightCone_sum_eq (k : ℝ) (d : ℕ) :
    ∑ i ∈ Finset.Icc 1 d, (k + 2 * (i : ℝ)) = k * (d : ℝ) + (d : ℝ) * ((d : ℝ) + 1) := by
  induction d with
  | zero => simp
  | succ m ih => rw [Icc_one_succ, Finset.sum_insert (by simp), ih]; push_cast; ring
/-- Counterexample to Appendix D.1 (`main.tex:811`) showing
$\sum_{i=1}^d (k + 2i) > k d + d^2$ at $d = 1, k = 1$. -/
theorem postLayer_lightCone_sum_counterexample :
    (1 : ℝ) * ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) ^ 2 <
      ∑ i ∈ Finset.Icc (1 : ℕ) 1, ((1 : ℝ) + 2 * (i : ℝ)) := by
  simp only [Finset.Icc_self, Finset.sum_singleton]; norm_num

/-- Decay rate $\gamma = 2 \log(5/4) > 0$, satisfying $e^{-\gamma} = (4/5)^2$
(Section 3.1, `main.tex:236`; Appendix D.1, `main.tex:797`). -/
noncomputable def decayRateGamma : ℝ := 2 * Real.log (5 / 4)
/-- Unfolding formula for `decayRateGamma`. -/
theorem decayRateGamma_def : decayRateGamma = 2 * Real.log (5 / 4) := by rfl
/-- Positivity of the bulk relaxation rate $\gamma = 2 \log(5/4)$. -/
theorem decayRateGamma_pos : 0 < decayRateGamma := by
  unfold decayRateGamma; linarith [Real.log_pos (show (1 : ℝ) < 5 / 4 by norm_num)]
/-- Characteristic identity $e^{-\gamma} = (4/5)^2$ for `decayRateGamma`. -/
theorem exp_neg_decayRateGamma : Real.exp (-decayRateGamma) = (4 / 5 : ℝ) ^ 2 := by
  unfold decayRateGamma
  rw [show (5 / 4 : ℝ) = (4 / 5 : ℝ)⁻¹ by norm_num, Real.log_inv, mul_neg, neg_neg,
    show 2 * Real.log (4 / 5) = (2 : ℕ) * Real.log (4 / 5) by norm_num,
    Real.exp_nat_mul, Real.exp_log (by norm_num)]
/-- Base-3 logarithmic sample-complexity upper-bound function for contiguous Pauli observables
(Section 3.1, `main.tex:234`). -/
noncomputable def shadowNormLog3Bound (k lam d : ℝ) : ℝ :=
  (k + d) * (3 / 4 + Real.exp (-decayRateGamma * d) / d ^ (3 / 2 : ℝ) + d * lam / Real.log 3)
/-- Unfolding formula for `shadowNormLog3Bound`. -/
theorem shadowNormLog3Bound_def (k lam d : ℝ) :
    shadowNormLog3Bound k lam d = (k + d) *
      (3 / 4 + Real.exp (-decayRateGamma * d) / d ^ (3 / 2 : ℝ) + d * lam / Real.log 3) := by rfl
/-- Repaired post-layer base-3 logarithmic sample-complexity upper-bound function for contiguous
Pauli observables (`main.tex:807, 811, 819-820`), replacing $d \lambda$ by $(d + 1)\lambda$. -/
noncomputable def shadowNormLog3PostBound (k lam d : ℝ) : ℝ :=
  (k + d) *
    (3 / 4 + Real.exp (-decayRateGamma * d) / d ^ (3 / 2 : ℝ) + (d + 1) * lam / Real.log 3)
/-- Unfolding formula for `shadowNormLog3PostBound`. -/
theorem shadowNormLog3PostBound_def (k lam d : ℝ) :
    shadowNormLog3PostBound k lam d = (k + d) *
      (3 / 4 + Real.exp (-decayRateGamma * d) / d ^ (3 / 2 : ℝ) +
        (d + 1) * lam / Real.log 3) := by rfl

section NoisyWalkBounds
variable {d : ℕ} {Ω : Type*}
private lemma noisyPauliWeightPre_ge_mul_noiseless (W : PauliWalkEnsemble d Ω) {k lam : ℝ}
    (hlam : 0 ≤ lam)
    (hcone : ∀ ω ∈ W.trajs, 0 < W.prob ω → ∀ i : Fin d, W.stepWeight i.castSucc ω ≤ k + 2 * i) :
    Real.exp (-lam * (k * (d : ℝ) + (d : ℝ) ^ 2)) * W.noiselessPauliWeight ≤
      W.noisyPauliWeightPre lam := by
  unfold PauliWalkEnsemble.noiselessPauliWeight PauliWalkEnsemble.noisyPauliWeightPre
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ω hω ↦ ?_
  rcases eq_or_lt_of_le (W.prob_nonneg ω hω) with h0 | hpos
  · simp [← h0]
  have hsum_le : ∑ i : Fin d, W.stepWeight i.castSucc ω ≤ k * (d : ℝ) + (d : ℝ) ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hcone ω hω hpos i).trans
      ((Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ k + 2 * (i : ℝ)) d).trans_le
        (preLayer_lightCone_sum_le k d))
  have hexp := Real.exp_le_exp.mpr
    (show -lam * (k * (d : ℝ) + (d : ℝ) ^ 2) ≤ -lam * ∑ i : Fin d, W.stepWeight i.castSucc ω by
      nlinarith)
  have hw0 := mul_nonneg (le_of_lt hpos)
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (W.stepWeight (Fin.last d) ω))
  linarith [mul_le_mul_of_nonneg_left hexp hw0]
/-- Repaired post-layer light-cone damping bound $\exp(-\lambda(k d + d(d+1))) \omega_0 \le
\omega_\lambda^{\mathrm{post}}$ under $l_{i+1} \le k + 2(i + 1)$ on positive-probability
trajectories. -/
theorem noisyPauliWeightPost_ge_mul_noiseless (W : PauliWalkEnsemble d Ω) {k lam : ℝ}
    (hlam : 0 ≤ lam)
    (hcone : ∀ ω ∈ W.trajs, 0 < W.prob ω →
      ∀ i : Fin d, W.stepWeight i.succ ω ≤ k + 2 * ((i : ℝ) + 1)) :
    Real.exp (-lam * (k * (d : ℝ) + (d : ℝ) * ((d : ℝ) + 1))) * W.noiselessPauliWeight ≤
      W.noisyPauliWeightPost lam := by
  unfold PauliWalkEnsemble.noiselessPauliWeight PauliWalkEnsemble.noisyPauliWeightPost
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ω hω ↦ ?_
  rcases eq_or_lt_of_le (W.prob_nonneg ω hω) with h0 | hpos
  · simp [← h0]
  have hsum_eq : ∑ i : Fin d, (k + 2 * ((i : ℝ) + 1)) =
      k * (d : ℝ) + (d : ℝ) * ((d : ℝ) + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ k + 2 * ((i : ℝ) + 1)) d]
    have h1 := preLayer_lightCone_sum_eq (k + 2) d
    have hcongr : ∑ i ∈ Finset.range d, (k + 2 * ((i : ℝ) + 1)) =
        ∑ i ∈ Finset.range d, (k + 2 + 2 * (i : ℝ)) := Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hsum_le := (Finset.sum_le_sum fun i _ ↦ hcone ω hω hpos i).trans_eq hsum_eq
  have hexp := Real.exp_le_exp.mpr (show -lam * (k * (d : ℝ) + (d : ℝ) * ((d : ℝ) + 1)) ≤
    -lam * ∑ i : Fin d, W.stepWeight i.succ ω by nlinarith)
  have hw0 := mul_nonneg (le_of_lt hpos)
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) (W.stepWeight (Fin.last d) ω))
  linarith [mul_le_mul_of_nonneg_left hexp hw0]
private lemma expectedFinalWeight_le_spreading (W : PauliWalkEnsemble d Ω) (k : ℝ) (hd : 1 ≤ d) :
    W.expectedFinalWeight ≤
      (3 / 4 + (d : ℝ) ^ (-3 / 2 : ℝ) * (4 / 5 : ℝ) ^ (2 * d)) *
        (k + 2 * W.butterflyVelocity k * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hbp_pos : 0 < bulkParticleDensity d := by
    linarith [bulkParticleDensity_gt_three_quarters d]
  have hW_nonneg : 0 ≤ W.expectedFinalWeight :=
    Finset.sum_nonneg fun ω hω ↦ mul_nonneg (W.prob_nonneg ω hω) (W.stepWeight_nonneg _ ω hω)
  have heq : k + 2 * W.butterflyVelocity k * (d : ℝ) =
      W.expectedFinalWeight / bulkParticleDensity d := by
    unfold PauliWalkEnsemble.butterflyVelocity; field_simp [ne_of_gt hd_pos]; ring
  rw [heq]; exact (le_of_eq (mul_div_cancel₀ _ (ne_of_gt hbp_pos)).symm).trans
    (mul_le_mul_of_nonneg_right (bulkParticleDensity_le hd) (by positivity))
private lemma expectedFinalWeight_le_contiguous (W : PauliWalkEnsemble d Ω) {k : ℝ}
    (hd : 1 ≤ d) (hvB : W.butterflyVelocity k ≤ 1 / 2) :
    W.expectedFinalWeight ≤
      (3 / 4 + Real.exp (-decayRateGamma * (d : ℝ)) / (d : ℝ) ^ (3 / 2 : ℝ)) * (k + (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  calc W.expectedFinalWeight
      ≤ (3 / 4 + (d : ℝ) ^ (-3 / 2 : ℝ) * (4 / 5 : ℝ) ^ (2 * d)) *
          (k + 2 * W.butterflyVelocity k * (d : ℝ)) := expectedFinalWeight_le_spreading W k hd
    _ ≤ (3 / 4 + (d : ℝ) ^ (-3 / 2 : ℝ) * (4 / 5 : ℝ) ^ (2 * d)) * (k + (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ = _ := by
        rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring, Real.rpow_neg (le_of_lt hd_pos),
          inv_mul_eq_div, mul_comm (-decayRateGamma), Real.exp_nat_mul, exp_neg_decayRateGamma,
          ← pow_mul]
private lemma rpow_one_third_eq (x : ℝ) : (1 / 3 : ℝ) ^ x = Real.exp (-Real.log 3 * x) := by
  rw [Real.rpow_def_of_pos (by norm_num), one_div, Real.log_inv, mul_comm]

/-- Velocity-resolved noisy Pauli-weight lower bound on a trajectory ensemble with pre-layer
light-cone growth on positive-probability trajectories. -/
theorem noisyPauliWeightPre_ge_exp_spreading (W : PauliWalkEnsemble d Ω) {k lam : ℝ}
    (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    (hcone : ∀ ω ∈ W.trajs, 0 < W.prob ω →
      ∀ i : Fin d, W.stepWeight i.castSucc ω ≤ k + 2 * (i : ℝ)) :
    Real.exp (-lam * (k * (d : ℝ) + (d : ℝ) ^ 2) - Real.log 3 *
        ((3 / 4 + (d : ℝ) ^ (-3 / 2 : ℝ) * (4 / 5 : ℝ) ^ (2 * d)) *
          (k + 2 * W.butterflyVelocity k * (d : ℝ)))) ≤
      W.noisyPauliWeightPre lam := by
  have hmul := mul_le_mul_of_nonneg_left (expectedFinalWeight_le_spreading W k hd)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
  have hexp_le : Real.exp (-lam * (k * (d : ℝ) + (d : ℝ) ^ 2) - Real.log 3 *
        ((3 / 4 + (d : ℝ) ^ (-3 / 2 : ℝ) * (4 / 5 : ℝ) ^ (2 * d)) *
          (k + 2 * W.butterflyVelocity k * (d : ℝ)))) ≤
      Real.exp (-lam * (k * (d : ℝ) + (d : ℝ) ^ 2)) * (1 / 3 : ℝ) ^ W.expectedFinalWeight := by
    rw [rpow_one_third_eq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  exact hexp_le.trans ((mul_le_mul_of_nonneg_left (noiseless_pauliWeight_ge_rpow W)
    (Real.exp_nonneg _)).trans (noisyPauliWeightPre_ge_mul_noiseless W hlam hcone))
/-- Contiguous Pauli noisy-weight lower bound on a trajectory ensemble with pre-layer light-cone
growth on positive-probability trajectories and butterfly velocity at most $1/2$. -/
theorem noisyPauliWeightPre_ge_exp_contiguous (W : PauliWalkEnsemble d Ω) {k lam : ℝ}
    (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    (hcone : ∀ ω ∈ W.trajs, 0 < W.prob ω →
      ∀ i : Fin d, W.stepWeight i.castSucc ω ≤ k + 2 * (i : ℝ))
    (hvB : W.butterflyVelocity k ≤ 1 / 2) :
    Real.exp (-(k + (d : ℝ)) * (lam * (d : ℝ) + Real.log 3 *
        (3 / 4 + Real.exp (-decayRateGamma * (d : ℝ)) / (d : ℝ) ^ (3 / 2 : ℝ)))) ≤
      W.noisyPauliWeightPre lam := by
  have hmul := mul_le_mul_of_nonneg_left (expectedFinalWeight_le_contiguous W hd hvB)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
  have hexp_le : Real.exp (-(k + (d : ℝ)) * (lam * (d : ℝ) + Real.log 3 *
        (3 / 4 + Real.exp (-decayRateGamma * (d : ℝ)) / (d : ℝ) ^ (3 / 2 : ℝ)))) ≤
      Real.exp (-lam * (k * (d : ℝ) + (d : ℝ) ^ 2)) * (1 / 3 : ℝ) ^ W.expectedFinalWeight := by
    rw [rpow_one_third_eq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  exact hexp_le.trans ((mul_le_mul_of_nonneg_left (noiseless_pauliWeight_ge_rpow W)
    (Real.exp_nonneg _)).trans (noisyPauliWeightPre_ge_mul_noiseless W hlam hcone))
private lemma logb3_le_shadowNormLog3Bound {X k c r : ℝ}
    (hlog : Real.log X ≤ c * (k * r + r ^ 2) +
      Real.log 3 * ((3 / 4 + Real.exp (-decayRateGamma * r) / r ^ (3 / 2 : ℝ)) * (k + r))) :
    Real.logb 3 X ≤ shadowNormLog3Bound k c r := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [Real.logb, div_le_iff₀ hlog3_pos]; unfold shadowNormLog3Bound
  have hcalc : (k + r) * (3 / 4 + Real.exp (-decayRateGamma * r) / r ^ (3 / 2 : ℝ) +
      r * c / Real.log 3) * Real.log 3 = c * (k * r + r ^ 2) +
        Real.log 3 * ((3 / 4 + Real.exp (-decayRateGamma * r) / r ^ (3 / 2 : ℝ)) * (k + r)) := by
    field_simp [ne_of_gt hlog3_pos]; ring
  linarith
/-- Base-3 logarithmic upper bound $\log_3(\omega_\lambda(P_k)^{-1}) \le f_{k,\lambda}(d)$
for a trajectory ensemble. -/
theorem shadowNormLog3_inv_noisyPauliWeightPre_le (W : PauliWalkEnsemble d Ω) {k lam : ℝ}
    (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    (hcone : ∀ ω ∈ W.trajs, 0 < W.prob ω →
      ∀ i : Fin d, W.stepWeight i.castSucc ω ≤ k + 2 * (i : ℝ))
    (hvB : W.butterflyVelocity k ≤ 1 / 2) :
    Real.logb 3 (W.noisyPauliWeightPre lam)⁻¹ ≤ shadowNormLog3Bound k lam (d : ℝ) := by
  have hlb := noisyPauliWeightPre_ge_exp_contiguous W hd hlam hcone hvB
  have hlog_le := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hlb)).mpr hlb
  exact logb3_le_shadowNormLog3Bound (by rw [Real.log_inv]; nlinarith)
/-- Sharp base-3 logarithmic upper bound $\log_3(\omega_0(P_k) / \omega_\lambda(P_k)^2) \le
f_{k, 2\lambda}(d)$ for the exact squared shadow-norm ratio. -/
theorem shadowNormLog3_sq_noisyPauliWeightPre_le (W : PauliWalkEnsemble d Ω) {k lam : ℝ}
    (hd : 1 ≤ d) (hlam : 0 ≤ lam)
    (hcone : ∀ ω ∈ W.trajs, 0 < W.prob ω →
      ∀ i : Fin d, W.stepWeight i.castSucc ω ≤ k + 2 * (i : ℝ))
    (hvB : W.butterflyVelocity k ≤ 1 / 2) :
    Real.logb 3 (W.noiselessPauliWeight / (W.noisyPauliWeightPre lam) ^ 2) ≤
      shadowNormLog3Bound k (2 * lam) (d : ℝ) := by
  have hjensen := noiseless_pauliWeight_ge_rpow W
  have hE0_pos : 0 < W.noiselessPauliWeight :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hjensen
  have hstep1 := noisyPauliWeightPre_ge_mul_noiseless W hlam hcone
  have hElam_pos := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hE0_pos) hstep1
  set B : ℝ := k * (d : ℝ) + (d : ℝ) ^ 2
  have hratio : W.noiselessPauliWeight / (W.noisyPauliWeightPre lam) ^ 2 ≤
      Real.exp (2 * lam * B) / (1 / 3 : ℝ) ^ W.expectedFinalWeight := by
    have hsq := pow_le_pow_left₀ (by positivity) hstep1 2
    have hexp_inv : (Real.exp (-lam * B) ^ 2)⁻¹ = Real.exp (2 * lam * B) := by
      rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    calc W.noiselessPauliWeight / (W.noisyPauliWeightPre lam) ^ 2
        ≤ W.noiselessPauliWeight / (Real.exp (-lam * B) * W.noiselessPauliWeight) ^ 2 :=
          div_le_div_of_nonneg_left (le_of_lt hE0_pos) (by positivity) hsq
      _ = Real.exp (2 * lam * B) / W.noiselessPauliWeight := by
          rw [← hexp_inv]; field_simp [ne_of_gt hE0_pos, ne_of_gt (Real.exp_pos (-lam * B))]
      _ ≤ Real.exp (2 * lam * B) / (1 / 3 : ℝ) ^ W.expectedFinalWeight :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by norm_num) _) hjensen
  have h1 := Real.log_le_log (div_pos hE0_pos (sq_pos_of_pos hElam_pos)) hratio
  rw [rpow_one_third_eq, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Real.exp_pos _)),
    Real.log_exp, Real.log_exp] at h1
  have hmul := mul_le_mul_of_nonneg_left (expectedFinalWeight_le_contiguous W hd hvB)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
  exact logb3_le_shadowNormLog3Bound (by dsimp [B] at h1; linarith)
private lemma logb3_le_shadowNormLog3PostBound {X k c r : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c)
    (hlog : Real.log X ≤ c * (k * r + r * (r + 1)) +
      Real.log 3 * ((3 / 4 + Real.exp (-decayRateGamma * r) / r ^ (3 / 2 : ℝ)) * (k + r))) :
    Real.logb 3 X ≤ shadowNormLog3PostBound k c r := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hquad : k * r + r * (r + 1) ≤ (k + r) * (r + 1) := by linarith
  have hcmul : c * (k * r + r * (r + 1)) ≤ c * ((k + r) * (r + 1)) :=
    mul_le_mul_of_nonneg_left hquad hc
  rw [Real.logb, div_le_iff₀ hlog3_pos]; unfold shadowNormLog3PostBound
  have hcalc : (k + r) * (3 / 4 + Real.exp (-decayRateGamma * r) / r ^ (3 / 2 : ℝ) +
      (r + 1) * c / Real.log 3) * Real.log 3 = c * ((k + r) * (r + 1)) +
        Real.log 3 * ((3 / 4 + Real.exp (-decayRateGamma * r) / r ^ (3 / 2 : ℝ)) * (k + r)) := by
    field_simp [ne_of_gt hlog3_pos]; ring
  linarith
/-- Repaired post-layer base-3 logarithmic upper bound
$\log_3(\omega_{\lambda,\mathrm{post}}(P_k)^{-1}) \le f_{k,\lambda}^{\mathrm{post}}(d)$
(`main.tex:807, 811, 819-820`) for a trajectory ensemble. -/
theorem shadowNormLog3Post_inv_noisyPauliWeightPost_le (W : PauliWalkEnsemble d Ω) {k lam : ℝ}
    (hd : 1 ≤ d) (hk : 0 ≤ k) (hlam : 0 ≤ lam)
    (hcone : ∀ ω ∈ W.trajs, 0 < W.prob ω →
      ∀ i : Fin d, W.stepWeight i.succ ω ≤ k + 2 * ((i : ℝ) + 1))
    (hvB : W.butterflyVelocity k ≤ 1 / 2) :
    Real.logb 3 (W.noisyPauliWeightPost lam)⁻¹ ≤ shadowNormLog3PostBound k lam (d : ℝ) := by
  have hjensen := noiseless_pauliWeight_ge_rpow W
  have hstep1 := noisyPauliWeightPost_ge_mul_noiseless W hlam hcone
  have hmul := mul_le_mul_of_nonneg_left (expectedFinalWeight_le_contiguous W hd hvB)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
  have hlb : Real.exp (-lam * (k * (d : ℝ) + (d : ℝ) * ((d : ℝ) + 1)) - Real.log 3 *
      ((3 / 4 + Real.exp (-decayRateGamma * (d : ℝ)) / (d : ℝ) ^ (3 / 2 : ℝ)) *
        (k + (d : ℝ)))) ≤ W.noisyPauliWeightPost lam := by
    have hexp : Real.exp (-lam * (k * (d : ℝ) + (d : ℝ) * ((d : ℝ) + 1)) - Real.log 3 *
        ((3 / 4 + Real.exp (-decayRateGamma * (d : ℝ)) / (d : ℝ) ^ (3 / 2 : ℝ)) *
          (k + (d : ℝ)))) ≤
        Real.exp (-lam * (k * (d : ℝ) + (d : ℝ) * ((d : ℝ) + 1))) *
          (1 / 3 : ℝ) ^ W.expectedFinalWeight := by
      rw [rpow_one_third_eq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    exact hexp.trans ((mul_le_mul_of_nonneg_left hjensen (Real.exp_nonneg _)).trans hstep1)
  have hlog_le := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hlb)).mpr hlb
  exact logb3_le_shadowNormLog3PostBound hk hlam (by rw [Real.log_inv]; linarith)
/-- Repaired post-layer base-3 logarithmic upper bound
$\log_3(\omega_0(P_k) / \omega_{\lambda,\mathrm{post}}(P_k)^2) \le
f_{k,2\lambda}^{\mathrm{post}}(d)$ for the exact squared shadow-norm ratio. -/
theorem shadowNormLog3Post_sq_noisyPauliWeightPost_le (W : PauliWalkEnsemble d Ω) {k lam : ℝ}
    (hd : 1 ≤ d) (hk : 0 ≤ k) (hlam : 0 ≤ lam)
    (hcone : ∀ ω ∈ W.trajs, 0 < W.prob ω →
      ∀ i : Fin d, W.stepWeight i.succ ω ≤ k + 2 * ((i : ℝ) + 1))
    (hvB : W.butterflyVelocity k ≤ 1 / 2) :
    Real.logb 3 (W.noiselessPauliWeight / (W.noisyPauliWeightPost lam) ^ 2) ≤
      shadowNormLog3PostBound k (2 * lam) (d : ℝ) := by
  have hjensen := noiseless_pauliWeight_ge_rpow W
  have hE0_pos : 0 < W.noiselessPauliWeight :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hjensen
  have hstep1 := noisyPauliWeightPost_ge_mul_noiseless W hlam hcone
  have hElam_pos := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hE0_pos) hstep1
  set B : ℝ := k * (d : ℝ) + (d : ℝ) * ((d : ℝ) + 1)
  have hratio : W.noiselessPauliWeight / (W.noisyPauliWeightPost lam) ^ 2 ≤
      Real.exp (2 * lam * B) / (1 / 3 : ℝ) ^ W.expectedFinalWeight := by
    have hsq := pow_le_pow_left₀ (by positivity) hstep1 2
    have hexp_inv : (Real.exp (-lam * B) ^ 2)⁻¹ = Real.exp (2 * lam * B) := by
      rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    calc W.noiselessPauliWeight / (W.noisyPauliWeightPost lam) ^ 2
        ≤ W.noiselessPauliWeight / (Real.exp (-lam * B) * W.noiselessPauliWeight) ^ 2 :=
          div_le_div_of_nonneg_left (le_of_lt hE0_pos) (by positivity) hsq
      _ = Real.exp (2 * lam * B) / W.noiselessPauliWeight := by
          rw [← hexp_inv]; field_simp [ne_of_gt hE0_pos, ne_of_gt (Real.exp_pos (-lam * B))]
      _ ≤ Real.exp (2 * lam * B) / (1 / 3 : ℝ) ^ W.expectedFinalWeight :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by norm_num) _) hjensen
  have h1 := Real.log_le_log (div_pos hE0_pos (sq_pos_of_pos hElam_pos)) hratio
  rw [rpow_one_third_eq, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Real.exp_pos _)),
    Real.log_exp, Real.log_exp] at h1
  have hmul := mul_le_mul_of_nonneg_left (expectedFinalWeight_le_contiguous W hd hvB)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
  exact logb3_le_shadowNormLog3PostBound hk (by linarith) (by dsimp [B] at h1; linarith)
end NoisyWalkBounds

/-- Non-degenerate two-trajectory stochastic ensemble on `Bool` weighted by
`bulkParticleDensity d` and `bulkHoleProb d` for initial contiguous support size $k$ and
spreading velocity $v_B$. -/
noncomputable def contiguousPauliWalk (d : ℕ) {k vB : ℝ}
    (hk : 0 ≤ k) (hvB0 : 0 ≤ vB) : PauliWalkEnsemble d Bool where
  trajs := Finset.univ
  prob b := if b then bulkParticleDensity d else bulkHoleProb d
  prob_nonneg := by
    rintro (_ | _) _ <;> dsimp
    · unfold bulkHoleProb
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    · linarith [bulkParticleDensity_gt_three_quarters d]
  prob_sum := by simp [Fintype.univ_bool, bulkParticleDensity]
  stepWeight j b := if b then k + 2 * vB * (j : ℝ) else (if (j : ℕ) = 0 then k else 0)
  stepWeight_nonneg := by
    intro j b _; cases b <;> dsimp
    · split_ifs <;> positivity
    · positivity
/-- Joint satisfiability of all hypotheses of `shadowNormLog3_inv_noisyPauliWeightPre_le` and
`shadowNormLog3_sq_noisyPauliWeightPre_le` on `contiguousPauliWalk`. -/
theorem contiguousPauliWalk_satisfies {d : ℕ} (hd : 1 ≤ d) {k vB : ℝ}
    (hk : 0 ≤ k) (hvB0 : 0 ≤ vB) (hvB1 : vB ≤ 1 / 2) :
    let W := contiguousPauliWalk d hk hvB0
    0 < W.prob true ∧ W.prob true < 1 ∧
      (∀ ω ∈ W.trajs, ∀ i : Fin d, W.stepWeight i.castSucc ω ≤ k + 2 * (i : ℝ)) ∧
      W.butterflyVelocity k = vB ∧ W.butterflyVelocity k ≤ 1 / 2 := by
  dsimp only; have hd_ne : d ≠ 0 := by omega
  have hexp_wt : (contiguousPauliWalk d hk hvB0).expectedFinalWeight =
      bulkParticleDensity d * (k + 2 * vB * (d : ℝ)) := by
    simp [PauliWalkEnsemble.expectedFinalWeight, contiguousPauliWalk, Fintype.univ_bool, hd_ne]
  have hvB_eq : (contiguousPauliWalk d hk hvB0).butterflyVelocity k = vB := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
    have hbp_pos : 0 < bulkParticleDensity d := by
      linarith [bulkParticleDensity_gt_three_quarters d]
    unfold PauliWalkEnsemble.butterflyVelocity
    rw [hexp_wt, mul_div_cancel_left₀ _ (ne_of_gt hbp_pos)]; field_simp [ne_of_gt hd_pos]; ring
  refine ⟨by change 0 < bulkParticleDensity d; linarith [bulkParticleDensity_gt_three_quarters d],
    ?_, ?_, hvB_eq, hvB_eq.trans_le hvB1⟩
  · change bulkParticleDensity d < 1; unfold bulkParticleDensity bulkHoleProb
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd_ne; rw [Finset.sum_range_succ']
    have hsum : 0 ≤ ∑ i ∈ Finset.range m, (catalan (i + 1) : ℝ) * (4 / 25 : ℝ) ^ (i + 1) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    simp only [catalan_zero, Nat.cast_one, pow_zero, mul_one]; linarith
  · rintro (_ | _) _ i
    · change (if (i : ℕ) = 0 then k else 0) ≤ k + 2 * (i : ℝ)
      split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) i]
    · change k + 2 * vB * (i : ℝ) ≤ k + 2 * (i : ℝ); nlinarith [Nat.cast_nonneg (α := ℝ) i]
/-- Joint satisfiability of all hypotheses of `shadowNormLog3Post_inv_noisyPauliWeightPost_le` and
`shadowNormLog3Post_sq_noisyPauliWeightPost_le` on `contiguousPauliWalk`. -/
theorem contiguousPauliWalk_post_satisfies {d : ℕ} (hd : 1 ≤ d) {k vB : ℝ}
    (hk : 0 ≤ k) (hvB0 : 0 ≤ vB) (hvB1 : vB ≤ 1 / 2) :
    let W := contiguousPauliWalk d hk hvB0
    0 < W.prob true ∧ W.prob true < 1 ∧
      (∀ ω ∈ W.trajs, ∀ i : Fin d, W.stepWeight i.succ ω ≤ k + 2 * ((i : ℝ) + 1)) ∧
      W.butterflyVelocity k = vB ∧ W.butterflyVelocity k ≤ 1 / 2 := by
  obtain ⟨h0, h1, _, hvb, hvb1⟩ := contiguousPauliWalk_satisfies hd hk hvB0 hvB1
  refine ⟨h0, h1, ?_, hvb, hvb1⟩
  rintro (_ | _) _ i
  · change (if (i.succ : ℕ) = 0 then k else 0) ≤ k + 2 * ((i : ℝ) + 1)
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    linarith [Nat.cast_nonneg (α := ℝ) i]
  · change k + 2 * vB * ((i.succ : ℕ) : ℝ) ≤ k + 2 * ((i : ℝ) + 1)
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) i]

/-! ### 3. Exact Bridge from Two-Qubit Haar Twirl to `particleHoleTransfer` (Appendix D) -/

/-- Particle-hole sector index in `Fin 4` of a two-qubit Pauli string `P : PauliString 2`:
`0` (`∘∘`), `1` (`•∘`), `2` (`∘•`), `3` (`••`). -/
def twoQubitParticleHoleSector (P : PauliString 2) : Fin 4 :=
  if P 0 = .I then (if P 1 = .I then 0 else 2) else (if P 1 = .I then 1 else 3)
/-- Unfolding formula for `twoQubitParticleHoleSector`. -/
theorem twoQubitParticleHoleSector_def (P : PauliString 2) :
    twoQubitParticleHoleSector P =
      (if P 0 = .I then (if P 1 = .I then 0 else 2) else (if P 1 = .I then 1 else 3)) := by rfl
/-- The all-identity two-qubit Pauli string maps to particle-hole sector `0`. -/
@[simp] theorem twoQubitParticleHoleSector_eq_zero_iff (P : PauliString 2) :
    twoQubitParticleHoleSector P = 0 ↔ P = fun _ ↦ .I := by
  rw [twoQubitParticleHoleSector_def]
  exact ⟨fun h ↦ funext fun i ↦ by
    fin_cases i <;> by_cases h0 : P 0 = .I <;> by_cases h1 : P 1 = .I <;> simp_all,
    by rintro rfl; simp⟩
private lemma twoQubitParticleHoleSector_eq_iff (Q : PauliString 2) :
    (twoQubitParticleHoleSector Q = 1 ↔ pauliSupport Q = {0}) ∧
    (twoQubitParticleHoleSector Q = 2 ↔ pauliSupport Q = {1}) ∧
    (twoQubitParticleHoleSector Q = 3 ↔ pauliSupport Q = {0, 1}) := by
  rw [twoQubitParticleHoleSector_def]
  simp only [Finset.ext_iff, mem_pauliSupport, Fin.forall_fin_two]
  by_cases h0 : Q 0 = .I <;> by_cases h1 : Q 1 = .I <;> simp [h0, h1]

/-- **Exact bridge from 2-qubit Haar twirl to `particleHoleTransfer`** (Appendix D,
`main.tex:777–786`): expanding `Matrix.haarTensorTwirl 2 (pauliStringOp P ⊗ pauliStringOp P)` in
the `PauliString 2` two-replica basis and summing weights over
`{Q | twoQubitParticleHoleSector Q = i}` equals
`(particleHoleTransfer i (twoQubitParticleHoleSector P) : ℂ)`. -/
theorem haarTensorTwirl_two_sector_sum_eq_particleHoleTransfer (P : PauliString 2) (i : Fin 4) :
    let w : PauliString 2 → ℂ := fun Q ↦
      if P = fun _ ↦ .I then (if Q = fun _ ↦ .I then 1 else 0)
      else (if Q = fun _ ↦ .I then 0 else 1 / 15)
    Matrix.haarTensorTwirl 2 (Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp P)) =
        ∑ Q : PauliString 2, w Q • Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp Q) ∧
      (∑ Q ∈ Finset.univ.filter fun Q : PauliString 2 ↦ twoQubitParticleHoleSector Q = i, w Q) =
        (particleHoleTransfer i (twoQubitParticleHoleSector P) : ℂ) := by
  dsimp only; constructor
  · by_cases hP : P = fun _ ↦ .I
    · subst hP; simp only [pauliStringOp_id, Matrix.piKronecker_one, ↓reduceIte]
      have htw : Matrix.haarTensorTwirl 2 (1 : Matrix (Fin 2 → Fin 2 → Fin 2)
          (Fin 2 → Fin 2 → Fin 2) ℂ) = 1 := by
        rw [← Matrix.piKronecker_one (ι := Fin 2), ← pauliStringOp_id 2,
          haarTensorTwirl_two_pauliStringOp (by norm_num : 1 ≤ 2),
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, pauliStringOp_id, Matrix.piKronecker_one]
      rw [htw, Finset.sum_eq_single (fun _ : Fin 2 ↦ .I)]
      · simp
      · intro Q _ hQ; simp [hQ]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [haarTensorTwirl_two_pauliStringOp_two P hP, Finset.smul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_; by_cases hQ : Q = fun _ ↦ .I <;> simp [hP, hQ]
  · obtain ⟨_, hc1, hc2, hc3, _, _, _⟩ := twoQubit_nonid_support_counts
    have hnonid {j : Fin 4} (hj : j ≠ 0) {Q : PauliString 2}
        (hQ : Q ∈ Finset.univ.filter fun Q : PauliString 2 ↦ twoQubitParticleHoleSector Q = j) :
        Q ≠ fun _ ↦ .I := fun heq ↦ hj (by
      have hsec := (Finset.mem_filter.mp hQ).2
      rw [heq, (twoQubitParticleHoleSector_eq_zero_iff _).mpr rfl] at hsec; exact hsec.symm)
    have hflt0 : (Finset.univ.filter fun Q : PauliString 2 ↦ twoQubitParticleHoleSector Q = 0) =
        {fun _ ↦ .I} := by ext Q; simp
    by_cases hP : P = fun _ ↦ .I
    · have hPs : twoQubitParticleHoleSector P = 0 :=
        (twoQubitParticleHoleSector_eq_zero_iff P).mpr hP
      rw [hPs, particleHoleTransfer_def]; simp only [hP, ↓reduceIte]
      by_cases hi : i = 0
      · subst hi; rw [hflt0]; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim,
          Finset.sum_eq_zero fun Q hQ ↦ by simp [hnonid hi hQ]]; simp
    · have hPs : twoQubitParticleHoleSector P ≠ 0 :=
        fun h ↦ hP ((twoQubitParticleHoleSector_eq_zero_iff P).mp h)
      rw [particleHoleTransfer_def, ite_eq_right_iff.mpr fun h ↦ (hPs h).elim]
      simp only [hP, ↓reduceIte]
      have hsec {j : Fin 4} (hj : j ≠ 0) {S : Finset (Fin 2)}
          (hS : ∀ Q, twoQubitParticleHoleSector Q = j ↔ pauliSupport Q = S) :
          (∑ Q ∈ Finset.univ.filter fun Q : PauliString 2 ↦ twoQubitParticleHoleSector Q = j,
            if Q = fun _ ↦ .I then (0 : ℂ) else 1 / 15) =
          ((Finset.univ.filter fun Q : PauliString 2 ↦ pauliSupport Q = S).card : ℂ) / 15 := by
        have hcongr : ∀ Q ∈ Finset.univ.filter (fun Q : PauliString 2 ↦
            twoQubitParticleHoleSector Q = j),
            (if Q = fun _ ↦ .I then (0 : ℂ) else 1 / 15) = 1 / 15 :=
          fun Q hQ ↦ by simp [hnonid hj hQ]
        have hflt :
            (Finset.univ.filter fun Q : PauliString 2 ↦ twoQubitParticleHoleSector Q = j) =
            Finset.univ.filter fun Q : PauliString 2 ↦ pauliSupport Q = S := by
          ext Q; simp [hS Q]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hflt, nsmul_eq_mul]; ring
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]; rw [hflt0]; simp
      · simp only [Fin.mk_one, Fin.isValue]
        rw [hsec (by decide) fun Q ↦ (twoQubitParticleHoleSector_eq_iff Q).1, hc1]; norm_num
      · simp only [Fin.reduceFinMk, Fin.isValue]
        rw [hsec (by decide) fun Q ↦ (twoQubitParticleHoleSector_eq_iff Q).2.1, hc2]; norm_num
      · simp only [Fin.reduceFinMk, Fin.isValue]
        rw [hsec (by decide) fun Q ↦ (twoQubitParticleHoleSector_eq_iff Q).2.2, hc3]; norm_num

end Papers.arxiv_2402_17911
