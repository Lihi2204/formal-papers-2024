module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Input Replication Invariance (Remark 2), Non-Vacuity, and Errata Witnesses

Formalizes **Remark 2 (`lines 757--767`)** on `L`-fold input replication invariance, together
with an explicit non-vacuity witness on a non-degenerate `tanh` single-hidden-layer neural
network and a full-hypothesis formal witness for the `A₃` (`eq. 303` vs `eq. 702` / `line 713`)
discrepancy in `arXiv:2411.17667`.

## Main declarations

- `Papers.«arxiv-2411.17667».replicateInput`,
  `Papers.«arxiv-2411.17667».replicateWeights`,
  `Papers.«arxiv-2411.17667».replicateWeights_mem_productL1Ball`,
  `Papers.«arxiv-2411.17667».inner_neuronBlock_replicate`,
  `Papers.«arxiv-2411.17667».neuralNetEval_replicate`,
  `Papers.«arxiv-2411.17667».sqLoss_replicate`,
  `Papers.«arxiv-2411.17667».replicateInput_l1Span_eq`,
  `Papers.«arxiv-2411.17667».dataLinearMap_image_productL1Ball_replicate`, and
  `Papers.«arxiv-2411.17667».replicate_dimension_bound`:
  **Remark 2 (`lines 757--767`)**.
- `Papers.«arxiv-2411.17667».nonvacuity_witness`: non-degenerate `tanh` network satisfying all
  hypotheses of `logConcaveCoupling_main` strictly (`A₃ (β N)^2 < K d`).
- `Papers.«arxiv-2411.17667».errata_constA3Paper_witness`: formal witness for Erratum 1.

## Source correspondence

- Section 4.4, Remark 2 (`lines 757--767`).

## Formalization notes

Full-hypothesis witness for Erratum 1 (`README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2411_17667

/-! ### 4. Remark 2: Input Replication Invariance (`lines 757--767`) -/

/-- `L`-fold input replication `x_i = (x̃_i, ..., x̃_i) ∈ ℝ^{L d}` (`eq. 760`). -/
def replicateInput {N d : ℕ} (L : ℕ) (hd : 0 < d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin (L * d)) :=
  WithLp.toLp 2 fun j : Fin (L * d) ↦ (x i) ⟨j.1 % d, Nat.mod_lt j.1 hd⟩

/-- `L`-fold replicated weight vector `w_{k, (l, j)} = w̃_{k, j} / L` (`line 764`). -/
def replicateWeights {K d : ℕ} (L : ℕ) (hd : 0 < d)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    EuclideanSpace ℝ (Fin K × Fin (L * d)) :=
  WithLp.toLp 2 fun p : Fin K × Fin (L * d) ↦
    w (p.1, ⟨p.2.1 % d, Nat.mod_lt p.2.1 hd⟩) / (L : ℝ)

theorem replicateWeights_mem_productL1Ball {K d : ℕ} {L : ℕ} (hL : 1 ≤ L) (hd : 0 < d)
    {w : EuclideanSpace ℝ (Fin K × Fin d)} (hw : w ∈ productL1Ball K d) :
    replicateWeights L hd w ∈ productL1Ball K (L * d) := by
  intro k
  rw [mem_unitLpBall_one_iff]
  have hwk : ∑ j : Fin d, |w (k, j)| ≤ 1 := by
    simpa [neuronBlock_apply] using mem_unitLpBall_one_iff.mp (hw k)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsum : ∑ j : Fin (L * d), |(neuronBlock k (replicateWeights L hd w)) j| =
      ∑ j : Fin d, |w (k, j)| := by
    simp only [neuronBlock_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hmod (l : Fin L) (j : Fin d) : (finProdFinEquiv (l, j)).1 % d = j.1 := by
      simp [finProdFinEquiv, Nat.mod_eq_of_lt j.2]
    calc ∑ l : Fin L, ∑ j : Fin d,
          |(replicateWeights L hd w) (k, finProdFinEquiv (l, j))|
        = ∑ _ : Fin L, ∑ j : Fin d, (|w (k, j)| / (L : ℝ)) := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hfin : (⟨(finProdFinEquiv (l, j)).1 % d,
              Nat.mod_lt (finProdFinEquiv (l, j)).1 hd⟩ : Fin d) = j := Fin.ext (hmod l j)
          simp only [replicateWeights, WithLp.ofLp_toLp, abs_div, abs_of_pos hL_pos]
          rw [hfin]
      _ = (L : ℝ) * ((∑ j : Fin d, |w (k, j)|) / (L : ℝ)) := by
          rw [← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      _ = ∑ j : Fin d, |w (k, j)| := mul_div_cancel₀ _ hL_pos.ne'
  rw [hsum]
  exact hwk

theorem inner_neuronBlock_replicate {N K d : ℕ} {L : ℕ} (hL : 1 ≤ L) (hd : 0 < d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin K × Fin d))
    (k : Fin K) (i : Fin N) :
    ⟪neuronBlock k (replicateWeights L hd w), replicateInput L hd x i⟫ =
      ⟪neuronBlock k w, x i⟫ := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, neuronBlock_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hmod (l : Fin L) (j : Fin d) : (finProdFinEquiv (l, j)).1 % d = j.1 := by
    simp [finProdFinEquiv, Nat.mod_eq_of_lt j.2]
  calc ∑ l : Fin L, ∑ j : Fin d,
        (replicateInput L hd x i) (finProdFinEquiv (l, j)) *
          (replicateWeights L hd w) (k, finProdFinEquiv (l, j))
      = ∑ _ : Fin L, ∑ j : Fin d, (x i j * w (k, j)) / (L : ℝ) := by
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hfin : (⟨(finProdFinEquiv (l, j)).1 % d,
            Nat.mod_lt (finProdFinEquiv (l, j)).1 hd⟩ : Fin d) = j := Fin.ext (hmod l j)
        simp only [replicateWeights, replicateInput, WithLp.ofLp_toLp]
        rw [hfin]
        ring
    _ = (L : ℝ) * ((∑ j : Fin d, x i j * w (k, j)) / (L : ℝ)) := by
        rw [← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    _ = ∑ j : Fin d, x i j * w (k, j) := mul_div_cancel₀ _ hL_pos.ne'

/-- `L`-fold input replication preserves neural network evaluations (`line 764`). -/
theorem neuralNetEval_replicate {N K d : ℕ} {L : ℕ} (hL : 1 ≤ L) (hd : 0 < d)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin K × Fin d)) (i : Fin N) :
    neuralNetEval c ψ (replicateWeights L hd w) (replicateInput L hd x i) =
      neuralNetEval c ψ w (x i) := by
  simp only [neuralNetEval_def, inner_neuronBlock_replicate hL hd x w]

/-- `L`-fold input replication preserves the empirical squared loss (`line 764`). -/
theorem sqLoss_replicate {N K d : ℕ} {L : ℕ} (hL : 1 ≤ L) (hd : 0 < d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ) (ψ : ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    sqLoss (replicateInput L hd x) y c ψ (replicateWeights L hd w) =
      sqLoss x y c ψ w := by
  simp only [sqLoss_def, residual_def, neuralNetEval_replicate hL hd]

/-- **Remark 2 (`line 764`)**: The `ℓ₁`-constrained linear span `{z : z_i = u · x_i | ‖u‖₁ ≤ 1}`
is preserved under `L`-fold input replication (`1 ≤ L`). -/
theorem replicateInput_l1Span_eq {N d : ℕ} {L : ℕ} (hL : 1 ≤ L) (hd : 0 < d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    {z : Fin N → ℝ |
        ∃ u ∈ unitLpBall (L * d) 1, ∀ i : Fin N, z i = ⟪u, replicateInput L hd x i⟫} =
      {z : Fin N → ℝ | ∃ u ∈ unitLpBall d 1, ∀ i : Fin N, z i = ⟪u, x i⟫} := by
  have hmod (l : Fin L) (j : Fin d) : (finProdFinEquiv (l, j)).1 % d = j.1 := by
    simp [finProdFinEquiv, Nat.mod_eq_of_lt j.2]
  ext z
  constructor
  · rintro ⟨u', hu', hz⟩
    let u : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun j : Fin d ↦ ∑ l : Fin L, u' (finProdFinEquiv (l, j))
    refine ⟨u, ?_, fun i ↦ ?_⟩
    · rw [mem_unitLpBall_one_iff]
      have hu'_l1 : ∑ m : Fin (L * d), |u' m| ≤ 1 := mem_unitLpBall_one_iff.mp hu'
      calc ∑ j : Fin d, |u j|
          ≤ ∑ j : Fin d, ∑ l : Fin L, |u' (finProdFinEquiv (l, j))| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simpa [u] using Finset.abs_sum_le_sum_abs
              (fun l : Fin L ↦ u' (finProdFinEquiv (l, j))) Finset.univ
        _ = ∑ l : Fin L, ∑ j : Fin d, |u' (finProdFinEquiv (l, j))| := Finset.sum_comm
        _ = ∑ m : Fin (L * d), |u' m| := by
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        _ ≤ 1 := hu'_l1
    · rw [hz i]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hfin : (⟨(finProdFinEquiv (l, j)).1 % d,
          Nat.mod_lt (finProdFinEquiv (l, j)).1 hd⟩ : Fin d) = j := Fin.ext (hmod l j)
      simp only [replicateInput, WithLp.ofLp_toLp, hfin]
  · rintro ⟨u, hu, hz⟩
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    let u' : EuclideanSpace ℝ (Fin (L * d)) :=
      WithLp.toLp 2 fun m : Fin (L * d) ↦ u ⟨m.1 % d, Nat.mod_lt m.1 hd⟩ / (L : ℝ)
    refine ⟨u', ?_, fun i ↦ ?_⟩
    · rw [mem_unitLpBall_one_iff]
      have hu_l1 : ∑ j : Fin d, |u j| ≤ 1 := mem_unitLpBall_one_iff.mp hu
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      calc ∑ l : Fin L, ∑ j : Fin d, |u' (finProdFinEquiv (l, j))|
          = ∑ _ : Fin L, ∑ j : Fin d, (|u j| / (L : ℝ)) := by
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hfin : (⟨(finProdFinEquiv (l, j)).1 % d,
                Nat.mod_lt (finProdFinEquiv (l, j)).1 hd⟩ : Fin d) = j := Fin.ext (hmod l j)
            simp only [u', abs_div, abs_of_pos hL_pos]
            rw [WithLp.ofLp_toLp, hfin]
        _ = (L : ℝ) * ((∑ j : Fin d, |u j|) / (L : ℝ)) := by
            rw [← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
              Fintype.card_fin]
        _ = ∑ j : Fin d, |u j| := mul_div_cancel₀ _ hL_pos.ne'
        _ ≤ 1 := hu_l1
    · rw [hz i]
      symm
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      calc ∑ l : Fin L, ∑ j : Fin d,
            (replicateInput L hd x i) (finProdFinEquiv (l, j)) * u' (finProdFinEquiv (l, j))
          = ∑ _ : Fin L, ∑ j : Fin d, (x i j * u j) / (L : ℝ) := by
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hfin : (⟨(finProdFinEquiv (l, j)).1 % d,
                Nat.mod_lt (finProdFinEquiv (l, j)).1 hd⟩ : Fin d) = j := Fin.ext (hmod l j)
            simp only [u', replicateInput, WithLp.ofLp_toLp]
            rw [hfin]
            ring
        _ = (L : ℝ) * ((∑ j : Fin d, x i j * u j) / (L : ℝ)) := by
            rw [← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
              Fintype.card_fin]
        _ = ∑ j : Fin d, x i j * u j := mul_div_cancel₀ _ hL_pos.ne'

/-- **Remark 2 (`line 764`)**: The multi-neuron `ℓ₁`-constrained image
`{X w | w ∈ (S^d_1)^K}` is invariant under `L`-fold input replication (`1 ≤ L`). -/
theorem dataLinearMap_image_productL1Ball_replicate {N K d : ℕ} {L : ℕ} (hL : 1 ≤ L) (hd : 0 < d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    dataLinearMap (K := K) (replicateInput L hd x) '' productL1Ball K (L * d) =
      dataLinearMap (K := K) x '' productL1Ball K d := by
  have hmod (l : Fin L) (j : Fin d) : (finProdFinEquiv (l, j)).1 % d = j.1 := by
    simp [finProdFinEquiv, Nat.mod_eq_of_lt j.2]
  ext z
  constructor
  · rintro ⟨w', hw', rfl⟩
    let w : EuclideanSpace ℝ (Fin K × Fin d) :=
      WithLp.toLp 2 fun p : Fin K × Fin d ↦ ∑ l : Fin L, w' (p.1, finProdFinEquiv (l, p.2))
    refine ⟨w, ?_, ?_⟩
    · intro k
      rw [mem_unitLpBall_one_iff]
      have hw'_k : ∑ m : Fin (L * d), |neuronBlock k w' m| ≤ 1 :=
        mem_unitLpBall_one_iff.mp (hw' k)
      calc ∑ j : Fin d, |neuronBlock k w j|
          ≤ ∑ j : Fin d, ∑ l : Fin L, |w' (k, finProdFinEquiv (l, j))| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simpa [w, neuronBlock_apply] using Finset.abs_sum_le_sum_abs
              (fun l : Fin L ↦ w' (k, finProdFinEquiv (l, j))) Finset.univ
        _ = ∑ l : Fin L, ∑ j : Fin d, |w' (k, finProdFinEquiv (l, j))| := Finset.sum_comm
        _ = ∑ m : Fin (L * d), |neuronBlock k w' m| := by
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
            rfl
        _ ≤ 1 := hw'_k
    · ext ⟨i, k⟩
      simp only [dataLinearMap_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [neuronBlock_apply, w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hfin : (⟨(finProdFinEquiv (l, j)).1 % d,
          Nat.mod_lt (finProdFinEquiv (l, j)).1 hd⟩ : Fin d) = j := Fin.ext (hmod l j)
      simp only [replicateInput, WithLp.ofLp_toLp]
      rw [hfin]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨replicateWeights L hd w, replicateWeights_mem_productL1Ball hL hd hw, ?_⟩
    ext ⟨i, k⟩
    simp [dataLinearMap_apply, inner_neuronBlock_replicate hL hd x w k i]

/-- Sufficiently large replication `L ≥ 1` ensures `K (L d) ≥ B_req` (`line 758`). -/
theorem replicate_dimension_bound {K d : ℕ} (hK : 1 ≤ K) (hd : 1 ≤ d) (B_req : ℝ) :
    ∃ L : ℕ, 1 ≤ L ∧ B_req ≤ (K : ℝ) * ((L * d : ℕ) : ℝ) := by
  let L : ℕ := max 1 (Nat.ceil (max 0 B_req))
  refine ⟨L, le_max_left _ _, ?_⟩
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hL_ge : max 0 B_req ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hB_le : B_req ≤ (L : ℝ) := (le_max_right 0 B_req).trans hL_ge
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have h1 : (L : ℝ) ≤ (L : ℝ) * (d : ℝ) := le_mul_of_one_le_right hL_nn hd1
  have h2 : (L : ℝ) * (d : ℝ) ≤ (K : ℝ) * ((L : ℝ) * (d : ℝ)) :=
    le_mul_of_one_le_left (mul_nonneg hL_nn (Nat.cast_nonneg d)) hK1
  rw [Nat.cast_mul]
  linarith

/-! ### 5. Non-Vacuity Witness and Source Discrepancies Verification -/

private lemma abs_tanh_le_one (t : ℝ) : |Real.tanh t| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos t),
    div_le_one (Real.cosh_pos t)]
  have hsq : |Real.sinh t| ^ 2 ≤ Real.cosh t ^ 2 := by
    rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq t]
  nlinarith [abs_nonneg (Real.sinh t), Real.cosh_pos t]

private lemma hasDerivAt_tanh (t : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have h : HasDerivAt (fun s ↦ Real.sinh s / Real.cosh s)
      ((Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2) t :=
    (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  have heq : (fun s ↦ Real.sinh s / Real.cosh s) = Real.tanh :=
    funext fun s ↦ (Real.tanh_eq_sinh_div_cosh s).symm
  rw [heq] at h
  refine h.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos t).ne']

private lemma abs_deriv_tanh_le_one (t : ℝ) : |deriv Real.tanh t| ≤ 1 := by
  rw [(hasDerivAt_tanh t).deriv, abs_le]
  have hsq : Real.tanh t ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_tanh_le_one t, abs_nonneg (Real.tanh t)]
  constructor <;> nlinarith [sq_nonneg (Real.tanh t)]

private lemma abs_iteratedDeriv2_tanh_le_one (t : ℝ) : |iteratedDeriv 2 Real.tanh t| ≤ 1 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd_eq : deriv Real.tanh = fun s ↦ 1 - Real.tanh s ^ 2 :=
    funext fun s ↦ (hasDerivAt_tanh s).deriv
  rw [hd_eq]
  have hd2 : HasDerivAt (fun s ↦ 1 - Real.tanh s ^ 2)
      (-2 * Real.tanh t * (1 - Real.tanh t ^ 2)) t := by
    convert ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_tanh t).pow 2)).congr_deriv ?_
    ring
  rw [hd2.deriv]
  have hsq_nn : 0 ≤ 1 - Real.tanh t ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_tanh_le_one t, abs_nonneg (Real.tanh t)]
  rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg hsq_nn]
  set a : ℝ := |Real.tanh t|
  have ha0 : 0 ≤ a := abs_nonneg _
  have ha1 : a ≤ 1 := abs_tanh_le_one t
  have ha_prod : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
  have h1a_le : 1 + a ≤ 2 := by linarith
  have hfact : 2 * a * (1 - Real.tanh t ^ 2) = 2 * (a * (1 - a)) * (1 + a) := by
    rw [← sq_abs]; ring
  rw [hfact]
  nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]

/-- **Non-vacuity witness**: There exists a non-degenerate `tanh` single-hidden-layer neural
network (`N = 1, K = 2`, `x 0 0 = 1`, `ψ 0 = 0`, nonzero network evaluation, `β N ≥ 2`) with
explicit positive parameters (`a₀ = 1, a₁ = 1, a₂ = 1, V = 1, β = 100, δ = 1/20`) satisfying
every hypothesis of `logConcaveCoupling_main` strictly (`A₃ (β N)^2 < K d`) and hence yielding
the mixture representation, log-concave reverse conditionals, and strictly log-concave marginal
density on `B`. -/
theorem nonvacuity_witness :
    ∃ (d : ℕ) (x : Fin 1 → EuclideanSpace ℝ (Fin d)) (y : Fin 1 → ℝ) (c : Fin 2 → ℝ),
      2 ≤ d ∧
      (∀ h0 : 0 < d, x 0 ⟨0, h0⟩ = 1) ∧
      Real.tanh 0 = 0 ∧
      (∀ (i : Fin 1) (j : Fin d), |x i j| ≤ 1) ∧
      (∀ k : Fin 2, |c k| ≤ 1 / (2 : ℝ)) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |Real.tanh t| ≤ 1) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |deriv Real.tanh t| ≤ 1) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 2 Real.tanh t| ≤ 1) ∧
      (2 : ℝ) ≤ 100 * 1 ∧
      (2 : ℝ) * (Real.log (2 * 2 * (d : ℝ)) + Real.log (1 / (1 / 20 : ℝ))) ≤ 100 * 1 ∧
      constA3 1 1 (residualBound y 1 1) 1 100 1 * (100 * 1) ^ 2 < (2 : ℝ) * (d : ℝ) ∧
      (∃ w ∈ productL1Ball 2 d, neuralNetEval c Real.tanh w (x 0) ≠ 0) ∧
      let ρ := rhoChoice 1 100 (residualBound y 1 1) 1 2
      (∀ w, posteriorDensity x y c Real.tanh 100 w =
        ∫ ξ, constrainedReverseDensity x y c Real.tanh 100 ρ (1 / 20) ξ w *
          constrainedMarginalDensity x y c Real.tanh 100 ρ (1 / 20) ξ) ∧
      (∀ ξ ∈ constraintSetB (K := 2) x ρ (1 / 20),
        IsLogConcaveDensity
          (constrainedReverseDensity x y c Real.tanh 100 ρ (1 / 20) ξ)) ∧
      IsLogConcaveDensity (constrainedMarginalDensity x y c Real.tanh 100 ρ (1 / 20)) ∧
      StrictConcaveOn ℝ (constraintSetB (K := 2) x ρ (1 / 20))
        (Real.log ∘ constrainedMarginalDensity x y c Real.tanh 100 ρ (1 / 20)) := by
  let y : Fin 1 → ℝ := fun _ ↦ 0
  let c : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hCN : residualBound y 1 1 = 1 := by
    rw [residualBound_def]; simp [y]
  let d : ℕ := Nat.ceil (constA3 1 1 1 1 100 1 * 100 ^ 2) + 2
  have hd_ge2 : 2 ≤ d := by dsimp only [d]; omega
  let x : Fin 1 → EuclideanSpace ℝ (Fin d) :=
    fun _ ↦ WithLp.toLp 2 fun j : Fin d ↦ if j.1 = 0 then (1 : ℝ) else 0
  have hx : ∀ (i : Fin 1) (j : Fin d), |x i j| ≤ 1 := by
    intro i j; simp only [x]; split_ifs <;> norm_num
  have hc : ∀ k : Fin 2, |c k| ≤ 1 / (2 : ℝ) := fun k ↦ by simp only [c]; norm_num
  have hψ₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Real.tanh t| ≤ 1 := fun t _ ↦ abs_tanh_le_one t
  have hψ₁ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |deriv Real.tanh t| ≤ 1 :=
    fun t _ ↦ abs_deriv_tanh_le_one t
  have hψ₂ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |iteratedDeriv 2 Real.tanh t| ≤ 1 :=
    fun t _ ↦ abs_iteratedDeriv2_tanh_le_one t
  have hK_ineq : (2 : ℝ) * (Real.log (2 * 2 * (d : ℝ)) + Real.log (1 / (1 / 20 : ℝ))) ≤
      100 * 1 := by
    have hA3_le : constA3 1 1 1 1 100 1 ≤ 1200 := by
      rw [constA3_def, constA1_def, constA2_def]
      have hexp_le : √(Real.exp 1) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith [Real.exp_one_lt_d9])
      have hsqrt2 : √(2 * 1) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hsqrt14 : √(1.4 * 1 * 1) ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hmid : 2 * (2 * √(2 * 1)) * √(1.4 * 1 * 1) ≤ 16 := by
        have h1 : 2 * (2 * √(2 * 1)) ≤ 8 := by linarith
        exact (mul_le_mul h1 hsqrt14 (Real.sqrt_nonneg _) (by norm_num)).trans (by norm_num)
      push_cast
      nlinarith [Real.sqrt_nonneg (Real.exp 1)]
    have hd_lt : (d : ℝ) < 12000003 := by
      have hceil_lt : (Nat.ceil (constA3 1 1 1 1 100 1 * 100 ^ 2) : ℝ) <
          constA3 1 1 1 1 100 1 * 100 ^ 2 + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (constA3_nonneg zero_le_one zero_le_one zero_le_one
          zero_le_one (by norm_num) 1) (by positivity))
      dsimp only [d]; push_cast; nlinarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.log_mul (by positivity) (by positivity)]
    have harg_le : 2 * 2 * (d : ℝ) * (1 / (1 / 20 : ℝ)) ≤ Real.exp 50 := by
      have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hp : (2 : ℝ) ^ 30 ≤ Real.exp 50 := by
        calc (2 : ℝ) ^ 30 ≤ (Real.exp 1) ^ 30 := pow_le_pow_left₀ (by norm_num) h2_le 30
          _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp 50 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hlog_le : Real.log (2 * 2 * (d : ℝ) * (1 / (1 / 20 : ℝ))) ≤ 50 :=
      (Real.log_le_log (by positivity) harg_le).trans_eq (Real.log_exp 50)
    linarith
  have hKd_strict : constA3 1 1 (residualBound y 1 1) 1 100 1 * (100 * 1) ^ 2 <
      (2 : ℝ) * (d : ℝ) := by
    rw [hCN]
    have hceil : constA3 1 1 1 1 100 1 * 100 ^ 2 ≤
        (Nat.ceil (constA3 1 1 1 1 100 1 * 100 ^ 2) : ℝ) := Nat.le_ceil _
    have hnonneg : 0 ≤ constA3 1 1 1 1 100 1 * 100 ^ 2 :=
      mul_nonneg (constA3_nonneg zero_le_one zero_le_one zero_le_one zero_le_one
        (by norm_num) 1) (by positivity)
    dsimp only [d]; push_cast; nlinarith
  have hmain := logConcaveCoupling_main (N := 1) (K := 2) (d := d)
    le_rfl le_rfl hd_ge2 Real.contDiff_tanh (by norm_num : (0 : ℝ) < 100) zero_lt_one
    zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num) hx hc hψ₀ hψ₁ hψ₂
    (by simpa using hK_ineq) (by simpa using hKd_strict.le)
  refine ⟨d, x, y, c, hd_ge2, fun _ ↦ by simp [x], Real.tanh_zero, hx, hc, hψ₀, hψ₁, hψ₂,
    by norm_num, hK_ineq, hKd_strict, ?_, hmain.1, hmain.2.1, hmain.2.2.1,
    hmain.2.2.2 (by simpa using hKd_strict)⟩
  refine ⟨WithLp.toLp 2 fun p : Fin 2 × Fin d ↦ if p.2.1 = 0 then (1 : ℝ) else 0, ?_, ?_⟩
  · intro k
    rw [mem_unitLpBall_one_iff]
    have hsum : (∑ j : Fin d, |(neuronBlock k (WithLp.toLp 2
        fun p : Fin 2 × Fin d ↦ if p.2.1 = 0 then (1 : ℝ) else 0)) j|) = 1 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro b _ hb; have hb0 : b ≠ 0 := fun h ↦ hb (by simp [h]); simp [hb0]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hsum.le
  · have hinner (k : Fin 2) : ⟪neuronBlock k (WithLp.toLp 2
        fun p : Fin 2 × Fin d ↦ if p.2.1 = 0 then (1 : ℝ) else 0), x 0⟫ = 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, neuronBlock_apply, x]
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro b _ hb; have hb0 : b ≠ 0 := fun h ↦ hb (by simp [h]); simp [hb0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [neuralNetEval_def]
    simp only [hinner, c, Fin.sum_univ_two]
    have hne : Real.tanh 1 ≠ 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_ne_zero (Real.sinh_ne_zero.mpr one_ne_zero) (Real.cosh_pos 1).ne'
    intro h0; apply hne; linarith

/-- **Source erratum 1 witness (`eq. 303` vs `eq. 702` / `line 713`)**: Under every standing
assumption of Theorem 1 (`N = 1, K = 2, d = 1000000, a₀ = a₁ = a₂ = 1, V = 1, β = 100, δ = 1/20,
y = 0, c k = 1/2, ψ = Real.tanh, x i 0 = 1`), the threshold `constA3Paper` printed in `eq. (303)`
is satisfied (`constA3Paper * (β N)^2 ≤ K d`) whereas Theorem 4's derived threshold `constA3`
(`eq. 702`, which `line 713` claims Theorem 1 collects) fails (`K d < constA3 * (β N)^2`). -/
theorem errata_constA3Paper_witness :
    let d : ℕ := 1000000
    let y : Fin 1 → ℝ := fun _ ↦ 0
    let x : Fin 1 → EuclideanSpace ℝ (Fin d) :=
      fun _ ↦ WithLp.toLp 2 fun j : Fin d ↦ if j.1 = 0 then (1 : ℝ) else 0
    let c : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let C_N : ℝ := residualBound y 1 1
    x 0 ⟨0, by norm_num⟩ = 1 ∧
    Real.tanh 0 = 0 ∧
    (∀ (i : Fin 1) (j : Fin d), |x i j| ≤ 1) ∧
    (∀ k : Fin 2, |c k| ≤ 1 / (2 : ℝ)) ∧
    (2 : ℝ) ≤ 100 * 1 ∧
    (2 : ℝ) * (Real.log (2 * 2 * (d : ℝ)) + Real.log (1 / (1 / 20 : ℝ))) ≤ 100 * 1 ∧
    constA3Paper 1 1 C_N 1 * (100 * 1) ^ 2 ≤ (2 : ℝ) * (d : ℝ) ∧
    (2 : ℝ) * (d : ℝ) < constA3 1 1 C_N 1 100 1 * (100 * 1) ^ 2 := by
  dsimp only
  have hCN : residualBound (fun _ : Fin 1 ↦ (0 : ℝ)) 1 1 = 1 := by
    rw [residualBound_eq_sup' (by decide)]; simp
  rw [hCN]
  have hsqrt_e_lt : √(Real.exp 1) < 1.649 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.649)]
    exact Real.sqrt_lt_sqrt (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9])
  have hsqrt_e_gt : 1.648 < √(Real.exp 1) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.648)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.exp_one_gt_d9])
  refine ⟨by simp, Real.tanh_zero, ?_, fun _ ↦ by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro i j; simp; split_ifs <;> norm_num
  · rw [← Real.log_mul (by positivity) (by positivity)]
    have harg_le : 2 * 2 * (1000000 : ℝ) * (1 / (1 / 20 : ℝ)) ≤ Real.exp 50 := by
      have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hp : (2 : ℝ) ^ 30 ≤ Real.exp 50 := by
        calc (2 : ℝ) ^ 30 ≤ (Real.exp 1) ^ 30 := pow_le_pow_left₀ (by norm_num) h2_le 30
          _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp 50 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hlog_le : Real.log (2 * 2 * (1000000 : ℝ) * (1 / (1 / 20 : ℝ))) ≤ 50 :=
      (Real.log_le_log (by positivity) harg_le).trans_eq (Real.log_exp 50)
    linarith
  · rw [constA3Paper_def, constA1_def]
    simp only [mul_one, Real.one_rpow, Real.sqrt_one]
    push_cast
    nlinarith [Real.sqrt_nonneg (Real.exp 1)]
  · rw [constA3_def, constA1_def, constA2_def]
    have hsqrt14_gt : 1.183 < √(1.4 * 1 * 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.183)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt2_gt : 1.414 < √(2 * 1) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.414)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hprod : 4 * (1.414 : ℝ) * 1.183 ≤ 2 * (2 * √(2 * 1)) * √(1.4 * 1 * 1) := by
      have h1 : 4 * (1.414 : ℝ) ≤ 2 * (2 * √(2 * 1)) := by linarith
      exact mul_le_mul h1 hsqrt14_gt.le (by norm_num) (by positivity)
    push_cast
    nlinarith [Real.sqrt_nonneg (Real.exp 1)]

end Papers.arxiv_2411_17667

end
