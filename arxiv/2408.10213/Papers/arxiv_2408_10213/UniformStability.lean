module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seung-Yeal Ha, Franca Hoffmann, Dohyeon Kim, and Wook Yoon, "Mono-cluster flocking and
uniform-in-time stability of the discrete Motsch-Tadmor model", arXiv:2408.10213,
https://arxiv.org/abs/2408.10213. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_10213/README.md. -/

public import Papers.arxiv_2408_10213.VelocityDiscrepancyProp

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform-in-Time Stability of the Discrete Motsch–Tadmor Model

This module formalizes rigid-motion invariance of pairwise shape discrepancies and Sections 4 and
4.2 of `arXiv:2408.10213`: explicit stability constants, one-step and global velocity shape
discrepancy contraction, position shape discrepancy bounds, vanishing-step convergence `C(n, h) →
C₀`, the uniform-in-time orbital stability theorem, a two-particle counterexample on quantifier
ordering, and a non-degenerate three-particle planar witness.

## Source correspondence

- `main.tex` (`arXiv:2408.10213`):
  - Section 1 (line 164) & `\label{rmk:orbital-stability}`:
    `frobPairNorm_linearIsometry_eq`, `frobPairNorm_translate_eq`,
    `frobPairDiffNorm_linearIsometry_eq`, `frobPairDiffNorm_translate_left_right_eq`,
    `frobPairNorm_eq_zero_iff`, `frobPairDiffNorm_eq_zero_iff`,
    `frobPairDiffNorm_eq_zero_iff_exists_translate`.
  - Section 4.2: `stabilityBarC0`, `stabilityBarC1`, `stabilityBarC2`,
    `stabilityB1`, `stabilityB2`, `stabilityStepBound`, `discreteMT_vel_discrepancy_step_of_lt`,
    `discreteMT_vel_discrepancy_step`, `discreteMT_vel_discrepancy_decay_of_lt`,
    `discreteMT_vel_discrepancy_decay`.
  - Section 4: `discreteMT_pos_discrepancy_step`, `discreteMT_pos_discrepancy_bound`,
    `stabilityErrorC`, `stabilityLimitC0`, `tendsto_one_sub_exp_stabilityB2_div`,
    `tendsto_stabilityErrorC`, `discreteMT_uniform_stability_explicit`,
    `discreteMT_uniform_stability`, `discreteMT_uniform_stability_pos`,
    `exists_nondegenerate_stability_pair`.

## Formalization Notes

- Quantifier order of `h` and `ε` in `\label{cor: v_fluctuation_bound}` (`main.tex` lines
  1415–1417): the statement places "For `h > 0` sufficiently small" outside "for any `0 < ε < 1`",
  whereas lines 1428–1434 and Step B (`\label{D-New-0}`, line 1016: "for any `0 < ε < 1` and `h`
  small enough") require `(1 - ε) exp(b₂(h)) < 1`, so `h₀` must depend on `ε`.
  `not_vel_fluctuation_bound_uniform_eps` exhibits a two-particle solution on which, for every
  `h > 0` and `C ∈ (0, 1]`, choosing `ε = (1 - exp(-b₂(h))) / 2 ∈ (0, 1)` gives
  `RHS < 0 = LHS` at `n = 1`; `discreteMT_vel_discrepancy_decay` formalizes the sharp order
  `∀ ε ∈ (0, 1), ∃ h₀ > 0`.
-/

public section

open Filter Finset
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2408_10213

variable {N d : ℕ}

section RigidMotionInvariance

private noncomputable def pairDiffMap (X : ParticleEnsemble N d) :
    PiLp 2 (fun _ : Fin N × Fin N ↦ EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 (fun p ↦ X p.1 - X p.2)

private lemma norm_pairDiffMap (X : ParticleEnsemble N d) :
    ‖pairDiffMap X‖ = frobPairNorm X := by
  have hsq : ‖pairDiffMap X‖ ^ 2 = frobPairNorm X ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, frobPairNorm_sq, Fintype.sum_prod_type]; rfl
  exact le_antisymm (le_of_sq_le_sq hsq.le (frobPairNorm_nonneg X))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

/-- Rigid-motion invariance of `frobPairNorm`: applying a common linear isometry `U` and
translation `c` to every particle preserves the Frobenius pairwise discrepancy norm. -/
theorem frobPairNorm_linearIsometry_eq (X : ParticleEnsemble N d)
    (U : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    frobPairNorm (WithLp.toLp 2 (fun i : Fin N ↦ U (X i) + c)) = frobPairNorm X := by
  simp only [frobPairNorm_def]; congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [WithLp.ofLp_toLp, add_sub_add_right_eq_sub, ← map_sub, U.norm_map]

/-- Translation invariance of `frobPairNorm`: shifting all particles by a common vector `c`
leaves the Frobenius pairwise discrepancy norm unchanged. -/
theorem frobPairNorm_translate_eq (X : ParticleEnsemble N d) (c : EuclideanSpace ℝ (Fin d)) :
    frobPairNorm (WithLp.toLp 2 (fun i : Fin N ↦ X i + c)) = frobPairNorm X :=
  frobPairNorm_linearIsometry_eq X LinearIsometry.id c

/-- Joint rigid-motion and independent-translation invariance of `frobPairDiffNorm`: applying a
common linear isometry `U` and independent translations `c₁` and `c₂` preserves `frobPairDiffNorm`.
-/
theorem frobPairDiffNorm_linearIsometry_eq (X X' : ParticleEnsemble N d)
    (U : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (c₁ c₂ : EuclideanSpace ℝ (Fin d)) :
    frobPairDiffNorm (WithLp.toLp 2 (fun i : Fin N ↦ U (X i) + c₁))
      (WithLp.toLp 2 (fun i : Fin N ↦ U (X' i) + c₂)) = frobPairDiffNorm X X' := by
  simp only [frobPairDiffNorm_def]; congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,
    ← map_sub, ← map_sub, ← map_sub, U.norm_map]

/-- Independent translation invariance of `frobPairDiffNorm`: translating `X` by `c₁` and `X'` by
`c₂` independently preserves their shape discrepancy norm. -/
theorem frobPairDiffNorm_translate_left_right_eq (X X' : ParticleEnsemble N d)
    (c₁ c₂ : EuclideanSpace ℝ (Fin d)) :
    frobPairDiffNorm (WithLp.toLp 2 (fun i : Fin N ↦ X i + c₁))
      (WithLp.toLp 2 (fun i : Fin N ↦ X' i + c₂)) = frobPairDiffNorm X X' :=
  frobPairDiffNorm_linearIsometry_eq X X' LinearIsometry.id c₁ c₂

/-- Vanishing characterization of `frobPairNorm`: the Frobenius pairwise discrepancy norm is zero
if and only if all particles occupy the same state. -/
theorem frobPairNorm_eq_zero_iff (X : ParticleEnsemble N d) :
    frobPairNorm X = 0 ↔ ∀ i j : Fin N, X i = X j := by
  rw [frobPairNorm_def, Real.sqrt_eq_zero (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _),
    sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [mem_univ, forall_true_left,
    sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- Vanishing characterization of `frobPairDiffNorm`: the shape discrepancy norm between `X` and
`X'` vanishes if and only if all pairwise relative displacements coincide. -/
theorem frobPairDiffNorm_eq_zero_iff (X X' : ParticleEnsemble N d) :
    frobPairDiffNorm X X' = 0 ↔ ∀ i j : Fin N, X i - X j = X' i - X' j := by
  rw [frobPairDiffNorm_eq_frobPairNorm_sub, frobPairNorm_eq_zero_iff]
  exact ⟨fun h i j ↦ sub_eq_sub_iff_sub_eq_sub.mp (by simpa only [PiLp.sub_apply] using h i j),
    fun h i j ↦ by simpa only [PiLp.sub_apply] using sub_eq_sub_iff_sub_eq_sub.mpr (h i j)⟩

/-- Orbital kernel characterization of `frobPairDiffNorm` for nonempty ensembles: two ensembles
have zero shape discrepancy if and only if they differ by a uniform spatial translation. -/
theorem frobPairDiffNorm_eq_zero_iff_exists_translate [NeZero N] (X X' : ParticleEnsemble N d) :
    frobPairDiffNorm X X' = 0 ↔
      ∃ c : EuclideanSpace ℝ (Fin d), ∀ i : Fin N, X i = X' i + c := by
  rw [frobPairDiffNorm_eq_zero_iff]
  refine ⟨fun h ↦ ⟨X 0 - X' 0, fun i ↦ ?_⟩, fun ⟨c, hc⟩ i j ↦ ?_⟩
  · calc X i = (X i - X 0) + X 0 := (sub_add_cancel _ _).symm
      _ = (X' i - X' 0) + X 0 := by rw [h i 0]
      _ = X' i + (X 0 - X' 0) := by abel
  · rw [hc i, hc j, add_sub_add_right_eq_sub]

end RigidMotionInvariance

section VelocityDiscrepancyDecay

/-- Leading velocity energy constant `c̄₀ = 4 (‖Δ^v(0)‖_F² + ‖Δ^{v̄}(0)‖_F²)`. -/
noncomputable def stabilityBarC0 (V₀ Vbar₀ : ParticleEnsemble N d) : ℝ :=
  4 * (frobPairNorm V₀ ^ 2 + frobPairNorm Vbar₀ ^ 2)
lemma stabilityBarC0_def (V₀ Vbar₀ : ParticleEnsemble N d) :
    stabilityBarC0 V₀ Vbar₀ = 4 * (frobPairNorm V₀ ^ 2 + frobPairNorm Vbar₀ ^ 2) := by rfl
@[simp, grind =] lemma stabilityBarC0_apply (V₀ Vbar₀ : ParticleEnsemble N d) :
    stabilityBarC0 V₀ Vbar₀ = 4 * (frobPairNorm V₀ ^ 2 + frobPairNorm Vbar₀ ^ 2) := by rfl

/-- First-order step-size coefficient `c̄₁` in the velocity shape discrepancy source amplitude. -/
noncomputable def stabilityBarC1 (c₁ c₂ Lₐ κ : ℝ) (N : ℕ)
    (V₀ Vbar₀ : ParticleEnsemble N d) : ℝ :=
  16 * κ * (1 + (Lₐ * flockingThreshold c₁ c₂ Lₐ N / c₁) * (1 + c₂ / c₁)) *
      (frobPairNorm V₀ ^ 2 + frobPairNorm Vbar₀ ^ 2) +
    (4 * κ * Lₐ * flockingThreshold c₁ c₂ Lₐ N / c₁) * (1 + c₂ / c₁) * frobPairNorm V₀ ^ 2
lemma stabilityBarC1_def (c₁ c₂ Lₐ κ : ℝ) (N : ℕ) (V₀ Vbar₀ : ParticleEnsemble N d) :
    stabilityBarC1 c₁ c₂ Lₐ κ N V₀ Vbar₀ =
      16 * κ * (1 + (Lₐ * flockingThreshold c₁ c₂ Lₐ N / c₁) * (1 + c₂ / c₁)) *
          (frobPairNorm V₀ ^ 2 + frobPairNorm Vbar₀ ^ 2) +
        (4 * κ * Lₐ * flockingThreshold c₁ c₂ Lₐ N / c₁) * (1 + c₂ / c₁) *
          frobPairNorm V₀ ^ 2 := by rfl
@[simp, grind =] lemma stabilityBarC1_apply (c₁ c₂ Lₐ κ : ℝ) (N : ℕ)
    (V₀ Vbar₀ : ParticleEnsemble N d) : stabilityBarC1 c₁ c₂ Lₐ κ N V₀ Vbar₀ =
      16 * κ * (1 + (Lₐ * flockingThreshold c₁ c₂ Lₐ N / c₁) * (1 + c₂ / c₁)) *
          (frobPairNorm V₀ ^ 2 + frobPairNorm Vbar₀ ^ 2) +
        (4 * κ * Lₐ * flockingThreshold c₁ c₂ Lₐ N / c₁) * (1 + c₂ / c₁) *
          frobPairNorm V₀ ^ 2 := by rfl

/-- Second-order step-size coefficient `c̄₂` in the velocity shape discrepancy source amplitude. -/
noncomputable def stabilityBarC2 (c₁ c₂ Lₐ κ : ℝ) (N : ℕ) (V₀ : ParticleEnsemble N d) : ℝ :=
  (32 * κ ^ 2 * Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / c₁ ^ 2) *
    (1 + c₂ / c₁) ^ 2 * frobPairNorm V₀ ^ 2
lemma stabilityBarC2_def (c₁ c₂ Lₐ κ : ℝ) (N : ℕ) (V₀ : ParticleEnsemble N d) :
    stabilityBarC2 c₁ c₂ Lₐ κ N V₀ =
      (32 * κ ^ 2 * Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / c₁ ^ 2) *
        (1 + c₂ / c₁) ^ 2 * frobPairNorm V₀ ^ 2 := by rfl
@[simp, grind =] lemma stabilityBarC2_apply (c₁ c₂ Lₐ κ : ℝ) (N : ℕ)
    (V₀ : ParticleEnsemble N d) : stabilityBarC2 c₁ c₂ Lₐ κ N V₀ =
      (32 * κ ^ 2 * Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / c₁ ^ 2) *
        (1 + c₂ / c₁) ^ 2 * frobPairNorm V₀ ^ 2 := by rfl

/-- Source amplitude `b₁(ε, h) = √(c̄₀ ε + c̄₁ h + c̄₂ h²)` in the velocity discrepancy decay
inequality. -/
noncomputable def stabilityB1 (c₁ c₂ Lₐ κ : ℝ) (N : ℕ)
    (V₀ Vbar₀ : ParticleEnsemble N d) (ε h : ℝ) : ℝ :=
  √(stabilityBarC0 V₀ Vbar₀ * ε + stabilityBarC1 c₁ c₂ Lₐ κ N V₀ Vbar₀ * h +
    stabilityBarC2 c₁ c₂ Lₐ κ N V₀ * h ^ 2)
lemma stabilityB1_def (c₁ c₂ Lₐ κ : ℝ) (N : ℕ) (V₀ Vbar₀ : ParticleEnsemble N d) (ε h : ℝ) :
    stabilityB1 c₁ c₂ Lₐ κ N V₀ Vbar₀ ε h =
      √(stabilityBarC0 V₀ Vbar₀ * ε + stabilityBarC1 c₁ c₂ Lₐ κ N V₀ Vbar₀ * h +
        stabilityBarC2 c₁ c₂ Lₐ κ N V₀ * h ^ 2) := by rfl
@[simp, grind =] lemma stabilityB1_apply (c₁ c₂ Lₐ κ : ℝ) (N : ℕ)
    (V₀ Vbar₀ : ParticleEnsemble N d) (ε h : ℝ) : stabilityB1 c₁ c₂ Lₐ κ N V₀ Vbar₀ ε h =
      √(stabilityBarC0 V₀ Vbar₀ * ε + stabilityBarC1 c₁ c₂ Lₐ κ N V₀ Vbar₀ * h +
        stabilityBarC2 c₁ c₂ Lₐ κ N V₀ * h ^ 2) := by rfl

/-- Exponential decay rate per step `b₂(h) = C κ ψ(M) h` in the velocity discrepancy source. -/
noncomputable def stabilityB2 (c₁ c₂ Lₐ κ C : ℝ) (N : ℕ) (h : ℝ) : ℝ :=
  C * κ * psiDecay c₁ c₂ Lₐ N (flockingThreshold c₁ c₂ Lₐ N) * h
lemma stabilityB2_def (c₁ c₂ Lₐ κ C : ℝ) (N : ℕ) (h : ℝ) : stabilityB2 c₁ c₂ Lₐ κ C N h =
    C * κ * psiDecay c₁ c₂ Lₐ N (flockingThreshold c₁ c₂ Lₐ N) * h := by rfl
@[simp, grind =] lemma stabilityB2_apply (c₁ c₂ Lₐ κ C : ℝ) (N : ℕ) (h : ℝ) :
    stabilityB2 c₁ c₂ Lₐ κ C N h =
      C * κ * psiDecay c₁ c₂ Lₐ N (flockingThreshold c₁ c₂ Lₐ N) * h := by rfl

/-- Explicit step-size threshold ensuring mono-cluster flocking and negativity of the quadratic
dissipation remainder in the velocity discrepancy propagation bound. -/
noncomputable def stabilityStepBound (c₁ c₂ Lₐ κ : ℝ) (N : ℕ) : ℝ :=
  min (min 1 (1 / κ))
    (c₁ / (κ * (N : ℝ) * c₂ *
      (2 + (Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / ((N : ℝ) * c₁ ^ 2)) *
        (1 + c₂ / c₁) ^ 2)))
lemma stabilityStepBound_def (c₁ c₂ Lₐ κ : ℝ) (N : ℕ) : stabilityStepBound c₁ c₂ Lₐ κ N =
    min (min 1 (1 / κ))
      (c₁ / (κ * (N : ℝ) * c₂ *
        (2 + (Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / ((N : ℝ) * c₁ ^ 2)) *
          (1 + c₂ / c₁) ^ 2))) := by rfl
@[simp, grind =] lemma stabilityStepBound_apply (c₁ c₂ Lₐ κ : ℝ) (N : ℕ) :
    stabilityStepBound c₁ c₂ Lₐ κ N =
      min (min 1 (1 / κ))
        (c₁ / (κ * (N : ℝ) * c₂ *
          (2 + (Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / ((N : ℝ) * c₁ ^ 2)) *
            (1 + c₂ / c₁) ^ 2))) := by rfl

private lemma three_quarters_le_psiDecay_flockingThreshold (c₁ c₂ Lₐ : ℝ) (N : ℕ) :
    3 / 4 ≤ psiDecay c₁ c₂ Lₐ N (flockingThreshold c₁ c₂ Lₐ N) := by
  rw [psiDecay_apply, flockingThreshold_def]
  set P := phiLip c₁ c₂ Lₐ N * (N : ℝ)
  rw [show 4 * (N : ℝ) * phiLip c₁ c₂ Lₐ N = 4 * P by dsimp [P]; ring]
  by_cases hP : P = 0
  · rw [hP]; norm_num
  · rw [show P * (1 / (4 * P)) = 1 / 4 by field_simp [hP]]; norm_num

/-- Strict positivity of `stabilityStepBound` for nonempty ensembles and positive coupling `κ`. -/
theorem stabilityStepBound_pos [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) : 0 < stabilityStepBound c₁ c₂ Lₐ κ N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hc₁ := ha.c₁_pos; have hc₂ := ha.c₂_pos; have hLₐ := ha.Lₐ_pos
  rw [stabilityStepBound_apply]
  exact lt_min (lt_min zero_lt_one (div_pos zero_lt_one hκ)) (by positivity)

/-- Non-negativity of `stabilityB1`. -/
theorem stabilityB1_nonneg (c₁ c₂ Lₐ κ : ℝ) (N : ℕ) (V₀ Vbar₀ : ParticleEnsemble N d)
    (ε h : ℝ) : 0 ≤ stabilityB1 c₁ c₂ Lₐ κ N V₀ Vbar₀ ε h := by
  rw [stabilityB1_apply]; exact Real.sqrt_nonneg _

/-- Strict positivity of `stabilityB1` when `0 < ε`, `0 ≤ h`, `0 ≤ κ`, and at least one initial
velocity ensemble is non-constant. -/
theorem stabilityB1_pos {a : ℝ → ℝ} {c₁ c₂ Lₐ κ ε h : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ)
    (hκ : 0 ≤ κ) (hε : 0 < ε) (hh : 0 ≤ h) {V₀ Vbar₀ : ParticleEnsemble N d}
    (hV : frobPairNorm V₀ ≠ 0 ∨ frobPairNorm Vbar₀ ≠ 0) :
    0 < stabilityB1 c₁ c₂ Lₐ κ N V₀ Vbar₀ ε h := by
  have hc₁ := ha.c₁_pos; have hc₂ := ha.c₂_pos; have hLₐ := ha.Lₐ_pos
  have hM_nn : 0 ≤ flockingThreshold c₁ c₂ Lₐ N := by
    rw [flockingThreshold_def, phiLip_def]; positivity
  have hsum_pos : 0 < frobPairNorm V₀ ^ 2 + frobPairNorm Vbar₀ ^ 2 :=
    hV.elim (fun h0 ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _))
      (fun h1 ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1))
  rw [stabilityB1_apply, stabilityBarC0_apply, stabilityBarC1_apply, stabilityBarC2_apply]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (by positivity) (by positivity)) (by positivity))

/-- Strict positivity of `stabilityB2` for `0 < C`, `0 < κ`, and `0 < h`. -/
theorem stabilityB2_pos {c₁ c₂ Lₐ κ C h : ℝ} (N : ℕ) (hC : 0 < C) (hκ : 0 < κ) (hh : 0 < h) :
    0 < stabilityB2 c₁ c₂ Lₐ κ C N h := by
  have hψ : 0 < psiDecay c₁ c₂ Lₐ N (flockingThreshold c₁ c₂ Lₐ N) :=
    (by norm_num : (0 : ℝ) < 3 / 4).trans_le
      (three_quarters_le_psiDecay_flockingThreshold c₁ c₂ Lₐ N)
  rw [stabilityB2_apply]; positivity

private lemma vel_discrepancy_step_algebra {c₁ c₂ Lₐ κ h ε M lam alp C₁ C₂ C₃
    D_next D_n V_n Vbar_n V₀_n Vbar₀_n E S : ℝ} {N : ℕ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hLₐ : 0 < Lₐ) (hκ : 0 < κ) (hh₀ : 0 < h)
    (hN : (0 : ℝ) < N) (hN1 : (1 : ℝ) ≤ N) (hc₁₂ : c₁ ≤ c₂) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hM_nn : 0 ≤ M) (hlam_lo : 2 * c₁ / ((N : ℝ) * c₂) ≤ lam) (hlam_hi : lam ≤ 2)
    (hlam_nn : 0 ≤ lam) (halp_hi : alp ≤ 1)
    (hh_quad : h < c₁ / (κ * (N : ℝ) * c₂ *
      (2 + (Lₐ ^ 2 * M ^ 2 / ((N : ℝ) * c₁ ^ 2)) * (1 + c₂ / c₁) ^ 2)))
    (hC1_eq : C₁ = (1 - h * κ * lam) ^ 2 + 4 * h ^ 2 * κ ^ 2 *
        (alp + (Lₐ ^ 2 * M ^ 2 / ((N : ℝ) * c₁ ^ 2)) * (1 + c₂ / c₁) ^ 2) +
      2 * √2 * h * κ * (1 - h * κ * lam) * √(alp + (Lₐ ^ 2 * M ^ 2 / c₁ ^ 2) * (1 + c₂ / c₁) ^ 2))
    (hC2_eq : C₂ = (8 * h * κ * Lₐ * M / c₁) * (1 - h * κ * lam) * (1 + c₂ / c₁))
    (hC3_eq : C₃ = (32 * h ^ 2 * κ ^ 2 * Lₐ ^ 2 * M ^ 2 / c₁ ^ 2) * (1 + c₂ / c₁) ^ 2)
    (hsq_step : D_next ^ 2 ≤ C₁ * D_n ^ 2 + C₂ * D_n * V_n + C₃ * V_n ^ 2)
    (hDn_sq_le : D_n ^ 2 ≤ 2 * (V_n ^ 2 + Vbar_n ^ 2))
    (hVn_sq : V_n ^ 2 ≤ V₀_n ^ 2 * E ^ 2) (hVbarn_sq : Vbar_n ^ 2 ≤ Vbar₀_n ^ 2 * E ^ 2)
    (hDn_nn : 0 ≤ D_n) (hE_nn : 0 ≤ E)
    (hS_eq : S = 4 * (V₀_n ^ 2 + Vbar₀_n ^ 2) * ε +
      (16 * κ * (1 + (Lₐ * M / c₁) * (1 + c₂ / c₁)) * (V₀_n ^ 2 + Vbar₀_n ^ 2) +
        (4 * κ * Lₐ * M / c₁) * (1 + c₂ / c₁) * V₀_n ^ 2) * h +
      ((32 * κ ^ 2 * Lₐ ^ 2 * M ^ 2 / c₁ ^ 2) * (1 + c₂ / c₁) ^ 2 * V₀_n ^ 2) * h ^ 2) :
    D_next ≤ (1 - ε) * D_n + √S * E := by
  have hhκ_pos : 0 < h * κ := mul_pos hh₀ hκ
  set γ := (Lₐ * M / c₁) * (1 + c₂ / c₁)
  have hγ_nn : 0 ≤ γ := by dsimp [γ]; positivity
  have hhκ_quad : h * κ * (2 + γ ^ 2 / (N : ℝ)) < c₁ / ((N : ℝ) * c₂) := by
    have hden_pos : 0 < κ * (N : ℝ) * c₂ * (2 + γ ^ 2 / (N : ℝ)) := by positivity
    have hh_quad' : h < c₁ / (κ * (N : ℝ) * c₂ * (2 + γ ^ 2 / (N : ℝ))) := by
      convert hh_quad using 4; dsimp [γ]; ring
    rw [lt_div_iff₀ (mul_pos hN hc₂)]
    linarith [(lt_div_iff₀ hden_pos).mp hh_quad',
      show h * κ * (2 + γ ^ 2 / (N : ℝ)) * ((N : ℝ) * c₂) =
        h * (κ * (N : ℝ) * c₂ * (2 + γ ^ 2 / (N : ℝ))) by ring]
  have hhκ_lt_half : h * κ < 1 / 2 := by
    have hc₁_div : c₁ / ((N : ℝ) * c₂) ≤ 1 :=
      div_le_one_of_le₀ (hc₁₂.trans (le_mul_of_one_le_left hc₂.le hN1)) (mul_pos hN hc₂).le
    have := mul_nonneg hhκ_pos.le (div_nonneg (sq_nonneg γ) hN.le)
    linarith [show h * κ * (2 + γ ^ 2 / (N : ℝ)) =
      2 * (h * κ) + h * κ * (γ ^ 2 / (N : ℝ)) by ring]
  have h1lam_nn : 0 ≤ 1 - h * κ * lam := by linarith [mul_le_mul_of_nonneg_left hlam_hi hhκ_pos.le]
  have h1lam_le : 1 - h * κ * lam ≤ 1 := by linarith [mul_nonneg hhκ_pos.le hlam_nn]
  have hC1_bound : C₁ - (1 - ε) ^ 2 ≤ ε * (2 - ε) + 2 * √2 * h * κ * (1 + γ) := by
    have hquad_neg : (1 - h * κ * lam) ^ 2 - 1 +
        4 * h ^ 2 * κ ^ 2 * (alp + γ ^ 2 / (N : ℝ)) ≤ 0 := by
      have hlam_sq : lam ^ 2 ≤ 4 := (pow_le_pow_left₀ hlam_nn hlam_hi 2).trans_eq (by norm_num)
      have h1 := mul_le_mul_of_nonneg_left hlam_lo (mul_nonneg zero_le_two hhκ_pos.le)
      have h2 : (h * κ) ^ 2 * lam ^ 2 ≤ 4 * h ^ 2 * κ ^ 2 :=
        (mul_le_mul_of_nonneg_left hlam_sq (sq_nonneg (h * κ))).trans_eq (by ring)
      have h3 : 4 * h ^ 2 * κ ^ 2 * (alp + γ ^ 2 / (N : ℝ)) ≤
          4 * h ^ 2 * κ ^ 2 * (1 + γ ^ 2 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add_left halp_hi _) (by positivity)
      have h4 := mul_lt_mul_of_pos_left hhκ_quad (by positivity : 0 < 4 * (h * κ))
      linarith [show 2 * (h * κ) * (2 * c₁ / ((N : ℝ) * c₂)) =
          4 * (h * κ) * (c₁ / ((N : ℝ) * c₂)) by ring,
        show (1 - h * κ * lam) ^ 2 - 1 = -2 * (h * κ) * lam + (h * κ) ^ 2 * lam ^ 2 by ring,
        show 4 * h ^ 2 * κ ^ 2 + 4 * h ^ 2 * κ ^ 2 * (1 + γ ^ 2 / (N : ℝ)) =
          4 * (h * κ) * (h * κ * (2 + γ ^ 2 / (N : ℝ))) by ring]
    have hsqrt_le : √(alp + (Lₐ ^ 2 * M ^ 2 / c₁ ^ 2) * (1 + c₂ / c₁) ^ 2) ≤ 1 + γ := by
      have hinside : alp + (Lₐ ^ 2 * M ^ 2 / c₁ ^ 2) * (1 + c₂ / c₁) ^ 2 ≤ (1 + γ) ^ 2 := by
        rw [show (Lₐ ^ 2 * M ^ 2 / c₁ ^ 2) * (1 + c₂ / c₁) ^ 2 = γ ^ 2 by dsimp [γ]; ring,
          show (1 + γ) ^ 2 = 1 + 2 * γ + γ ^ 2 by ring]; linarith
      exact (Real.sqrt_le_sqrt hinside).trans_eq (Real.sqrt_sq (by linarith))
    have hrad : (1 - h * κ * lam) * √(alp + (Lₐ ^ 2 * M ^ 2 / c₁ ^ 2) * (1 + c₂ / c₁) ^ 2) ≤
        1 + γ :=
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) h1lam_le).trans hsqrt_le
    have hrad2 : 2 * √2 * h * κ * (1 - h * κ * lam) *
        √(alp + (Lₐ ^ 2 * M ^ 2 / c₁ ^ 2) * (1 + c₂ / c₁) ^ 2) ≤ 2 * √2 * h * κ * (1 + γ) := by
      rw [mul_assoc (2 * √2 * h * κ)]
      exact mul_le_mul_of_nonneg_left hrad (by positivity)
    rw [hC1_eq, show (Lₐ ^ 2 * M ^ 2 / ((N : ℝ) * c₁ ^ 2)) * (1 + c₂ / c₁) ^ 2 =
      γ ^ 2 / (N : ℝ) by dsimp [γ]; ring]
    linarith [hquad_neg, hrad2, show -(1 - ε) ^ 2 = -1 + ε * (2 - ε) by ring]
  have hC2_nn : 0 ≤ C₂ := by
    rw [hC2_eq]; exact mul_nonneg (mul_nonneg (by positivity) h1lam_nn) (by positivity)
  have hC2_le : C₂ ≤ 8 * h * κ * γ := by
    rw [hC2_eq]; exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) h1lam_le) (by positivity)).trans_eq
      (by dsimp [γ]; ring)
  have hcross : C₂ * D_n * V_n ≤ (C₂ / 2) * D_n ^ 2 + (C₂ / 2) * V_n ^ 2 := by
    have hamgm : 2 * (D_n * V_n) ≤ D_n ^ 2 + V_n ^ 2 := by linarith [sq_nonneg (D_n - V_n)]
    linarith [mul_le_mul_of_nonneg_left hamgm (div_nonneg hC2_nn zero_le_two)]
  have hsqrt2 : √2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)
  have hcoeff_D : C₁ - (1 - ε) ^ 2 + C₂ / 2 ≤ 2 * ε + 8 * h * κ * (1 + γ) := by
    have hε_sq : ε * (2 - ε) ≤ 2 * ε := by linarith [sq_nonneg ε]
    have h_lin : 2 * √2 * (1 + γ) + 4 * γ ≤ 8 * (1 + γ) := by
      linarith [mul_le_mul_of_nonneg_right hsqrt2.le hγ_nn]
    linarith [(mul_le_mul_of_nonneg_left h_lin hhκ_pos.le).trans_eq
      (show h * κ * (8 * (1 + γ)) = 8 * h * κ * (1 + γ) by ring)]
  have hcoeff_V : C₃ + C₂ / 2 ≤ 32 * h ^ 2 * κ ^ 2 * γ ^ 2 + 4 * h * κ * γ := by
    rw [hC3_eq, show (32 * h ^ 2 * κ ^ 2 * Lₐ ^ 2 * M ^ 2 / c₁ ^ 2) *
      (1 + c₂ / c₁) ^ 2 = 32 * h ^ 2 * κ ^ 2 * γ ^ 2 by dsimp [γ]; ring]
    linarith
  have hS_nn : 0 ≤ S := by rw [hS_eq]; positivity
  have hI3 : (C₁ - (1 - ε) ^ 2) * D_n ^ 2 + C₂ * D_n * V_n + C₃ * V_n ^ 2 ≤ S * E ^ 2 := by
    have h1 : (C₁ - (1 - ε) ^ 2) * D_n ^ 2 + C₂ * D_n * V_n + C₃ * V_n ^ 2 ≤
        (2 * ε + 8 * h * κ * (1 + γ)) * D_n ^ 2 +
          (32 * h ^ 2 * κ ^ 2 * γ ^ 2 + 4 * h * κ * γ) * V_n ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hcoeff_D (sq_nonneg D_n),
        mul_le_mul_of_nonneg_right hcoeff_V (sq_nonneg V_n)]
    refine h1.trans ((add_le_add (mul_le_mul_of_nonneg_left (by linarith : D_n ^ 2 ≤
      2 * (V₀_n ^ 2 + Vbar₀_n ^ 2) * E ^ 2) (by positivity))
      (mul_le_mul_of_nonneg_left hVn_sq (by positivity))).trans_eq ?_)
    rw [hS_eq]; dsimp [γ]; ring
  have hRHS_nn : 0 ≤ (1 - ε) * D_n + √S * E :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hε₁) hDn_nn) (mul_nonneg (Real.sqrt_nonneg _) hE_nn)
  refine le_of_sq_le_sq ?_ hRHS_nn
  have hdist : (C₁ - (1 - ε) ^ 2) * D_n ^ 2 = C₁ * D_n ^ 2 - (1 - ε) ^ 2 * D_n ^ 2 := by ring
  have hcross_nn : 0 ≤ 2 * ((1 - ε) * D_n) * (√S * E) :=
    mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (sub_nonneg.mpr hε₁) hDn_nn))
      (mul_nonneg (Real.sqrt_nonneg _) hE_nn)
  have hsqS : (√S * E) ^ 2 = S * E ^ 2 := by rw [mul_pow, Real.sq_sqrt hS_nn]
  calc
    D_next ^ 2
        ≤ (1 - ε) ^ 2 * D_n ^ 2 +
            ((C₁ - (1 - ε) ^ 2) * D_n ^ 2 + C₂ * D_n * V_n + C₃ * V_n ^ 2) := by
          linarith [hsq_step, hdist]
    _ ≤ (1 - ε) ^ 2 * D_n ^ 2 + (√S * E) ^ 2 + 2 * ((1 - ε) * D_n) * (√S * E) := by
          linarith [hI3, hcross_nn, hsqS]
    _ = ((1 - ε) * D_n + √S * E) ^ 2 := by ring

/-- Explicit-step one-step linear-plus-exponential contraction bound for the velocity shape
discrepancy between two discrete Motsch–Tadmor trajectories. -/
theorem discreteMT_vel_discrepancy_step_of_lt [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ h C ε : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) (hh₀ : 0 < h)
    (hh₁ : h < stabilityStepBound c₁ c₂ Lₐ κ N) (hC : C ∈ Set.Ioc 0 1) (hε : ε ∈ Set.Icc 0 1)
    {X V Xbar Vbar : ℕ → ParticleEnsemble N d}
    (hsol : IsDiscreteMTSol a κ h X V) (hsol_bar : IsDiscreteMTSol a κ h Xbar Vbar)
    (hx0 : max (frobPairNorm (X 0)) (frobPairNorm (Xbar 0)) < flockingThreshold c₁ c₂ Lₐ N)
    (hv0 : frobPairNorm (V 0) <
      κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    (hvbar0 : frobPairNorm (Vbar 0) <
      κ * ∫ s in frobPairNorm (Xbar 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    (n : ℕ) :
    frobPairDiffNorm (V (n + 1)) (Vbar (n + 1)) ≤
      (1 - ε) * frobPairDiffNorm (V n) (Vbar n) +
        stabilityB1 c₁ c₂ Lₐ κ N (V 0) (Vbar 0) ε h *
          Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ))) := by
  have hh_min : h < min 1 (1 / κ) :=
    hh₁.trans_le (stabilityStepBound_apply c₁ c₂ Lₐ κ N ▸ min_le_left _ _)
  have hh_quad : h < c₁ / (κ * (N : ℝ) * c₂ *
      (2 + (Lₐ ^ 2 * flockingThreshold c₁ c₂ Lₐ N ^ 2 / ((N : ℝ) * c₁ ^ 2)) *
        (1 + c₂ / c₁) ^ 2)) :=
    hh₁.trans_le (stabilityStepBound_apply c₁ c₂ Lₐ κ N ▸ min_le_right _ _)
  have hv_fl := (discreteMT_flocking_sharp ha hκ hh₀ hh_min hsol
    ((le_max_left _ _).trans_lt hx0) hv0 hC).2 n
  have hvbar_fl := (discreteMT_flocking_sharp ha hκ hh₀ hh_min hsol_bar
    ((le_max_right _ _).trans_lt hx0) hvbar0 hC).2 n
  have hE_eq : Real.exp (-(C * κ * psiDecay c₁ c₂ Lₐ N (flockingThreshold c₁ c₂ Lₐ N) *
      (n : ℝ) * h)) = Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ))) := by
    rw [stabilityB2_apply]; congr 1; ring
  rw [hE_eq] at hv_fl hvbar_fl
  rw [stabilityB1_apply]
  exact vel_discrepancy_step_algebra ha.c₁_pos ha.c₂_pos ha.Lₐ_pos hκ hh₀
    (Nat.cast_pos.mpr (NeZero.pos N)) (by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N))
    ha.c₁_le_c₂ hε.1 hε.2 (flockingThreshold_pos ha.c₁_pos ha.c₂_pos ha.Lₐ_pos).le
    (two_mul_div_le_mtLambdaMin ha (Xbar n)) (mtLambdaMin_le_two ha (Xbar n))
    (mtLambdaMin_pos ha (Xbar n)).le (mtAlphaMax_le_one ha (Xbar n)) hh_quad
    (propCoeffC1_apply _ _ _ _ _ _ _) (propCoeffC2_apply _ _ _ _ _ _ _)
    (propCoeffC3_apply _ _ _ _ _ _)
    (discreteMT_vel_discrepancy_sq_step ha hκ hh₀ hh_min hsol hsol_bar hx0 hv0 hvbar0 n)
    (frobPairDiffNorm_sq_le (V n) (Vbar n))
    ((pow_le_pow_left₀ (frobPairNorm_nonneg _) hv_fl 2).trans_eq (mul_pow _ _ 2))
    ((pow_le_pow_left₀ (frobPairNorm_nonneg _) hvbar_fl 2).trans_eq (mul_pow _ _ 2))
    (frobPairDiffNorm_nonneg _ _) (Real.exp_pos _).le
    (by rw [stabilityBarC0_apply, stabilityBarC1_apply, stabilityBarC2_apply])

/-- Existential small-step form of the one-step velocity shape discrepancy decay inequality. -/
theorem discreteMT_vel_discrepancy_step [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ C : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) (hC : C ∈ Set.Ioc 0 1) :
    ∃ h₀ > 0, ∀ {h : ℝ}, 0 < h → h < h₀ →
      ∀ {ε : ℝ}, ε ∈ Set.Icc 0 1 →
        ∀ {X V Xbar Vbar : ℕ → ParticleEnsemble N d},
          IsDiscreteMTSol a κ h X V → IsDiscreteMTSol a κ h Xbar Vbar →
          max (frobPairNorm (X 0)) (frobPairNorm (Xbar 0)) < flockingThreshold c₁ c₂ Lₐ N →
          frobPairNorm (V 0) <
            κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s →
          frobPairNorm (Vbar 0) <
            κ * ∫ s in frobPairNorm (Xbar 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s →
          ∀ n : ℕ,
            frobPairDiffNorm (V (n + 1)) (Vbar (n + 1)) ≤
              (1 - ε) * frobPairDiffNorm (V n) (Vbar n) +
                stabilityB1 c₁ c₂ Lₐ κ N (V 0) (Vbar 0) ε h *
                  Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ))) :=
  ⟨stabilityStepBound c₁ c₂ Lₐ κ N, stabilityStepBound_pos ha hκ,
    fun hh₀ hh₁ _ hε _ _ _ _ hsol hsol_bar hx0 hv0 hvbar0 n ↦
      discreteMT_vel_discrepancy_step_of_lt ha hκ hh₀ hh₁ hC hε hsol hsol_bar hx0 hv0 hvbar0 n⟩

/-- Explicit-step global velocity shape discrepancy fluctuation bound obtained by discrete Duhamel
iteration when `(1 - ε) exp(b₂(h)) < 1`. -/
theorem discreteMT_vel_discrepancy_decay_of_lt [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ h C ε : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) (hh₀ : 0 < h)
    (hh₁ : h < stabilityStepBound c₁ c₂ Lₐ κ N) (hC : C ∈ Set.Ioc 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (hexp : (1 - ε) * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h) < 1)
    {X V Xbar Vbar : ℕ → ParticleEnsemble N d}
    (hsol : IsDiscreteMTSol a κ h X V) (hsol_bar : IsDiscreteMTSol a κ h Xbar Vbar)
    (hx0 : max (frobPairNorm (X 0)) (frobPairNorm (Xbar 0)) < flockingThreshold c₁ c₂ Lₐ N)
    (hv0 : frobPairNorm (V 0) <
      κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    (hvbar0 : frobPairNorm (Vbar 0) <
      κ * ∫ s in frobPairNorm (Xbar 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    (n : ℕ) :
    frobPairDiffNorm (V n) (Vbar n) ≤
      (1 - ε) ^ n * frobPairDiffNorm (V 0) (Vbar 0) +
        (stabilityB1 c₁ c₂ Lₐ κ N (V 0) (Vbar 0) ε h *
          Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h) /
          (1 - (1 - ε) * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h))) *
          Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ))) := by
  set b₁ := stabilityB1 c₁ c₂ Lₐ κ N (V 0) (Vbar 0) ε h
  set b₂ := stabilityB2 c₁ c₂ Lₐ κ C N h
  have hden_pos : 0 < 1 - (1 - ε) * Real.exp b₂ := sub_pos.mpr hexp
  set K := b₁ * Real.exp b₂ / (1 - (1 - ε) * Real.exp b₂)
  have hK_nn : 0 ≤ K :=
    div_nonneg (mul_nonneg (stabilityB1_nonneg _ _ _ _ _ _ _ _ _) (Real.exp_pos _).le) hden_pos.le
  have hK_step : (1 - ε) * K + b₁ = K * Real.exp (-b₂) := by
    have h1 : ((1 - ε) * K + b₁) * Real.exp b₂ = K := by
      linarith [div_mul_cancel₀ (b₁ * Real.exp b₂) hden_pos.ne']
    rw [show (1 - ε) * K + b₁ = ((1 - ε) * K + b₁) * (Real.exp b₂ * Real.exp (-b₂)) by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one], ← mul_assoc, h1]
  have hsharp : ∀ m : ℕ, frobPairDiffNorm (V m) (Vbar m) ≤
      (1 - ε) ^ m * frobPairDiffNorm (V 0) (Vbar 0) +
        K * (Real.exp (-(b₂ * (m : ℝ))) - (1 - ε) ^ m) := by
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      have hstep := discreteMT_vel_discrepancy_step_of_lt ha hκ hh₀ hh₁ hC
        ⟨hε.1.le, hε.2.le⟩ hsol hsol_bar hx0 hv0 hvbar0 k
      have hexp_succ : Real.exp (-b₂) * Real.exp (-(b₂ * (k : ℝ))) =
          Real.exp (-(b₂ * ((k + 1 : ℕ) : ℝ))) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      refine hstep.trans ((add_le_add
        (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hε.2.le)) le_rfl).trans_eq ?_)
      rw [show (1 - ε) * ((1 - ε) ^ k * frobPairDiffNorm (V 0) (Vbar 0) +
          K * (Real.exp (-(b₂ * (k : ℝ))) - (1 - ε) ^ k)) + b₁ * Real.exp (-(b₂ * (k : ℝ))) =
          (1 - ε) ^ (k + 1) * frobPairDiffNorm (V 0) (Vbar 0) +
          ((1 - ε) * K + b₁) * Real.exp (-(b₂ * (k : ℝ))) - K * (1 - ε) ^ (k + 1) by
        rw [pow_succ']; ring, hK_step, mul_assoc, hexp_succ]; ring
  have hpow_nn : 0 ≤ (1 - ε) ^ n := pow_nonneg (sub_nonneg.mpr hε.2.le) n
  exact (hsharp n).trans (by nlinarith)

private lemma exists_step_threshold_of_eps (N : ℕ) [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ C ε : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ)
    (hC : C ∈ Set.Ioc 0 1) (hε : ε ∈ Set.Ioo 0 1) :
    ∃ h₀ > 0, ∀ {h : ℝ}, 0 < h → h < h₀ →
      h < stabilityStepBound c₁ c₂ Lₐ κ N ∧
      (1 - ε) * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h) < 1 := by
  set α := C * κ * psiDecay c₁ c₂ Lₐ N (flockingThreshold c₁ c₂ Lₐ N)
  have hψ : 0 < psiDecay c₁ c₂ Lₐ N (flockingThreshold c₁ c₂ Lₐ N) :=
    (by norm_num : (0 : ℝ) < 3 / 4).trans_le
      (three_quarters_le_psiDecay_flockingThreshold c₁ c₂ Lₐ N)
  have hα_pos : 0 < α := mul_pos (mul_pos hC.1 hκ) hψ
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have hlog_pos : 0 < Real.log (1 / (1 - ε)) :=
    Real.log_pos ((lt_div_iff₀ h1ε_pos).mpr (by linarith [hε.1]))
  refine ⟨min (stabilityStepBound c₁ c₂ Lₐ κ N) (Real.log (1 / (1 - ε)) / α),
    lt_min (stabilityStepBound_pos ha hκ) (div_pos hlog_pos hα_pos), fun {h} _ hh₁ ↦ ?_⟩
  refine ⟨hh₁.trans_le (min_le_left _ _), (lt_div_iff₀' h1ε_pos).mp ?_⟩
  have hb2_lt : stabilityB2 c₁ c₂ Lₐ κ C N h < Real.log (1 / (1 - ε)) := by
    rw [stabilityB2_apply]; change α * h < _; rw [mul_comm α]
    exact (lt_div_iff₀ hα_pos).mp (hh₁.trans_le (min_le_right _ _))
  exact (Real.exp_lt_exp.mpr hb2_lt).trans_eq (Real.exp_log (by positivity))

/-- Existential small-step velocity shape discrepancy decay bound for any fixed `ε ∈ (0, 1)` and
`C ∈ (0, 1]`. -/
theorem discreteMT_vel_discrepancy_decay [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ C ε : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) (hC : C ∈ Set.Ioc 0 1) (hε : ε ∈ Set.Ioo 0 1) :
    ∃ h₀ > 0, ∀ {h : ℝ}, 0 < h → h < h₀ →
      ∀ {X V Xbar Vbar : ℕ → ParticleEnsemble N d},
        IsDiscreteMTSol a κ h X V → IsDiscreteMTSol a κ h Xbar Vbar →
        max (frobPairNorm (X 0)) (frobPairNorm (Xbar 0)) < flockingThreshold c₁ c₂ Lₐ N →
        frobPairNorm (V 0) <
          κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s →
        frobPairNorm (Vbar 0) <
          κ * ∫ s in frobPairNorm (Xbar 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s →
        ∀ n : ℕ,
          frobPairDiffNorm (V n) (Vbar n) ≤
            (1 - ε) ^ n * frobPairDiffNorm (V 0) (Vbar 0) +
              (stabilityB1 c₁ c₂ Lₐ κ N (V 0) (Vbar 0) ε h *
                Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h) /
                (1 - (1 - ε) * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h))) *
                Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ))) := by
  obtain ⟨h₀, hh₀_pos, hh₀_spec⟩ := exists_step_threshold_of_eps N ha hκ hC hε
  exact ⟨h₀, hh₀_pos, fun {h} hh₀ hh₁ {X V Xbar Vbar} hsol hsol_bar hx0 hv0 hvbar0 n ↦
    discreteMT_vel_discrepancy_decay_of_lt ha hκ hh₀ (hh₀_spec hh₀ hh₁).1 hC hε
      (hh₀_spec hh₀ hh₁).2 hsol hsol_bar hx0 hv0 hvbar0 n⟩

private lemma integral_psiDecay_eq {c₁ c₂ Lₐ u v : ℝ} (N : ℕ) :
    ∫ s in u..v, psiDecay c₁ c₂ Lₐ N s =
      (v - u) * (1 - phiLip c₁ c₂ Lₐ N * (N : ℝ) * (u + v) / 2) := by
  have hderiv : ∀ s ∈ Set.uIcc u v,
      HasDerivAt (fun r : ℝ ↦ r - (phiLip c₁ c₂ Lₐ N * (N : ℝ) / 2) * r ^ 2)
        (psiDecay c₁ c₂ Lₐ N s) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ (phiLip c₁ c₂ Lₐ N * (N : ℝ) / 2) * r ^ 2)
        (phiLip c₁ c₂ Lₐ N * (N : ℝ) * s) s :=
      ((hasDerivAt_pow 2 s).const_mul _).congr_deriv (by ring)
    exact ((hasDerivAt_id' s).sub h1).congr_deriv (psiDecay_apply _ _ _ _ _).symm
  have hint : IntervalIntegrable (psiDecay c₁ c₂ Lₐ N) MeasureTheory.volume u v :=
    (Continuous.continuousOn
      (continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

/-- Genuine two-particle counterexample showing that no single positive step threshold `h₀` can
make the velocity fluctuation bound hold simultaneously for all `ε ∈ (0, 1)`: on `N = 2, d = 1`
with unit kernel and non-constant admissible initial velocities, for every `h > 0` and
`C ∈ (0, 1]`, there exists `ε ∈ (0, 1)` at which the bound at `n = 1` fails (`RHS < 0 = LHS`). -/
theorem not_vel_fluctuation_bound_uniform_eps :
    ∃ (a : ℝ → ℝ) (κ : ℝ) (X₀ V₀ : ParticleEnsemble 2 1),
      IsMTKernel a 1 1 1 ∧ 0 < κ ∧
      max (frobPairNorm X₀) (frobPairNorm X₀) < flockingThreshold 1 1 1 2 ∧
      0 < frobPairNorm V₀ ∧
      frobPairNorm V₀ <
        κ * ∫ s in frobPairNorm X₀..flockingThreshold 1 1 1 2, psiDecay 1 1 1 2 s ∧
      ∀ {h C : ℝ}, 0 < h → C ∈ Set.Ioc 0 1 →
        ∃ ε ∈ Set.Ioo 0 1,
          let X : ℕ → ParticleEnsemble 2 1 := fun n ↦ (discreteMTSol a κ h X₀ V₀ n).fst
          let V : ℕ → ParticleEnsemble 2 1 := fun n ↦ (discreteMTSol a κ h X₀ V₀ n).snd
          IsDiscreteMTSol a κ h X V ∧ X 0 = X₀ ∧ V 0 = V₀ ∧
          (stabilityB1 1 1 1 κ 2 (V 0) (V 0) ε h *
              Real.exp (stabilityB2 1 1 1 κ C 2 h) /
              (1 - (1 - ε) * Real.exp (stabilityB2 1 1 1 κ C 2 h))) *
              Real.exp (-(stabilityB2 1 1 1 κ C 2 h * (1 : ℝ))) < 0 ∧
          ¬ (frobPairDiffNorm (V 1) (V 1) ≤
              (1 - ε) ^ 1 * frobPairDiffNorm (V 0) (V 0) +
                (stabilityB1 1 1 1 κ 2 (V 0) (V 0) ε h *
                  Real.exp (stabilityB2 1 1 1 κ C 2 h) /
                  (1 - (1 - ε) * Real.exp (stabilityB2 1 1 1 κ C 2 h))) *
                  Real.exp (-(stabilityB2 1 1 1 κ C 2 h * (1 : ℝ)))) := by
  let a : ℝ → ℝ := fun _ ↦ 1
  have ha : IsMTKernel a 1 1 1 :=
    ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, fun _ _ _ _ ↦ by simp [a]⟩
  let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun c ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ c)
  let X₀ : ParticleEnsemble 2 1 := 0
  let V₀ : ParticleEnsemble 2 1 := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then e 1 else e 0)
  have hX₀ : frobPairNorm X₀ = 0 := (frobPairNorm_eq_zero_iff X₀).mpr fun _ _ ↦ rfl
  have hM : flockingThreshold 1 1 1 2 = 1 / 8 := by rw [flockingThreshold_def, phiLip_def]; norm_num
  have hV₀_sq : frobPairNorm V₀ ^ 2 = 2 := by
    rw [frobPairNorm_sq, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, V₀, e, Fin.isValue, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, sub_self, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    norm_num
  have hV₀_pos : 0 < frobPairNorm V₀ := by nlinarith [frobPairNorm_nonneg V₀]
  have hV₀_lt_two : frobPairNorm V₀ < 2 := by nlinarith [frobPairNorm_nonneg V₀]
  have hint : ∫ s in frobPairNorm X₀..flockingThreshold 1 1 1 2, psiDecay 1 1 1 2 s = 7 / 64 := by
    rw [hX₀, hM, integral_psiDecay_eq, phiLip_def]; norm_num
  refine ⟨a, 100, X₀, V₀, ha, by norm_num, by rw [hX₀, hM]; norm_num, hV₀_pos,
    by rw [hint]; linarith, fun {h C} hh hC ↦ ?_⟩
  set b₂ := stabilityB2 1 1 1 100 C 2 h
  have hb₂_pos : 0 < b₂ := stabilityB2_pos 2 hC.1 (by norm_num) hh
  have hexp_neg_lt1 : Real.exp (-b₂) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb₂_pos)
  have hexp_neg_pos : 0 < Real.exp (-b₂) := Real.exp_pos _
  set ε := (1 - Real.exp (-b₂)) / 2
  have hε_mem : ε ∈ Set.Ioo 0 1 := ⟨by dsimp [ε]; linarith, by dsimp [ε]; linarith⟩
  refine ⟨ε, hε_mem, ?_⟩
  intro X V
  have hV0_eq : V 0 = V₀ := by simp [V]
  have hb₁_pos : 0 < stabilityB1 1 1 1 100 2 (V 0) (V 0) ε h := by
    rw [hV0_eq]; exact stabilityB1_pos ha (by norm_num) hε_mem.1 hh.le (Or.inl hV₀_pos.ne')
  have hden_neg : 1 - (1 - ε) * Real.exp b₂ < 0 := by
    have hexp_mul : Real.exp (-b₂) * Real.exp b₂ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hprod : (1 - ε) * Real.exp b₂ = (Real.exp b₂ + 1) / 2 := by dsimp [ε]; linarith
    linarith [Real.one_lt_exp_iff.mpr hb₂_pos]
  have hfrac_neg : (stabilityB1 1 1 1 100 2 (V 0) (V 0) ε h * Real.exp b₂ /
      (1 - (1 - ε) * Real.exp b₂)) * Real.exp (-(b₂ * (1 : ℝ))) < 0 :=
    mul_neg_of_neg_of_pos
      (div_neg_of_pos_of_neg (mul_pos hb₁_pos (Real.exp_pos _)) hden_neg) (Real.exp_pos _)
  refine ⟨isDiscreteMTSol_discreteMTSol a 100 h X₀ V₀, by simp [X], hV0_eq, hfrac_neg, ?_⟩
  rw [frobPairDiffNorm_self, frobPairDiffNorm_self, mul_zero, zero_add]
  exact not_le.mpr hfrac_neg

end VelocityDiscrepancyDecay

section UniformStabilityTheorem

/-- One-step position shape discrepancy inequality along any two discrete Motsch–Tadmor
trajectories with step size `0 ≤ h`. -/
theorem discreteMT_pos_discrepancy_step {a : ℝ → ℝ} {κ h : ℝ} (hh : 0 ≤ h)
    {X V Xbar Vbar : ℕ → ParticleEnsemble N d}
    (hsol : IsDiscreteMTSol a κ h X V) (hsol_bar : IsDiscreteMTSol a κ h Xbar Vbar) (n : ℕ) :
    frobPairDiffNorm (X (n + 1)) (Xbar (n + 1)) ≤
      frobPairDiffNorm (X n) (Xbar n) + h * frobPairDiffNorm (V n) (Vbar n) := by
  rw [frobPairDiffNorm_eq_frobPairNorm_sub, frobPairDiffNorm_eq_frobPairNorm_sub,
    frobPairDiffNorm_eq_frobPairNorm_sub, ← norm_pairDiffMap, ← norm_pairDiffMap,
    ← norm_pairDiffMap]
  have hstep : pairDiffMap (X (n + 1) - Xbar (n + 1)) =
      pairDiffMap (X n - Xbar n) + h • pairDiffMap (V n - Vbar n) :=
    PiLp.ext fun p ↦ PiLp.ext fun k ↦ by
      simp only [pairDiffMap, WithLp.ofLp_toLp, (hsol n).1, (hsol_bar n).1, PiLp.sub_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hstep]; exact (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hh])

/-- Global position shape discrepancy bound obtained by summing the velocity fluctuation decay
along discrete Motsch–Tadmor trajectories. -/
theorem discreteMT_pos_discrepancy_bound [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ h C ε : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) (hh₀ : 0 < h)
    (hh₁ : h < stabilityStepBound c₁ c₂ Lₐ κ N) (hC : C ∈ Set.Ioc 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (hexp : (1 - ε) * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h) < 1)
    {X V Xbar Vbar : ℕ → ParticleEnsemble N d}
    (hsol : IsDiscreteMTSol a κ h X V) (hsol_bar : IsDiscreteMTSol a κ h Xbar Vbar)
    (hx0 : max (frobPairNorm (X 0)) (frobPairNorm (Xbar 0)) < flockingThreshold c₁ c₂ Lₐ N)
    (hv0 : frobPairNorm (V 0) <
      κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    (hvbar0 : frobPairNorm (Vbar 0) <
      κ * ∫ s in frobPairNorm (Xbar 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    (n : ℕ) :
    frobPairDiffNorm (X n) (Xbar n) ≤
      frobPairDiffNorm (X 0) (Xbar 0) +
        h * ((1 - (1 - ε) ^ n) / ε) * frobPairDiffNorm (V 0) (Vbar 0) +
        h * (stabilityB1 c₁ c₂ Lₐ κ N (V 0) (Vbar 0) ε h *
            Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h) /
            (1 - (1 - ε) * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h))) *
          ((1 - Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ)))) /
            (1 - Real.exp (-stabilityB2 c₁ c₂ Lₐ κ C N h))) := by
  set b₂ := stabilityB2 c₁ c₂ Lₐ κ C N h
  set K := stabilityB1 c₁ c₂ Lₐ κ N (V 0) (Vbar 0) ε h * Real.exp b₂ /
    (1 - (1 - ε) * Real.exp b₂)
  have h1q_ne : 1 - Real.exp (-b₂) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
      (stabilityB2_pos N hC.1 hκ hh₀)))).ne'
  induction n with
  | zero => simp
  | succ k ih =>
    have hx_step := discreteMT_pos_discrepancy_step hh₀.le hsol hsol_bar k
    have hv_step := discreteMT_vel_discrepancy_decay_of_lt ha hκ hh₀ hh₁ hC hε hexp
      hsol hsol_bar hx0 hv0 hvbar0 k
    have hgeom1 : h * ((1 - (1 - ε) ^ k) / ε) + h * (1 - ε) ^ k =
        h * ((1 - (1 - ε) ^ (k + 1)) / ε) := by
      have hε_ne : ε ≠ 0 := hε.1.ne'; rw [pow_succ']; field_simp [hε_ne]; ring
    have hgeom2 : (1 - Real.exp (-(b₂ * (k : ℝ)))) / (1 - Real.exp (-b₂)) +
        Real.exp (-(b₂ * (k : ℝ))) =
        (1 - Real.exp (-(b₂ * ((k + 1 : ℕ) : ℝ)))) / (1 - Real.exp (-b₂)) := by
      rw [show Real.exp (-(b₂ * ((k + 1 : ℕ) : ℝ))) =
          Real.exp (-b₂) * Real.exp (-(b₂ * (k : ℝ))) by
        rw [← Real.exp_add]; congr 1; push_cast; ring]
      field_simp [h1q_ne]; ring
    refine hx_step.trans ((add_le_add ih (mul_le_mul_of_nonneg_left hv_step hh₀.le)).trans_eq ?_)
    rw [show (frobPairDiffNorm (X 0) (Xbar 0) +
          h * ((1 - (1 - ε) ^ k) / ε) * frobPairDiffNorm (V 0) (Vbar 0) +
          h * K * ((1 - Real.exp (-(b₂ * (k : ℝ)))) / (1 - Real.exp (-b₂)))) +
        h * ((1 - ε) ^ k * frobPairDiffNorm (V 0) (Vbar 0) + K * Real.exp (-(b₂ * (k : ℝ)))) =
        frobPairDiffNorm (X 0) (Xbar 0) +
          (h * ((1 - (1 - ε) ^ k) / ε) + h * (1 - ε) ^ k) * frobPairDiffNorm (V 0) (Vbar 0) +
          h * K * ((1 - Real.exp (-(b₂ * (k : ℝ)))) / (1 - Real.exp (-b₂)) +
            Real.exp (-(b₂ * (k : ℝ)))) by ring, hgeom1, hgeom2]

/-- Explicit stability error `C(n, h)` in the uniform-in-time shape discrepancy estimate. -/
noncomputable def stabilityErrorC (c₁ c₂ Lₐ κ C : ℝ) (N : ℕ)
    (V₀ Vbar₀ : ParticleEnsemble N d) (ε : ℝ) (n : ℕ) (h : ℝ) : ℝ :=
  h * (stabilityB1 c₁ c₂ Lₐ κ N V₀ Vbar₀ ε h * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h) /
      (1 - (1 - ε) * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h))) *
    ((1 - Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ)))) /
      (1 - Real.exp (-stabilityB2 c₁ c₂ Lₐ κ C N h))) +
  (stabilityB1 c₁ c₂ Lₐ κ N V₀ Vbar₀ ε h * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h) /
      (1 - (1 - ε) * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h))) *
    Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ)))
lemma stabilityErrorC_def (c₁ c₂ Lₐ κ C : ℝ) (N : ℕ) (V₀ Vbar₀ : ParticleEnsemble N d)
    (ε : ℝ) (n : ℕ) (h : ℝ) : stabilityErrorC c₁ c₂ Lₐ κ C N V₀ Vbar₀ ε n h =
      h * (stabilityB1 c₁ c₂ Lₐ κ N V₀ Vbar₀ ε h * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h) /
          (1 - (1 - ε) * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h))) *
        ((1 - Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ)))) /
          (1 - Real.exp (-stabilityB2 c₁ c₂ Lₐ κ C N h))) +
      (stabilityB1 c₁ c₂ Lₐ κ N V₀ Vbar₀ ε h * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h) /
          (1 - (1 - ε) * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h))) *
        Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ))) := by rfl
@[simp, grind =] lemma stabilityErrorC_apply (c₁ c₂ Lₐ κ C : ℝ) (N : ℕ)
    (V₀ Vbar₀ : ParticleEnsemble N d) (ε : ℝ) (n : ℕ) (h : ℝ) :
    stabilityErrorC c₁ c₂ Lₐ κ C N V₀ Vbar₀ ε n h =
      h * (stabilityB1 c₁ c₂ Lₐ κ N V₀ Vbar₀ ε h * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h) /
          (1 - (1 - ε) * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h))) *
        ((1 - Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ)))) /
          (1 - Real.exp (-stabilityB2 c₁ c₂ Lₐ κ C N h))) +
      (stabilityB1 c₁ c₂ Lₐ κ N V₀ Vbar₀ ε h * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h) /
          (1 - (1 - ε) * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h))) *
        Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ))) := by rfl

/-- Asymptotic stability error constant `C₀ = (2 / √ε) √(‖Δ^v(0)‖_F² + ‖Δ^{v̄}(0)‖_F²)`,
depending only on `V₀`, `Vbar₀`, and `ε`. -/
noncomputable def stabilityLimitC0 (V₀ Vbar₀ : ParticleEnsemble N d) (ε : ℝ) : ℝ :=
  (2 / √ε) * √(frobPairNorm V₀ ^ 2 + frobPairNorm Vbar₀ ^ 2)
lemma stabilityLimitC0_def (V₀ Vbar₀ : ParticleEnsemble N d) (ε : ℝ) :
    stabilityLimitC0 V₀ Vbar₀ ε =
      (2 / √ε) * √(frobPairNorm V₀ ^ 2 + frobPairNorm Vbar₀ ^ 2) := by rfl
@[simp, grind =] lemma stabilityLimitC0_apply (V₀ Vbar₀ : ParticleEnsemble N d) (ε : ℝ) :
    stabilityLimitC0 V₀ Vbar₀ ε =
      (2 / √ε) * √(frobPairNorm V₀ ^ 2 + frobPairNorm Vbar₀ ^ 2) := by rfl

/-- Equivalent square-root quotient formula `stabilityLimitC0 V₀ Vbar₀ ε = √(c̄₀ / ε)`. -/
theorem stabilityLimitC0_eq_sqrt_div (V₀ Vbar₀ : ParticleEnsemble N d) (ε : ℝ) :
    stabilityLimitC0 V₀ Vbar₀ ε = √(stabilityBarC0 V₀ Vbar₀ / ε) := by
  rw [stabilityLimitC0_apply, stabilityBarC0_apply, Real.sqrt_div (by positivity),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  ring

/-- Vanishing-step limit `(1 - exp(-b₂(h) n)) / (1 - exp(-b₂(h))) → n` as `h → 0⁺` when `κ ≠ 0`
and `0 < C`. -/
theorem tendsto_one_sub_exp_stabilityB2_div (c₁ c₂ Lₐ : ℝ) {κ C : ℝ} (N : ℕ)
    (hκ : κ ≠ 0) (hC : 0 < C) (n : ℕ) :
    Tendsto (fun h : ℝ ↦
        (1 - Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ)))) /
          (1 - Real.exp (-stabilityB2 c₁ c₂ Lₐ κ C N h)))
      (𝓝[>] 0) (𝓝 (n : ℝ)) := by
  have hψ_ne : psiDecay c₁ c₂ Lₐ N (flockingThreshold c₁ c₂ Lₐ N) ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 3 / 4).trans_le
      (three_quarters_le_psiDecay_flockingThreshold c₁ c₂ Lₐ N)).ne'
  let q : ℝ → ℝ := fun h ↦ Real.exp (-stabilityB2 c₁ c₂ Lₐ κ C N h)
  have hq_cont : Continuous q :=
    Real.continuous_exp.comp (continuous_neg.comp (continuous_const.mul continuous_id))
  have hsum_tend : Tendsto (fun h : ℝ ↦ ∑ k ∈ range n, q h ^ k) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    induction n with
    | zero => simp
    | succ m ih =>
      simp only [sum_range_succ, Nat.cast_succ]
      exact ih.add ((by simp [q] : q 0 ^ m = 1) ▸
        ((hq_cont.pow m).tendsto 0).mono_left nhdsWithin_le_nhds)
  refine hsum_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh_pos : 0 < h := hh
  have hb2_ne : stabilityB2 c₁ c₂ Lₐ κ C N h ≠ 0 := by
    rw [stabilityB2_apply]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hC.ne' hκ) hψ_ne) hh_pos.ne'
  have h1q_ne : 1 - q h ≠ 0 := by
    rcases lt_or_gt_of_ne hb2_ne with hlt | hgt
    · have := Real.one_lt_exp_iff.mpr (neg_pos.mpr hlt); dsimp [q]; linarith
    · have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hgt); dsimp [q]; linarith
  rw [show Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ))) = q h ^ n by
    dsimp [q]; rw [← Real.exp_nat_mul]; congr 1; ring]
  exact eq_div_of_mul_eq h1q_ne (geom_sum_mul_neg (q h) n)

/-- Vanishing-step convergence `lim_{h → 0⁺} C(n, h) = C₀` for any `ε ∈ (0, 1)`, `C ∈ (0, 1]`,
and step index `n : ℕ`. -/
theorem tendsto_stabilityErrorC (c₁ c₂ Lₐ κ : ℝ) {C : ℝ} (N : ℕ)
    (V₀ Vbar₀ : ParticleEnsemble N d) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (hC : C ∈ Set.Ioc 0 1) (n : ℕ) :
    Tendsto (stabilityErrorC c₁ c₂ Lₐ κ C N V₀ Vbar₀ ε n)
      (𝓝[>] 0) (𝓝 (stabilityLimitC0 V₀ Vbar₀ ε)) := by
  let num : ℝ → ℝ := fun h ↦
    stabilityB1 c₁ c₂ Lₐ κ N V₀ Vbar₀ ε h * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h)
  let den : ℝ → ℝ := fun h ↦ 1 - (1 - ε) * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h)
  let K : ℝ → ℝ := fun h ↦ num h / den h
  have hnum_cont : Continuous num :=
    (Real.continuous_sqrt.comp ((continuous_const.add (continuous_const.mul continuous_id)).add
      (continuous_const.mul (continuous_id.pow 2)))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hden_cont : Continuous den := continuous_const.sub
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hden0 : den 0 = ε := by simp [den]
  have hK_tend : Tendsto K (𝓝[>] 0) (𝓝 (num 0 / ε)) :=
    (hden0 ▸ (hnum_cont.tendsto 0).div (hden_cont.tendsto 0)
      (by rw [hden0]; exact hε.1.ne')).mono_left nhdsWithin_le_nhds
  have hexpn_tend : Tendsto
      (fun h : ℝ ↦ Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ)))) (𝓝[>] 0) (𝓝 1) := by
    have hcont : Continuous
        (fun h : ℝ ↦ Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ)))) :=
      Real.continuous_exp.comp
        (continuous_neg.comp ((continuous_const.mul continuous_id).mul continuous_const))
    exact (by simp : Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N 0 * (n : ℝ))) = 1) ▸
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hterm1 : Tendsto (fun h : ℝ ↦ h * K h *
      ((1 - Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ)))) /
        (1 - Real.exp (-stabilityB2 c₁ c₂ Lₐ κ C N h)))) (𝓝[>] 0) (𝓝 0) := by
    rcases eq_or_ne κ 0 with rfl | hκ
    · simp [stabilityB2_apply]
    · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).mul hK_tend).mul
        (tendsto_one_sub_exp_stabilityB2_div c₁ c₂ Lₐ N hκ hC.1 n)
  have hnum0_div : num 0 / ε = stabilityLimitC0 V₀ Vbar₀ ε := by
    have hc0_nn : 0 ≤ stabilityBarC0 V₀ Vbar₀ := by rw [stabilityBarC0_apply]; positivity
    dsimp [num]; simp only [stabilityB1_apply, stabilityB2_apply, mul_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, Real.exp_zero, mul_one]
    rw [stabilityLimitC0_eq_sqrt_div V₀ Vbar₀ ε, Real.sqrt_mul hc0_nn, Real.sqrt_div hc0_nn]
    have hsqrt_pos : 0 < √ε := Real.sqrt_pos.mpr hε.1
    field_simp [hε.1.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hε.1.le]
  have hterm2 : Tendsto (fun h : ℝ ↦ K h *
      Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ))))
      (𝓝[>] 0) (𝓝 (stabilityLimitC0 V₀ Vbar₀ ε)) := by
    simpa only [hnum0_div, mul_one] using hK_tend.mul hexpn_tend
  rw [show stabilityErrorC c₁ c₂ Lₐ κ C N V₀ Vbar₀ ε n = fun h : ℝ ↦
      h * K h * ((1 - Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ)))) /
        (1 - Real.exp (-stabilityB2 c₁ c₂ Lₐ κ C N h))) +
      K h * Real.exp (-(stabilityB2 c₁ c₂ Lₐ κ C N h * (n : ℝ))) from
    funext fun h ↦ stabilityErrorC_apply _ _ _ _ _ _ _ _ _ _ h]
  simpa only [zero_add] using hterm1.add hterm2

private lemma stabilityErrorC_nonneg_and_pos {a : ℝ → ℝ} {c₁ c₂ Lₐ κ C ε h : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) (hh₀ : 0 < h) (hC : C ∈ Set.Ioc 0 1)
    (hε : ε ∈ Set.Ioo 0 1) (hexp : (1 - ε) * Real.exp (stabilityB2 c₁ c₂ Lₐ κ C N h) < 1)
    (V₀ Vbar₀ : ParticleEnsemble N d) (n : ℕ) :
    0 ≤ stabilityErrorC c₁ c₂ Lₐ κ C N V₀ Vbar₀ ε n h ∧
      (frobPairNorm V₀ ≠ 0 ∨ frobPairNorm Vbar₀ ≠ 0 →
        0 < stabilityLimitC0 V₀ Vbar₀ ε ∧
          0 < stabilityErrorC c₁ c₂ Lₐ κ C N V₀ Vbar₀ ε n h) := by
  set b₁ := stabilityB1 c₁ c₂ Lₐ κ N V₀ Vbar₀ ε h; set b₂ := stabilityB2 c₁ c₂ Lₐ κ C N h
  have hb₁_nn : 0 ≤ b₁ := stabilityB1_nonneg _ _ _ _ _ _ _ _ _
  have hb₂_pos : 0 < b₂ := stabilityB2_pos N hC.1 hκ hh₀
  have hden_pos : 0 < 1 - (1 - ε) * Real.exp b₂ := sub_pos.mpr hexp
  have h1q_pos : 0 < 1 - Real.exp (-b₂) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb₂_pos))
  have h1qn_nn : 0 ≤ 1 - Real.exp (-(b₂ * (n : ℝ))) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb₂_pos.le (Nat.cast_nonneg n))))
  have hterm1_nn : 0 ≤ h * (b₁ * Real.exp b₂ / (1 - (1 - ε) * Real.exp b₂)) *
      ((1 - Real.exp (-(b₂ * (n : ℝ)))) / (1 - Real.exp (-b₂))) := by positivity
  rw [stabilityErrorC_apply]
  refine ⟨add_nonneg hterm1_nn (by positivity), fun hV ↦ ?_⟩
  have hb₁_pos : 0 < b₁ := stabilityB1_pos ha hκ.le hε.1 hh₀.le hV
  have hsum_pos : 0 < frobPairNorm V₀ ^ 2 + frobPairNorm Vbar₀ ^ 2 :=
    hV.elim (fun h0 ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _))
      (fun h1 ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1))
  rw [stabilityLimitC0_apply]
  exact ⟨mul_pos (div_pos zero_lt_two (Real.sqrt_pos.mpr hε.1)) (Real.sqrt_pos.mpr hsum_pos),
    add_pos_of_nonneg_of_pos hterm1_nn
      (mul_pos (div_pos (mul_pos hb₁_pos (Real.exp_pos _)) hden_pos) (Real.exp_pos _))⟩

/-- Parameterized uniform-in-time stability theorem for the forward-Euler discrete Motsch–Tadmor
model: for any `ε ∈ (0, 1)` and `C ∈ (0, 1]`, there exists a step threshold `h₀ > 0` independent
of the initial data and step index `n` such that for all `h ∈ (0, h₀)`, all pairs of trajectories
satisfying `(ℱ1)–(ℱ2)`, and all `n : ℕ`, the combined position and velocity shape discrepancies
remain bounded by their initial sum plus `C(n, h)`. -/
theorem discreteMT_uniform_stability_explicit [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ C ε : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ)
    (hC : C ∈ Set.Ioc 0 1) (hε : ε ∈ Set.Ioo 0 1) :
    ∃ h₀ > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 h₀ →
      ∀ {X V Xbar Vbar : ℕ → ParticleEnsemble N d},
        IsDiscreteMTSol a κ h X V → IsDiscreteMTSol a κ h Xbar Vbar →
        max (frobPairNorm (X 0)) (frobPairNorm (Xbar 0)) < flockingThreshold c₁ c₂ Lₐ N →
        frobPairNorm (V 0) <
          κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s →
        frobPairNorm (Vbar 0) <
          κ * ∫ s in frobPairNorm (Xbar 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s →
        ∀ n : ℕ,
          0 ≤ stabilityErrorC c₁ c₂ Lₐ κ C N (V 0) (Vbar 0) ε n h ∧
          (frobPairNorm (V 0) ≠ 0 ∨ frobPairNorm (Vbar 0) ≠ 0 →
            0 < stabilityLimitC0 (V 0) (Vbar 0) ε ∧
              0 < stabilityErrorC c₁ c₂ Lₐ κ C N (V 0) (Vbar 0) ε n h) ∧
          frobPairDiffNorm (X n) (Xbar n) + frobPairDiffNorm (V n) (Vbar n) ≤
            frobPairDiffNorm (X 0) (Xbar 0) + frobPairDiffNorm (V 0) (Vbar 0) +
              stabilityErrorC c₁ c₂ Lₐ κ C N (V 0) (Vbar 0) ε n h := by
  obtain ⟨h₁, hh₁_pos, hh₁_spec⟩ := exists_step_threshold_of_eps N ha hκ hC hε
  refine ⟨min ε h₁, lt_min hε.1 hh₁_pos,
    fun {h} hh {X V Xbar Vbar} hsol hsol_bar hx0 hv0 hvbar0 n ↦ ?_⟩
  obtain ⟨hh_step, hexp⟩ := hh₁_spec hh.1 (hh.2.trans_le (min_le_right _ _))
  have hx_bd := discreteMT_pos_discrepancy_bound ha hκ hh.1 hh_step hC hε hexp
    hsol hsol_bar hx0 hv0 hvbar0 n
  have hv_bd := discreteMT_vel_discrepancy_decay_of_lt ha hκ hh.1 hh_step hC hε hexp
    hsol hsol_bar hx0 hv0 hvbar0 n
  have hconv : (h / ε) * (1 - (1 - ε) ^ n) + (1 - ε) ^ n ≤ 1 := by
    have hpow := pow_le_one₀ (sub_nonneg.mpr hε.2.le) (by linarith [hε.1] : 1 - ε ≤ 1) (n := n)
    have hdiv := ((div_lt_one hε.1).mpr (hh.2.trans_le (min_le_left _ _))).le
    nlinarith [mul_le_mul_of_nonneg_right hdiv (sub_nonneg.mpr hpow)]
  obtain ⟨herr_nn, herr_pos⟩ :=
    stabilityErrorC_nonneg_and_pos ha hκ hh.1 hC hε hexp (V 0) (Vbar 0) n
  have hV_comb : (h * ((1 - (1 - ε) ^ n) / ε) + (1 - ε) ^ n) *
      frobPairDiffNorm (V 0) (Vbar 0) ≤ frobPairDiffNorm (V 0) (Vbar 0) := by
    rw [show h * ((1 - (1 - ε) ^ n) / ε) + (1 - ε) ^ n =
      (h / ε) * (1 - (1 - ε) ^ n) + (1 - ε) ^ n by ring]
    exact mul_le_of_le_one_left (frobPairDiffNorm_nonneg _ _) hconv
  refine ⟨herr_nn, herr_pos, ?_⟩; rw [stabilityErrorC_apply]; linarith

/-- Uniform-in-time stability theorem for the forward-Euler discrete Motsch–Tadmor model
(specialized to `ε = 1 / 2` and `C = 1`): there exists `h₀ > 0` independent of initial data and
time index `n` such that for all `h ∈ (0, h₀)`, all solution pairs satisfying `(ℱ1)–(ℱ2)`, and all
`n : ℕ`, the explicit error `C(n, h)` converges to `C₀` (depending only on `V(0)` and `V̄(0)`) as
`h → 0⁺`, is strictly positive whenever at least one initial velocity ensemble is non-constant,
and uniformly bounds the total position-and-velocity shape discrepancy growth. -/
theorem discreteMT_uniform_stability [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) :
    ∃ h₀ > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 h₀ →
      ∀ {X V Xbar Vbar : ℕ → ParticleEnsemble N d},
        IsDiscreteMTSol a κ h X V → IsDiscreteMTSol a κ h Xbar Vbar →
        max (frobPairNorm (X 0)) (frobPairNorm (Xbar 0)) < flockingThreshold c₁ c₂ Lₐ N →
        frobPairNorm (V 0) <
          κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s →
        frobPairNorm (Vbar 0) <
          κ * ∫ s in frobPairNorm (Xbar 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s →
        let C₀ : ℝ := stabilityLimitC0 (V 0) (Vbar 0) (1 / 2)
        let C : ℕ → ℝ → ℝ := stabilityErrorC c₁ c₂ Lₐ κ 1 N (V 0) (Vbar 0) (1 / 2)
        ∀ n : ℕ,
          0 ≤ C n h ∧ 0 ≤ C₀ ∧
          (frobPairNorm (V 0) ≠ 0 ∨ frobPairNorm (Vbar 0) ≠ 0 → 0 < C₀ ∧ 0 < C n h) ∧
          Tendsto (fun h' : ℝ ↦ C n h') (𝓝[>] 0) (𝓝 C₀) ∧
          frobPairDiffNorm (X n) (Xbar n) + frobPairDiffNorm (V n) (Vbar n) ≤
            frobPairDiffNorm (X 0) (Xbar 0) + frobPairDiffNorm (V 0) (Vbar 0) + C n h := by
  have hC1 : (1 : ℝ) ∈ Set.Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have hε_half : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨h₀, hh₀_pos, hh₀_spec⟩ :=
    discreteMT_uniform_stability_explicit (N := N) (d := d) ha hκ hC1 hε_half
  refine ⟨h₀, hh₀_pos, ?_⟩
  intro h hh X V Xbar Vbar hsol hsol_bar hx0 hv0 hvbar0 C₀ C n
  obtain ⟨herr_nn, herr_pos, hbd⟩ := hh₀_spec hh hsol hsol_bar hx0 hv0 hvbar0 n
  exact ⟨herr_nn, by dsimp [C₀]; rw [stabilityLimitC0_apply]; positivity, herr_pos,
    tendsto_stabilityErrorC c₁ c₂ Lₐ κ N (V 0) (Vbar 0) hε_half hC1 n, hbd⟩

/-- Unconditional strictly-positive-error form of `discreteMT_uniform_stability`: adding `δ = 1`
when both initial velocity ensembles are constant yields `0 < C n h` and `0 < C₀` depending only
on `V 0` and `Vbar 0`, `C n h → C₀` as `h → 0⁺`, and the uniform stability inequality. -/
theorem discreteMT_uniform_stability_pos [NeZero N] {a : ℝ → ℝ} {c₁ c₂ Lₐ κ : ℝ}
    (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ) :
    ∃ h₀ > 0, ∀ {h : ℝ}, h ∈ Set.Ioo 0 h₀ →
      ∀ {X V Xbar Vbar : ℕ → ParticleEnsemble N d},
        IsDiscreteMTSol a κ h X V → IsDiscreteMTSol a κ h Xbar Vbar →
        max (frobPairNorm (X 0)) (frobPairNorm (Xbar 0)) < flockingThreshold c₁ c₂ Lₐ N →
        frobPairNorm (V 0) <
          κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s →
        frobPairNorm (Vbar 0) <
          κ * ∫ s in frobPairNorm (Xbar 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s →
        let δ : ℝ := if frobPairNorm (V 0) = 0 ∧ frobPairNorm (Vbar 0) = 0 then 1 else 0
        let C₀ : ℝ := stabilityLimitC0 (V 0) (Vbar 0) (1 / 2) + δ
        let C : ℕ → ℝ → ℝ :=
          fun n h' ↦ stabilityErrorC c₁ c₂ Lₐ κ 1 N (V 0) (Vbar 0) (1 / 2) n h' + δ
        ∀ n : ℕ,
          0 < C n h ∧ 0 < C₀ ∧ Tendsto (fun h' : ℝ ↦ C n h') (𝓝[>] 0) (𝓝 C₀) ∧
          frobPairDiffNorm (X n) (Xbar n) + frobPairDiffNorm (V n) (Vbar n) ≤
            frobPairDiffNorm (X 0) (Xbar 0) + frobPairDiffNorm (V 0) (Vbar 0) + C n h := by
  obtain ⟨h₀, hh₀_pos, hh₀_spec⟩ := discreteMT_uniform_stability (N := N) (d := d) ha hκ
  refine ⟨h₀, hh₀_pos, ?_⟩
  intro h hh X V Xbar Vbar hsol hsol_bar hx0 hv0 hvbar0 δ C₀ C n
  obtain ⟨hC_nn, hC₀_nn, hpos, htend, hbd⟩ := hh₀_spec hh hsol hsol_bar hx0 hv0 hvbar0 n
  have hC_pos : 0 < C n h := by
    by_cases hV : frobPairNorm (V 0) = 0 ∧ frobPairNorm (Vbar 0) = 0
    · dsimp [C, δ]; split_ifs; linarith
    · dsimp [C, δ]; split_ifs; rw [not_and_or] at hV; linarith [(hpos hV).2]
  have hC₀_pos : 0 < C₀ := by
    by_cases hV : frobPairNorm (V 0) = 0 ∧ frobPairNorm (Vbar 0) = 0
    · dsimp [C₀, δ]; split_ifs; linarith
    · dsimp [C₀, δ]; split_ifs; rw [not_and_or] at hV; linarith [(hpos hV).1]
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; split_ifs <;> norm_num
  exact ⟨hC_pos, hC₀_pos, htend.add tendsto_const_nhds, by dsimp [C]; linarith⟩

private lemma isMTKernel_tent : IsMTKernel (fun r : ℝ ↦ max 1 (2 - max r 0)) 1 2 1 := by
  refine ⟨zero_lt_one, zero_lt_two, zero_lt_one, fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  · rw [max_eq_left hr]; exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  · rw [max_eq_left hr₁, max_eq_left hr₂]
    cases le_total (2 - r₁) 1 <;> cases le_total (2 - r₂) 1
    · rw [max_eq_left ‹2 - r₁ ≤ 1›, max_eq_left ‹2 - r₂ ≤ 1›, sub_self, abs_zero]
      exact mul_nonneg zero_le_one (abs_nonneg _)
    · rw [max_eq_left ‹2 - r₁ ≤ 1›, max_eq_right ‹1 ≤ 2 - r₂›, abs_le]
      constructor <;> cases le_total r₁ r₂ <;>
        simp only [abs_of_nonneg (sub_nonneg.mpr ‹_›), abs_of_nonpos (sub_nonpos.mpr ‹_›)] <;>
        linarith
    · rw [max_eq_right ‹1 ≤ 2 - r₁›, max_eq_left ‹2 - r₂ ≤ 1›, abs_le]
      constructor <;> cases le_total r₁ r₂ <;>
        simp only [abs_of_nonneg (sub_nonneg.mpr ‹_›), abs_of_nonpos (sub_nonpos.mpr ‹_›)] <;>
        linarith
    · rw [max_eq_right ‹1 ≤ 2 - r₁›, max_eq_right ‹1 ≤ 2 - r₂›,
        show (2 - r₁) - (2 - r₂) = -(r₁ - r₂) by ring, abs_neg]; linarith

/-- Existence of a concrete pair of distinct three-particle planar initial configurations and
non-constant velocities under a non-constant Lipschitz communication kernel `IsMTKernel a 1 2 1`
jointly satisfying the stability hypotheses `(ℱ1)–(ℱ2)` together with strict positivity of all
initial shape norms and discrepancies. -/
theorem exists_nondegenerate_stability_pair :
    ∃ (a : ℝ → ℝ) (κ : ℝ) (X₀ V₀ Xbar₀ Vbar₀ : ParticleEnsemble 3 2),
      IsMTKernel a 1 2 1 ∧ a 0 ≠ a 1 ∧ 0 < κ ∧
      0 < frobPairDiffNorm X₀ Xbar₀ ∧ 0 < frobPairDiffNorm V₀ Vbar₀ ∧
      0 < frobPairNorm V₀ ∧ 0 < frobPairNorm Vbar₀ ∧
      max (frobPairNorm X₀) (frobPairNorm Xbar₀) < flockingThreshold 1 2 1 3 ∧
      frobPairNorm V₀ <
        κ * ∫ s in frobPairNorm X₀..flockingThreshold 1 2 1 3, psiDecay 1 2 1 3 s ∧
      frobPairNorm Vbar₀ <
        κ * ∫ s in frobPairNorm Xbar₀..flockingThreshold 1 2 1 3, psiDecay 1 2 1 3 s := by
  let a : ℝ → ℝ := fun r ↦ max 1 (2 - max r 0)
  let p2 : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x y ↦ WithLp.toLp 2 (fun k : Fin 2 ↦ if k = 0 then x else y)
  let mk3 : EuclideanSpace ℝ (Fin 2) → ParticleEnsemble 3 2 :=
    fun u ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then u else 0)
  have hfrob_mk3 : ∀ u : EuclideanSpace ℝ (Fin 2), frobPairNorm (mk3 u) = 2 * ‖u‖ := fun u ↦ by
    have hsq : frobPairNorm (mk3 u) ^ 2 = (2 * ‖u‖) ^ 2 := by
      rw [frobPairNorm_sq, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, mk3, Fin.isValue, ↓reduceIte,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        sub_self, sub_zero, zero_sub, norm_zero, norm_neg]; ring
    exact le_antisymm (le_of_sq_le_sq hsq.le (by positivity))
      (le_of_sq_le_sq hsq.ge (frobPairNorm_nonneg _))
  have hnorm_p2 : ∀ x y r : ℝ, 0 ≤ r → x ^ 2 + y ^ 2 = r ^ 2 → ‖p2 x y‖ = r :=
    fun x y r hr hxy ↦ by
      have hsq : ‖p2 x y‖ ^ 2 = r ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simpa [p2] using hxy
      exact le_antisymm (le_of_sq_le_sq hsq.le hr) (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  let X₀ : ParticleEnsemble 3 2 := mk3 (p2 (1 / 48) 0)
  let Xbar₀ : ParticleEnsemble 3 2 := mk3 (p2 0 (1 / 48))
  let V₀ : ParticleEnsemble 3 2 := mk3 (p2 1 0)
  let Vbar₀ : ParticleEnsemble 3 2 := mk3 (p2 0 1)
  have hX₀ : frobPairNorm X₀ = 1 / 24 := by
    rw [hfrob_mk3, hnorm_p2 (1 / 48) 0 (1 / 48) (by norm_num) (by norm_num)]; norm_num
  have hXbar₀ : frobPairNorm Xbar₀ = 1 / 24 := by
    rw [hfrob_mk3, hnorm_p2 0 (1 / 48) (1 / 48) (by norm_num) (by norm_num)]; norm_num
  have hV₀ : frobPairNorm V₀ = 2 := by
    rw [hfrob_mk3, hnorm_p2 1 0 1 zero_le_one (by norm_num)]; norm_num
  have hVbar₀ : frobPairNorm Vbar₀ = 2 := by
    rw [hfrob_mk3, hnorm_p2 0 1 1 zero_le_one (by norm_num)]; norm_num
  have hM : flockingThreshold 1 2 1 3 = 1 / 12 := by
    rw [flockingThreshold_def, phiLip_def]; norm_num
  have hint : ∫ s in (1 / 24 : ℝ)..(1 / 12 : ℝ), psiDecay 1 2 1 3 s = 13 / 384 := by
    rw [integral_psiDecay_eq, phiLip_def]; norm_num
  have hdiff_pos : ∀ x : ℝ, x ≠ 0 →
      0 < frobPairDiffNorm (mk3 (p2 x 0)) (mk3 (p2 0 x)) := fun x hx ↦ by
    refine lt_of_le_of_ne (frobPairDiffNorm_nonneg _ _) (Ne.symm fun h0 ↦ hx ?_)
    have hc0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
      ((frobPairDiffNorm_eq_zero_iff (mk3 (p2 x 0)) (mk3 (p2 0 x))).mp h0 2 0)
    simp only [mk3, p2, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte,
      show (0 : Fin 3) ≠ 2 by decide, sub_zero] at hc0
    exact hc0
  exact ⟨a, 100, X₀, V₀, Xbar₀, Vbar₀, isMTKernel_tent, by norm_num [a], by norm_num,
    hdiff_pos (1 / 48) (by norm_num), hdiff_pos 1 one_ne_zero,
    by rw [hV₀]; norm_num, by rw [hVbar₀]; norm_num, by rw [hX₀, hXbar₀, hM]; norm_num,
    by rw [hX₀, hV₀, hM, hint]; norm_num, by rw [hXbar₀, hVbar₀, hM, hint]; norm_num⟩

end UniformStabilityTheorem

end Papers.arxiv_2408_10213
