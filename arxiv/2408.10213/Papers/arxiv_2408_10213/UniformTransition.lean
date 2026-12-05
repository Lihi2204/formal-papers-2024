module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seung-Yeal Ha, Franca Hoffmann, Dohyeon Kim, and Wook Yoon, "Mono-cluster flocking and
uniform-in-time stability of the discrete Motsch-Tadmor model", arXiv:2408.10213,
https://arxiv.org/abs/2408.10213. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_10213/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2408_10213.ContinuousFlocking
public import Papers.arxiv_2408_10213.DiscreteFlocking
public import Papers.arxiv_2408_10213.FiniteTimeTransition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Uniform-in-Time Discrete-to-Continuous Transition and Power-Law Kernel Instantiation

This module formalizes the uniform-in-time discrete-to-continuous transition theory for the
forward-Euler Motsch–Tadmor model and the Cucker–Smale-type power-law communication kernel under
standard Lean axioms.

## Main declarations

- `IsUniformInTimeTransition`, `isUniformInTimeTransition_iff_limsup`: uniform-in-time transition
  predicate guarding supremum and `Filter.limsup` boundedness on `(0, ∞)`.
- `uniformTransitionConst`, `discreteMT_pos_discrepancy_uniform_le`: explicit constant
  `(N / κ) * (4 / 3 + c₂ / c₁)` and uniform-in-time position shape-discrepancy bound.
- `discreteMT_vel_uniform_transition_eps`, `discreteMT_vel_uniform_tendsto_zero`,
  `discreteMT_uniform_time_transition`, `discreteMT_uniform_time_transition_discreteMTSol`:
  uniform-in-time velocity convergence and full uniform-in-time transition theorems.
- `sec5Kernel`, `sec5InflectionPoint`, `sec5LipConst`, `hasDerivAt_sec5Kernel`,
  `hasDerivAt_sec5Kernel_deriv`, `sec5Kernel_deriv2_zero_iff`, `sec5Kernel_deriv2_lt_zero_iff`,
  `sec5Kernel_deriv2_gt_zero_iff`, `abs_sec5Kernel_deriv_le`, `isMTKernel_sec5Kernel`,
  `flockingThreshold_sec5Kernel_eq`: power-law kernel calculus, sharp Lipschitz constant,
  `IsMTKernel`, and explicit flocking threshold.
- `exists_nondegenerate_sec5_flocking_and_transition`: concrete 3-particle 2D configuration with
  pairwise distinct positions and velocities satisfying all flocking and transition hypotheses.

## Source correspondence

- `main.tex` (`arXiv:2408.10213`):
  - Section 3.3, Definition 3.8 and Theorem 3.12.
  - Section 5 (`\label{sec:5}`, lines 1445–1466).

## Formalization Notes

None. (In Section 5, line 1460 prints `a''(s) < 0` for `s > s*` instead of `a''(s) > 0`;
the global bound `|a'(s)| ≤ Lₐ` holds as stated via `sec5Kernel_deriv2_lt_zero_iff` and
`sec5Kernel_deriv2_gt_zero_iff`.)
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2408_10213

/-! ### 1. Uniform-in-Time Discrete-to-Continuous Transition -/

/-- Uniform-in-time convergence of a step-size-indexed family `(X_h, V_h)` of discrete trajectories
to a continuous trajectory `(X, V)` with asymptotic shape-discrepancy bound `C ≥ 0`, including
explicit `BddAbove` and `Filter.IsBoundedUnder` guards on `(0, ∞)`. -/
def IsUniformInTimeTransition {N d : ℕ}
    (X_h V_h : ℝ → ℕ → ParticleEnsemble N d) (X V : ℝ → ParticleEnsemble N d) (C : ℝ) : Prop :=
  0 ≤ C ∧
  (∀ᶠ h in 𝓝[>] (0 : ℝ),
    BddAbove (Set.range (fun n : ℕ ↦ frobPairDiffNorm (X_h h n) (X ((n : ℝ) * h))))) ∧
  Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
    (fun h : ℝ ↦ ⨆ n : ℕ, frobPairDiffNorm (X_h h n) (X ((n : ℝ) * h))) ∧
  Filter.limsup (fun h : ℝ ↦ ⨆ n : ℕ, frobPairDiffNorm (X_h h n) (X ((n : ℝ) * h)))
    (𝓝[>] (0 : ℝ)) ≤ C ∧
  (∀ᶠ h in 𝓝[>] (0 : ℝ), BddAbove (Set.range (fun n : ℕ ↦ ‖V_h h n - V ((n : ℝ) * h)‖))) ∧
  Tendsto (fun h : ℝ ↦ ⨆ n : ℕ, ‖V_h h n - V ((n : ℝ) * h)‖) (𝓝[>] (0 : ℝ)) (𝓝 0)

lemma isUniformInTimeTransition_def {N d : ℕ} :
    IsUniformInTimeTransition (N := N) (d := d) = fun X_h V_h X V C ↦ 0 ≤ C ∧
      (∀ᶠ h in 𝓝[>] (0 : ℝ),
        BddAbove (Set.range (fun n : ℕ ↦ frobPairDiffNorm (X_h h n) (X ((n : ℝ) * h))))) ∧
      Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
        (fun h : ℝ ↦ ⨆ n : ℕ, frobPairDiffNorm (X_h h n) (X ((n : ℝ) * h))) ∧
      Filter.limsup (fun h : ℝ ↦ ⨆ n : ℕ, frobPairDiffNorm (X_h h n) (X ((n : ℝ) * h)))
        (𝓝[>] (0 : ℝ)) ≤ C ∧
      (∀ᶠ h in 𝓝[>] (0 : ℝ), BddAbove (Set.range (fun n : ℕ ↦ ‖V_h h n - V ((n : ℝ) * h)‖))) ∧
      Tendsto (fun h : ℝ ↦ ⨆ n : ℕ, ‖V_h h n - V ((n : ℝ) * h)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by rfl

@[simp, grind =]
lemma isUniformInTimeTransition_iff {N d : ℕ} {X_h V_h : ℝ → ℕ → ParticleEnsemble N d}
    {X V : ℝ → ParticleEnsemble N d} {C : ℝ} :
    IsUniformInTimeTransition X_h V_h X V C ↔ 0 ≤ C ∧
      (∀ᶠ h in 𝓝[>] (0 : ℝ),
        BddAbove (Set.range (fun n : ℕ ↦ frobPairDiffNorm (X_h h n) (X ((n : ℝ) * h))))) ∧
      Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
        (fun h : ℝ ↦ ⨆ n : ℕ, frobPairDiffNorm (X_h h n) (X ((n : ℝ) * h))) ∧
      Filter.limsup (fun h : ℝ ↦ ⨆ n : ℕ, frobPairDiffNorm (X_h h n) (X ((n : ℝ) * h)))
        (𝓝[>] (0 : ℝ)) ≤ C ∧
      (∀ᶠ h in 𝓝[>] (0 : ℝ), BddAbove (Set.range (fun n : ℕ ↦ ‖V_h h n - V ((n : ℝ) * h)‖))) ∧
      Tendsto (fun h : ℝ ↦ ⨆ n : ℕ, ‖V_h h n - V ((n : ℝ) * h)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by rfl

/-- Equivalence of `IsUniformInTimeTransition` with the `Filter.limsup = 0` formulation for the
uniform-in-time velocity error. -/
theorem isUniformInTimeTransition_iff_limsup {N d : ℕ} {X_h V_h : ℝ → ℕ → ParticleEnsemble N d}
    {X V : ℝ → ParticleEnsemble N d} {C : ℝ} :
    IsUniformInTimeTransition X_h V_h X V C ↔ 0 ≤ C ∧
      (∀ᶠ h in 𝓝[>] (0 : ℝ),
        BddAbove (Set.range (fun n : ℕ ↦ frobPairDiffNorm (X_h h n) (X ((n : ℝ) * h))))) ∧
      Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
        (fun h : ℝ ↦ ⨆ n : ℕ, frobPairDiffNorm (X_h h n) (X ((n : ℝ) * h))) ∧
      Filter.limsup (fun h : ℝ ↦ ⨆ n : ℕ, frobPairDiffNorm (X_h h n) (X ((n : ℝ) * h)))
        (𝓝[>] (0 : ℝ)) ≤ C ∧
      (∀ᶠ h in 𝓝[>] (0 : ℝ), BddAbove (Set.range (fun n : ℕ ↦ ‖V_h h n - V ((n : ℝ) * h)‖))) ∧
      Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
        (fun h : ℝ ↦ ⨆ n : ℕ, ‖V_h h n - V ((n : ℝ) * h)‖) ∧
      Filter.limsup (fun h : ℝ ↦ ⨆ n : ℕ, ‖V_h h n - V ((n : ℝ) * h)‖) (𝓝[>] (0 : ℝ)) = 0 := by
  rw [isUniformInTimeTransition_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun hbdd_v ↦ ?_
  let u : ℝ → ℝ := fun h ↦ ⨆ n : ℕ, ‖V_h h n - V ((n : ℝ) * h)‖
  change Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 0) ↔
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) u ∧ Filter.limsup u (𝓝[>] (0 : ℝ)) = 0
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  refine ⟨fun ht ↦ ⟨ht.isBoundedUnder_le, ht.limsup_eq⟩, fun ⟨hbdd_u, hsup⟩ ↦ ?_⟩
  have hnn : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ u h :=
    hbdd_v.mono fun _ hh ↦ (norm_nonneg _).trans (le_ciSup hh 0)
  exact tendsto_order.mpr ⟨fun _ hb ↦ hnn.mono fun _ hh ↦ hb.trans_le hh,
    fun _ hb ↦ Filter.eventually_lt_of_limsup_lt (hsup.trans_lt hb) hbdd_u⟩

/-- Explicit uniform-in-time position shape-discrepancy constant
`((N : ℝ) / κ) * (4 / 3 + c₂ / c₁)`. -/
noncomputable def uniformTransitionConst (κ c₁ c₂ : ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ) / κ) * (4 / 3 + c₂ / c₁)

lemma uniformTransitionConst_def :
    uniformTransitionConst = fun (κ c₁ c₂ : ℝ) (N : ℕ) ↦ ((N : ℝ) / κ) * (4 / 3 + c₂ / c₁) := by
  rfl

@[simp, grind =]
lemma uniformTransitionConst_apply (κ c₁ c₂ : ℝ) (N : ℕ) :
    uniformTransitionConst κ c₁ c₂ N = ((N : ℝ) / κ) * (4 / 3 + c₂ / c₁) := by rfl

/-- Non-negativity of `uniformTransitionConst` for non-negative parameters. -/
theorem uniformTransitionConst_nonneg {κ c₁ c₂ : ℝ} (hκ : 0 ≤ κ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (N : ℕ) : 0 ≤ uniformTransitionConst κ c₁ c₂ N := by
  rw [uniformTransitionConst_apply]; positivity

/-- Strict positivity of `uniformTransitionConst` for `N ≥ 1` and `κ, c₁, c₂ > 0`. -/
theorem uniformTransitionConst_pos {N : ℕ} [NeZero N] {κ c₁ c₂ : ℝ}
    (hκ : 0 < κ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    0 < uniformTransitionConst κ c₁ c₂ N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [uniformTransitionConst_apply]; positivity

private noncomputable def pairDiffLM {N d : ℕ} :
    ParticleEnsemble N d →ₗ[ℝ] PiLp 2 (fun _ : Fin N × Fin N ↦ EuclideanSpace ℝ (Fin d)) where
  toFun A := WithLp.toLp 2 (fun p : Fin N × Fin N ↦ A p.1 - A p.2)
  map_add' _ _ := by ext p k; simp only [PiLp.add_apply, PiLp.sub_apply]; ring
  map_smul' _ _ := by
    ext p k; simp only [PiLp.smul_apply, PiLp.sub_apply, RingHom.id_apply]; ring

private lemma frobPairNorm_eq_norm_pairDiffLM {N d : ℕ} (A : ParticleEnsemble N d) :
    frobPairNorm A = ‖pairDiffLM A‖ := by
  have hsq : frobPairNorm A ^ 2 = ‖pairDiffLM A‖ ^ 2 := by
    rw [frobPairNorm_sq, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]; rfl
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.ge (frobPairNorm_nonneg A))

private lemma mul_sum_one_sub_pow_le_one {r : ℝ} (hr₁ : r ≤ 1) (n : ℕ) :
    r * ∑ k ∈ Finset.range n, (1 - r) ^ k ≤ 1 := by
  have heq : r * ∑ k ∈ Finset.range n, (1 - r) ^ k = 1 - (1 - r) ^ n := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [heq]; linarith [pow_nonneg (sub_nonneg.mpr hr₁) n]

/-- Uniform-in-`n` position shape-discrepancy bound between a discrete Motsch–Tadmor trajectory
`(X_d, V_d)` and a continuous Motsch–Tadmor trajectory `(X, V)` sharing initial data `(X 0, V 0)`
under the discrete mono-cluster flocking initial condition. -/
theorem discreteMT_pos_discrepancy_uniform_le {N d : ℕ} [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ h : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ)
    (hh₀ : 0 < h) (hh₁ : h < min 1 (1 / κ))
    {X V : ℝ → ParticleEnsemble N d} (hcont : IsContinuousMTSol a κ X V)
    {X_d V_d : ℕ → ParticleEnsemble N d} (hdisc : IsDiscreteMTSol a κ h X_d V_d)
    (hX0 : X_d 0 = X 0) (hV0 : V_d 0 = V 0)
    (hx0 : frobPairNorm (X 0) < flockingThreshold c₁ c₂ Lₐ N)
    (hv0 : frobPairNorm (V 0) <
      κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    (n : ℕ) :
    frobPairDiffNorm (X_d n) (X ((n : ℝ) * h)) ≤
      uniformTransitionConst κ c₁ c₂ N * diamEnsemble (V 0) := by
  set M : ℝ := flockingThreshold c₁ c₂ Lₐ N
  have hhκ_lt : h * κ < 1 := (lt_div_iff₀ hκ).mp (hh₁.trans_le (min_le_right _ _))
  have hx_bound : ∀ k : ℕ, frobPairNorm (X_d k) ≤ M :=
    (discreteMT_flocking_sharp ha hκ hh₀ hh₁ hdisc (hX0 ▸ hx0) (hX0 ▸ hV0 ▸ hv0)
      ⟨zero_lt_one, le_rfl⟩).1.2.2
  have hψM : psiDecay c₁ c₂ Lₐ N M = 3 / 4 :=
    psiDecay_flockingThreshold ha.c₁_pos ha.c₂_pos ha.Lₐ_pos
  set r : ℝ := (3 / 4) * h * κ
  have hr_le1 : r ≤ 1 := by dsimp [r]; linarith
  have hv_pow : ∀ k : ℕ, frobPairNorm (V_d k) ≤ (1 - r) ^ k * frobPairNorm (V 0) := fun k ↦ by
    induction k with
    | zero => simp [hV0]
    | succ m ih =>
      have hstep := (discreteMT_delta_recurrence ha hh₀.le hκ.le hhκ_lt.le hdisc m).2
      have hpsi_ge : (3 / 4 : ℝ) ≤ psiDecay c₁ c₂ Lₐ N (frobPairNorm (X_d m)) :=
        hψM ▸ (psiDecay_strictAnti ha.c₁_pos ha.c₂_pos ha.Lₐ_pos).antitone (hx_bound m)
      have hfac_le : 1 - h * κ * psiDecay c₁ c₂ Lₐ N (frobPairNorm (X_d m)) ≤ 1 - r := by
        have hmul := mul_le_mul_of_nonneg_left hpsi_ge (mul_nonneg hh₀.le hκ.le)
        exact sub_le_sub_left ((show r = h * κ * (3 / 4) by dsimp [r]; ring) ▸ hmul) 1
      exact hstep.trans ((mul_le_mul_of_nonneg_right hfac_le (frobPairNorm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hr_le1)).trans_eq (by rw [pow_succ']; ring)))
  have hdisc_diff : ∀ m : ℕ, X_d m - X_d 0 = h • ∑ k ∈ Finset.range m, V_d k := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih => rw [(hdisc k).1, Finset.sum_range_succ, smul_add, ← ih]; abel
  have hdisc_part :
      frobPairNorm (X_d n - X_d 0) ≤ ((N : ℝ) / κ) * (4 / 3) * diamEnsemble (V 0) := by
    have hsum_r : h * ∑ k ∈ Finset.range n, (1 - r) ^ k ≤ 4 / (3 * κ) := by
      have h2 := mul_le_mul_of_nonneg_left (mul_sum_one_sub_pow_le_one hr_le1 n)
        (show 0 ≤ 4 / (3 * κ) by positivity)
      have hid : (4 / (3 * κ)) * (r * ∑ k ∈ Finset.range n, (1 - r) ^ k) =
          h * ∑ k ∈ Finset.range n, (1 - r) ^ k := by dsimp [r]; field_simp [hκ.ne']
      linarith
    calc frobPairNorm (X_d n - X_d 0)
        ≤ h * ∑ k ∈ Finset.range n, frobPairNorm (V_d k) := by
          rw [hdisc_diff n, frobPairNorm_eq_norm_pairDiffLM, map_smul, map_sum, norm_smul,
            Real.norm_of_nonneg hh₀.le]
          simpa only [← frobPairNorm_eq_norm_pairDiffLM] using mul_le_mul_of_nonneg_left
            (norm_sum_le (Finset.range n) (fun k ↦ pairDiffLM (V_d k))) hh₀.le
      _ ≤ (h * ∑ k ∈ Finset.range n, (1 - r) ^ k) * frobPairNorm (V 0) := by
          rw [mul_assoc, Finset.sum_mul]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hv_pow k) hh₀.le
      _ ≤ (4 / (3 * κ)) * ((N : ℝ) * diamEnsemble (V 0)) :=
          (mul_le_mul_of_nonneg_right hsum_r (frobPairNorm_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (frobPairNorm_le_mul_diamEnsemble (V 0)) (by positivity))
      _ = ((N : ℝ) / κ) * (4 / 3) * diamEnsemble (V 0) := by ring
  set t : ℝ := (n : ℝ) * h
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg n) hh₀.le
  set rate : ℝ := κ * (c₁ / c₂)
  have hrate : 0 < rate := mul_pos hκ (div_pos ha.c₁_pos ha.c₂_pos)
  have hv_cont := (continuousMT_flocking_of_isMTKernel ha hκ hcont).1
  have hcont_diam : diamEnsemble (X t - X 0) ≤ (c₂ / (κ * c₁)) * diamEnsemble (V 0) := by
    rw [diamEnsemble_def]
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    have hV_int : ∀ k : Fin N, IntervalIntegrable (fun τ ↦ V τ k) volume 0 t := fun k ↦
      (Set.uIcc_of_le ht ▸ (continuousMT_vel_coord_continuousOn hcont k).mono
        Icc_subset_Ici_self).intervalIntegrable
    have hsub_int : (X t - X 0) p.1 - (X t - X 0) p.2 = ∫ τ in (0 : ℝ)..t, (V τ p.1 - V τ p.2) := by
      rw [intervalIntegral.integral_sub (hV_int p.1) (hV_int p.2),
        intervalIntegral_vel_eq_sub hcont le_rfl ht p.1,
        intervalIntegral_vel_eq_sub hcont le_rfl ht p.2]; simp only [PiLp.sub_apply]
    have hnorm_int : IntervalIntegrable (fun τ ↦ ‖V τ p.1 - V τ p.2‖) volume 0 t :=
      (Set.uIcc_of_le ht ▸ (((continuousMT_vel_coord_continuousOn hcont p.1).sub
        (continuousMT_vel_coord_continuousOn hcont p.2)).mono
        Icc_subset_Ici_self).norm).intervalIntegrable
    have hexp_int : IntervalIntegrable (fun τ ↦ diamEnsemble (V 0) * Real.exp (-rate * τ))
        volume 0 t :=
      (Continuous.continuousOn (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on ht hnorm_int hexp_int fun τ hτ ↦
      (norm_sub_le_diamEnsemble (V τ) p.1 p.2).trans
        ((hv_cont τ hτ.1).trans_eq (by dsimp [rate]; ring_nf))
    have h_int_exp : ∫ τ in (0 : ℝ)..t, diamEnsemble (V 0) * Real.exp (-rate * τ) =
        (diamEnsemble (V 0) / rate) * (1 - Real.exp (-rate * t)) := by
      have hderiv_F : ∀ τ ∈ Set.uIcc 0 t,
          HasDerivAt (fun s ↦ -(diamEnsemble (V 0) / rate) * Real.exp (-rate * s))
            (diamEnsemble (V 0) * Real.exp (-rate * τ)) τ := fun τ _ ↦
        (((hasDerivAt_id' τ).const_mul (-rate)).exp.const_mul
          (-(diamEnsemble (V 0) / rate))).congr_deriv (by field_simp [hrate.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F hexp_int, mul_zero,
        Real.exp_zero]; ring
    have h_le_c : (diamEnsemble (V 0) / rate) * (1 - Real.exp (-rate * t)) ≤
        (c₂ / (κ * c₁)) * diamEnsemble (V 0) := by
      rw [show diamEnsemble (V 0) / rate = (c₂ / (κ * c₁)) * diamEnsemble (V 0) by
        dsimp [rate]; field_simp [hκ.ne', ha.c₁_pos.ne', ha.c₂_pos.ne']]
      exact mul_le_of_le_one_right (mul_nonneg (div_nonneg ha.c₂_pos.le
        (mul_pos hκ ha.c₁_pos).le) (diamEnsemble_nonneg (V 0)))
        (by linarith [Real.exp_pos (-rate * t)])
    rw [hsub_int]
    exact (intervalIntegral.norm_integral_le_integral_norm ht).trans
      ((hmono.trans_eq h_int_exp).trans h_le_c)
  have hcont_part : frobPairNorm (X t - X 0) ≤ ((N : ℝ) / κ) * (c₂ / c₁) * diamEnsemble (V 0) :=
    ((frobPairNorm_le_mul_diamEnsemble (X t - X 0)).trans
      (mul_le_mul_of_nonneg_left hcont_diam (Nat.cast_nonneg N))).trans_eq
      (by field_simp [hκ.ne', ha.c₁_pos.ne'])
  rw [frobPairDiffNorm_eq_frobPairNorm_sub, show X_d n - X t = (X_d n - X_d 0) - (X t - X 0) by
    rw [hX0]; abel, frobPairNorm_eq_norm_pairDiffLM, map_sub, uniformTransitionConst_apply]
  exact ((norm_sub_le _ _).trans (by
    simp_rw [← frobPairNorm_eq_norm_pairDiffLM]; exact add_le_add hdisc_part hcont_part)).trans_eq
    (by ring)

private lemma half_le_one_sub_exp_neg {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have hexp_ge : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hprod1 : (1 + x) * Real.exp (-x) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos (-x)).le).trans_eq
      (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hle : Real.exp (-x) ≤ 1 - x / 2 :=
    le_of_mul_le_mul_left (hprod1.trans (show 1 ≤ (1 + x) * (1 - x / 2) by nlinarith))
      (by linarith : (0 : ℝ) < 1 + x)
  linarith

private lemma norm_ensemble_le_of_coord {N d : ℕ} (Z : ParticleEnsemble N d) {B : ℝ}
    (hB : 0 ≤ B) (hZ : ∀ i : Fin N, ‖Z i‖ ≤ B) : ‖Z‖ ≤ √(N : ℝ) * B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hB)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hZ i) 2).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

private lemma tendsto_const_mul_exp_neg (K : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ K * Real.exp (-r * t)) atTop (𝓝 0) := by
  simpa only [mul_zero, Function.comp_apply, id_eq] using Tendsto.const_mul K
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr)))

/-- Quantitative uniform-in-time velocity transition: for every `ε > 0`, there exists `h₀ > 0`
such that `‖V_h h n - V (n * h)‖ < ε` for all `h ∈ (0, h₀)` and all `n : ℕ`. -/
theorem discreteMT_vel_uniform_transition_eps {N d : ℕ} [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ)
    {X V : ℝ → ParticleEnsemble N d} (hcont : IsContinuousMTSol a κ X V)
    {X_h V_h : ℝ → ℕ → ParticleEnsemble N d}
    (hdisc : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      IsDiscreteMTSol a κ h (X_h h) (V_h h) ∧ X_h h 0 = X 0 ∧ V_h h 0 = V 0)
    (hx0 : frobPairNorm (X 0) < flockingThreshold c₁ c₂ Lₐ N)
    (hv0 : frobPairNorm (V 0) <
      κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ > 0, ∀ h ∈ Set.Ioo 0 h₀, ∀ n : ℕ, ‖V_h h n - V ((n : ℝ) * h)‖ < ε := by
  obtain ⟨V_inf, -, hV_inf_bound⟩ := continuousMT_v_limit_of_isMTKernel ha hκ hcont
  set r_c : ℝ := κ * (c₁ / c₂); have hr_c : 0 < r_c := mul_pos hκ (div_pos ha.c₁_pos ha.c₂_pos)
  set K_c : ℝ := √(N : ℝ) * ((N : ℝ) * diamEnsemble (V 0) / (c₁ / c₂))
  have hcont_tail : ∀ t ≥ 0, ‖V t - V_inf‖ ≤ K_c * Real.exp (-r_c * t) := fun t ht ↦ by
    have hB_nn : 0 ≤ ((N : ℝ) * diamEnsemble (V 0) / (c₁ / c₂)) * Real.exp (-(r_c * t)) := by
      have := ha.c₁_pos; have := ha.c₂_pos; have := diamEnsemble_nonneg (V 0); positivity
    refine (norm_ensemble_le_of_coord (V t - V_inf) hB_nn fun i ↦ ?_).trans_eq
      (by dsimp [K_c]; rw [neg_mul]; ring)
    simpa only [PiLp.sub_apply, r_c] using hV_inf_bound t ht i
  set r_d : ℝ := (3 / 4) * κ; have hr_d : 0 < r_d := by dsimp [r_d]; positivity
  set K_d : ℝ := (8 / 3) * (N : ℝ) * frobPairNorm (V 0)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_const_mul_exp_neg K_d hr_d)).2 (ε / 9) (by positivity))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_const_mul_exp_neg K_c hr_c)).2 (ε / 9) (by positivity))
  set Tbar : ℝ := max (max T₁ T₂ + 1) 1
  have hTbar_nn : 0 ≤ Tbar := zero_le_one.trans (le_max_right _ _)
  obtain ⟨h_f, hh_f_pos, hh_f⟩ :=
    discreteMT_finite_time_transition_eps ha hκ.le hTbar_nn hcont hdisc (by positivity : 0 < ε / 9)
  obtain ⟨h_d, hh_d_pos, hh_d⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hdisc)
  refine ⟨min (min h_d h_f) (min 1 (1 / κ)),
    lt_min (lt_min hh_d_pos hh_f_pos) (lt_min zero_lt_one (one_div_pos.mpr hκ)), fun h hh n ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_lt_d : h < h_d := hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh_lt_f : h < h_f := hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hh_lt_min : h < min 1 (1 / κ) := hh.2.trans_le (min_le_right _ _)
  have hh_lt1 : h < 1 := hh_lt_min.trans_le (min_le_left _ _)
  rcases le_or_gt n ⌊Tbar / h⌋₊ with hn_le | hn_gt
  · linarith [hh_f h ⟨hh_pos, hh_lt_f⟩ n hn_le, norm_nonneg (X_h h n - X ((n : ℝ) * h))]
  · obtain ⟨hsol_h, hX0_h, hV0_h⟩ :=
      hh_d (by rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]; exact hh_lt_d)
        (Set.mem_Ioi.mpr hh_pos)
    obtain ⟨V_h_inf, -, -, hVh_bound⟩ :=
      discreteMT_v_limit ha hκ hh_pos hh_lt_min hsol_h (hX0_h ▸ hx0) (hX0_h ▸ hV0_h ▸ hv0)
        ⟨zero_lt_one, le_rfl⟩
    have hψM : psiDecay c₁ c₂ Lₐ N (flockingThreshold c₁ c₂ Lₐ N) = 3 / 4 :=
      psiDecay_flockingThreshold ha.c₁_pos ha.c₂_pos ha.Lₐ_pos
    have hdisc_tail : ∀ m : ℕ, ‖V_h h m - V_h_inf‖ ≤ K_d * Real.exp (-r_d * ((m : ℝ) * h)) := by
      intro m
      have hhκ_lt1 : h * κ < 1 := (lt_div_iff₀ hκ).mp (hh_lt_min.trans_le (min_le_right _ _))
      have hden_ge : (3 / 8) * κ * h ≤ 1 - Real.exp (-(κ * (3 / 4) * h)) := by
        have hx := half_le_one_sub_exp_neg (x := (3 / 4) * κ * h) (by positivity) (by linarith)
        rw [show -(κ * (3 / 4) * h) = -((3 / 4) * κ * h) by ring]; linarith
      set B_m : ℝ := ((8 / 3) * √(N : ℝ) * frobPairNorm (V 0)) * Real.exp (-r_d * ((m : ℝ) * h))
      have hBm_nn : 0 ≤ B_m := by dsimp [B_m]; have := frobPairNorm_nonneg (V 0); positivity
      have hcoord : ∀ i : Fin N, ‖(V_h h m - V_h_inf) i‖ ≤ B_m := fun i ↦ by
        have hi := hVh_bound m i
        rw [one_mul, hψM, hV0_h] at hi; rw [PiLp.sub_apply, norm_sub_rev]
        refine hi.trans ?_
        rw [show Real.exp (-(κ * (3 / 4) * h * (m : ℝ))) = Real.exp (-r_d * ((m : ℝ) * h)) by
          dsimp [r_d]; congr 1; ring]
        refine (div_le_div_of_nonneg_left ?_ (by positivity) hden_ge).trans_eq
          (by dsimp [B_m]; field_simp [hκ.ne', hh_pos.ne'])
        have := frobPairNorm_nonneg (V 0); positivity
      refine (norm_ensemble_le_of_coord (V_h h m - V_h_inf) hBm_nn hcoord).trans_eq ?_
      dsimp [B_m, K_d]
      rw [show √(N : ℝ) * ((8 / 3) * √(N : ℝ) * frobPairNorm (V 0) *
            Real.exp (-r_d * ((m : ℝ) * h))) =
          (8 / 3) * (√(N : ℝ) * √(N : ℝ)) * frobPairNorm (V 0) *
            Real.exp (-r_d * ((m : ℝ) * h)) by ring, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    have htail_both : ∀ m : ℕ, ⌊Tbar / h⌋₊ ≤ m →
        ‖V_h h m - V_h_inf‖ < ε / 9 ∧ ‖V ((m : ℝ) * h) - V_inf‖ < ε / 9 := fun m hm ↦ by
      have hfl : Tbar / h < (m : ℝ) + 1 :=
        by linarith [Nat.lt_floor_add_one (Tbar / h), (Nat.cast_le (α := ℝ)).mpr hm]
      have htm : Tbar - 1 ≤ (m : ℝ) * h := by linarith [(div_lt_iff₀ hh_pos).mp hfl]
      have hT12 : max T₁ T₂ ≤ Tbar - 1 := by dsimp [Tbar]; linarith [le_max_left (max T₁ T₂ + 1) 1]
      exact ⟨(hdisc_tail m).trans_lt (hT₁ _ ((le_max_left T₁ T₂).trans (hT12.trans htm))),
        (hcont_tail _ (mul_nonneg (Nat.cast_nonneg m) hh_pos.le)).trans_lt
          (hT₂ _ ((le_max_right T₁ T₂).trans (hT12.trans htm)))⟩
    set n_tilde : ℕ := ⌊Tbar / h⌋₊
    obtain ⟨hd_nt, hc_nt⟩ := htail_both n_tilde le_rfl
    have hf_nt : ‖V_h h n_tilde - V ((n_tilde : ℝ) * h)‖ < ε / 9 := by
      linarith [hh_f h ⟨hh_pos, hh_lt_f⟩ n_tilde le_rfl,
        norm_nonneg (X_h h n_tilde - X ((n_tilde : ℝ) * h))]
    have hinf_diff : ‖V_h_inf - V_inf‖ < ε / 3 := by
      have htri : ‖V_h_inf - V_inf‖ ≤ ‖V_h h n_tilde - V_h_inf‖ +
          ‖V_h h n_tilde - V ((n_tilde : ℝ) * h)‖ + ‖V ((n_tilde : ℝ) * h) - V_inf‖ := by
        rw [show V_h_inf - V_inf = (V_h_inf - V_h h n_tilde) +
          (V_h h n_tilde - V ((n_tilde : ℝ) * h)) + (V ((n_tilde : ℝ) * h) - V_inf) by abel,
          norm_sub_rev (V_h h n_tilde) V_h_inf]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith
    obtain ⟨hd_n, hc_n⟩ := htail_both n hn_gt.le
    have htri_n : ‖V_h h n - V ((n : ℝ) * h)‖ ≤
        ‖V_h h n - V_h_inf‖ + ‖V_h_inf - V_inf‖ + ‖V ((n : ℝ) * h) - V_inf‖ := by
      rw [show V_h h n - V ((n : ℝ) * h) =
        (V_h h n - V_h_inf) + (V_h_inf - V_inf) + (V_inf - V ((n : ℝ) * h)) by abel,
        norm_sub_rev (V ((n : ℝ) * h)) V_inf]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith

/-- Filter-limit formulation `sup_n ‖V_h h n - V (n * h)‖ → 0` as `h → 0+` for the discrete
Motsch–Tadmor model under discrete mono-cluster flocking initial data. -/
theorem discreteMT_vel_uniform_tendsto_zero {N d : ℕ} [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ)
    {X V : ℝ → ParticleEnsemble N d} (hcont : IsContinuousMTSol a κ X V)
    {X_h V_h : ℝ → ℕ → ParticleEnsemble N d}
    (hdisc : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      IsDiscreteMTSol a κ h (X_h h) (V_h h) ∧ X_h h 0 = X 0 ∧ V_h h 0 = V 0)
    (hx0 : frobPairNorm (X 0) < flockingThreshold c₁ c₂ Lₐ N)
    (hv0 : frobPairNorm (V 0) <
      κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s) :
    (∀ᶠ h in 𝓝[>] (0 : ℝ), BddAbove (Set.range (fun n : ℕ ↦ ‖V_h h n - V ((n : ℝ) * h)‖))) ∧
    Tendsto (fun h : ℝ ↦ ⨆ n : ℕ, ‖V_h h n - V ((n : ℝ) * h)‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine ⟨?_, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨h₀, hh₀_pos, hh₀⟩ :=
      discreteMT_vel_uniform_transition_eps ha hκ hcont hdisc hx0 hv0 zero_lt_one
    filter_upwards [Ioo_mem_nhdsGT hh₀_pos] with h hh
      using ⟨1, by rintro _ ⟨n, rfl⟩; exact (hh₀ h hh n).le⟩
  · obtain ⟨h₀, hh₀_pos, hh₀⟩ :=
      discreteMT_vel_uniform_transition_eps ha hκ hcont hdisc hx0 hv0 (half_pos hε)
    refine ⟨h₀, hh₀_pos, fun h hh_pos hh_dist ↦ ?_⟩
    rw [Set.mem_Ioi] at hh_pos; rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hh_dist
    have hbdd : BddAbove (Set.range (fun n : ℕ ↦ ‖V_h h n - V ((n : ℝ) * h)‖)) :=
      ⟨ε / 2, by rintro _ ⟨n, rfl⟩; exact (hh₀ h ⟨hh_pos, hh_dist⟩ n).le⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((norm_nonneg _).trans (le_ciSup hbdd 0))]
    exact (ciSup_le fun n ↦ (hh₀ h ⟨hh_pos, hh_dist⟩ n).le).trans_lt (half_lt_self hε)

/-- Uniform-in-time discrete-to-continuous transition for the Motsch–Tadmor model: under
`IsMTKernel a c₁ c₂ Lₐ`, `0 < κ`, and discrete mono-cluster flocking initial conditions on
`(X 0, V 0)`, any family of discrete solutions sharing `(X 0, V 0)` for small `h > 0` converges
uniformly in time to `(X, V)` with shape-discrepancy constant
`uniformTransitionConst κ c₁ c₂ N * diamEnsemble (V 0)`. -/
theorem discreteMT_uniform_time_transition {N d : ℕ} [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ)
    {X V : ℝ → ParticleEnsemble N d} (hcont : IsContinuousMTSol a κ X V)
    {X_h V_h : ℝ → ℕ → ParticleEnsemble N d}
    (hdisc : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      IsDiscreteMTSol a κ h (X_h h) (V_h h) ∧ X_h h 0 = X 0 ∧ V_h h 0 = V 0)
    (hx0 : frobPairNorm (X 0) < flockingThreshold c₁ c₂ Lₐ N)
    (hv0 : frobPairNorm (V 0) <
      κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s) :
    IsUniformInTimeTransition X_h V_h X V
      (uniformTransitionConst κ c₁ c₂ N * diamEnsemble (V 0)) := by
  set C : ℝ := uniformTransitionConst κ c₁ c₂ N * diamEnsemble (V 0)
  have hC_nn : 0 ≤ C :=
    mul_nonneg (uniformTransitionConst_pos hκ ha.c₁_pos ha.c₂_pos).le (diamEnsemble_nonneg (V 0))
  have hev_pos : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ n : ℕ, frobPairDiffNorm (X_h h n) (X ((n : ℝ) * h)) ≤ C := by
    filter_upwards [hdisc, Ioo_mem_nhdsGT (lt_min zero_lt_one (one_div_pos.mpr hκ))] with h
      ⟨hsol_h, hX0_h, hV0_h⟩ ⟨hh₀, hh₁⟩ n
    exact discreteMT_pos_discrepancy_uniform_le ha hκ hh₀ hh₁ hcont hsol_h hX0_h hV0_h hx0 hv0 n
  have hbdd_x : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      BddAbove (Set.range (fun n : ℕ ↦ frobPairDiffNorm (X_h h n) (X ((n : ℝ) * h)))) :=
    hev_pos.mono fun _ hh ↦ ⟨C, by rintro _ ⟨n, rfl⟩; exact hh n⟩
  let u_x : ℝ → ℝ := fun h ↦ ⨆ n : ℕ, frobPairDiffNorm (X_h h n) (X ((n : ℝ) * h))
  have hev_ux : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ u_x h ∧ u_x h ≤ C := by
    filter_upwards [hev_pos, hbdd_x] with h hh hbdd
      using ⟨(frobPairDiffNorm_nonneg _ _).trans (le_ciSup hbdd 0), ciSup_le hh⟩
  have hcobdd_x : Filter.IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) u_x := by
    have : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
    exact isCoboundedUnder_le_of_eventually_le (l := 𝓝[>] (0 : ℝ))
      (x := (0 : ℝ)) (hev_ux.mono fun _ h ↦ h.1)
  obtain ⟨hbdd_v, htend_v⟩ := discreteMT_vel_uniform_tendsto_zero ha hκ hcont hdisc hx0 hv0
  rw [isUniformInTimeTransition_iff]
  exact ⟨hC_nn, hbdd_x, ⟨C, eventually_map.mpr (hev_ux.mono fun _ h ↦ h.2)⟩,
    Filter.limsup_le_of_le hcobdd_x (hev_ux.mono fun _ h ↦ h.2), hbdd_v, htend_v⟩

/-- Specialization of `discreteMT_uniform_time_transition` to the explicit forward-Euler trajectory
`discreteMTSol a κ h (X 0) (V 0)`. -/
theorem discreteMT_uniform_time_transition_discreteMTSol {N d : ℕ} [NeZero N] {a : ℝ → ℝ}
    {c₁ c₂ Lₐ κ : ℝ} (ha : IsMTKernel a c₁ c₂ Lₐ) (hκ : 0 < κ)
    {X V : ℝ → ParticleEnsemble N d} (hcont : IsContinuousMTSol a κ X V)
    (hx0 : frobPairNorm (X 0) < flockingThreshold c₁ c₂ Lₐ N)
    (hv0 : frobPairNorm (V 0) <
      κ * ∫ s in frobPairNorm (X 0)..flockingThreshold c₁ c₂ Lₐ N, psiDecay c₁ c₂ Lₐ N s) :
    IsUniformInTimeTransition
      (fun h n ↦ (discreteMTSol a κ h (X 0) (V 0) n).fst)
      (fun h n ↦ (discreteMTSol a κ h (X 0) (V 0) n).snd)
      X V (uniformTransitionConst κ c₁ c₂ N * diamEnsemble (V 0)) :=
  discreteMT_uniform_time_transition ha hκ hcont
    (eventually_nhdsWithin_of_forall fun h _ ↦
      ⟨isDiscreteMTSol_discreteMTSol a κ h (X 0) (V 0), rfl, rfl⟩) hx0 hv0

/-! ### 2. Power-Law Communication Kernel and Multi-Particle Non-Vacuity -/

/-- Power-law communication weight `a(s) = c₁ + (c₂ - c₁) / (1 + s ^ 2) ^ β`. -/
noncomputable def sec5Kernel (c₁ c₂ β s : ℝ) : ℝ :=
  c₁ + (c₂ - c₁) / (1 + s ^ 2) ^ β

lemma sec5Kernel_def : sec5Kernel = fun c₁ c₂ β s ↦ c₁ + (c₂ - c₁) / (1 + s ^ 2) ^ β := by rfl

@[simp, grind =]
lemma sec5Kernel_apply (c₁ c₂ β s : ℝ) :
    sec5Kernel c₁ c₂ β s = c₁ + (c₂ - c₁) / (1 + s ^ 2) ^ β := by rfl

/-- Positive inflection point `s* = √(1 / (2 * β + 1))` of `sec5Kernel`. -/
noncomputable def sec5InflectionPoint (β : ℝ) : ℝ :=
  √(1 / (2 * β + 1))

lemma sec5InflectionPoint_def : sec5InflectionPoint = fun β ↦ √(1 / (2 * β + 1)) := by rfl

@[simp, grind =]
lemma sec5InflectionPoint_apply (β : ℝ) : sec5InflectionPoint β = √(1 / (2 * β + 1)) := by rfl

/-- Sharp global Lipschitz constant `(2 * β * (c₂ - c₁) / √(2 * β + 1)) * (1 + 1 / (2 * β + 1)) ^
(-β - 1)` of `sec5Kernel c₁ c₂ β` on `[0, ∞)`. -/
noncomputable def sec5LipConst (c₁ c₂ β : ℝ) : ℝ :=
  (2 * β * (c₂ - c₁) / √(2 * β + 1)) * (1 + 1 / (2 * β + 1)) ^ (-β - 1)

lemma sec5LipConst_def :
    sec5LipConst = fun c₁ c₂ β ↦
      (2 * β * (c₂ - c₁) / √(2 * β + 1)) * (1 + 1 / (2 * β + 1)) ^ (-β - 1) := by rfl

@[simp, grind =]
lemma sec5LipConst_apply (c₁ c₂ β : ℝ) :
    sec5LipConst c₁ c₂ β =
      (2 * β * (c₂ - c₁) / √(2 * β + 1)) * (1 + 1 / (2 * β + 1)) ^ (-β - 1) := by rfl

/-- Exact first derivative `a'(s) = -2 * s * β * (c₂ - c₁) * (1 + s ^ 2) ^ (-β - 1)` of
`sec5Kernel c₁ c₂ β` for all `s : ℝ`. -/
theorem hasDerivAt_sec5Kernel (c₁ c₂ β s : ℝ) :
    HasDerivAt (sec5Kernel c₁ c₂ β)
      (-2 * s * β * (c₂ - c₁) * (1 + s ^ 2) ^ (-β - 1)) s := by
  have h1s : 0 < 1 + s ^ 2 := by positivity
  rw [show sec5Kernel c₁ c₂ β = fun r ↦ c₁ + (c₂ - c₁) * (1 + r ^ 2) ^ (-β) by
    ext r; rw [sec5Kernel_apply, Real.rpow_neg (by positivity : 0 ≤ 1 + r ^ 2), div_eq_mul_inv]]
  have hquad : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * s) s :=
    ((hasDerivAt_pow 2 s).const_add 1).congr_deriv (by ring)
  exact ((hquad.rpow_const (p := -β) (Or.inl h1s.ne')).const_mul (c₂ - c₁)
    |>.const_add c₁).congr_deriv (by ring)

/-- Exact second derivative `a''(s) = 2 * (c₂ - c₁) * β * (1 + s ^ 2) ^ (-β - 1) *
(2 * (β + 1) * (1 + s ^ 2)⁻¹ * s ^ 2 - 1)` of `sec5Kernel c₁ c₂ β` for all `s : ℝ`. -/
theorem hasDerivAt_sec5Kernel_deriv (c₁ c₂ β s : ℝ) :
    HasDerivAt (fun r ↦ -2 * r * β * (c₂ - c₁) * (1 + r ^ 2) ^ (-β - 1))
      (2 * (c₂ - c₁) * β * (1 + s ^ 2) ^ (-β - 1) *
        (2 * (β + 1) * (1 + s ^ 2)⁻¹ * s ^ 2 - 1)) s := by
  have h1s : 0 < 1 + s ^ 2 := by positivity
  rw [show (fun r : ℝ ↦ -2 * r * β * (c₂ - c₁) * (1 + r ^ 2) ^ (-β - 1)) =
      fun r ↦ (-2 * β * (c₂ - c₁)) * (r * (1 + r ^ 2) ^ (-β - 1)) by ext r; ring]
  have hquad : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * s) s :=
    ((hasDerivAt_pow 2 s).const_add 1).congr_deriv (by ring)
  refine (((hasDerivAt_id' s).mul (hquad.rpow_const (p := -β - 1) (Or.inl h1s.ne'))).const_mul
    (-2 * β * (c₂ - c₁))).congr_deriv ?_
  rw [show -β - 1 - 1 = (-β - 1) + (-1) by ring, Real.rpow_add h1s, Real.rpow_neg_one]; ring

private lemma sec5Kernel_deriv2_eq_mul (c₁ c₂ β s : ℝ) :
    2 * (c₂ - c₁) * β * (1 + s ^ 2) ^ (-β - 1) * (2 * (β + 1) * (1 + s ^ 2)⁻¹ * s ^ 2 - 1) =
      (2 * (c₂ - c₁) * β * (1 + s ^ 2) ^ (-β - 1) / (1 + s ^ 2)) *
        ((2 * β + 1) * s ^ 2 - 1) := by
  field_simp [show (1 + s ^ 2) ≠ 0 by positivity]; ring

private lemma sec5Kernel_deriv2_pref_pos {c₁ c₂ β : ℝ} (hc : c₁ < c₂) (hβ : 0 < β) (s : ℝ) :
    0 < 2 * (c₂ - c₁) * β * (1 + s ^ 2) ^ (-β - 1) / (1 + s ^ 2) := by
  have hc_pos : 0 < c₂ - c₁ := sub_pos.mpr hc
  have hrpow : 0 < (1 + s ^ 2) ^ (-β - 1) := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- On `[0, ∞)`, the second derivative of `sec5Kernel c₁ c₂ β` vanishes if and only if
`s = sec5InflectionPoint β` (when `c₁ < c₂` and `0 < β`). -/
theorem sec5Kernel_deriv2_zero_iff {c₁ c₂ β s : ℝ} (hc : c₁ < c₂) (hβ : 0 < β) (hs : 0 ≤ s) :
    2 * (c₂ - c₁) * β * (1 + s ^ 2) ^ (-β - 1) *
        (2 * (β + 1) * (1 + s ^ 2)⁻¹ * s ^ 2 - 1) = 0 ↔
      s = sec5InflectionPoint β := by
  have h2β1 : 0 < 2 * β + 1 := by positivity
  rw [sec5Kernel_deriv2_eq_mul, mul_eq_zero_iff_left (sec5Kernel_deriv2_pref_pos hc hβ s).ne',
    sec5InflectionPoint_apply]
  refine ⟨fun h0 ↦ ?_, fun hs_eq ↦ ?_⟩
  · rw [← show s ^ 2 = 1 / (2 * β + 1) by field_simp [h2β1.ne']; linarith, Real.sqrt_sq hs]
  · rw [hs_eq, Real.sq_sqrt (by positivity)]; field_simp [h2β1.ne']; ring

/-- On `[0, ∞)`, the second derivative of `sec5Kernel c₁ c₂ β` is strictly negative if and only if
`s < sec5InflectionPoint β` (`c₁ < c₂`, `0 < β`). -/
theorem sec5Kernel_deriv2_lt_zero_iff {c₁ c₂ β s : ℝ} (hc : c₁ < c₂) (hβ : 0 < β) (hs : 0 ≤ s) :
    2 * (c₂ - c₁) * β * (1 + s ^ 2) ^ (-β - 1) *
        (2 * (β + 1) * (1 + s ^ 2)⁻¹ * s ^ 2 - 1) < 0 ↔
      s < sec5InflectionPoint β := by
  have h2β1 : 0 < 2 * β + 1 := by positivity
  have hp := sec5Kernel_deriv2_pref_pos hc hβ s
  rw [sec5Kernel_deriv2_eq_mul, sec5InflectionPoint_apply]
  refine ⟨fun hneg ↦ ?_, fun hlt ↦ ?_⟩
  · have hlin : (2 * β + 1) * s ^ 2 - 1 < 0 := by
      by_contra! hge; exact hneg.not_ge (mul_nonneg hp.le hge)
    have hsq : s ^ 2 < √(1 / (2 * β + 1)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), lt_div_iff₀ h2β1]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
  · have hsq := (pow_lt_pow_left₀ hlt hs (by norm_num : 2 ≠ 0)).trans_eq
      (Real.sq_sqrt (by positivity))
    exact mul_neg_of_pos_of_neg hp (by linarith [(lt_div_iff₀ h2β1).mp hsq])

/-- On `[0, ∞)`, the second derivative of `sec5Kernel c₁ c₂ β` is strictly positive if and only if
`sec5InflectionPoint β < s` (`c₁ < c₂`, `0 < β`). -/
theorem sec5Kernel_deriv2_gt_zero_iff {c₁ c₂ β s : ℝ} (hc : c₁ < c₂) (hβ : 0 < β) (hs : 0 ≤ s) :
    0 < 2 * (c₂ - c₁) * β * (1 + s ^ 2) ^ (-β - 1) *
        (2 * (β + 1) * (1 + s ^ 2)⁻¹ * s ^ 2 - 1) ↔
      sec5InflectionPoint β < s := by
  have h2β1 : 0 < 2 * β + 1 := by positivity
  have hp := sec5Kernel_deriv2_pref_pos hc hβ s
  rw [sec5Kernel_deriv2_eq_mul, sec5InflectionPoint_apply]
  refine ⟨fun hpos ↦ ?_, fun hgt ↦ ?_⟩
  · have hlin : 0 < (2 * β + 1) * s ^ 2 - 1 := by
      by_contra! hle; exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hp.le hle)
    have hsq : √(1 / (2 * β + 1)) ^ 2 < s ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_lt_iff₀ h2β1]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 hs hsq
  · have hsq := (Real.sq_sqrt (by positivity)).symm.trans_lt
      (pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0))
    exact mul_pos hp (by linarith [(div_lt_iff₀ h2β1).mp hsq])

/-- Global derivative bound `|a'(s)| ≤ sec5LipConst c₁ c₂ β` on `[0, ∞)` for `c₁ < c₂` and
`0 < β`, attained at `s = sec5InflectionPoint β`. -/
theorem abs_sec5Kernel_deriv_le {c₁ c₂ β s : ℝ} (hc : c₁ < c₂) (hβ : 0 < β) (hs : 0 ≤ s) :
    |-2 * s * β * (c₂ - c₁) * (1 + s ^ 2) ^ (-β - 1)| ≤ sec5LipConst c₁ c₂ β := by
  let f1 : ℝ → ℝ := fun r ↦ -2 * r * β * (c₂ - c₁) * (1 + r ^ 2) ^ (-β - 1)
  let f2 : ℝ → ℝ := fun r ↦ 2 * (c₂ - c₁) * β * (1 + r ^ 2) ^ (-β - 1) *
    (2 * (β + 1) * (1 + r ^ 2)⁻¹ * r ^ 2 - 1)
  set s_star : ℝ := sec5InflectionPoint β
  have hf1_cont : Continuous f1 :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_sec5Kernel_deriv c₁ c₂ β r).continuousAt
  have hmin : f1 s_star ≤ f1 s := by
    rcases lt_trichotomy s s_star with hlt | rfl | hgt
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f1 f2 hlt hf1_cont.continuousOn
        (fun r _ ↦ hasDerivAt_sec5Kernel_deriv c₁ c₂ β r)
      have heq : f1 s_star - f1 s = f2 ξ * (s_star - s) :=
        ((eq_div_iff (sub_pos.mpr hlt).ne').mp hslope).symm
      linarith [mul_neg_of_neg_of_pos
        ((sec5Kernel_deriv2_lt_zero_iff hc hβ (hs.trans hξ.1.le)).mpr hξ.2) (sub_pos.mpr hlt)]
    · exact le_rfl
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f1 f2 hgt hf1_cont.continuousOn
        (fun r _ ↦ hasDerivAt_sec5Kernel_deriv c₁ c₂ β r)
      have hs_star_nn : 0 ≤ s_star := by dsimp [s_star]; rw [sec5InflectionPoint_apply]; positivity
      have heq : f1 s - f1 s_star = f2 ξ * (s - s_star) :=
        ((eq_div_iff (sub_pos.mpr hgt).ne').mp hslope).symm
      linarith [mul_pos ((sec5Kernel_deriv2_gt_zero_iff hc hβ (hs_star_nn.trans hξ.1.le)).mpr hξ.1)
        (sub_pos.mpr hgt)]
  have hf1_np : f1 s ≤ 0 := by
    have hc_pos : 0 < c₂ - c₁ := sub_pos.mpr hc
    have hrpow_pos : 0 < (1 + s ^ 2) ^ (-β - 1) := Real.rpow_pos_of_pos (by positivity) _
    dsimp [f1]; linarith [show 0 ≤ 2 * s * β * (c₂ - c₁) * (1 + s ^ 2) ^ (-β - 1) by positivity]
  have hval_star : -f1 s_star = sec5LipConst c₁ c₂ β := by
    dsimp [f1, s_star]
    rw [sec5InflectionPoint_apply, sec5LipConst_apply,
      Real.sq_sqrt (by positivity : 0 ≤ 1 / (2 * β + 1)), Real.sqrt_div zero_le_one, Real.sqrt_one]
    ring
  change |f1 s| ≤ sec5LipConst c₁ c₂ β
  rw [abs_of_nonpos hf1_np, ← hval_star]; linarith

/-- For `0 < c₁`, `c₁ < c₂`, and `0 < β`, `sec5Kernel c₁ c₂ β` satisfies `IsMTKernel` with bounds
`c₁`, `c₂` and sharp Lipschitz constant `sec5LipConst c₁ c₂ β`. -/
theorem isMTKernel_sec5Kernel {c₁ c₂ β : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hβ : 0 < β) :
    IsMTKernel (sec5Kernel c₁ c₂ β) c₁ c₂ (sec5LipConst c₁ c₂ β) := by
  have hc_sub : 0 < c₂ - c₁ := sub_pos.mpr hc
  refine ⟨hc₁, hc₁.trans hc, ?_, fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ ↦ ?_⟩
  · rw [sec5LipConst_apply]
    have hrpow : 0 < (1 + 1 / (2 * β + 1)) ^ (-β - 1) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  · rw [sec5Kernel_apply]
    have h1r : 1 ≤ (1 + r ^ 2) ^ β := Real.one_le_rpow (by linarith [sq_nonneg r]) hβ.le
    exact ⟨by linarith [div_pos hc_sub (zero_lt_one.trans_le h1r)],
      by linarith [div_le_self hc_sub.le h1r]⟩
  · have hlip_ord : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
        |sec5Kernel c₁ c₂ β v - sec5Kernel c₁ c₂ β u| ≤ sec5LipConst c₁ c₂ β * |v - u| := by
      intro u v hu huv
      rcases huv.eq_or_lt with rfl | hlt
      · simp
      · have hcont : Continuous (sec5Kernel c₁ c₂ β) :=
          continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_sec5Kernel c₁ c₂ β r).continuousAt
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (sec5Kernel c₁ c₂ β)
          (fun r ↦ -2 * r * β * (c₂ - c₁) * (1 + r ^ 2) ^ (-β - 1)) hlt hcont.continuousOn
          (fun r _ ↦ hasDerivAt_sec5Kernel c₁ c₂ β r)
        rw [((eq_div_iff (sub_pos.mpr hlt).ne').mp hslope).symm, abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_sec5Kernel_deriv_le hc hβ (hu.trans hξ.1.le))
          (abs_nonneg _)
    rcases le_total r₁ r₂ with h12 | h21
    · simpa only [abs_sub_comm] using hlip_ord r₁ r₂ hr₁ h12
    · exact hlip_ord r₂ r₁ hr₂ h21

/-- Explicit formula for the discrete flocking threshold `flockingThreshold` associated with
`sec5Kernel c₁ c₂ β` for `N ≥ 1`, `0 < c₁`, `c₁ < c₂`, and `0 < β`. -/
theorem flockingThreshold_sec5Kernel_eq {N : ℕ} [NeZero N] {c₁ c₂ β : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hβ : 0 < β) :
    flockingThreshold c₁ c₂ (sec5LipConst c₁ c₂ β) N =
      (c₁ * √(2 * β + 1) / (8 * β * (c₂ - c₁) * (1 + c₂ / c₁))) *
        (1 + 1 / (2 * β + 1)) ^ (β + 1) := by
  have hc₂ : 0 < c₂ := hc₁.trans hc; have hc_sub : 0 < c₂ - c₁ := sub_pos.mpr hc
  have h2β1 : 0 < √(2 * β + 1) := Real.sqrt_pos.mpr (by positivity)
  have h1c : 0 < 1 + c₂ / c₁ := by positivity
  have hbase : 0 < 1 + 1 / (2 * β + 1) := by positivity
  have hrpow_pos : 0 < (1 + 1 / (2 * β + 1)) ^ (β + 1) := Real.rpow_pos_of_pos hbase _
  rw [flockingThreshold_def, show 4 * (N : ℝ) * phiLip c₁ c₂ (sec5LipConst c₁ c₂ β) N =
      4 * ((N : ℝ) * phiLip c₁ c₂ (sec5LipConst c₁ c₂ β) N) by ring,
    mul_phiLip, sec5LipConst_apply, show -β - 1 = -(β + 1) by ring, Real.rpow_neg hbase.le]
  field_simp [hc₁.ne', hc_sub.ne', hβ.ne', h2β1.ne', h1c.ne', hrpow_pos.ne']; ring

private noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma norm_sq_vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    ‖vec2 x₁ y₁ - vec2 x₂ y₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [vec2]

/-- Multi-particle 2D non-vacuity witness: for `N = 3`, `d = 2`, `c₁ = 1 / 10`, `c₂ = 1 / 2`,
`β = 1`, and `κ = 1`, there exist non-degenerate initial positions and velocities `X₀, V₀ :
ParticleEnsemble 3 2` with pairwise distinct particle positions and pairwise distinct particle
velocities that jointly satisfy `IsMTKernel`, `0 < frobPairNorm X₀`, `0 < frobPairNorm V₀`, and
both strict discrete flocking inequalities, yielding a unique global continuous solution `(X, V)`
with mono-cluster flocking and uniform-in-time convergence of `discreteMTSol`. -/
theorem exists_nondegenerate_sec5_flocking_and_transition :
    let c₁ : ℝ := 1 / 10; let c₂ : ℝ := 1 / 2; let β : ℝ := 1; let κ : ℝ := 1
    let a : ℝ → ℝ := sec5Kernel c₁ c₂ β; let Lₐ : ℝ := sec5LipConst c₁ c₂ β
    ∃ X₀ V₀ : ParticleEnsemble 3 2,
      IsMTKernel a c₁ c₂ Lₐ ∧
      (∀ i j : Fin 3, i ≠ j → X₀ i ≠ X₀ j) ∧ (∀ i j : Fin 3, i ≠ j → V₀ i ≠ V₀ j) ∧
      0 < frobPairNorm X₀ ∧ 0 < frobPairNorm V₀ ∧
      frobPairNorm X₀ < flockingThreshold c₁ c₂ Lₐ 3 ∧
      frobPairNorm V₀ <
        κ * ∫ s in frobPairNorm X₀..flockingThreshold c₁ c₂ Lₐ 3, psiDecay c₁ c₂ Lₐ 3 s ∧
      ∃ X V : ℝ → ParticleEnsemble 3 2,
        X 0 = X₀ ∧ V 0 = V₀ ∧ IsContinuousMTSol a κ X V ∧ IsMonoClusterFlocking X V ∧
        IsUniformInTimeTransition
          (fun h n ↦ (discreteMTSol a κ h X₀ V₀ n).fst)
          (fun h n ↦ (discreteMTSol a κ h X₀ V₀ n).snd)
          X V (uniformTransitionConst κ c₁ c₂ 3 * diamEnsemble V₀) := by
  dsimp only
  set c₁ : ℝ := 1 / 10; set c₂ : ℝ := 1 / 2; set β : ℝ := 1; set κ : ℝ := 1
  set a : ℝ → ℝ := sec5Kernel c₁ c₂ β; set Lₐ : ℝ := sec5LipConst c₁ c₂ β
  let X₀ : ParticleEnsemble 3 2 := WithLp.toLp 2 ![vec2 0 0, vec2 (1 / 1000) 0, vec2 0 (1 / 1000)]
  let V₀ : ParticleEnsemble 3 2 := WithLp.toLp 2 ![vec2 0 0, vec2 (1 / 1000) 0, vec2 0 (2 / 1000)]
  have ha : IsMTKernel a c₁ c₂ Lₐ :=
    isMTKernel_sec5Kernel (by norm_num [c₁]) (by norm_num [c₁, c₂]) (by norm_num [β])
  have hX₀_sq : frobPairNorm X₀ ^ 2 = 8 / 1000000 := by
    rw [frobPairNorm_sq, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, X₀, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, norm_sq_vec2_sub]; norm_num
  have hV₀_sq : frobPairNorm V₀ ^ 2 = 20 / 1000000 := by
    rw [frobPairNorm_sq, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, V₀, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, norm_sq_vec2_sub]; norm_num
  have hX₀_pos : 0 < frobPairNorm X₀ := by
    by_contra! hle; nlinarith [le_antisymm hle (frobPairNorm_nonneg X₀), hX₀_sq]
  have hV₀_pos : 0 < frobPairNorm V₀ := by
    by_contra! hle; nlinarith [le_antisymm hle (frobPairNorm_nonneg V₀), hV₀_sq]
  have hX₀_lt : frobPairNorm X₀ < 1 / 200 :=
    le_of_sq_le_sq (by rw [hX₀_sq]; norm_num : frobPairNorm X₀ ^ 2 ≤ (3 / 1000) ^ 2)
      (by norm_num) |>.trans_lt (by norm_num)
  have hV₀_lt : frobPairNorm V₀ < 1 / 200 :=
    le_of_sq_le_sq (by rw [hV₀_sq]; norm_num : frobPairNorm V₀ ^ 2 ≤ (9 / 2000) ^ 2)
      (by norm_num) |>.trans_lt (by norm_num)
  set M : ℝ := flockingThreshold c₁ c₂ Lₐ 3
  have hM_gt : 1 / 72 < M := by
    have hMeq := flockingThreshold_sec5Kernel_eq (N := 3) (c₁ := c₁) (c₂ := c₂) (β := β)
      (by norm_num [c₁]) (by norm_num [c₁, c₂]) (by norm_num [β])
    have hrpow : (1 + 1 / (2 * β + 1)) ^ (β + 1) = (16 / 9 : ℝ) := by
      rw [show (1 + 1 / (2 * β + 1) : ℝ) = 4 / 3 by norm_num [β],
        show (β + 1 : ℝ) = (2 : ℕ) by norm_num [β], Real.rpow_natCast]; norm_num
    have hsimp : M = √3 / 108 := by
      dsimp [M, Lₐ]; rw [hMeq, hrpow, show (2 * β + 1 : ℝ) = 3 by norm_num [β]]
      norm_num [c₁, c₂, β]; ring
    have hsqrt3 : (3 / 2 : ℝ) < √3 :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hsimp]; linarith
  have hx0_cond : frobPairNorm X₀ < M :=
    hX₀_lt.trans ((by norm_num : (1 / 200 : ℝ) < 1 / 72).trans hM_gt)
  have hv0_cond : frobPairNorm V₀ < κ * ∫ s in frobPairNorm X₀..M, psiDecay c₁ c₂ Lₐ 3 s := by
    have h_cont : Continuous (psiDecay c₁ c₂ Lₐ 3) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    have hψM : psiDecay c₁ c₂ Lₐ 3 M = 3 / 4 :=
      psiDecay_flockingThreshold ha.c₁_pos ha.c₂_pos ha.Lₐ_pos
    have hint_ge : (3 / 4) * (M - frobPairNorm X₀) ≤
        ∫ s in frobPairNorm X₀..M, psiDecay c₁ c₂ Lₐ 3 s := by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ : ℝ ↦ (3 / 4 : ℝ))
        hx0_cond.le intervalIntegrable_const h_cont.continuousOn.intervalIntegrable fun s hs ↦
          hψM ▸ (psiDecay_strictAnti ha.c₁_pos ha.c₂_pos ha.Lₐ_pos).antitone hs.2
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm _ (3 / 4 : ℝ)] using hm
    change frobPairNorm V₀ < 1 * ∫ s in frobPairNorm X₀..M, psiDecay c₁ c₂ Lₐ 3 s; linarith
  have hX₀_dist : ∀ i j : Fin 3, i ≠ j → X₀ i ≠ X₀ j := by
    intro i j hij heq
    have h0 : ‖X₀ i - X₀ j‖ ^ 2 = 0 := by rw [heq, sub_self, norm_zero, sq, mul_zero]
    fin_cases i <;> fin_cases j
    all_goals
      first | contradiction | (dsimp [X₀] at h0; rw [norm_sq_vec2_sub] at h0; norm_num at h0)
  have hV₀_dist : ∀ i j : Fin 3, i ≠ j → V₀ i ≠ V₀ j := by
    intro i j hij heq
    have h0 : ‖V₀ i - V₀ j‖ ^ 2 = 0 := by rw [heq, sub_self, norm_zero, sq, mul_zero]
    fin_cases i <;> fin_cases j
    all_goals
      first | contradiction | (dsimp [V₀] at h0; rw [norm_sq_vec2_sub] at h0; norm_num at h0)
  obtain ⟨X, V, hX0, hV0, hcont, -⟩ :=
    existsUnique_continuousMTSol ha (by norm_num [κ] : (0 : ℝ) ≤ κ) X₀ V₀
  have hflock := (continuousMT_flocking_of_isMTKernel ha (by norm_num [κ] : (0 : ℝ) < κ) hcont).2.2
  have htrans := discreteMT_uniform_time_transition_discreteMTSol ha
    (by norm_num [κ] : (0 : ℝ) < κ) hcont (hX0.symm ▸ hx0_cond) (hX0.symm ▸ hV0.symm ▸ hv0_cond)
  rw [hX0, hV0] at htrans
  exact ⟨X₀, V₀, ha, hX₀_dist, hV₀_dist, hX₀_pos, hV₀_pos, hx0_cond, hv0_cond,
    X, V, hX0, hV0, hcont, hflock, htrans⟩

end Papers.arxiv_2408_10213
