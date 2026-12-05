module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia S. Brennan, Alain Goriely, "A
   network aggregation model for the dynamics and treatment of neurodegenerative diseases at the
   brain scale", arXiv:2407.03905 (v1), https://arxiv.org/abs/2407.03905v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03905.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Size-Dependent Clearance and Dynamic Aging-Damage Local Model

Formalizes the size-dependent steady-state clearance analysis (Section 2.2, Part 2) and the
dynamic aging-and-damage clearance model (Section 2.3) from Georgia S. Brennan and Alain Goriely,
*A network aggregation model for the dynamics and treatment of neurodegenerative diseases at the
brain scale* (`arXiv:2407.03905v1`).

## Main declarations

- **Linearly increasing clearance** ($\lambda_i = i \lambda_0$): `linearClearance_steadyCond2`,
  `linearClearance_steadyCond1`, `linearClearance_steadyMassFactor_strictAnti`,
  `linearClearance_steadyMassFactor_continuousOn`, `linearClearance_steadyMassFactor_tendsto_zero`,
  `linearClearance_steadyMassFactor_tendsto_top`, `existsUnique_linearClearance_crit`,
  `linearCritClearance`, `linearCritClearance_spec`, `linearCritClearance_strictMono_k2`.
- **Inverse-size clearance** ($\lambda_i = \lambda_0 / i$): `invClearance_steadyCond1_iff`,
  `invClearance_steadyCond2_iff`, `invClearance_steadyMassFactor`, `invCritClearance`,
  `two_mul_lt_invCritClearance`, `invClearance_cond2_and_cond3_iff`,
  `invCritFactor_firstOrder_tendsto`, `invCritClearance_firstOrder_tendsto`.
- **Dynamic clearance with aging and damage**: `dynamicClearance_invariant_antitone`,
  `isVivoLocalSol_of_isDynamicClearanceSol_eq`, `dynamicClearance_equilibria`,
  `dynamicClearance_moment_closure`, `dynamicClearance_tendsto_basal`.

## Source correspondence

Corresponds to `drug_model_paper.tex` (`arXiv:2407.03905v1`),
Section 2.2 (lines 400–415, `\eqref{cond1}`–`\eqref{eq:lcrit_decreasing_cl}`) and Section 2.3
(`\eqref{eq:vivo6}`).
-/

public section

namespace Papers.arxiv_2407_03905

open Filter Topology

/-! ### Section 2.2 (Part 2a): Linearly Increasing Clearance $\lambda_i = i \lambda_0$ -/

private lemma linearClearance_stepFactor_nonneg {kPlus m0 lam0 : ℝ}
    (hk : 0 ≤ kPlus) (hm : 0 ≤ m0) (hlam : 0 ≤ lam0) (j : ℕ) :
    0 ≤ stepFactor kPlus m0 (fun i ↦ (i : ℝ) * lam0) j := by
  rw [stepFactor_def]; positivity

private lemma linearClearance_stepFactor_le_one {kPlus m0 lam0 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) (hlam : 0 ≤ lam0) (j : ℕ) :
    stepFactor kPlus m0 (fun i ↦ (i : ℝ) * lam0) j ≤ 1 := by
  rw [stepFactor_def, div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) j]

private lemma linearClearance_steadyProfile_le_pow {kPlus m0 lam0 L : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) (hL : 0 < L) (hlam : L ≤ lam0) {N : ℕ}
    (hN : 2 ≤ N) (hNstep : 2 * kPlus * m0 / ((N : ℝ) * L) ≤ 1 / 2) (i : ℕ) :
    steadyProfile kPlus m0 (fun n ↦ (n : ℝ) * lam0) i ≤ (1 / 2 : ℝ) ^ (i - N) := by
  have hlam_pos : 0 < lam0 := hL.trans_le hlam
  have hle1 : ∀ n : ℕ, steadyProfile kPlus m0 (fun k ↦ (k : ℝ) * lam0) n ≤ 1 := fun n ↦ by
    rw [steadyProfile_def]
    exact Finset.prod_le_one₀
      (fun j _ ↦ linearClearance_stepFactor_nonneg hk.le hm.le hlam_pos.le j)
      (fun j _ ↦ linearClearance_stepFactor_le_one hk hm hlam_pos.le j)
  induction i with
  | zero => simpa using hle1 0
  | succ i ih =>
    by_cases hi : i + 1 ≤ N
    · rw [Nat.sub_eq_zero_of_le hi, pow_zero]; exact hle1 (i + 1)
    · rw [steadyProfile_succ kPlus m0 _ (hN.trans (by omega)),
        show i + 1 - N = (i - N) + 1 by omega, pow_succ']
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hmul : (N : ℝ) * L ≤ ((i + 1 : ℕ) : ℝ) * lam0 :=
        mul_le_mul (by exact_mod_cast (by omega : N ≤ i + 1)) hlam hL.le (by positivity)
      have hstep : stepFactor kPlus m0 (fun n ↦ (n : ℝ) * lam0) (i + 1) ≤ 1 / 2 := by
        rw [stepFactor_def]
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith [show 0 < 2 * kPlus * m0 by positivity])).trans hNstep
      exact mul_le_mul hstep ih (steadyProfile_nonneg hk.le hm.le (fun n _ ↦ by positivity) i)
        (by norm_num)

private lemma linearClearance_summable_half_pow (N : ℕ) :
    Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2 - N)) := by
  rw [← summable_nat_add_iff N]
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).summable
  have h2 := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [show (fun k : ℕ ↦ ((k + N + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + N + 2 - N)) =
      (fun k : ℕ ↦ (1 / 4 : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) +
        (((N + 2 : ℕ) : ℝ) / 4) * (1 / 2 : ℝ) ^ k) by
    ext k; rw [show k + N + 2 - N = k + 2 by omega]; push_cast; ring]
  exact (h1.const_smul (1 / 4 : ℝ)).add (h2.const_smul (((N + 2 : ℕ) : ℝ) / 4))

private lemma linearClearance_exists_cutoff (kPlus m0 : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ N : ℕ, 2 ≤ N ∧ 2 * kPlus * m0 / ((N : ℝ) * L) ≤ 1 / 2 := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * kPlus * m0 / L)
  refine ⟨max N0 2, le_max_right _ _, ?_⟩
  have hN_gt : 4 * kPlus * m0 / L < (max N0 2 : ℕ) :=
    lt_of_lt_of_le hN0 (by exact_mod_cast le_max_left N0 2)
  have hN_pos : (0 : ℝ) < (max N0 2 : ℕ) := by exact_mod_cast (by omega : 0 < max N0 2)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [(div_lt_iff₀ hL).mp hN_gt]

/-- For every positive slope $\lambda_0 > 0$, the linearly increasing clearance profile
$\lambda_i = i \lambda_0$ satisfies convergence condition (C2). -/
theorem linearClearance_steadyCond2 {kPlus m0 lam0 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) (hlam : 0 < lam0) :
    SteadyCond2 kPlus m0 (fun i ↦ (i : ℝ) * lam0) := by
  rw [steadyCond2_def]
  obtain ⟨N, hN2, hNstep⟩ := linearClearance_exists_cutoff kPlus m0 hlam
  exact Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (by positivity)
      (steadyProfile_nonneg hk.le hm.le (fun i _ ↦ by positivity) _))
    (fun k ↦ mul_le_mul_of_nonneg_left
      (linearClearance_steadyProfile_le_pow hk hm hlam le_rfl hN2 hNstep (k + 2)) (by positivity))
    (linearClearance_summable_half_pow N)

/-- For every positive slope $\lambda_0 > 0$, the linearly increasing clearance profile
$\lambda_i = i \lambda_0$ satisfies vanishing tail condition (C1). -/
theorem linearClearance_steadyCond1 {kPlus m0 lam0 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) (hlam : 0 < lam0) :
    SteadyCond1 kPlus m0 (fun i ↦ (i : ℝ) * lam0) := by
  rw [steadyCond1_def, ← tendsto_add_atTop_iff_nat 2]
  have hs := linearClearance_steadyCond2 hk hm hlam
  rw [steadyCond2_def] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs.tendsto_atTop_zero
    (fun k ↦ steadyProfile_nonneg hk.le hm.le (fun i _ ↦ by positivity) (k + 2))
    (fun k ↦ le_mul_of_one_le_left
      (steadyProfile_nonneg hk.le hm.le (fun i _ ↦ by positivity) (k + 2))
      (by exact_mod_cast (by omega : 1 ≤ k + 2)))

private lemma linearClearance_steadyProfile_anti {kPlus m0 lam1 lam2 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) (h1 : 0 < lam1) (h12 : lam1 < lam2) :
    (∀ i : ℕ, steadyProfile kPlus m0 (fun n ↦ (n : ℝ) * lam2) i ≤
      steadyProfile kPlus m0 (fun n ↦ (n : ℝ) * lam1) i) ∧
    steadyProfile kPlus m0 (fun n ↦ (n : ℝ) * lam2) 3 <
      steadyProfile kPlus m0 (fun n ↦ (n : ℝ) * lam1) 3 := by
  have hstep_lt : ∀ {j : ℕ}, 1 ≤ j → stepFactor kPlus m0 (fun n ↦ (n : ℝ) * lam2) j <
      stepFactor kPlus m0 (fun n ↦ (n : ℝ) * lam1) j := fun {j} hj ↦ by
    rw [stepFactor_def, stepFactor_def]
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [steadyProfile_def, steadyProfile_def]
    exact Finset.prod_le_prod₀
      (fun j _ ↦ linearClearance_stepFactor_nonneg hk.le hm.le (h1.trans h12).le j)
      (fun j hj ↦ (hstep_lt (by simp only [Finset.mem_Icc] at hj; omega)).le)
  · rw [steadyProfile_succ kPlus m0 _ (le_refl 2), steadyProfile_succ kPlus m0 _ (le_refl 2),
      steadyProfile_two, steadyProfile_two, mul_one, mul_one]
    exact hstep_lt (by omega)

/-- The steady-state mass factor $\Delta(\lambda_0)$ for $\lambda_i = i \lambda_0$ is strictly
decreasing on $(0, \infty)$. -/
theorem linearClearance_steadyMassFactor_strictAnti {kPlus m0 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) :
    StrictAntiOn (fun lam0 ↦ steadyMassFactor kPlus m0 (fun i ↦ (i : ℝ) * lam0))
      (Set.Ioi 0) := by
  intro lam1 hlam1 lam2 hlam2 hlt; dsimp only
  rw [steadyMassFactor_def, steadyMassFactor_def, aggMass_def, aggMass_def]
  have hs1 : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
      steadyProfile kPlus m0 (fun i ↦ (i : ℝ) * lam1) (k + 2)) := by
    simpa only [steadyCond2_def] using linearClearance_steadyCond2 hk hm hlam1
  have hs2 : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
      steadyProfile kPlus m0 (fun i ↦ (i : ℝ) * lam2) (k + 2)) := by
    simpa only [steadyCond2_def] using linearClearance_steadyCond2 hk hm hlam2
  obtain ⟨hle, h3⟩ := linearClearance_steadyProfile_anti hk hm hlam1 hlt
  exact Summable.tsum_lt_tsum (i := 1)
    (fun k ↦ mul_le_mul_of_nonneg_left (hle (k + 2)) (by positivity))
    (mul_lt_mul_of_pos_left h3 (by norm_num)) hs2 hs1

/-- The steady-state mass factor $\Delta(\lambda_0)$ for $\lambda_i = i \lambda_0$ is continuous
on $(0, \infty)$. -/
theorem linearClearance_steadyMassFactor_continuousOn {kPlus m0 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) :
    ContinuousOn (fun lam0 ↦ steadyMassFactor kPlus m0 (fun i ↦ (i : ℝ) * lam0))
      (Set.Ioi 0) := by
  intro lam0 hlam0
  have hL : 0 < lam0 / 2 := half_pos hlam0
  have hL_lt : lam0 / 2 < lam0 := half_lt_self hlam0
  obtain ⟨N, hN2, hNstep⟩ := linearClearance_exists_cutoff kPlus m0 hL
  let f : ℕ → ℝ → ℝ := fun k x ↦
    ((k + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 (fun i ↦ (i : ℝ) * x) (k + 2)
  have hf_cont : ∀ k : ℕ, ContinuousOn (f k) (Set.Ioi (lam0 / 2)) := fun k ↦ by
    refine continuousOn_const.mul ?_; simp only [steadyProfile_def]
    refine continuousOn_finsetProd (Finset.Icc 3 (k + 2)) fun j _ ↦ ?_; simp only [stepFactor_def]
    exact continuousOn_const.div ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      fun x hx ↦ by have hxL : 0 < x := hL.trans hx; positivity
  have hfu : ∀ k x, x ∈ Set.Ioi (lam0 / 2) →
      ‖f k x‖ ≤ ((k + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 2 - N) := fun k x hx ↦ by
    have hx_pos : 0 < x := hL.trans hx
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (steadyProfile_nonneg hk.le hm.le (fun i _ ↦ by positivity) (k + 2)))]
    exact mul_le_mul_of_nonneg_left
      (linearClearance_steadyProfile_le_pow hk hm hL (le_of_lt hx) hN2 hNstep (k + 2))
      (by positivity)
  have hwithin : ContinuousWithinAt (fun x ↦ ∑' k : ℕ, f k x) (Set.Ioi 0) lam0 :=
    ((continuousOn_tsum hf_cont (linearClearance_summable_half_pow N) hfu) lam0 hL_lt).mono_left
      (nhdsWithin_le_iff.mpr (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hL_lt)))
  simpa only [f, steadyMassFactor_def, aggMass_def] using hwithin

/-- As $\lambda_0 \to 0^+$, the steady-state mass factor for $\lambda_i = i \lambda_0$ diverges
to $+\infty$. -/
theorem linearClearance_steadyMassFactor_tendsto_zero {kPlus m0 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) :
    Tendsto (fun lam0 ↦ steadyMassFactor kPlus m0 (fun i ↦ (i : ℝ) * lam0))
      (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro B; obtain ⟨N, hN⟩ := exists_nat_gt B
  let S : ℝ → ℝ := fun lam0 ↦ ∑ k ∈ Finset.range N,
    ((k + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 (fun i ↦ (i : ℝ) * lam0) (k + 2)
  have hS_tend : Tendsto S (𝓝[>] 0) (nhds (∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ))) := by
    refine tendsto_finsetSum (Finset.range N) fun k _ ↦ ?_
    have hprof_t : Tendsto (fun lam0 ↦ steadyProfile kPlus m0 (fun i ↦ (i : ℝ) * lam0) (k + 2))
        (𝓝[>] 0) (nhds 1) := by
      simp only [steadyProfile_def]; rw [← Finset.prod_const_one (s := Finset.Icc 3 (k + 2))]
      refine tendsto_finsetProd (Finset.Icc 3 (k + 2)) fun j _ ↦ ?_; simp only [stepFactor_def]
      have hcat : ContinuousAt
          (fun lam0 : ℝ ↦ (2 * kPlus * m0) / ((j : ℝ) * lam0 + 2 * kPlus * m0)) 0 :=
        continuousAt_const.div ((continuousAt_const.mul continuousAt_id).add continuousAt_const)
          (by dsimp; positivity)
      simpa only [mul_zero, zero_add, div_self (show 2 * kPlus * m0 ≠ 0 by positivity)] using
        hcat.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [mul_one] using tendsto_const_nhds.mul hprof_t
  have hBN : B < ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) := by
    have hsum : (N : ℝ) ≤ ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) := by
      simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦
        (by exact_mod_cast (by omega : 1 ≤ k + 2) : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
    linarith
  filter_upwards [hS_tend.eventually (Ioi_mem_nhds hBN), self_mem_nhdsWithin] with lam0 hS_gt hlam0
  have hlam0_pos : 0 < lam0 := hlam0
  have hsum : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
      steadyProfile kPlus m0 (fun i ↦ (i : ℝ) * lam0) (k + 2)) := by
    simpa only [steadyCond2_def] using linearClearance_steadyCond2 hk hm hlam0_pos
  have hS_le : S lam0 ≤ steadyMassFactor kPlus m0 (fun i ↦ (i : ℝ) * lam0) := by
    rw [steadyMassFactor_def, aggMass_def]
    exact Summable.sum_le_tsum (Finset.range N) (fun k _ ↦ mul_nonneg (by positivity)
      (steadyProfile_nonneg hk.le hm.le (fun i _ ↦ mul_nonneg (Nat.cast_nonneg i) hlam0_pos.le) _))
      hsum
  exact hS_gt.le.trans hS_le

/-- As $\lambda_0 \to \infty$, the steady-state mass factor for $\lambda_i = i \lambda_0$
converges to the dimer baseline value $2$. -/
theorem linearClearance_steadyMassFactor_tendsto_top {kPlus m0 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) :
    Tendsto (fun lam0 ↦ steadyMassFactor kPlus m0 (fun i ↦ (i : ℝ) * lam0))
      atTop (nhds 2) := by
  let f : ℝ → ℕ → ℝ := fun lam0 k ↦
    ((k + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 (fun i ↦ (i : ℝ) * lam0) (k + 2)
  let bound : ℕ → ℝ := fun k ↦
    ((k + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 (fun i ↦ (i : ℝ) * 1) (k + 2)
  let g : ℕ → ℝ := fun k ↦ if k = 0 then (2 : ℝ) else 0
  have h_sum : Summable bound := by
    simpa only [bound, steadyCond2_def] using linearClearance_steadyCond2 hk hm zero_lt_one
  have h_lim : ∀ k : ℕ, Tendsto (fun lam0 ↦ f lam0 k) atTop (nhds (g k)) := fun k ↦ by
    cases k with
    | zero => simp [f, g, steadyProfile_two]
    | succ k =>
      simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hzero : Tendsto (fun lam0 : ℝ ↦ ((k + 3 : ℕ) : ℝ) *
          stepFactor kPlus m0 (fun i ↦ (i : ℝ) * lam0) 3) atTop (nhds 0) := by
        have ht : Tendsto (fun lam0 : ℝ ↦ (2 * kPlus * m0) / ((3 : ℝ) * lam0 + 2 * kPlus * m0))
            atTop (nhds 0) := tendsto_const_nhds.div_atTop
          ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3)).atTop_add tendsto_const_nhds)
        simpa only [stepFactor_def, Nat.cast_ofNat, mul_zero] using tendsto_const_nhds.mul ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam0 hlam0
        exact mul_nonneg (by positivity)
          (steadyProfile_nonneg hk.le hm.le (fun i _ ↦ by positivity) _)
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam0 hlam0
        have hlam0_pos : 0 < lam0 := zero_lt_one.trans_le hlam0
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [steadyProfile_def, ← Finset.mul_prod_erase (Finset.Icc 3 (k + 3)) _
          (by simp : 3 ∈ Finset.Icc 3 (k + 3))]
        exact mul_le_of_le_one_right (linearClearance_stepFactor_nonneg hk.le hm.le hlam0_pos.le 3)
          (Finset.prod_le_one₀
            (fun j _ ↦ linearClearance_stepFactor_nonneg hk.le hm.le hlam0_pos.le j)
            (fun j _ ↦ linearClearance_stepFactor_le_one hk hm hlam0_pos.le j))
  have h_bound : ∀ᶠ lam0 in atTop, ∀ k : ℕ, ‖f lam0 k‖ ≤ bound k := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam0 hlam0 k
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (steadyProfile_nonneg hk.le hm.le (fun i _ ↦ by positivity) _))]
    rcases eq_or_lt_of_le hlam0 with rfl | hlt
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left
        ((linearClearance_steadyProfile_anti hk hm zero_lt_one hlt).1 (k + 2)) (by positivity)
  have htend := tendsto_tsum_of_dominated_convergence h_sum h_lim h_bound
  rw [show ∑' k : ℕ, g k = 2 by simp [g]] at htend
  simpa only [f, steadyMassFactor_def, aggMass_def] using htend

private lemma constClearance_steadyProfile (kPlus m0 lam : ℝ) (k : ℕ) :
    steadyProfile kPlus m0 (fun _ ↦ lam) (k + 2) =
      ((2 * kPlus * m0) / (lam + 2 * kPlus * m0)) ^ k := by
  induction k with
  | zero => simp [steadyProfile_two]
  | succ k ih => rw [steadyProfile_succ kPlus m0 _ (by omega), ih, stepFactor_def, pow_succ']

private lemma constClearance_hasSum {kPlus m0 lam : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) (hlam : 0 < lam) :
    HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 (fun _ ↦ lam) (k + 2))
      ((2 * lam + 2 * kPlus * m0) * (lam + 2 * kPlus * m0) / lam ^ 2) := by
  let a : ℝ := 2 * kPlus * m0
  let r : ℝ := a / (lam + a)
  have ha : 0 < a := by positivity
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hnorm_lt : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_nn]
  have hsum : HasSum (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * r ^ k) (r / (1 - r) ^ 2 + 2 * (1 - r)⁻¹) := by
    rw [show (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * r ^ k) =
        (fun k : ℕ ↦ (k : ℝ) * r ^ k + (2 : ℝ) * r ^ k) by ext k; push_cast; ring]
    exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm_lt).add
      ((hasSum_geometric_of_lt_one hr_nn hr_lt).const_smul (2 : ℝ))
  have h1 : lam + a ≠ 0 := by positivity
  have h2 : lam ≠ 0 := hlam.ne'
  have hval : r / (1 - r) ^ 2 + 2 * (1 - r)⁻¹ = (2 * lam + a) * (lam + a) / lam ^ 2 := by
    rw [show 1 - r = lam / (lam + a) by dsimp [r]; field_simp; ring]; dsimp [r]; field_simp; ring
  rw [hval] at hsum
  exact hsum.congr_fun fun k ↦ by rw [constClearance_steadyProfile]

private lemma critClearance_eq_zero_steadyCond3 {k2 kPlus m0 : ℝ}
    (hk2 : 0 < k2) (hk : 0 < kPlus) (hm : 0 < m0) :
    -(critClearance k2 kPlus m0) - 2 * kPlus * m0 +
      k2 * m0 ^ 2 * steadyMassFactor kPlus m0 (fun _ ↦ critClearance k2 kPlus m0) = 0 := by
  set lamC := critClearance k2 kPlus m0
  have hlamC_pos : 0 < lamC := by dsimp only [lamC]; rw [critClearance_def]; positivity
  have hlamC_ne : lamC ≠ 0 := hlamC_pos.ne'
  have hsq : -lamC ^ 2 + 2 * k2 * m0 ^ 2 * lamC + 2 * kPlus * k2 * m0 ^ 3 = 0 := by
    have hsub : lamC - k2 * m0 ^ 2 = Real.sqrt (k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus)) := by
      dsimp only [lamC]; rw [critClearance_def]; ring
    linarith [Real.sq_sqrt (show 0 ≤ k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus) by positivity),
      show (lamC - k2 * m0 ^ 2) ^ 2 = (Real.sqrt (k2 * m0 ^ 3 * (k2 * m0 + 2 * kPlus))) ^ 2 by
        rw [hsub]]
  rw [steadyMassFactor_def, aggMass_def, (constClearance_hasSum hk hm hlamC_pos).tsum_eq]
  rw [show -lamC - 2 * kPlus * m0 + k2 * m0 ^ 2 *
      ((2 * lamC + 2 * kPlus * m0) * (lamC + 2 * kPlus * m0) / lamC ^ 2) =
      (lamC + 2 * kPlus * m0) *
        (-lamC ^ 2 + 2 * k2 * m0 ^ 2 * lamC + 2 * kPlus * k2 * m0 ^ 3) / lamC ^ 2 by
    field_simp; ring, hsq, mul_zero, zero_div]

/-- There exists a unique critical slope $\lambda_{0,\mathrm{crit}} > 0$ for the linearly
increasing clearance $\lambda_i = i \lambda_0$ separating satisfaction and violation of (C3), and
this threshold is strictly below half the uniform critical clearance
$\lambda_{\mathrm{crit}} / 2$. -/
theorem existsUnique_linearClearance_crit {k2 kPlus m0 : ℝ}
    (hk2 : 0 < k2) (hk : 0 < kPlus) (hm : 0 < m0) :
    ∃! lamCrit : ℝ, 0 < lamCrit ∧ lamCrit < critClearance k2 kPlus m0 / 2 ∧
      ∀ lam0 > 0, (SteadyCond3 k2 kPlus m0 (fun i ↦ (i : ℝ) * lam0) ↔ lam0 < lamCrit) := by
  let g : ℝ → ℝ := fun lam0 ↦ -((2 : ℝ) * lam0) - 2 * kPlus * m0 +
    k2 * m0 ^ 2 * steadyMassFactor kPlus m0 (fun i ↦ (i : ℝ) * lam0)
  have hg_iff : ∀ lam0, SteadyCond3 k2 kPlus m0 (fun i ↦ (i : ℝ) * lam0) ↔ 0 < g lam0 :=
    fun lam0 ↦ by rw [steadyCond3_def]; simp only [g, Nat.cast_ofNat]
  have hg_anti : StrictAntiOn g (Set.Ioi 0) := fun x hx y hy hxy ↦ by
    have hΔ := linearClearance_steadyMassFactor_strictAnti hk hm hx hy hxy
    have hk2m : 0 < k2 * m0 ^ 2 := by positivity
    dsimp only [g]; nlinarith
  let lamC : ℝ := critClearance k2 kPlus m0
  have hlamC_pos : 0 < lamC := by dsimp only [lamC]; rw [critClearance_def]; positivity
  have hhalf_pos : 0 < lamC / 2 := half_pos hlamC_pos
  have hg_half_neg : g (lamC / 2) < 0 := by
    have hΔ_lt : steadyMassFactor kPlus m0 (fun i ↦ (i : ℝ) * (lamC / 2)) <
        steadyMassFactor kPlus m0 (fun _ ↦ lamC) := by
      rw [steadyMassFactor_def, steadyMassFactor_def, aggMass_def, aggMass_def]
      have hs1 : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
          steadyProfile kPlus m0 (fun i ↦ (i : ℝ) * (lamC / 2)) (k + 2)) := by
        simpa only [steadyCond2_def] using linearClearance_steadyCond2 hk hm hhalf_pos
      have hstep_lt : ∀ j ≥ 3, stepFactor kPlus m0 (fun i ↦ (i : ℝ) * (lamC / 2)) j <
          stepFactor kPlus m0 (fun _ ↦ lamC) j := fun j hj ↦ by
        rw [stepFactor_def, stepFactor_def]
        refine div_lt_div_of_pos_left (by positivity) (by positivity) ?_
        have hj_gt : (2 : ℝ) < j := by exact_mod_cast (by omega : 2 < j)
        nlinarith
      refine Summable.tsum_lt_tsum (i := 1) (fun k ↦ mul_le_mul_of_nonneg_left ?_ (by positivity))
        (mul_lt_mul_of_pos_left ?_ (by norm_num)) hs1
        (constClearance_hasSum hk hm hlamC_pos).summable
      · rw [steadyProfile_def, steadyProfile_def]
        exact Finset.prod_le_prod₀ (fun j _ ↦ by rw [stepFactor_def]; positivity)
          (fun j hj ↦ (hstep_lt j (Finset.mem_Icc.mp hj).1).le)
      · rw [steadyProfile_succ kPlus m0 _ (le_refl 2), steadyProfile_succ kPlus m0 _ (le_refl 2),
          steadyProfile_two, steadyProfile_two, mul_one, mul_one]
        exact hstep_lt 3 (le_refl 3)
    have hcrit_eq := critClearance_eq_zero_steadyCond3 hk2 hk hm
    have hk2m : 0 < k2 * m0 ^ 2 := by positivity
    dsimp only [g]; linarith [mul_lt_mul_of_pos_left hΔ_lt hk2m]
  have hg_tend : Tendsto g (𝓝[>] 0) atTop :=
    (((by fun_prop : Continuous fun lam0 : ℝ ↦ -((2 : ℝ) * lam0) - 2 * kPlus * m0).continuousAt
      |>.tendsto.mono_left nhdsWithin_le_nhds)).add_atTop
      ((linearClearance_steadyMassFactor_tendsto_zero hk hm).const_mul_atTop (by positivity))
  obtain ⟨a0, ⟨ha0_pos_g, ha0_lt⟩, ha0_pos⟩ :=
    (((hg_tend.eventually (eventually_gt_atTop (0 : ℝ))).and
      (nhdsWithin_le_nhds (Iio_mem_nhds hhalf_pos))).and self_mem_nhdsWithin).exists
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    ((continuousOn_const.mul continuousOn_id).neg.sub continuousOn_const).add
      (continuousOn_const.mul (linearClearance_steadyMassFactor_continuousOn hk hm))
  obtain ⟨lamCrit, hlamCrit_Icc, hlamCrit_eq⟩ := intermediate_value_Icc' ha0_lt.le
    (hg_cont.mono fun x hx ↦ ha0_pos.trans_le hx.1) ⟨hg_half_neg.le, ha0_pos_g.le⟩
  have hlamCrit_pos : 0 < lamCrit := ha0_pos.trans_le hlamCrit_Icc.1
  have hlamCrit_lt : lamCrit < lamC / 2 :=
    lt_of_le_of_ne hlamCrit_Icc.2 fun hEq ↦ by rw [hEq] at hlamCrit_eq; linarith
  have hiff : ∀ lam0 > 0, SteadyCond3 k2 kPlus m0 (fun i ↦ (i : ℝ) * lam0) ↔ lam0 < lamCrit := by
    intro lam0 hlam0; rw [hg_iff]
    refine ⟨fun hg0 ↦ by_contra fun hnot ↦ ?_,
      fun hlt ↦ by linarith [hg_anti hlam0 hlamCrit_pos hlt]⟩
    rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hlt
    · linarith
    · linarith [hg_anti hlamCrit_pos hlam0 hlt]
  refine ⟨lamCrit, ⟨hlamCrit_pos, hlamCrit_lt, hiff⟩, fun y ⟨hy_pos, _, hy_iff⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_trichotomy y lamCrit with hlt | heq | hgt
  · linarith [(hy_iff y hy_pos).mp ((hiff y hy_pos).mpr hlt)]
  · exact hne heq
  · linarith [(hiff lamCrit hlamCrit_pos).mp ((hy_iff lamCrit hlamCrit_pos).mpr hgt)]

/-- Unique critical slope $\lambda_{0,\mathrm{crit}}(k_2, k_+, m_0)$ for the linearly increasing
clearance profile $\lambda_i = i \lambda_0$, characterized by `existsUnique_linearClearance_crit`.
-/
noncomputable def linearCritClearance (k2 kPlus m0 : ℝ) : ℝ :=
  if h : 0 < k2 ∧ 0 < kPlus ∧ 0 < m0 then
    Classical.choose (existsUnique_linearClearance_crit h.1 h.2.1 h.2.2)
  else 0

/-- Positivity, upper bound `critClearance / 2`, and `(C3)` threshold equivalence for
`linearCritClearance` in the linearly increasing clearance regime `λ_i = i λ_0`. -/
theorem linearCritClearance_spec {k2 kPlus m0 : ℝ}
    (hk2 : 0 < k2) (hk : 0 < kPlus) (hm : 0 < m0) :
    0 < linearCritClearance k2 kPlus m0 ∧
    linearCritClearance k2 kPlus m0 < critClearance k2 kPlus m0 / 2 ∧
    ∀ lam0 > 0, (SteadyCond3 k2 kPlus m0 (fun i ↦ (i : ℝ) * lam0) ↔
      lam0 < linearCritClearance k2 kPlus m0) := by
  have h : 0 < k2 ∧ 0 < kPlus ∧ 0 < m0 := ⟨hk2, hk, hm⟩
  simpa only [linearCritClearance, dite_eq_left h] using
    (Classical.choose_spec (existsUnique_linearClearance_crit hk2 hk hm)).1

/-- For fixed $k_+, m_0 > 0$, the critical linear clearance slope `linearCritClearance` is
strictly increasing in the secondary nucleation rate $k_2 > 0$. -/
theorem linearCritClearance_strictMono_k2 {kPlus m0 : ℝ} (hk : 0 < kPlus) (hm : 0 < m0) :
    StrictMonoOn (fun k2 ↦ linearCritClearance k2 kPlus m0) (Set.Ioi 0) := by
  intro k₁ hk₁ k₂ hk₂ hlt; dsimp only
  have hk₁_pos : 0 < k₁ := hk₁
  have hk₂_pos : 0 < k₂ := hk₂
  obtain ⟨hL1_pos, _, hiff1⟩ := linearCritClearance_spec hk₁_pos hk hm
  obtain ⟨_, _, hiff2⟩ := linearCritClearance_spec hk₂_pos hk hm
  have hDelta_pos : 0 < steadyMassFactor kPlus m0
      (fun i ↦ (i : ℝ) * linearCritClearance k₁ kPlus m0) := by
    rw [steadyMassFactor_def, aggMass_def]
    have hsum : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
        steadyProfile kPlus m0 (fun i ↦ (i : ℝ) * linearCritClearance k₁ kPlus m0) (k + 2)) := by
      simpa only [steadyCond2_def] using linearClearance_steadyCond2 hk hm hL1_pos
    rw [hsum.tsum_eq_zero_add]
    have htail : 0 ≤ ∑' k : ℕ, ((k + 1 + 2 : ℕ) : ℝ) *
        steadyProfile kPlus m0 (fun i ↦ (i : ℝ) * linearCritClearance k₁ kPlus m0) (k + 1 + 2) :=
      tsum_nonneg fun k ↦ mul_nonneg (by positivity)
        (steadyProfile_nonneg hk.le hm.le (fun i _ ↦ by positivity) _)
    have h0 : ((0 + 2 : ℕ) : ℝ) *
        steadyProfile kPlus m0 (fun i ↦ (i : ℝ) * linearCritClearance k₁ kPlus m0) (0 + 2) = 2 := by
      simp
    linarith
  have hnot1 : ¬ SteadyCond3 k₁ kPlus m0 (fun i ↦ (i : ℝ) * linearCritClearance k₁ kPlus m0) := by
    rw [hiff1 _ hL1_pos]; exact lt_irrefl _
  rw [steadyCond3_def, not_lt] at hnot1
  have hge0 : -(2 : ℝ) * linearCritClearance k₁ kPlus m0 - 2 * kPlus * m0 +
      k₁ * m0 ^ 2 * steadyMassFactor kPlus m0
        (fun i ↦ (i : ℝ) * linearCritClearance k₁ kPlus m0) = 0 := by
    have hcont : ContinuousOn (fun lam0 ↦ -((2 : ℝ) * lam0) - 2 * kPlus * m0 +
        k₁ * m0 ^ 2 * steadyMassFactor kPlus m0 (fun i ↦ (i : ℝ) * lam0)) (Set.Ioi 0) :=
      ((continuousOn_const.mul continuousOn_id).neg.sub continuousOn_const).add
        (continuousOn_const.mul (linearClearance_steadyMassFactor_continuousOn hk hm))
    have hval_ge : 0 ≤ -((2 : ℝ) * linearCritClearance k₁ kPlus m0) - 2 * kPlus * m0 +
        k₁ * m0 ^ 2 * steadyMassFactor kPlus m0
          (fun i ↦ (i : ℝ) * linearCritClearance k₁ kPlus m0) := by
      have htend : Tendsto (fun lam0 ↦ -((2 : ℝ) * lam0) - 2 * kPlus * m0 +
          k₁ * m0 ^ 2 * steadyMassFactor kPlus m0 (fun i ↦ (i : ℝ) * lam0))
          (𝓝[<] linearCritClearance k₁ kPlus m0)
          (𝓝 (-((2 : ℝ) * linearCritClearance k₁ kPlus m0) - 2 * kPlus * m0 +
            k₁ * m0 ^ 2 * steadyMassFactor kPlus m0
              (fun i ↦ (i : ℝ) * linearCritClearance k₁ kPlus m0))) :=
        (hcont.continuousAt (Ioi_mem_nhds hL1_pos)).tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hL1_pos] with x hx
      have hx_c3 := (hiff1 x hx.1).mpr hx.2
      rw [steadyCond3_def] at hx_c3
      simpa using hx_c3.le
    simp only [Nat.cast_ofNat] at hnot1
    linarith
  have hc3_2 : SteadyCond3 k₂ kPlus m0 (fun i ↦ (i : ℝ) * linearCritClearance k₁ kPlus m0) := by
    rw [steadyCond3_def]
    have hinc : k₁ * m0 ^ 2 * steadyMassFactor kPlus m0
        (fun i ↦ (i : ℝ) * linearCritClearance k₁ kPlus m0) <
        k₂ * m0 ^ 2 * steadyMassFactor kPlus m0
          (fun i ↦ (i : ℝ) * linearCritClearance k₁ kPlus m0) := by
      rw [mul_assoc, mul_assoc]
      exact mul_lt_mul_of_pos_right hlt (mul_pos (sq_pos_of_pos hm) hDelta_pos)
    simp only [Nat.cast_ofNat]
    linarith
  exact (hiff2 _ hL1_pos).mp hc3_2

/-! ### Section 2.2 (Part 2b): Inverse-Size Clearance $\lambda_i = \lambda_0 / i$ -/

private lemma invClearance_stepFactor_eq {kPlus m0 : ℝ} (hk : 0 < kPlus) (hm : 0 < m0)
    (lam0 : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    stepFactor kPlus m0 (fun i ↦ lam0 / (i : ℝ)) j =
      (j : ℝ) / ((j : ℝ) + lam0 / (2 * kPlus * m0)) := by
  rw [stepFactor_def]
  have ha : 2 * kPlus * m0 ≠ 0 := by positivity
  have hj_ne : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  field_simp; ring

private lemma tendsto_exp_neg_mul_sum_Ico {K : ℕ} (hK : 1 ≤ K) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : ℕ ↦ Real.exp (-a * ∑ j ∈ Finset.Ico K (K + m), (1 : ℝ) / (j : ℝ)))
      atTop (nhds 0) := by
  let tail : ℝ := -(∑ j ∈ Finset.range K, (1 : ℝ) / ((j : ℝ) + 1))
  have hharm : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.Ico K (K + m), (1 : ℝ) / (j : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun m ↦ ?_) ((Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
      (tendsto_add_atTop_nat K)).atTop_add (tendsto_const_nhds (x := tail)))
    dsimp only [tail, Function.comp_def]
    rw [← sub_eq_add_neg, add_comm m K, ← Finset.sum_Ico_eq_sub _ (by omega : K ≤ K + m)]
    exact Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_left zero_le_one
      (by exact_mod_cast (by have := (Finset.mem_Ico.mp hj).1; omega : 0 < j) : (0 : ℝ) < j)
      (by linarith [(Finset.mem_Ico.mp hj).1])
  exact Real.tendsto_exp_atBot.comp ((hharm.const_mul_atTop_of_neg (by linarith)).congr fun _ ↦ rfl)

/-- For the inverse-size clearance profile $\lambda_i = \lambda_0 / i$ ($\lambda_0 \ge 0$),
condition (C1) holds if and only if $\lambda_0 > 0$. -/
theorem invClearance_steadyCond1_iff {kPlus m0 lam0 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) (hlam : 0 ≤ lam0) :
    SteadyCond1 kPlus m0 (fun i ↦ lam0 / (i : ℝ)) ↔ 0 < lam0 := by
  rw [steadyCond1_def]
  constructor
  · intro htend
    rcases eq_or_lt_of_le hlam with rfl | hpos
    · have hconst : ∀ i : ℕ, steadyProfile kPlus m0 (fun n ↦ (0 : ℝ) / (n : ℝ)) i = 1 := fun i ↦ by
        rw [steadyProfile_def]; refine Finset.prod_eq_one fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1 |> fun h ↦ by omega
        rw [invClearance_stepFactor_eq hk hm 0 hj1, zero_div, add_zero, div_self]
        exact_mod_cast (by omega : j ≠ 0)
      exact absurd (tendsto_nhds_unique (htend.congr hconst) tendsto_const_nhds) zero_ne_one
    · exact hpos
  · intro hpos
    let c : ℝ := lam0 / (2 * kPlus * m0)
    have hc : 0 < c := div_pos hpos (by positivity)
    have hprof_le : ∀ m : ℕ, steadyProfile kPlus m0 (fun n ↦ lam0 / (n : ℝ)) (3 + m) ≤
        Real.exp (-(c / (1 + c)) * ∑ j ∈ Finset.Ico 3 (3 + m), (1 : ℝ) / (j : ℝ)) := fun m ↦ by
      rw [steadyProfile_def]
      calc ∏ j ∈ Finset.Icc 3 (3 + m), stepFactor kPlus m0 (fun n ↦ lam0 / (n : ℝ)) j
          ≤ ∏ j ∈ Finset.Icc 3 (3 + m), Real.exp (-(c / ((j : ℝ) + c))) :=
            Finset.prod_le_prod₀
              (fun j hj ↦ by rw [invClearance_stepFactor_eq hk hm lam0
                (by have := (Finset.mem_Icc.mp hj).1; omega)]; positivity)
              (fun j hj ↦ by
                have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
                have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
                rw [invClearance_stepFactor_eq hk hm lam0 hj1,
                  show (j : ℝ) / ((j : ℝ) + c) = -(c / ((j : ℝ) + c)) + 1 by
                    have : (j : ℝ) + c ≠ 0 := by positivity
                    field_simp; ring]
                exact Real.add_one_le_exp _)
        _ = Real.exp (-c * ∑ j ∈ Finset.Icc 3 (3 + m), 1 / ((j : ℝ) + c)) := by
            rw [← Real.exp_sum, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ Real.exp (-(c / (1 + c)) * ∑ j ∈ Finset.Ico 3 (3 + m), (1 : ℝ) / (j : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hIcc : Finset.Icc 3 (3 + m) = Finset.Ico 3 (3 + m + 1) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            rw [hIcc, neg_mul, neg_mul, neg_le_neg_iff, Finset.mul_sum, Finset.mul_sum]
            have hstep : ∑ j ∈ Finset.Ico 3 (3 + m + 1), (c / (1 + c)) * ((1 : ℝ) / (j : ℝ)) ≤
                ∑ j ∈ Finset.Ico 3 (3 + m + 1), c * (1 / ((j : ℝ) + c)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj3 : 3 ≤ j := (Finset.mem_Ico.mp hj).1
              have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
              have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
              rw [div_mul_div_comm, mul_one, mul_one_div]
              exact div_le_div_of_nonneg_left hc.le (by positivity) (by nlinarith)
            exact (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Ico_subset_Ico_right (Nat.le_succ (3 + m)))
              fun j _ _ ↦ by positivity).trans hstep
    rw [← tendsto_add_atTop_iff_nat 3]
    exact (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_exp_neg_mul_sum_Ico (K := 3) (by omega) (by positivity))
      (fun m ↦ steadyProfile_nonneg hk.le hm.le
        (fun n _ ↦ div_nonneg hlam (Nat.cast_nonneg n)) (3 + m))
      hprof_le).congr fun m ↦ by rw [add_comm m 3]

private lemma prod_nat_div_add_two {i : ℕ} (hi : 2 ≤ i) :
    ∏ j ∈ Finset.Icc 3 i, (j : ℝ) / ((j : ℝ) + 2) =
      12 / (((i + 1 : ℕ) : ℝ) * ((i + 2 : ℕ) : ℝ)) := by
  induction i, hi using Nat.le_induction with
  | base => rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.prod_empty]; norm_num
  | succ i hi ih =>
    have hIcc : Finset.Icc 3 (i + 1) = insert (i + 1) (Finset.Icc 3 i) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ih]; push_cast
    have h1 : (i : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (i : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (i : ℝ) + 3 ≠ 0 := by positivity
    field_simp; ring

private def telePoly (c x : ℝ) : ℝ := (c - 1) * x ^ 2 + (c ^ 2 - c + 1) * x + c

private noncomputable def invTeleTerm (kPlus m0 lam0 : ℝ) (k : ℕ) : ℝ :=
  let c := lam0 / (2 * kPlus * m0)
  (telePoly c (k : ℝ) / ((c - 1) * (c - 2))) * steadyProfile kPlus m0 (fun i ↦ lam0 / (i : ℝ)) k

private lemma invTeleTerm_nonneg {kPlus m0 lam0 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) (hc : 2 * (2 * kPlus * m0) < lam0) (k : ℕ) :
    0 ≤ invTeleTerm kPlus m0 lam0 k := by
  dsimp only [invTeleTerm, telePoly]
  have ha : 0 < 2 * kPlus * m0 := by positivity
  have hlam_pos : 0 < lam0 := by linarith
  have hc2 : 2 < lam0 / (2 * kPlus * m0) := (lt_div_iff₀ ha).mpr hc
  have h1 : 0 < lam0 / (2 * kPlus * m0) - 1 := by linarith
  have h2 : 0 < (lam0 / (2 * kPlus * m0)) ^ 2 - lam0 / (2 * kPlus * m0) + 1 := by nlinarith
  have hden : 0 < (lam0 / (2 * kPlus * m0) - 1) * (lam0 / (2 * kPlus * m0) - 2) := by nlinarith
  exact mul_nonneg (div_nonneg (by positivity) hden.le) (steadyProfile_nonneg hk.le hm.le
    (fun i _ ↦ div_nonneg hlam_pos.le (Nat.cast_nonneg i)) k)

private lemma invTeleTerm_sub {kPlus m0 lam0 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) (hc : 2 * (2 * kPlus * m0) < lam0)
    {k : ℕ} (hk2 : 2 ≤ k) :
    invTeleTerm kPlus m0 lam0 k - invTeleTerm kPlus m0 lam0 (k + 1) =
      (k : ℝ) * steadyProfile kPlus m0 (fun i ↦ lam0 / (i : ℝ)) k := by
  dsimp only [invTeleTerm]
  rw [steadyProfile_succ kPlus m0 _ hk2, invClearance_stepFactor_eq hk hm lam0 (by omega)]
  set c := lam0 / (2 * kPlus * m0)
  have hc2 : 2 < c := (lt_div_iff₀ (by positivity)).mpr hc
  have hc1 : c - 1 ≠ 0 := by linarith
  have hc2' : c - 2 ≠ 0 := by linarith
  have hden2 : ((k : ℝ) + 1 + c) ≠ 0 := by positivity
  push_cast; field_simp; simp only [telePoly]; ring

/-- For the inverse-size clearance profile $\lambda_i = \lambda_0 / i$ ($\lambda_0 > 0$),
condition (C2) holds if and only if $\lambda_0 > 2 (2 k_+ m_0)$. -/
theorem invClearance_steadyCond2_iff {kPlus m0 lam0 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) (hlam : 0 < lam0) :
    SteadyCond2 kPlus m0 (fun i ↦ lam0 / (i : ℝ)) ↔ 2 * (2 * kPlus * m0) < lam0 := by
  rw [steadyCond2_def]
  let a : ℝ := 2 * kPlus * m0
  let c : ℝ := lam0 / a
  have ha : 0 < a := by positivity
  constructor
  · intro hsum; by_contra hnot
    have hc_le : c ≤ 2 := (div_le_iff₀ ha).mpr (by simpa [a] using not_lt.mp hnot)
    have hlow : ∀ k : ℕ, 3 / ((k + 2 : ℕ) : ℝ) ≤
        ((k + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 (fun i ↦ lam0 / (i : ℝ)) (k + 2) := fun k ↦ by
      have h12 := prod_nat_div_add_two (i := k + 2) (by omega)
      rw [show k + 2 + 1 = k + 3 by omega, show k + 2 + 2 = k + 4 by omega] at h12
      have hprof_ge : 12 / (((k + 3 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ)) ≤
          steadyProfile kPlus m0 (fun i ↦ lam0 / (i : ℝ)) (k + 2) := by
        rw [← h12, steadyProfile_def]
        refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j hj ↦ ?_
        rw [invClearance_stepFactor_eq hk hm lam0 (by have := (Finset.mem_Icc.mp hj).1; omega)]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg j) (by positivity) (by linarith)
      have hpos : 0 < (((k + 3 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ)) := by positivity
      have hstep : 3 / ((k + 2 : ℕ) : ℝ) ≤
          ((k + 2 : ℕ) : ℝ) * (12 / (((k + 3 : ℕ) : ℝ) * ((k + 4 : ℕ) : ℝ))) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hpos]; push_cast; nlinarith
      exact hstep.trans (mul_le_mul_of_nonneg_left hprof_ge (by positivity))
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp
      (((Summable.of_nonneg_of_le (fun _ ↦ by positivity) hlow hsum).const_smul
        (1 / 3 : ℝ)).congr fun k ↦ by push_cast; ring))
  · intro hc_gt
    refine summable_of_sum_range_le (c := invTeleTerm kPlus m0 lam0 2)
      (fun k ↦ mul_nonneg (by positivity) (steadyProfile_nonneg hk.le hm.le
        (fun i _ ↦ div_nonneg hlam.le (Nat.cast_nonneg i)) (k + 2))) fun n ↦ ?_
    have hcongr : ∑ j ∈ Finset.range n,
        ((j + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 (fun i ↦ lam0 / (i : ℝ)) (j + 2) =
        ∑ j ∈ Finset.range n,
          (invTeleTerm kPlus m0 lam0 (j + 2) - invTeleTerm kPlus m0 lam0 (j + 3)) :=
      Finset.sum_congr rfl fun j _ ↦ (invTeleTerm_sub hk hm hc_gt (by omega)).symm
    rw [hcongr, Finset.sum_range_sub' (fun j ↦ invTeleTerm kPlus m0 lam0 (j + 2)) n, zero_add]
    linarith [invTeleTerm_nonneg hk hm hc_gt (n + 2)]

private lemma invTeleTerm_tendsto_zero {kPlus m0 lam0 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) (hlam : 2 * (2 * kPlus * m0) < lam0) :
    Tendsto (fun n : ℕ ↦ invTeleTerm kPlus m0 lam0 (n + 2)) atTop (nhds 0) := by
  have hlam_pos : 0 < lam0 := by linarith [show 0 < 2 * kPlus * m0 by positivity]
  set c := lam0 / (2 * kPlus * m0)
  have hc2 : 2 < c := (lt_div_iff₀ (by positivity)).mpr hlam
  obtain ⟨K0, hK0⟩ := exists_nat_gt ((c ^ 2 + 1) / (c - 1))
  let K : ℕ := max K0 2
  have hK2 : 2 ≤ K := le_max_right _ _
  have hK_gt : (c ^ 2 + 1) / (c - 1) < (K : ℝ) :=
    lt_of_lt_of_le hK0 (by exact_mod_cast le_max_left K0 2)
  have hstep : ∀ k ≥ K, invTeleTerm kPlus m0 lam0 (k + 1) ≤
      Real.exp (-((c - 2) / (2 * (k : ℝ)))) * invTeleTerm kPlus m0 lam0 k := fun k hk_ge ↦ by
    have hk2 : 2 ≤ k := hK2.trans hk_ge
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hmul : c ^ 2 + 1 < (k : ℝ) * (c - 1) :=
      (div_lt_iff₀ (by linarith)).mp (lt_of_lt_of_le hK_gt (by exact_mod_cast hk_ge))
    have hpoly_le : telePoly c (k : ℝ) ≤ 2 * (c - 1) * (k : ℝ) ^ 2 := by
      dsimp only [telePoly]; nlinarith
    have hden_pos : 0 < (c - 1) * (c - 2) := by nlinarith
    have h1 : telePoly c (k : ℝ) / ((c - 1) * (c - 2)) ≤ 2 * (k : ℝ) ^ 2 / (c - 2) := by
      rw [div_le_div_iff₀ hden_pos (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hpoly_le (show 0 ≤ c - 2 by linarith)]
    have hprof_nn := steadyProfile_nonneg hk.le hm.le
      (fun i _ ↦ div_nonneg hlam_pos.le (Nat.cast_nonneg i)) k
    have hT_le : invTeleTerm kPlus m0 lam0 k ≤ (2 * (k : ℝ) / (c - 2)) *
        ((k : ℝ) * steadyProfile kPlus m0 (fun i ↦ lam0 / (i : ℝ)) k) := by
      dsimp only [invTeleTerm]
      refine (mul_le_mul_of_nonneg_right h1 hprof_nn).trans_eq ?_
      change 2 * (k : ℝ) ^ 2 / (c - 2) * steadyProfile kPlus m0 (fun i ↦ lam0 / (i : ℝ)) k =
        2 * (k : ℝ) / (c - 2) * ((k : ℝ) * steadyProfile kPlus m0 (fun i ↦ lam0 / (i : ℝ)) k)
      ring
    have hdiff := invTeleTerm_sub hk hm hlam hk2
    have hm2 := mul_le_mul_of_nonneg_left hT_le (by positivity : 0 ≤ (c - 2) / (2 * (k : ℝ)))
    have hcancel : ((c - 2) / (2 * (k : ℝ))) * ((2 * (k : ℝ) / (c - 2)) *
        ((k : ℝ) * steadyProfile kPlus m0 (fun i ↦ lam0 / (i : ℝ)) k)) =
        (k : ℝ) * steadyProfile kPlus m0 (fun i ↦ lam0 / (i : ℝ)) k := by field_simp
    have hratio : ((c - 2) / (2 * (k : ℝ))) * invTeleTerm kPlus m0 lam0 k ≤
        (k : ℝ) * steadyProfile kPlus m0 (fun i ↦ lam0 / (i : ℝ)) k := hcancel ▸ hm2
    exact (show invTeleTerm kPlus m0 lam0 (k + 1) ≤ (-((c - 2) / (2 * (k : ℝ))) + 1) *
      invTeleTerm kPlus m0 lam0 k by linarith).trans
      (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (invTeleTerm_nonneg hk hm hlam k))
  have hiter : ∀ m : ℕ, invTeleTerm kPlus m0 lam0 (K + m) ≤ invTeleTerm kPlus m0 lam0 K *
      Real.exp (-((c - 2) / 2) * ∑ j ∈ Finset.Ico K (K + m), (1 : ℝ) / (j : ℝ)) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hIco : Finset.Ico K (K + (m + 1)) = insert (K + m) (Finset.Ico K (K + m)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      calc invTeleTerm kPlus m0 lam0 (K + (m + 1))
          ≤ Real.exp (-((c - 2) / (2 * ((K + m : ℕ) : ℝ)))) *
              invTeleTerm kPlus m0 lam0 (K + m) := hstep (K + m) (by omega)
        _ ≤ Real.exp (-((c - 2) / (2 * ((K + m : ℕ) : ℝ)))) * (invTeleTerm kPlus m0 lam0 K *
              Real.exp (-((c - 2) / 2) * ∑ j ∈ Finset.Ico K (K + m), (1 : ℝ) / (j : ℝ))) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = invTeleTerm kPlus m0 lam0 K *
              Real.exp (-((c - 2) / 2) * ∑ j ∈ Finset.Ico K (K + (m + 1)), (1 : ℝ) / (j : ℝ)) := by
            rw [mul_left_comm, ← Real.exp_add, hIco, Finset.sum_insert (by simp)]; congr 2; ring
  have hexp_zero : Tendsto (fun m : ℕ ↦ invTeleTerm kPlus m0 lam0 K *
      Real.exp (-((c - 2) / 2) * ∑ j ∈ Finset.Ico K (K + m), (1 : ℝ) / (j : ℝ)))
      atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := invTeleTerm kPlus m0 lam0 K)).mul
      (tendsto_exp_neg_mul_sum_Ico (K := K) (by omega) (by linarith))
  rw [← tendsto_add_atTop_iff_nat (K - 2)]
  exact (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp_zero
    (fun m ↦ invTeleTerm_nonneg hk hm hlam (K + m)) hiter).congr fun m ↦ by
      rw [show m + (K - 2) + 2 = K + m by omega]

/-- Whenever $\lambda_0 > 2 (2 k_+ m_0)$, the inverse-size clearance mass factor evaluates in
closed form to $(c + 2)(2c - 1) / ((c - 1)(c - 2))$ where $c = \lambda_0 / (2 k_+ m_0)$. -/
theorem invClearance_steadyMassFactor {kPlus m0 lam0 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) (hlam : 2 * (2 * kPlus * m0) < lam0) :
    let c := lam0 / (2 * kPlus * m0)
    steadyMassFactor kPlus m0 (fun i ↦ lam0 / (i : ℝ)) =
      (c + 2) * (2 * c - 1) / ((c - 1) * (c - 2)) := by
  intro c
  have hlam_pos : 0 < lam0 := by linarith [show 0 < 2 * kPlus * m0 by positivity]
  have h2 : invTeleTerm kPlus m0 lam0 2 = (c + 2) * (2 * c - 1) / ((c - 1) * (c - 2)) := by
    dsimp only [invTeleTerm, telePoly]; rw [steadyProfile_two, mul_one]
    change (((c - 1) * (2 : ℝ) ^ 2 + (c ^ 2 - c + 1) * 2 + c) / ((c - 1) * (c - 2))) = _
    congr 1; ring
  have hsum : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) *
      steadyProfile kPlus m0 (fun i ↦ lam0 / (i : ℝ)) (k + 2)) := by
    simpa only [steadyCond2_def] using (invClearance_steadyCond2_iff hk hm hlam_pos).mpr hlam
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n,
    ((k + 2 : ℕ) : ℝ) * steadyProfile kPlus m0 (fun i ↦ lam0 / (i : ℝ)) (k + 2)
  have hpartial : Tendsto S atTop (nhds (steadyMassFactor kPlus m0 (fun i ↦ lam0 / (i : ℝ)))) := by
    rw [steadyMassFactor_def, aggMass_def]
    exact (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ mul_nonneg (by positivity)
      (steadyProfile_nonneg hk.le hm.le (fun i _ ↦ div_nonneg hlam_pos.le (Nat.cast_nonneg i)) _))
      _).mp hsum.hasSum
  have heq : S = fun n : ℕ ↦ invTeleTerm kPlus m0 lam0 2 - invTeleTerm kPlus m0 lam0 (n + 2) :=
    funext fun n ↦ by
      have hcongr : S n = ∑ k ∈ Finset.range n,
          (invTeleTerm kPlus m0 lam0 (k + 2) - invTeleTerm kPlus m0 lam0 (k + 3)) :=
        Finset.sum_congr rfl fun k _ ↦ (invTeleTerm_sub hk hm hlam (by omega)).symm
      rw [hcongr, Finset.sum_range_sub' (fun k ↦ invTeleTerm kPlus m0 lam0 (k + 2)) n, zero_add]
  have hpartial2 : Tendsto S atTop (nhds (invTeleTerm kPlus m0 lam0 2)) := by
    rw [heq]
    simpa only [sub_zero] using tendsto_const_nhds.sub (invTeleTerm_tendsto_zero hk hm hlam)
  rw [tendsto_nhds_unique hpartial hpartial2, h2]

/-- Exact critical clearance threshold $\lambda_{0,\mathrm{crit}}$ for the inverse-size
clearance profile $\lambda_i = \lambda_0 / i$. -/
noncomputable def invCritClearance (k2 kPlus m0 : ℝ) : ℝ :=
  let a := 2 * kPlus * m0
  let eps := k2 * m0 ^ 2 / a
  a * ((3 + 4 * eps + Real.sqrt ((3 + 4 * eps) ^ 2 - 8 * (1 + eps))) / 2)

theorem invCritClearance_def (k2 kPlus m0 : ℝ) :
    invCritClearance k2 kPlus m0 =
      let a := 2 * kPlus * m0
      let eps := k2 * m0 ^ 2 / a
      a * ((3 + 4 * eps + Real.sqrt ((3 + 4 * eps) ^ 2 - 8 * (1 + eps))) / 2) := by
  rfl

private lemma invCrit_discriminant_gt {eps : ℝ} (heps : 0 < eps) :
    (4 * eps - 1) ^ 2 < (3 + 4 * eps) ^ 2 - 8 * (1 + eps) := by
  nlinarith

/-- The exact critical clearance threshold for $\lambda_i = \lambda_0 / i$ always exceeds
$2 a = 4 k_+ m_0$. -/
theorem two_mul_lt_invCritClearance {k2 kPlus m0 : ℝ}
    (hk2 : 0 < k2) (hk : 0 < kPlus) (hm : 0 < m0) :
    2 * (2 * kPlus * m0) < invCritClearance k2 kPlus m0 := by
  rw [invCritClearance_def]
  set a := 2 * kPlus * m0
  set eps := k2 * m0 ^ 2 / a
  have ha : 0 < a := by positivity
  have heps : 0 < eps := by positivity
  have hsqrt : |4 * eps - 1| < Real.sqrt ((3 + 4 * eps) ^ 2 - 8 * (1 + eps)) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (invCrit_discriminant_gt heps)
  have hlow : 4 < 3 + 4 * eps + Real.sqrt ((3 + 4 * eps) ^ 2 - 8 * (1 + eps)) := by
    linarith [(neg_le_abs (4 * eps - 1)).trans_lt hsqrt]
  change 2 * a < a * ((3 + 4 * eps + Real.sqrt ((3 + 4 * eps) ^ 2 - 8 * (1 + eps))) / 2)
  nlinarith

private lemma invClearance_steadyCond3_iff_quad (k2 : ℝ) {kPlus m0 lam0 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) (h2a : 2 * (2 * kPlus * m0) < lam0) :
    SteadyCond3 k2 kPlus m0 (fun i ↦ lam0 / (i : ℝ)) ↔
      (lam0 / (2 * kPlus * m0)) ^ 2 -
        (3 + 4 * (k2 * m0 ^ 2 / (2 * kPlus * m0))) * (lam0 / (2 * kPlus * m0)) +
        2 * (1 + k2 * m0 ^ 2 / (2 * kPlus * m0)) < 0 := by
  set a := 2 * kPlus * m0
  set c := lam0 / a
  set eps := k2 * m0 ^ 2 / a
  have ha : 0 < a := by positivity
  have hc2 : 2 < c := (lt_div_iff₀ ha).mpr h2a
  rw [steadyCond3_def, invClearance_steadyMassFactor hk hm h2a]
  have hc1 : c - 1 ≠ 0 := by linarith
  have hc2' : c - 2 ≠ 0 := by linarith
  have hpos_fac : 0 < (c + 2) * a / (2 * ((c - 1) * (c - 2))) := by
    have : 0 < (c - 1) * (c - 2) := by nlinarith
    positivity
  have hrew : -(lam0 / (2 : ℕ)) - 2 * kPlus * m0 +
      k2 * m0 ^ 2 * ((c + 2) * (2 * c - 1) / ((c - 1) * (c - 2))) =
      ((c + 2) * a / (2 * ((c - 1) * (c - 2)))) *
        (-(c ^ 2 - (3 + 4 * eps) * c + 2 * (1 + eps))) := by
    rw [show lam0 = c * a by dsimp [c]; field_simp,
      show k2 * m0 ^ 2 = eps * a by dsimp [eps]; field_simp]
    push_cast; field_simp; ring
  change (0 < -(lam0 / (2 : ℕ)) - 2 * kPlus * m0 +
      k2 * m0 ^ 2 * ((c + 2) * (2 * c - 1) / ((c - 1) * (c - 2)))) ↔ _
  rw [hrew, mul_pos_iff_of_pos_left hpos_fac]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For the inverse-size clearance profile $\lambda_i = \lambda_0 / i$ ($\lambda_0 > 0$),
conditions (C2) and (C3) hold simultaneously if and only if
$2 a < \lambda_0 < \lambda_{0,\mathrm{crit}}$, where $a = 2 k_+ m_0$. -/
theorem invClearance_cond2_and_cond3_iff {k2 kPlus m0 lam0 : ℝ}
    (hk2 : 0 < k2) (hk : 0 < kPlus) (hm : 0 < m0) (hlam : 0 < lam0) :
    (SteadyCond2 kPlus m0 (fun i ↦ lam0 / (i : ℝ)) ∧
      SteadyCond3 k2 kPlus m0 (fun i ↦ lam0 / (i : ℝ))) ↔
      (2 * (2 * kPlus * m0) < lam0 ∧ lam0 < invCritClearance k2 kPlus m0) := by
  set a := 2 * kPlus * m0
  set c := lam0 / a
  set eps := k2 * m0 ^ 2 / a
  set D := (3 + 4 * eps) ^ 2 - 8 * (1 + eps)
  have ha : 0 < a := by positivity
  have heps : 0 < eps := by positivity
  have hdisc := invCrit_discriminant_gt heps
  have hD_pos : 0 < D := (sq_nonneg _).trans_lt hdisc
  rw [invClearance_steadyCond2_iff hk hm hlam]
  refine and_congr_right fun h2a ↦ ?_
  rw [invClearance_steadyCond3_iff_quad k2 hk hm h2a, invCritClearance_def]
  have hc2 : 2 < c := (lt_div_iff₀ ha).mpr h2a
  have hsqrt : |4 * eps - 1| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  have hc_gt : (3 + 4 * eps - Real.sqrt D) / 2 < c := by
    linarith [(le_abs_self (4 * eps - 1)).trans_lt hsqrt]
  have hsq_eq : c ^ 2 - (3 + 4 * eps) * c + 2 * (1 + eps) =
      (c - (3 + 4 * eps) / 2) ^ 2 - (Real.sqrt D / 2) ^ 2 := by
    rw [div_pow (Real.sqrt D) 2, Real.sq_sqrt hD_pos.le]; ring
  change c ^ 2 - (3 + 4 * eps) * c + 2 * (1 + eps) < 0 ↔ _
  rw [hsq_eq, sub_lt_zero, sq_lt_sq, abs_of_pos (half_pos (Real.sqrt_pos.mpr hD_pos)), abs_lt]
  refine ⟨fun ⟨_, h⟩ ↦ (div_lt_iff₀' ha).mp (by linarith),
    fun h ↦ have hc_lt := (div_lt_iff₀' ha).mpr h; ⟨by linarith, by linarith⟩⟩

/-- First-order asymptotic coefficient of the normalized inverse-size critical clearance factor
as $\varepsilon = k_2 m_0^2 / (2 k_+ m_0) \to 0^+$: its slope at $0$ equals $6$. -/
theorem invCritFactor_firstOrder_tendsto :
    Tendsto
      (fun eps : ℝ ↦
        ((3 + 4 * eps + Real.sqrt ((3 + 4 * eps) ^ 2 - 8 * (1 + eps))) / 2 - 2) / eps)
      (𝓝[>] 0) (nhds 6) := by
  let g : ℝ → ℝ := fun eps ↦
    2 + 8 * (1 + eps) / (Real.sqrt ((3 + 4 * eps) ^ 2 - 8 * (1 + eps)) + 1)
  have hev : (fun eps : ℝ ↦
      ((3 + 4 * eps + Real.sqrt ((3 + 4 * eps) ^ 2 - 8 * (1 + eps))) / 2 - 2) / eps) =ᶠ[𝓝[>] 0]
      g := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have heps_gt : 0 < eps := heps
    set D := (3 + 4 * eps) ^ 2 - 8 * (1 + eps)
    have hD_nn : 0 ≤ D := by dsimp [D]; nlinarith
    have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by dsimp [D]; nlinarith)
    have hden : Real.sqrt D + 1 ≠ 0 := by positivity
    have hconj : Real.sqrt D - 1 = (16 * eps * (1 + eps)) / (Real.sqrt D + 1) := by
      rw [eq_div_iff hden]; have hsq := Real.mul_self_sqrt hD_nn
      have hD_eq : D - 1 = 16 * eps * (1 + eps) := by dsimp [D]; ring
      linarith
    have hne : eps ≠ 0 := heps_gt.ne'
    have hg_eq : g eps = 2 + 8 * (1 + eps) / (Real.sqrt D + 1) := rfl
    rw [hg_eq, show ((3 + 4 * eps + Real.sqrt D) / 2 - 2) / eps =
      (4 * eps + (Real.sqrt D - 1)) / (2 * eps) by ring, hconj]
    field_simp; ring
  have hg_cont : ContinuousAt g 0 :=
    continuousAt_const.add ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
      ((Continuous.continuousAt (Continuous.sqrt (by fun_prop))).add continuousAt_const)
      (by norm_num))
  have hg0 : g 0 = 6 := by dsimp only [g]; norm_num
  exact Tendsto.congr' hev.symm
    (by simpa only [hg0] using hg_cont.tendsto.mono_left nhdsWithin_le_nhds)

/-- First-order asymptotic limit of $\lambda_{0,\mathrm{crit}}$ for $\lambda_i = \lambda_0 / i$
as $k_2 \to 0^+$: $(\lambda_{0,\mathrm{crit}} - 2a) / (k_2 m_0^2) \to 6$, matching
$\lambda_{0,\mathrm{crit}} = 2a + 6 k_2 m_0^2 + o(k_2)$. -/
theorem invCritClearance_firstOrder_tendsto {kPlus m0 : ℝ}
    (hk : 0 < kPlus) (hm : 0 < m0) :
    Tendsto
      (fun k2 : ℝ ↦ (invCritClearance k2 kPlus m0 - 2 * (2 * kPlus * m0)) / (k2 * m0 ^ 2))
      (𝓝[>] 0) (nhds 6) := by
  let a : ℝ := 2 * kPlus * m0
  have ha : 0 < a := by positivity
  let φ : ℝ → ℝ := fun k2 ↦ k2 * m0 ^ 2 / a
  have hφ_tend : Tendsto φ (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt φ 0 := by fun_prop
      simpa only [φ, zero_mul, zero_div] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k2 hk2
      exact div_pos (mul_pos hk2 (sq_pos_of_pos hm)) ha
  have heq : (fun k2 : ℝ ↦ (invCritClearance k2 kPlus m0 - 2 * a) / (k2 * m0 ^ 2)) =ᶠ[𝓝[>] 0]
      (fun k2 : ℝ ↦ ((3 + 4 * φ k2 +
        Real.sqrt ((3 + 4 * φ k2) ^ 2 - 8 * (1 + φ k2))) / 2 - 2) / φ k2) := by
    filter_upwards [self_mem_nhdsWithin] with k2 hk2
    have hkm : k2 * m0 ^ 2 ≠ 0 := (mul_pos hk2 (sq_pos_of_pos hm)).ne'
    have ha_ne : a ≠ 0 := ha.ne'
    rw [invCritClearance_def]
    change (a * ((3 + 4 * φ k2 +
      Real.sqrt ((3 + 4 * φ k2) ^ 2 - 8 * (1 + φ k2))) / 2) - 2 * a) / (k2 * m0 ^ 2) = _
    dsimp only [φ]; field_simp
  exact Tendsto.congr' heq.symm (invCritFactor_firstOrder_tendsto.comp hφ_tend)

/-! ### Section 2.3: Dynamic Clearance with Aging and Damage -/

/-- Along any solution of the dynamic aging-damage model with nonnegative aggregate mass $M(t)$
and nonnegative damage sensitivities $\beta_i \ge 0$, every clearance rate $\lambda_i(t)$
starting above $\mu_i$ remains in the invariant interval $[\mu_i, \lambda_i(0)]$ and decreases
monotonically for $t \ge 0$. -/
theorem dynamicClearance_invariant_antitone
    {m0 kN k2 KM kPlus : ℝ} {beta mu : ℕ → ℝ} {p lam : ℝ → ℕ → ℝ}
    (hsol : IsDynamicClearanceSol m0 kN k2 KM kPlus beta mu p lam)
    (hM : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ aggMass (p t))
    {i : ℕ} (hi : 2 ≤ i) (hbeta : 0 ≤ beta i) (hmu : mu i ≤ lam 0 i) :
    (∀ t ∈ Set.Ici (0 : ℝ), mu i ≤ lam t i ∧ lam t i ≤ lam 0 i) ∧
      AntitoneOn (fun t ↦ lam t i) (Set.Ici 0) := by
  rw [isDynamicClearanceSol_def] at hsol
  have hlam_deriv : ∀ s : ℝ,
      HasDerivAt (fun r ↦ lam r i) (beta i * aggMass (p s) * (mu i - lam s i)) s :=
    fun s ↦ (hsol s).2.2 i hi
  have hlam_cont : Continuous (fun r ↦ lam r i) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hlam_deriv s).continuousAt
  have hmu_le : ∀ t ∈ Set.Ici (0 : ℝ), mu i ≤ lam t i := fun t ht ↦ by
    have hle := ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun s ↦ mu i - lam s i)
      (y' := fun s ↦ -(beta i * aggMass (p s) * (mu i - lam s i))) (B := 0)
      (continuous_const.sub hlam_cont).continuousOn
      (fun s _ ↦ ((hasDerivAt_const s (mu i)).sub (hlam_deriv s)).hasDerivWithinAt.congr_deriv
        (by ring))
      (by linarith) (fun s hs hgt ↦ by linarith [mul_nonneg (mul_nonneg hbeta (hM s hs)) hgt.le])
    linarith [hle t ht]
  have hanti : AntitoneOn (fun t ↦ lam t i) (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ)) hlam_cont.continuousOn
      (fun s _ ↦ (hlam_deriv s).hasDerivWithinAt) fun s hs ↦
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hbeta (hM s (interior_subset hs)))
          (sub_nonpos.mpr (hmu_le s (interior_subset hs)))
  exact ⟨fun t ht ↦ ⟨hmu_le t ht, hanti (Set.mem_Ici.mpr le_rfl) ht ht⟩, hanti⟩

/-- When the dynamic clearance rates match the basal capacities $\lambda_i(t) = \mu_i$ for all
$i \ge 2$ and $t \in \mathbb{R}$, the dynamic aging-damage model reduces to the static local
aggregation ODE system with clearance $\mu$. -/
theorem isVivoLocalSol_of_isDynamicClearanceSol_eq
    {m0 kN k2 KM kPlus : ℝ} {beta mu : ℕ → ℝ} {p lam : ℝ → ℕ → ℝ}
    (hsol : IsDynamicClearanceSol m0 kN k2 KM kPlus beta mu p lam)
    (heq : ∀ t : ℝ, ∀ i ≥ 2, lam t i = mu i) :
    IsVivoLocalSol m0 kN k2 KM kPlus mu p := by
  rw [isDynamicClearanceSol_def] at hsol; rw [isVivoLocalSol_def]
  intro t; obtain ⟨hp2, hpi, _⟩ := hsol t
  exact ⟨by simpa only [heq t 2 (le_refl 2)] using hp2,
    fun i hi ↦ by simpa only [heq t i (by omega)] using hpi i hi⟩

/-- Any constant-in-time equilibrium $(p^*, \lambda^*)$ of the dynamic aging-damage system with
strictly positive damage sensitivities $\beta_i > 0$ ($i \ge 2$) satisfies either zero total
aggregate mass $M^* = 0$ or complete clearance depletion $\lambda_i^* = \mu_i$ for all
$i \ge 2$ (reducing to an equilibrium of the static local system with clearance $\mu$). -/
theorem dynamicClearance_equilibria
    {m0 kN k2 KM kPlus : ℝ} {beta mu : ℕ → ℝ} {pStar lamStar : ℕ → ℝ}
    (hsol : IsDynamicClearanceSol m0 kN k2 KM kPlus beta mu (fun _ ↦ pStar) (fun _ ↦ lamStar))
    (hbeta : ∀ i ≥ 2, 0 < beta i) :
    aggMass pStar = 0 ∨
      ((∀ i ≥ 2, lamStar i = mu i) ∧
        IsVivoLocalSol m0 kN k2 KM kPlus mu (fun _ ↦ pStar)) := by
  by_cases hM : aggMass pStar = 0
  · exact Or.inl hM
  · refine Or.inr ?_
    have hlam_eq : ∀ i ≥ 2, lamStar i = mu i := fun i hi ↦ by
      have hsol' := hsol; rw [isDynamicClearanceSol_def] at hsol'
      have hzero : beta i * aggMass pStar * (mu i - lamStar i) = 0 :=
        ((hsol' 0).2.2 i hi).unique (hasDerivAt_const 0 (lamStar i))
      rcases mul_eq_zero.mp hzero with h1 | h2
      · rcases mul_eq_zero.mp h1 with hb | hm
        · exact absurd hb (hbeta i hi).ne'
        · exact absurd hm hM
      · linarith
    exact ⟨hlam_eq, isVivoLocalSol_of_isDynamicClearanceSol_eq hsol (fun _ i hi ↦ hlam_eq i hi)⟩

private noncomputable def dynamicLocalRhs
    (m0 kN k2 KM kPlus : ℝ) (p lam : ℝ → ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  match k with
  | 0 => -lam t 2 * p t 2 + kN * m0 ^ 2 - 2 * kPlus * m0 * p t 2 +
      k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t)
  | n + 1 => -lam t (n + 3) * p t (n + 3) + 2 * kPlus * m0 * (p t (n + 2) - p t (n + 3))

private lemma dynamicLocal_hasDerivAt {m0 kN k2 KM kPlus : ℝ} {beta mu : ℕ → ℝ}
    {p lam : ℝ → ℕ → ℝ} (hsol : IsDynamicClearanceSol m0 kN k2 KM kPlus beta mu p lam)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s ↦ p s (k + 2)) (dynamicLocalRhs m0 kN k2 KM kPlus p lam k t) t := by
  rw [isDynamicClearanceSol_def] at hsol
  rcases hsol t with ⟨h2, hi, _⟩
  cases k with
  | zero => exact h2
  | succ n => exact hi (n + 3) (by omega)

private theorem summable_of_local_hasDerivAt {f f' : ℕ → ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ k t, HasDerivAt (f k) (f' k t) t)
    (hdom : ∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ, ‖f' k s‖ ≤ u k)
    (hf0 : Summable fun k : ℕ ↦ f k t₀) (t : ℝ) :
    Summable fun k : ℕ ↦ f k t := by
  let S : Set ℝ := {x : ℝ | Summable fun k : ℕ ↦ f k x}
  have hmem : ∀ x r : ℝ, 0 < r → x ∈ Set.Ioo (x - r) (x + r) :=
    fun x r hr ↦ ⟨by linarith, by linarith⟩
  have hclopen : IsClopen S := by
    refine ⟨?_, ?_⟩
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨r, hr, u, hu, hle⟩ := hdom x
      refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds (hmem x r hr)) fun y hy hyS ↦ hx ?_
      exact summable_of_summable_hasDerivAt_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
        (fun k s _ ↦ hf k s) (fun k s hs ↦ hle s hs k) hy hyS (hmem x r hr)
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨r, hr, u, hu, hle⟩ := hdom x
      refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds (hmem x r hr)) fun y hy ↦ ?_
      exact summable_of_summable_hasDerivAt_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
        (fun k s _ ↦ hf k s) (fun k s hs ↦ hle s hs k) (hmem x r hr) hx hy
  rcases isClopen_iff.mp hclopen with hS | hS
  · have ht₀ : t₀ ∈ S := hf0
    exact absurd (hS ▸ ht₀) (Set.notMem_empty t₀)
  · change t ∈ S; rw [hS]; trivial

/-- Moment closure for the dynamic aging-and-damage model `\eqref{eq:vivo6}`, deriving the closed
number and mass moment ODEs with size-dependent clearance sums $-\sum_{i=2}^\infty \lambda_i p_i$
and $-\sum_{i=2}^\infty \lambda_i i p_i$ under weighted summability at a single time $t_0$ and
local uniform derivative domination on open time neighborhoods. -/
theorem dynamicClearance_moment_closure {m0 kN k2 KM kPlus : ℝ} {beta mu : ℕ → ℝ}
    {p lam : ℝ → ℕ → ℝ} (hsol : IsDynamicClearanceSol m0 kN k2 KM kPlus beta mu p lam)
    {t₀ : ℝ} (hm0 : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t₀ (k + 2))
    (hdom : ∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ,
        ‖((k + 2 : ℕ) : ℝ) * deriv (fun τ ↦ p τ (k + 2)) s‖ ≤ u k)
    (hlam_bdd : ∀ t : ℝ, ∃ L : ℝ, ∀ i ≥ 2, |lam t i| ≤ L) :
    ∀ t : ℝ,
      HasDerivAt (fun s ↦ aggNumber (p s))
        (-(∑' k : ℕ, lam t (k + 2) * p t (k + 2)) + kN * m0 ^ 2 +
          k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t)) t ∧
      HasDerivAt (fun s ↦ aggMass (p s))
        (-(∑' k : ℕ, lam t (k + 2) * ((k + 2 : ℕ) : ℝ) * p t (k + 2)) + 2 * kN * m0 ^ 2 +
          2 * kPlus * m0 * aggNumber (p t) +
          2 * k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t)) t := by
  let dp := dynamicLocalRhs m0 kN k2 KM kPlus p lam
  have hp0 : Summable fun k : ℕ ↦ p t₀ (k + 2) := by
    refine Summable.of_norm_bounded hm0.norm fun k ↦ ?_
    have hk1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
    calc ‖p t₀ (k + 2)‖
        ≤ ((k + 2 : ℕ) : ℝ) * ‖p t₀ (k + 2)‖ := le_mul_of_one_le_left (norm_nonneg _) hk1
      _ = ‖((k + 2 : ℕ) : ℝ) * p t₀ (k + 2)‖ := by
        rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg (k + 2))]
  have hdom_m : ∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ, ‖((k + 2 : ℕ) : ℝ) * dp k s‖ ≤ u k := by
    intro t
    obtain ⟨r, hr, u, hu, hle⟩ := hdom t
    refine ⟨r, hr, u, hu, fun s hs k ↦ ?_⟩
    dsimp [dp]; rw [← (dynamicLocal_hasDerivAt hsol k s).deriv]; exact hle s hs k
  have hnorm_p_le : ∀ k s, ‖dp k s‖ ≤ ‖((k + 2 : ℕ) : ℝ) * dp k s‖ := fun k s ↦ by
    have hk1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
    calc ‖dp k s‖
        ≤ ((k + 2 : ℕ) : ℝ) * ‖dp k s‖ := le_mul_of_one_le_left (norm_nonneg _) hk1
      _ = ‖((k + 2 : ℕ) : ℝ) * dp k s‖ := by
        rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg (k + 2))]
  have hdom_p : ∀ t : ℝ, ∃ r > 0, ∃ u : ℕ → ℝ, Summable u ∧
      ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ, ‖dp k s‖ ≤ u k := fun t ↦ by
    obtain ⟨r, hr, u, hu, hle⟩ := hdom_m t
    exact ⟨r, hr, u, hu, fun s hs k ↦ (hnorm_p_le k s).trans (hle s hs k)⟩
  intro t
  have hp_sum : Summable fun k : ℕ ↦ p t (k + 2) :=
    summable_of_local_hasDerivAt (fun k s ↦ dynamicLocal_hasDerivAt hsol k s) hdom_p hp0 t
  have hm_sum : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * p t (k + 2) :=
    summable_of_local_hasDerivAt
      (fun k s ↦ (dynamicLocal_hasDerivAt hsol k s).const_mul ((k + 2 : ℕ) : ℝ)) hdom_m hm0 t
  obtain ⟨r, hr, u, hu, hle_m⟩ := hdom_m t
  have ht_mem : t ∈ Set.Ioo (t - r) (t + r) := ⟨by linarith, by linarith⟩
  have hle_p : ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : ℕ, ‖dp k s‖ ≤ u k :=
    fun s hs k ↦ (hnorm_p_le k s).trans (hle_m s hs k)
  have hP_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k s _ ↦ dynamicLocal_hasDerivAt hsol k s) (fun k s hs ↦ hle_p s hs k) ht_mem hp_sum ht_mem
  have hM_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k s _ ↦ (dynamicLocal_hasDerivAt hsol k s).const_mul ((k + 2 : ℕ) : ℝ))
    (fun k s hs ↦ hle_m s hs k) ht_mem hm_sum ht_mem
  have hdp_sum : Summable fun k : ℕ ↦ dp k t :=
    Summable.of_norm_bounded hu (fun k ↦ hle_p t ht_mem k)
  have hdm_sum : Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * dp k t :=
    Summable.of_norm_bounded hu (fun k ↦ hle_m t ht_mem k)
  obtain ⟨L, hL⟩ := hlam_bdd t
  have hL_nn : 0 ≤ L := (abs_nonneg _).trans (hL 2 (le_refl 2))
  have hlp_sum : Summable fun k : ℕ ↦ lam t (k + 2) * p t (k + 2) := by
    refine Summable.of_norm_bounded (hp_sum.norm.mul_left L) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hL (k + 2) (by omega)) (abs_nonneg _)
  have hlm_sum : Summable fun k : ℕ ↦ lam t (k + 2) * ((k + 2 : ℕ) : ℝ) * p t (k + 2) := by
    refine Summable.of_norm_bounded (hm_sum.norm.mul_left L) fun k ↦ ?_
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right (hL (k + 2) (by omega)) (abs_nonneg _)
  have hp_shift : Summable fun n : ℕ ↦ p t (n + 3) := (summable_nat_add_iff 1).2 hp_sum
  have hm_shift : Summable fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) * p t (n + 3) :=
    (summable_nat_add_iff 1).2 hm_sum
  have hlp_shift : Summable fun n : ℕ ↦ lam t (n + 3) * p t (n + 3) :=
    (summable_nat_add_iff 1).2 hlp_sum
  have hlm_shift : Summable fun n : ℕ ↦ lam t (n + 3) * ((n + 3 : ℕ) : ℝ) * p t (n + 3) :=
    (summable_nat_add_iff 1).2 hlm_sum
  have hP_tail : (∑' n : ℕ, dp (n + 1) t) =
      -(∑' n : ℕ, lam t (n + 3) * p t (n + 3)) +
        2 * kPlus * m0 * ((∑' n : ℕ, p t (n + 2)) - ∑' n : ℕ, p t (n + 3)) := by
    have hterm : (fun n : ℕ ↦ dp (n + 1) t) = fun n : ℕ ↦
        -(lam t (n + 3) * p t (n + 3)) + 2 * kPlus * m0 * (p t (n + 2) - p t (n + 3)) := by
      ext n; dsimp [dp, dynamicLocalRhs]; ring
    rw [hterm, hlp_shift.neg.tsum_add ((hp_sum.sub hp_shift).mul_left (2 * kPlus * m0)),
      tsum_neg, tsum_mul_left, hp_sum.tsum_sub hp_shift]
  have hP_eq : (∑' k : ℕ, dp k t) =
      -(∑' k : ℕ, lam t (k + 2) * p t (k + 2)) + kN * m0 ^ 2 +
        k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t) := by
    rw [hdp_sum.tsum_eq_zero_add, hP_tail, hlp_sum.tsum_eq_zero_add, hp_sum.tsum_eq_zero_add]
    dsimp [dp, dynamicLocalRhs]; ring
  have hM_tail : (∑' n : ℕ, ((n + 3 : ℕ) : ℝ) * dp (n + 1) t) =
      -(∑' n : ℕ, lam t (n + 3) * ((n + 3 : ℕ) : ℝ) * p t (n + 3)) +
        2 * kPlus * m0 * (((∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * p t (n + 2)) -
          ∑' n : ℕ, ((n + 3 : ℕ) : ℝ) * p t (n + 3)) + ∑' n : ℕ, p t (n + 2)) := by
    have hterm : (fun n : ℕ ↦ ((n + 3 : ℕ) : ℝ) * dp (n + 1) t) = fun n : ℕ ↦
        -(lam t (n + 3) * ((n + 3 : ℕ) : ℝ) * p t (n + 3)) +
          2 * kPlus * m0 * ((((n + 2 : ℕ) : ℝ) * p t (n + 2) -
            ((n + 3 : ℕ) : ℝ) * p t (n + 3)) + p t (n + 2)) := by
      ext n; dsimp [dp, dynamicLocalRhs]; push_cast; ring
    have hs1 := hlm_shift.neg
    have hs2 := ((hm_sum.sub hm_shift).add hp_sum).mul_left (2 * kPlus * m0)
    rw [hterm, hs1.tsum_add hs2, tsum_neg, tsum_mul_left,
      (hm_sum.sub hm_shift).tsum_add hp_sum, hm_sum.tsum_sub hm_shift]
  have hM_eq : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * dp k t) =
      -(∑' k : ℕ, lam t (k + 2) * ((k + 2 : ℕ) : ℝ) * p t (k + 2)) + 2 * kN * m0 ^ 2 +
        2 * kPlus * m0 * aggNumber (p t) +
        2 * k2 * satFactor KM (aggMass (p t)) * m0 ^ 2 * aggMass (p t) := by
    rw [hdm_sum.tsum_eq_zero_add, hM_tail, hlm_sum.tsum_eq_zero_add, hm_sum.tsum_eq_zero_add,
      aggNumber_def, show ((0 + 2 : ℕ) : ℝ) = 2 by norm_num]
    dsimp [dp, dynamicLocalRhs]; ring
  have hP_fun : (fun s ↦ aggNumber (p s)) = fun s ↦ ∑' k : ℕ, p s (k + 2) :=
    funext fun s ↦ aggNumber_def (p s)
  have hM_fun : (fun s ↦ aggMass (p s)) = fun s ↦ ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * p s (k + 2) :=
    funext fun s ↦ aggMass_def (p s)
  exact ⟨hP_fun ▸ hP_eq ▸ hP_deriv, hM_fun ▸ hM_eq ▸ hM_deriv⟩

/-- Exponential convergence $\lambda_i(t) \to \mu_i$ as $t \to \infty$ whenever toxic aggregate
mass remains uniformly bounded below ($M(t) \ge c > 0$) and $\beta_i > 0$, $\mu_i \le \lambda_i(0)$.
-/
theorem dynamicClearance_tendsto_basal
    {m0 kN k2 KM kPlus : ℝ} {beta mu : ℕ → ℝ} {p lam : ℝ → ℕ → ℝ}
    (hsol : IsDynamicClearanceSol m0 kN k2 KM kPlus beta mu p lam)
    {c : ℝ} (hc : 0 < c) (hM : ∀ t ∈ Set.Ici (0 : ℝ), c ≤ aggMass (p t))
    {i : ℕ} (hi : 2 ≤ i) (hbeta : 0 < beta i) (hmu : mu i ≤ lam 0 i) :
    (∀ t ∈ Set.Ici (0 : ℝ),
      lam t i - mu i ≤ (lam 0 i - mu i) * Real.exp (-(beta i * c) * t)) ∧
      Tendsto (fun t ↦ lam t i) atTop (nhds (mu i)) := by
  have hinv := (dynamicClearance_invariant_antitone hsol
    (fun t ht ↦ hc.le.trans (hM t ht)) hi hbeta.le hmu).1
  rw [isDynamicClearanceSol_def] at hsol
  let g : ℝ → ℝ := fun t ↦ (lam t i - mu i) * Real.exp (beta i * c * t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      ((-beta i * (aggMass (p t) - c) * (lam t i - mu i)) * Real.exp (beta i * c * t)) t := by
    intro t
    have hd1 : HasDerivAt (fun s ↦ lam s i - mu i)
        (beta i * aggMass (p t) * (mu i - lam t i)) t :=
      ((hsol t).2.2 i hi).sub_const (mu i)
    have hd2 : HasDerivAt (fun s ↦ Real.exp (beta i * c * s))
        (beta i * c * Real.exp (beta i * c * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (beta i * c)).exp
    convert hd1.mul hd2 using 1; ring
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hg_deriv t).deriv]
    have ht0 : t ∈ Set.Ici (0 : ℝ) := (interior_subset ht : t ∈ Set.Ici 0)
    have h1 : 0 ≤ aggMass (p t) - c := sub_nonneg.mpr (hM t ht0)
    have h2 : 0 ≤ lam t i - mu i := sub_nonneg.mpr (hinv t ht0).1
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hbeta.le) h1) h2) (Real.exp_pos _).le
  have hbound : ∀ t ∈ Set.Ici (0 : ℝ),
      lam t i - mu i ≤ (lam 0 i - mu i) * Real.exp (-(beta i * c) * t) := by
    intro t ht
    have hle := hg_anti (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp only [g] at hle
    rw [mul_zero, Real.exp_zero, mul_one] at hle
    have hexp : Real.exp (-(beta i * c) * t) = (Real.exp (beta i * c * t))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact hle
  refine ⟨hbound, ?_⟩
  have hexp_zero : Tendsto (fun t : ℝ ↦ mu i + (lam 0 i - mu i) * Real.exp (-(beta i * c) * t))
      atTop (nhds (mu i)) := by
    have h1 := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos hbeta hc)))
    simpa only [Function.comp_def, id_eq, mul_zero, add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hinv t ht).1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linarith [hbound t ht]

end Papers.arxiv_2407_03905
