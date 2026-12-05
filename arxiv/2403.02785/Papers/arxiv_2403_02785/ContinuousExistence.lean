module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v1),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02785.Convergence
import Mathlib.Topology.MetricSpace.Basic

/-!
# Existence of Continuous Weak MFG Solutions under Standing Assumptions

This module completes the end-to-end existence theorem for Section 7.2 (`Proposition 7.7`
`\label{prop:convergence}`, lines 1586–1660) of `arXiv:2403.02785v1` under standard Lean axioms,
building convergent discrete Semi-Lagrangian solutions on grids `(h_n ^ 2, h_n)` from the six
standing assumptions and instantiating an explicit non-degenerate intended-domain witness.

## Main declarations

* `Papers.arxiv_2403_02785.exists_isContinuousWeakMFGSolution_of_assumptions`: under
  `IsLegendreMFGHamiltonian`, `HasHamiltonianDerivBounds`, `HasBoundedSecondDerivatives`,
  `HasLipschitzConvexData`, `IsC1SupplyOn`, and `IsCompactlySupportedProbDensity`, constructs a
  continuous weak MFG solution `(R_lim, μ, u, ϖ)` with continuous `u` and spacetime mass
  `μ Set.univ = ENNReal.ofReal T`.
* `Papers.arxiv_2403_02785.exists_convergence_witness`: joint non-degenerate intended-domain
  witness with non-constant `V, uBar, mBar, Q` and nonzero spacetime mass `μ Set.univ ≠ 0`.
-/

public section

namespace Papers.arxiv_2403_02785

open MeasureTheory
open scoped ENNReal NNReal Topology

/-- **Existence of continuous Minty weak MFG solutions (`Proposition 7.7`)**: under the six
standing assumptions (`IsLegendreMFGHamiltonian`, `HasHamiltonianDerivBounds`,
`HasBoundedSecondDerivatives`, `HasLipschitzConvexData`, `IsC1SupplyOn`,
`IsCompactlySupportedProbDensity`), there exists a continuous weak solution
`IsContinuousWeakMFGSolution H Q mBar uBar T R_lim μ u ϖ` with continuous `u` and spacetime mass
`μ Set.univ = ENNReal.ofReal T`, obtained as a convergent subsequence limit of discrete
Semi-Lagrangian solutions on grids `(h_n^2, h_n)`. -/
theorem exists_isContinuousWeakMFGSolution_of_assumptions {l₀ V uBar mBar Q : ℝ → ℝ}
    {H : ℝ → ℝ → ℝ} {κ θ C_H C_data RBar T : ℝ} {Lv Lu : NNReal}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hH : HasHamiltonianDerivBounds H θ C_H)
    (hBdd2 : HasBoundedSecondDerivatives V uBar mBar C_data)
    (hData : HasLipschitzConvexData V uBar Lv Lu) (hQ : IsC1SupplyOn Q T)
    (hmBar : IsCompactlySupportedProbDensity mBar RBar) :
    ∃ (R_lim : ℝ) (μ : Measure (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ),
      0 < R_lim ∧ Continuous (Function.uncurry u) ∧ μ Set.univ = ENNReal.ofReal T ∧
      IsContinuousWeakMFGSolution H Q mBar uBar T R_lim μ u ϖ := by
  have hT : 0 < T := hQ.1
  have hRBar : 0 < RBar := hmBar.1
  have hκ : 0 < κ := hLeg.1.2.1
  let h₀ : ℕ → ℝ := fun k ↦ T * ((k : ℝ) + 1)⁻¹
  let ρ₀ : ℕ → ℝ := fun k ↦ (h₀ k) ^ 2
  have hh₀_pos : ∀ k, 0 < h₀ k := fun k ↦ mul_pos hT (inv_pos.mpr (by positivity))
  have hρ₀_pos : ∀ k, 0 < ρ₀ k := fun k ↦ pow_pos (hh₀_pos k) 2
  have hh₀_lim : Filter.Tendsto h₀ Filter.atTop (nhds 0) := by
    simpa [h₀] using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_add_atTop_nat 1))).const_mul T
  have hρ₀_lim : Filter.Tendsto ρ₀ Filter.atTop (nhds 0) := by simpa [ρ₀] using hh₀_lim.pow 2
  have hm_cont : Continuous (Function.uncurry fun x (_t : ℝ) ↦ mBar x) :=
    hBdd2.2.2.1.continuous.comp continuous_fst
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (tendsto_spatial_quadrature_uniform
    (g := fun x _ ↦ mBar x) (T := T) hRBar.le hm_cont (fun _ x hx ↦ hmBar.eq_zero_of_abs_gt hx)
    hρ₀_pos hρ₀_lim (by norm_num : (0 : ℝ) < 1 / 2))
  let N : ℕ → ℕ := fun n ↦ n + n₀ + 1
  let h : ℕ → ℝ := fun n ↦ h₀ (n + n₀)
  let ρ : ℕ → ℝ := fun n ↦ ρ₀ (n + n₀)
  have hh : ∀ n, 0 < h n := fun n ↦ hh₀_pos (n + n₀)
  have hρ : ∀ n, 0 < ρ n := fun n ↦ hρ₀_pos (n + n₀)
  have hNh : ∀ n, (N n : ℝ) * h n = T := fun n ↦ by
    dsimp only [N, h, h₀]
    rw [show ((n + n₀ + 1 : ℕ) : ℝ) = ((n + n₀ : ℕ) : ℝ) + 1 by push_cast; ring,
      mul_comm T, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hh_lim : Filter.Tendsto h Filter.atTop (nhds 0) :=
    hh₀_lim.comp (Filter.tendsto_add_atTop_nat n₀)
  have hρ_lim : Filter.Tendsto ρ Filter.atTop (nhds 0) :=
    hρ₀_lim.comp (Filter.tendsto_add_atTop_nat n₀)
  have hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0) := by
    refine (show Filter.Tendsto (fun n ↦ (h n) ^ 3) Filter.atTop (nhds 0) by
      simpa using hh_lim.pow 3).congr fun n ↦ ?_
    dsimp only [ρ, ρ₀, h]; have := (hh n).ne'; field_simp
  let S : ℕ → ℝ := fun n ↦ ∑' i : ℤ, mBar (gridX (ρ n) i) * ρ n
  have hS_half : ∀ n, 1 / 2 ≤ S n := fun n ↦ by
    have h1 := hn₀ (n + n₀) (Nat.le_add_left n₀ n) 0 ⟨le_rfl, hT.le⟩
    rw [hmBar.2.2.2.2] at h1
    exact (by linarith [(abs_lt.mp h1).1] : 1 / 2 ≤ S n)
  have hS_lim : Filter.Tendsto S Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (tendsto_spatial_quadrature_uniform
      (g := fun x _ ↦ mBar x) (T := T) hRBar.le hm_cont (fun _ x hx ↦ hmBar.eq_zero_of_abs_gt hx)
      hρ hρ_lim hε)
    refine ⟨K₀, fun n hn ↦ ?_⟩
    have h1 := hK₀ n hn 0 ⟨le_rfl, hT.le⟩
    rwa [hmBar.2.2.2.2, ← Real.dist_eq] at h1
  let cSeq : ℕ → ℝ := fun n ↦ (S n)⁻¹
  have hc_lim : Filter.Tendsto cSeq Filter.atTop (nhds 1) := by
    simpa only [inv_one] using hS_lim.inv₀ one_ne_zero
  have hc_pos : ∀ n, 0 < cSeq n := fun n ↦ inv_pos.mpr (by linarith [hS_half n])
  let mBar_n : ℕ → ℝ → ℝ := fun n x ↦ cSeq n * mBar x
  have hmBar_nn : ∀ n x, 0 ≤ mBar_n n x := fun n x ↦
    mul_nonneg (hc_pos n).le (hmBar.2.1 x)
  have hmBar_sum : ∀ n, Summable (fun i : ℤ ↦ mBar_n n (gridX (ρ n) i)) := fun n ↦ by
    refine summable_of_ne_finset_zero
      (s := Finset.Icc (-(Nat.ceil (RBar / ρ n) : ℤ)) (Nat.ceil (RBar / ρ n) : ℤ)) fun i hi ↦ ?_
    have hi_gt : (Nat.ceil (RBar / ρ n) : ℤ) < |i| :=
      not_le.mp fun hle ↦ hi (Finset.mem_Icc.mpr (abs_le.mp hle))
    have hj1 : (Nat.ceil (RBar / ρ n) : ℝ) + 1 ≤ |(i : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast (by omega : (Nat.ceil (RBar / ρ n) : ℤ) + 1 ≤ |i|)
    have hgt : RBar < |gridX (ρ n) i| := by
      rw [gridX_apply, abs_mul, abs_of_pos (hρ n)]
      nlinarith [(div_le_iff₀ (hρ n)).mp (Nat.le_ceil (RBar / ρ n))]
    dsimp only [mBar_n]; rw [hmBar.eq_zero_of_abs_gt hgt, mul_zero]
  have hmBar_mass : ∀ n, (∑' i : ℤ, mBar_n n (gridX (ρ n) i) * ρ n) = 1 := fun n ↦ by
    rw [tsum_eq_sum_ceil_Icc (hρ n) (R := RBar) _
      (fun i hi ↦ by dsimp only [mBar_n]; rw [hmBar.eq_zero_of_abs_gt hi, mul_zero, zero_mul])]
    have hS_eq : S n = ∑ i ∈ Finset.Icc (-(Nat.ceil (RBar / ρ n) : ℤ)) (Nat.ceil (RBar / ρ n) : ℤ),
        mBar (gridX (ρ n) i) * ρ n :=
      tsum_eq_sum_ceil_Icc (hρ n) (R := RBar) _ fun i hi ↦ by
        rw [hmBar.eq_zero_of_abs_gt hi, zero_mul]
    have hmul_eq : (∑ i ∈ Finset.Icc (-(Nat.ceil (RBar / ρ n) : ℤ)) (Nat.ceil (RBar / ρ n) : ℤ),
          mBar_n n (gridX (ρ n) i) * ρ n) = cSeq n * S n := by
      rw [hS_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [mBar_n]; ring
    rw [hmul_eq]; dsimp only [cSeq]; exact inv_mul_cancel₀ (by linarith [hS_half n])
  choose mSeq uSeq αSeq ϖSeq hsol _ _ hmass using fun n ↦
    exists_isDiscreteMFGSolution (Q := Q) (T := T) hLeg hH hData (hρ n) (hh n)
      (by dsimp [N]; omega) (hNh n) (hmBar_nn n) (hmBar_sum n) (hmBar_mass n)
  have hCFL : ∀ n, ρ n / h n ≤ T := fun n ↦ by
    dsimp only [ρ, ρ₀, h, h₀]
    rw [sq, mul_div_cancel_right₀ _ (hh n).ne']
    have hge1 : (1 : ℝ) ≤ ((n + n₀ : ℕ) : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) (n + n₀)]
    calc T * (((n + n₀ : ℕ) : ℝ) + 1)⁻¹ = T / (((n + n₀ : ℕ) : ℝ) + 1) := by rw [div_eq_mul_inv]
      _ ≤ T := div_le_self hT.le hge1
  obtain ⟨_, R_lim, _, μ, u, ϖ, hR_lim_pos, _, _, _, _, hμ_univ, hu_cont, _, _, _, _, _,
      hweak_sol⟩ :=
    prop_convergence_rescaled_of_discreteMFGSolution hLeg hBdd2 hData hQ hmBar hT.le hρ hh hNh
      hρ_lim hh_lim hratio hCFL hc_pos hc_lim hmBar_mass hsol
  exact ⟨R_lim, μ, u, ϖ, hR_lim_pos, hu_cont, hμ_univ, hweak_sol⟩

/-- Joint non-degenerate intended-domain witness for `prop_convergence` and
`exists_isContinuousWeakMFGSolution_of_assumptions`: instantiates non-constant model data
(`quadCost`, `hypPotential`, `bumpDensity`, `sinSupply`) to produce a nontrivial continuous weak
MFG solution with `μ Set.univ = ENNReal.ofReal T ≠ 0`. -/
theorem exists_convergence_witness :
    ∃ (l₀ V uBar mBar Q : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (κ T R_lim : ℝ)
      (μ : Measure (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ),
      V 0 ≠ V 1 ∧ uBar 0 ≠ uBar 1 ∧ mBar 0 ≠ mBar 1 ∧ Q 0 ≠ Q 1 ∧
      0 < T ∧ 0 < R_lim ∧ IsLegendreMFGHamiltonian l₀ V H κ ∧
      Continuous (Function.uncurry u) ∧ μ Set.univ = ENNReal.ofReal T ∧ μ Set.univ ≠ 0 ∧
      IsContinuousWeakMFGSolution H Q mBar uBar T R_lim μ u ϖ := by
  obtain ⟨l₀, V, uBar, mBar, Q, H, κ, _, _, _, _, T, _, _,
    hV_nc, hu_nc, hm_nc, hQ_nc, hLeg, hH, hBdd2, hData, hQ, hmBar⟩ :=
    exists_joint_nondegenerate_assumptions
  obtain ⟨R_lim, μ, u, ϖ, hR_lim, hu_cont, hμ_univ, hweak⟩ :=
    exists_isContinuousWeakMFGSolution_of_assumptions hLeg hH hBdd2 hData hQ hmBar
  refine ⟨l₀, V, uBar, mBar, Q, H, κ, T, R_lim, μ, u, ϖ,
    hV_nc, hu_nc, hm_nc, hQ_nc, hQ.1, hR_lim, hLeg, hu_cont, hμ_univ, ?_, hweak⟩
  rw [hμ_univ]; exact ENNReal.ofReal_ne_zero_iff.mpr hQ.1

end Papers.arxiv_2403_02785
