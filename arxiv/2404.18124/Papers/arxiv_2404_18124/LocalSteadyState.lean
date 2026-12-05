module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongle Liu, Wasilij Barsukow, "An
   Arbitrarily High-Order Fully Well-balanced Hybrid Finite Element-Finite Volume Method for a
   One-dimensional Blood Flow Model", arXiv:2404.18124, https://arxiv.org/abs/2404.18124.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18124.BloodFlowPDE
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Reference Steady-State Construction and Solvability Analysis

This module formalizes the nonlinear equilibrium-residual function `digamma`, its derivative
`digammaDeriv`, the auxiliary monotone function `criticalPoly`, the complete solvability and
flow-regime classification for both nonzero and zero discharge (including sharp boundary
behaviour and concrete arterial and venous witnesses), the greedy admissible reference-index
search across nodal values, and canonical branch-resolved local reference steady-state solvers
with exact steady-state recovery and constant-parameter invariance.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_18124

open Filter Topology

/-! ## Equilibrium-Residual Function, Derivative, and Auxiliary Function -/

/-- Equilibrium-residual function `digamma(A) = Q^2 / (2 A^2) + (K / ρ) ϕ(A / A₀) + pExt / ρ - E`
whose positive zeros recover steady-state cross-sectional areas from equilibrium variables. -/
def digamma (tl : TubeLaw) (Q E K A₀ pExt A : ℝ) : ℝ :=
  Q ^ 2 / (2 * A ^ 2) + K / tl.ρ * tl.transmuralPressure (A / A₀) + pExt / tl.ρ - E

/-- First derivative `digamma'(A) = -Q^2 / A^3 + (K / (ρ A₀)) ϕ'(A / A₀)` with respect to area. -/
def digammaDeriv (tl : TubeLaw) (Q K A₀ A : ℝ) : ℝ :=
  -(Q ^ 2 / A ^ 3) + K / (tl.ρ * A₀) * tl.transmuralPressureDeriv (A / A₀)

/-- Auxiliary function `g(A) = (K / ρ) (m A^(m + 2) / A₀^m - n A^(n + 2) / A₀^n) - Q^2` satisfying
`g(A) = A^3 * digamma'(A)` for positive area and reference area. -/
def criticalPoly (tl : TubeLaw) (Q K A₀ A : ℝ) : ℝ :=
  K / tl.ρ * (tl.m * A ^ (tl.m + 2) / A₀ ^ tl.m - tl.n * A ^ (tl.n + 2) / A₀ ^ tl.n) - Q ^ 2

/-- Derivative `g'(A)` of `criticalPoly` with respect to area. -/
def criticalPolyDeriv (tl : TubeLaw) (K A₀ A : ℝ) : ℝ :=
  K / tl.ρ * (tl.m * (tl.m + 2) * A ^ (tl.m + 1) / A₀ ^ tl.m -
    tl.n * (tl.n + 2) * A ^ (tl.n + 1) / A₀ ^ tl.n)

/-- Definitional expansion of `digamma`. -/
theorem digamma_def (tl : TubeLaw) (Q E K A₀ pExt A : ℝ) :
    digamma tl Q E K A₀ pExt A =
      Q ^ 2 / (2 * A ^ 2) + K / tl.ρ * tl.transmuralPressure (A / A₀) + pExt / tl.ρ - E := by
  rfl

/-- Definitional expansion of `digammaDeriv`. -/
theorem digammaDeriv_def (tl : TubeLaw) (Q K A₀ A : ℝ) :
    digammaDeriv tl Q K A₀ A =
      -(Q ^ 2 / A ^ 3) + K / (tl.ρ * A₀) * tl.transmuralPressureDeriv (A / A₀) := by
  rfl

/-- Definitional expansion of `criticalPoly`. -/
theorem criticalPoly_def (tl : TubeLaw) (Q K A₀ A : ℝ) :
    criticalPoly tl Q K A₀ A =
      K / tl.ρ * (tl.m * A ^ (tl.m + 2) / A₀ ^ tl.m - tl.n * A ^ (tl.n + 2) / A₀ ^ tl.n) -
        Q ^ 2 := by
  rfl

/-- Definitional expansion of `criticalPolyDeriv`. -/
theorem criticalPolyDeriv_def (tl : TubeLaw) (K A₀ A : ℝ) :
    criticalPolyDeriv tl K A₀ A =
      K / tl.ρ * (tl.m * (tl.m + 2) * A ^ (tl.m + 1) / A₀ ^ tl.m -
        tl.n * (tl.n + 2) * A ^ (tl.n + 1) / A₀ ^ tl.n) := by
  rfl

/-- `digamma` equals the total-energy equilibrium variable minus the target energy `E`. -/
theorem digamma_eq_equilibriumEnergy_sub (tl : TubeLaw) (Q E K A₀ pExt A : ℝ) :
    digamma tl Q E K A₀ pExt A =
      equilibriumVarsOfCons tl K A₀ pExt ![A, Q] 1 - E := by
  rw [digamma_def, equilibriumVarsOfCons_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_eq_mul_inv, mul_pow, mul_inv]
  ring

/-- Vanishing of `digamma` is equivalent to matching the total-energy equilibrium variable `E`. -/
theorem digamma_eq_zero_iff_equilibriumEnergy (tl : TubeLaw) (Q E K A₀ pExt A : ℝ) :
    digamma tl Q E K A₀ pExt A = 0 ↔
      equilibriumVarsOfCons tl K A₀ pExt ![A, Q] 1 = E := by
  rw [digamma_eq_equilibriumEnergy_sub, sub_eq_zero]

/-- Derivative of `digamma` with respect to area at any `A > 0` and `A₀ > 0`. -/
theorem hasDerivAt_digamma (tl : TubeLaw) {Q E K A₀ pExt A : ℝ}
    (hA₀ : 0 < A₀) (hA : 0 < A) :
    HasDerivAt (digamma tl Q E K A₀ pExt) (digammaDeriv tl Q K A₀ A) A := by
  have hkin : HasDerivAt (fun a : ℝ ↦ Q ^ 2 / (2 * a ^ 2)) (-(Q ^ 2 / A ^ 3)) A := by
    have hden : HasDerivAt (fun a : ℝ ↦ 2 * a ^ 2) (4 * A) A := by
      convert (hasDerivAt_pow 2 A).const_mul (2 : ℝ) using 1; ring
    have hden0 : 2 * A ^ 2 ≠ 0 := by positivity
    convert (hden.inv hden0).const_mul (Q ^ 2) using 1
    · funext a; simp [div_eq_mul_inv]
    · have hA0 : A ≠ 0 := hA.ne'; field_simp; ring
  have hϕ := (hasDerivAt_transmuralPressure tl (div_pos hA hA₀)).comp A
    ((hasDerivAt_id A).div_const A₀)
  have hpress : HasDerivAt (fun a : ℝ ↦ K / tl.ρ * tl.transmuralPressure (a / A₀))
      (K / (tl.ρ * A₀) * tl.transmuralPressureDeriv (A / A₀)) A := by
    convert hϕ.const_mul (K / tl.ρ) using 1
    · funext a; rfl
    · have hρ0 : tl.ρ ≠ 0 := tl.ρ_ne_zero
      have hA₀0 : A₀ ≠ 0 := hA₀.ne'
      field_simp
  convert ((hkin.add hpress).add_const (pExt / tl.ρ)).sub_const E using 1
  · funext a; exact digamma_def tl Q E K A₀ pExt a
  · exact (digammaDeriv_def tl Q K A₀ A).symm

/-- Continuity of `digamma` at any positive area `A > 0` (for `A₀ > 0`). -/
theorem continuousAt_digamma (tl : TubeLaw) {Q E K A₀ pExt A : ℝ}
    (hA₀ : 0 < A₀) (hA : 0 < A) :
    ContinuousAt (digamma tl Q E K A₀ pExt) A :=
  (hasDerivAt_digamma tl hA₀ hA).continuousAt

/-- Continuity of `digamma` on `(0, ∞)` (for `A₀ > 0`). -/
theorem continuousOn_digamma (tl : TubeLaw) (Q E K A₀ pExt : ℝ) (hA₀ : 0 < A₀) :
    ContinuousOn (digamma tl Q E K A₀ pExt) (Set.Ioi 0) :=
  fun _ hx ↦ (continuousAt_digamma tl hA₀ hx).continuousWithinAt

private theorem rpow_cube_mul_sub_one {a : ℝ} (ha : 0 < a) (p : ℝ) :
    a ^ 3 * a ^ (p - 1) = a ^ (p + 2) := by
  have h3 : a ^ (3 : ℕ) = a ^ (3 : ℝ) := (Real.rpow_natCast a 3).symm
  rw [h3, ← Real.rpow_add ha]; congr 1; ring

private theorem rpow_mul_sub_one {a : ℝ} (ha : 0 < a) (p : ℝ) :
    a * a ^ (p - 1) = a ^ p := by
  rw [Real.rpow_sub_one ha.ne' p, mul_div_cancel₀ _ ha.ne']

private theorem tendsto_rpow_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun a : ℝ ↦ a ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hc : Tendsto (fun a : ℝ ↦ a ^ p) (𝓝 0) (𝓝 ((0 : ℝ) ^ p)) :=
    ((Real.continuous_rpow_const hp.le).continuousAt (x := (0 : ℝ))).tendsto
  rw [Real.zero_rpow hp.ne'] at hc
  exact tendsto_nhdsWithin_of_tendsto_nhds hc

/-- Exact identity `A ^ 3 * digamma'(A) = criticalPoly(A)` for `A > 0` and `A₀ > 0`. -/
theorem mul_cube_digammaDeriv_eq_criticalPoly (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hA₀ : 0 < A₀) (hA : 0 < A) :
    A ^ 3 * digammaDeriv tl Q K A₀ A = criticalPoly tl Q K A₀ A := by
  rw [digammaDeriv_def, criticalPoly_def, transmuralPressureDeriv_def,
    Real.div_rpow hA.le hA₀.le, Real.div_rpow hA.le hA₀.le]
  have hA0 : A ≠ 0 := hA.ne'
  have hA₀0 : A₀ ≠ 0 := hA₀.ne'
  have hρ0 : tl.ρ ≠ 0 := tl.ρ_ne_zero
  have hA₀m : A₀ ^ (tl.m - 1) ≠ 0 := (Real.rpow_pos_of_pos hA₀ _).ne'
  have hA₀n : A₀ ^ (tl.n - 1) ≠ 0 := (Real.rpow_pos_of_pos hA₀ _).ne'
  calc A ^ 3 * (-(Q ^ 2 / A ^ 3) +
        K / (tl.ρ * A₀) * (tl.m * (A ^ (tl.m - 1) / A₀ ^ (tl.m - 1)) -
          tl.n * (A ^ (tl.n - 1) / A₀ ^ (tl.n - 1))))
      = K / tl.ρ * (tl.m * (A ^ 3 * A ^ (tl.m - 1)) / (A₀ * A₀ ^ (tl.m - 1)) -
          tl.n * (A ^ 3 * A ^ (tl.n - 1)) / (A₀ * A₀ ^ (tl.n - 1))) - Q ^ 2 := by
        field_simp; ring
    _ = K / tl.ρ * (tl.m * A ^ (tl.m + 2) / A₀ ^ tl.m -
          tl.n * A ^ (tl.n + 2) / A₀ ^ tl.n) - Q ^ 2 := by
        rw [rpow_cube_mul_sub_one hA tl.m, rpow_cube_mul_sub_one hA tl.n,
          rpow_mul_sub_one hA₀ tl.m, rpow_mul_sub_one hA₀ tl.n]

/-- For `A > 0` and `A₀ > 0`, `digamma'(A) = 0` iff `criticalPoly(A) = 0`. -/
theorem digammaDeriv_eq_zero_iff_criticalPoly_eq_zero (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hA₀ : 0 < A₀) (hA : 0 < A) :
    digammaDeriv tl Q K A₀ A = 0 ↔ criticalPoly tl Q K A₀ A = 0 := by
  rw [← mul_cube_digammaDeriv_eq_criticalPoly tl hA₀ hA]
  exact ⟨fun h ↦ by simp [h], fun h ↦ (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hA.ne')⟩

/-- For `A > 0` and `A₀ > 0`, `0 < digamma'(A)` iff `0 < criticalPoly(A)`. -/
theorem digammaDeriv_pos_iff_criticalPoly_pos (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hA₀ : 0 < A₀) (hA : 0 < A) :
    0 < digammaDeriv tl Q K A₀ A ↔ 0 < criticalPoly tl Q K A₀ A := by
  rw [← mul_cube_digammaDeriv_eq_criticalPoly tl hA₀ hA,
    mul_pos_iff_of_pos_left (pow_pos hA 3)]

/-- For `A > 0` and `A₀ > 0`, `digamma'(A) < 0` iff `criticalPoly(A) < 0`. -/
theorem digammaDeriv_neg_iff_criticalPoly_neg (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hA₀ : 0 < A₀) (hA : 0 < A) :
    digammaDeriv tl Q K A₀ A < 0 ↔ criticalPoly tl Q K A₀ A < 0 := by
  rw [← mul_cube_digammaDeriv_eq_criticalPoly tl hA₀ hA]
  exact ⟨fun h ↦ mul_neg_of_pos_of_neg (pow_pos hA 3) h,
    fun h ↦ neg_of_mul_neg_right h (pow_pos hA 3).le⟩

/-- Derivative of `criticalPoly` with respect to area at any `A > 0`. -/
theorem hasDerivAt_criticalPoly (tl : TubeLaw) {Q K A₀ A : ℝ} (hA : 0 < A) :
    HasDerivAt (criticalPoly tl Q K A₀) (criticalPolyDeriv tl K A₀ A) A := by
  have hm := ((Real.hasDerivAt_rpow_const (p := tl.m + 2) (Or.inl hA.ne')).const_mul
    tl.m).div_const (A₀ ^ tl.m)
  have hn := ((Real.hasDerivAt_rpow_const (p := tl.n + 2) (Or.inl hA.ne')).const_mul
    tl.n).div_const (A₀ ^ tl.n)
  convert ((hm.sub hn).const_mul (K / tl.ρ)).sub_const (Q ^ 2) using 1
  · funext a; exact criticalPoly_def tl Q K A₀ a
  · rw [criticalPolyDeriv_def, show tl.m + 2 - 1 = tl.m + 1 by ring,
      show tl.n + 2 - 1 = tl.n + 1 by ring]
    ring

/-- The derivative of `criticalPoly` is strictly positive on `(0, ∞)` for `K > 0` and `A₀ > 0`. -/
theorem criticalPolyDeriv_pos (tl : TubeLaw) {K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    0 < criticalPolyDeriv tl K A₀ A := by
  rw [criticalPolyDeriv_def]
  have hm2 : 0 < tl.m + 2 := by linarith [tl.m_pos]
  have hn2 : 0 < tl.n + 2 := by linarith [tl.n_gt]
  have hm_term : 0 < tl.m * (tl.m + 2) * A ^ (tl.m + 1) / A₀ ^ tl.m :=
    div_pos (mul_pos (mul_pos tl.m_pos hm2) (Real.rpow_pos_of_pos hA _))
      (Real.rpow_pos_of_pos hA₀ _)
  have hn_nonpos : tl.n * (tl.n + 2) * A ^ (tl.n + 1) / A₀ ^ tl.n ≤ 0 := by
    rw [mul_div_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg tl.n_le hn2.le)
      (div_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hA₀ _)).le
  exact mul_pos (div_pos hK tl.ρ_pos) (by linarith)

/-- `criticalPoly` is strictly increasing on `(0, ∞)` for `K > 0` and `A₀ > 0`. -/
theorem strictMonoOn_criticalPoly (tl : TubeLaw) {Q K A₀ : ℝ} (hK : 0 < K) (hA₀ : 0 < A₀) :
    StrictMonoOn (criticalPoly tl Q K A₀) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    (fun _ hx ↦ (hasDerivAt_criticalPoly tl hx).continuousAt.continuousWithinAt) ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_criticalPoly tl hx).deriv]
  exact criticalPolyDeriv_pos tl hK hA₀ hx

/-- Right-hand limit `lim_{A → 0+} criticalPoly(A) = -Q^2`. -/
theorem tendsto_criticalPoly_nhdsGT_zero (tl : TubeLaw) (Q K A₀ : ℝ) :
    Tendsto (criticalPoly tl Q K A₀) (𝓝[>] 0) (𝓝 (-(Q ^ 2))) := by
  have hm := tendsto_rpow_nhdsGT_zero (by linarith [tl.m_pos] : 0 < tl.m + 2)
  have hn := tendsto_rpow_nhdsGT_zero (by linarith [tl.n_gt] : 0 < tl.n + 2)
  have h1 := ((hm.const_mul tl.m).div_const (A₀ ^ tl.m)).sub
    ((hn.const_mul tl.n).div_const (A₀ ^ tl.n))
  have h2 : Tendsto
      (fun a : ℝ ↦ K / tl.ρ *
        (tl.m * a ^ (tl.m + 2) / A₀ ^ tl.m - tl.n * a ^ (tl.n + 2) / A₀ ^ tl.n) - Q ^ 2)
      (𝓝[>] 0) (𝓝 (-(Q ^ 2))) := by
    simpa using (h1.const_mul (K / tl.ρ)).sub tendsto_const_nhds
  exact h2.congr fun a ↦ (criticalPoly_def tl Q K A₀ a).symm

/-- Asymptotic growth `lim_{A → +∞} criticalPoly(A) = +∞` for `K > 0` and `A₀ > 0`. -/
theorem tendsto_criticalPoly_atTop (tl : TubeLaw) {Q K A₀ : ℝ} (hK : 0 < K) (hA₀ : 0 < A₀) :
    Tendsto (criticalPoly tl Q K A₀) atTop atTop := by
  have hm2 : 0 < tl.m + 2 := by linarith [tl.m_pos]
  have hcoeff : 0 < K / tl.ρ * tl.m / A₀ ^ tl.m :=
    div_pos (mul_pos (div_pos hK tl.ρ_pos) tl.m_pos) (Real.rpow_pos_of_pos hA₀ _)
  have hlow := ((tendsto_rpow_atTop hm2).const_mul_atTop hcoeff).atTop_add
    (tendsto_const_nhds (x := -(Q ^ 2)))
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [criticalPoly_def]
  have hn_nonpos : tl.n * a ^ (tl.n + 2) / A₀ ^ tl.n ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg tl.n_le (Real.rpow_pos_of_pos ha _).le)
      (Real.rpow_pos_of_pos hA₀ _).le
  have hmul : K / tl.ρ * (tl.m * a ^ (tl.m + 2) / A₀ ^ tl.m) ≤
      K / tl.ρ * (tl.m * a ^ (tl.m + 2) / A₀ ^ tl.m - tl.n * a ^ (tl.n + 2) / A₀ ^ tl.n) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_pos hK tl.ρ_pos).le
  have hrew : K / tl.ρ * tl.m / A₀ ^ tl.m * a ^ (tl.m + 2) =
      K / tl.ρ * (tl.m * a ^ (tl.m + 2) / A₀ ^ tl.m) := by ring
  linarith

/-! ## Nonzero-Discharge Analysis, Critical Area, and Shapiro-Number Regimes -/

/-- For nonzero discharge `Q ≠ 0`, `digamma'` has a unique strictly positive root `A* > 0`. -/
theorem existsUnique_criticalArea (tl : TubeLaw) {Q K A₀ : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) :
    ∃! A : ℝ, 0 < A ∧ digammaDeriv tl Q K A₀ A = 0 := by
  have hev_neg : ∀ᶠ a in 𝓝[>] (0 : ℝ), criticalPoly tl Q K A₀ a < 0 :=
    (tendsto_criticalPoly_nhdsGT_zero tl Q K A₀).eventually
      (Iio_mem_nhds (by nlinarith [sq_pos_of_ne_zero hQ]))
  obtain ⟨a, ha_pos, ha_neg⟩ :=
    (Filter.Eventually.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)) hev_neg).exists
  obtain ⟨b, hab, hb_pos⟩ := ((eventually_ge_atTop a).and
    ((tendsto_criticalPoly_atTop tl hK hA₀).eventually (eventually_gt_atTop 0))).exists
  have hcont : ContinuousOn (criticalPoly tl Q K A₀) (Set.Icc a b) := fun _ hx ↦
    (hasDerivAt_criticalPoly tl (lt_of_lt_of_le ha_pos hx.1)).continuousAt.continuousWithinAt
  obtain ⟨A, hA_mem, hA_eq⟩ := intermediate_value_Icc hab hcont ⟨ha_neg.le, hb_pos.le⟩
  have hA_pos : 0 < A := lt_of_lt_of_le ha_pos hA_mem.1
  refine ⟨A, ⟨hA_pos, (digammaDeriv_eq_zero_iff_criticalPoly_eq_zero tl hA₀ hA_pos).mpr hA_eq⟩,
    ?_⟩
  intro B ⟨hB_pos, hB_deriv⟩
  exact (strictMonoOn_criticalPoly tl hK hA₀).injOn hB_pos hA_pos
    (((digammaDeriv_eq_zero_iff_criticalPoly_eq_zero tl hA₀ hB_pos).mp hB_deriv).trans hA_eq.symm)

/-- Unique critical cross-sectional area `A* > 0` where `digamma'(A*) = 0` for `Q ≠ 0`, `K > 0`,
and `A₀ > 0` (set to `0` outside that domain). -/
def criticalArea (tl : TubeLaw) (Q K A₀ : ℝ) : ℝ :=
  if h : 0 < K ∧ 0 < A₀ ∧ Q ≠ 0 then
    (existsUnique_criticalArea tl h.1 h.2.1 h.2.2).exists.choose
  else 0

private theorem criticalArea_eq (tl : TubeLaw) (Q K A₀ : ℝ) :
    criticalArea tl Q K A₀ =
      if h : 0 < K ∧ 0 < A₀ ∧ Q ≠ 0 then
        (existsUnique_criticalArea tl h.1 h.2.1 h.2.2).exists.choose
      else 0 := rfl

private theorem criticalArea_spec (tl : TubeLaw) {Q K A₀ : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) :
    0 < criticalArea tl Q K A₀ ∧ digammaDeriv tl Q K A₀ (criticalArea tl Q K A₀) = 0 := by
  rw [criticalArea_eq]
  split_ifs with h
  · exact (existsUnique_criticalArea tl h.1 h.2.1 h.2.2).exists.choose_spec
  · exact absurd ⟨hK, hA₀, hQ⟩ h

/-- The critical cross-sectional area `A*` is strictly positive for `K > 0`, `A₀ > 0`, `Q ≠ 0`. -/
theorem criticalArea_pos (tl : TubeLaw) {Q K A₀ : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) :
    0 < criticalArea tl Q K A₀ :=
  (criticalArea_spec tl hK hA₀ hQ).1

/-- `digamma'` vanishes at `criticalArea`. -/
theorem digammaDeriv_criticalArea (tl : TubeLaw) {Q K A₀ : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) :
    digammaDeriv tl Q K A₀ (criticalArea tl Q K A₀) = 0 :=
  (criticalArea_spec tl hK hA₀ hQ).2

/-- `criticalPoly` vanishes at `criticalArea`. -/
theorem criticalPoly_criticalArea (tl : TubeLaw) {Q K A₀ : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) :
    criticalPoly tl Q K A₀ (criticalArea tl Q K A₀) = 0 :=
  (digammaDeriv_eq_zero_iff_criticalPoly_eq_zero tl hA₀
    (criticalArea_pos tl hK hA₀ hQ)).mp (digammaDeriv_criticalArea tl hK hA₀ hQ)

/-- Any positive zero of `digamma'` equals `criticalArea`. -/
theorem eq_criticalArea_of_digammaDeriv_eq_zero (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) (hA : 0 < A)
    (hderiv : digammaDeriv tl Q K A₀ A = 0) :
    A = criticalArea tl Q K A₀ :=
  (existsUnique_criticalArea tl hK hA₀ hQ).unique ⟨hA, hderiv⟩ (criticalArea_spec tl hK hA₀ hQ)

/-- Exact link between `digamma'` and the squared wave speed:
`digamma'(A) = (c² - (Q / A)²) / A`. -/
theorem digammaDeriv_eq_waveSpeedSq_sub (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hA₀ : 0 < A₀) (hA : 0 < A) :
    digammaDeriv tl Q K A₀ A = (waveSpeedSq tl K A₀ A - (Q / A) ^ 2) / A := by
  rw [digammaDeriv_def, waveSpeedSq_def]
  have hA0 : A ≠ 0 := hA.ne'
  have hA₀0 : A₀ ≠ 0 := hA₀.ne'
  have hρ0 : tl.ρ ≠ 0 := tl.ρ_ne_zero
  field_simp; ring

/-- Sign characterization: `0 < digamma'(A)` iff the state `(A, Q / A)` is subcritical
(`S_h < 1`). -/
theorem digammaDeriv_pos_iff_isSubcritical (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    0 < digammaDeriv tl Q K A₀ A ↔ IsSubcritical tl K A₀ A (Q / A) := by
  rw [digammaDeriv_eq_waveSpeedSq_sub tl hA₀ hA, div_pos_iff_of_pos_right hA, sub_pos,
    isSubcritical_iff, shapiroNumber_def]
  have hc : 0 < waveSpeed tl K A₀ A := waveSpeed_pos tl hK hA₀ hA
  rw [div_lt_one hc, ← waveSpeed_sq tl hK hA₀ hA, ← sq_abs (Q / A)]
  exact ⟨fun h ↦ lt_of_pow_lt_pow_left₀ 2 hc.le h,
    fun h ↦ sq_lt_sq' (by linarith [abs_nonneg (Q / A)]) h⟩

/-- Vanishing characterization: `digamma'(A) = 0` iff the state `(A, Q / A)` is critical
(`S_h = 1`). -/
theorem digammaDeriv_eq_zero_iff_isCritical (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    digammaDeriv tl Q K A₀ A = 0 ↔ IsCritical tl K A₀ A (Q / A) := by
  rw [digammaDeriv_eq_waveSpeedSq_sub tl hA₀ hA, div_eq_zero_iff,
    or_iff_left hA.ne', sub_eq_zero, isCritical_iff, shapiroNumber_def]
  have hc : 0 < waveSpeed tl K A₀ A := waveSpeed_pos tl hK hA₀ hA
  rw [div_eq_one_iff_eq hc.ne', ← waveSpeed_sq tl hK hA₀ hA, ← sq_abs (Q / A)]
  exact ⟨fun h ↦ ((sq_eq_sq₀ hc.le (abs_nonneg (Q / A))).mp h).symm, fun h ↦ by rw [h]⟩

/-- Sign characterization: `digamma'(A) < 0` iff the state `(A, Q / A)` is supercritical
(`S_h > 1`). -/
theorem digammaDeriv_neg_iff_isSupercritical (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    digammaDeriv tl Q K A₀ A < 0 ↔ IsSupercritical tl K A₀ A (Q / A) := by
  rw [digammaDeriv_eq_waveSpeedSq_sub tl hA₀ hA, div_neg_iff,
    or_iff_right (not_and_of_not_right _ hA.not_gt), and_iff_left hA, sub_neg,
    isSupercritical_iff, shapiroNumber_def]
  have hc : 0 < waveSpeed tl K A₀ A := waveSpeed_pos tl hK hA₀ hA
  rw [one_lt_div hc, ← waveSpeed_sq tl hK hA₀ hA, ← sq_abs (Q / A)]
  exact ⟨fun h ↦ lt_of_pow_lt_pow_left₀ 2 (abs_nonneg (Q / A)) h,
    fun h ↦ sq_lt_sq' (by linarith) h⟩

/-- For `Q ≠ 0`, `0 < digamma'(A)` iff `criticalArea < A`. -/
theorem digammaDeriv_pos_iff_criticalArea_lt (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) (hA : 0 < A) :
    0 < digammaDeriv tl Q K A₀ A ↔ criticalArea tl Q K A₀ < A := by
  rw [digammaDeriv_pos_iff_criticalPoly_pos tl hA₀ hA,
    ← criticalPoly_criticalArea tl hK hA₀ hQ]
  exact (strictMonoOn_criticalPoly tl hK hA₀).lt_iff_lt (criticalArea_pos tl hK hA₀ hQ) hA

/-- For `Q ≠ 0`, `digamma'(A) = 0` iff `A = criticalArea`. -/
theorem digammaDeriv_eq_zero_iff_eq_criticalArea (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) (hA : 0 < A) :
    digammaDeriv tl Q K A₀ A = 0 ↔ A = criticalArea tl Q K A₀ :=
  ⟨eq_criticalArea_of_digammaDeriv_eq_zero tl hK hA₀ hQ hA,
    fun h ↦ h ▸ digammaDeriv_criticalArea tl hK hA₀ hQ⟩

/-- For `Q ≠ 0`, `digamma'(A) < 0` iff `A < criticalArea`. -/
theorem digammaDeriv_neg_iff_lt_criticalArea (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) (hA : 0 < A) :
    digammaDeriv tl Q K A₀ A < 0 ↔ A < criticalArea tl Q K A₀ := by
  rw [digammaDeriv_neg_iff_criticalPoly_neg tl hA₀ hA,
    ← criticalPoly_criticalArea tl hK hA₀ hQ]
  exact (strictMonoOn_criticalPoly tl hK hA₀).lt_iff_lt hA (criticalArea_pos tl hK hA₀ hQ)

/-- For `Q ≠ 0`, subcriticality `S_h < 1` is equivalent to `criticalArea < A`. -/
theorem isSubcritical_iff_criticalArea_lt (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) (hA : 0 < A) :
    IsSubcritical tl K A₀ A (Q / A) ↔ criticalArea tl Q K A₀ < A :=
  (digammaDeriv_pos_iff_isSubcritical tl hK hA₀ hA).symm.trans
    (digammaDeriv_pos_iff_criticalArea_lt tl hK hA₀ hQ hA)

/-- For `Q ≠ 0`, criticality `S_h = 1` is equivalent to `A = criticalArea`. -/
theorem isCritical_iff_eq_criticalArea (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) (hA : 0 < A) :
    IsCritical tl K A₀ A (Q / A) ↔ A = criticalArea tl Q K A₀ :=
  (digammaDeriv_eq_zero_iff_isCritical tl hK hA₀ hA).symm.trans
    (digammaDeriv_eq_zero_iff_eq_criticalArea tl hK hA₀ hQ hA)

/-- For `Q ≠ 0`, supercriticality `S_h > 1` is equivalent to `A < criticalArea`. -/
theorem isSupercritical_iff_lt_criticalArea (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) (hA : 0 < A) :
    IsSupercritical tl K A₀ A (Q / A) ↔ A < criticalArea tl Q K A₀ :=
  (digammaDeriv_neg_iff_isSupercritical tl hK hA₀ hA).symm.trans
    (digammaDeriv_neg_iff_lt_criticalArea tl hK hA₀ hQ hA)

/-- For `Q ≠ 0`, `S_h ≤ 1` (not supercritical) is equivalent to `criticalArea ≤ A`. -/
theorem shapiro_le_one_iff_criticalArea_le (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) (hA : 0 < A) :
    shapiroNumber tl K A₀ A (Q / A) ≤ 1 ↔ criticalArea tl Q K A₀ ≤ A := by
  rw [← not_lt, ← isSupercritical_iff, isSupercritical_iff_lt_criticalArea tl hK hA₀ hQ hA,
    not_lt]

/-- For `Q ≠ 0`, `1 ≤ S_h` (not subcritical) is equivalent to `A ≤ criticalArea`. -/
theorem one_le_shapiro_iff_le_criticalArea (tl : TubeLaw) {Q K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) (hA : 0 < A) :
    1 ≤ shapiroNumber tl K A₀ A (Q / A) ↔ A ≤ criticalArea tl Q K A₀ := by
  rw [← not_lt, ← isSubcritical_iff, isSubcritical_iff_criticalArea_lt tl hK hA₀ hQ hA, not_lt]

/-- For `Q ≠ 0`, `digamma` is strictly decreasing on `(0, A*]`. -/
theorem strictAntiOn_digamma_Ioc (tl : TubeLaw) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) :
    StrictAntiOn (digamma tl Q E K A₀ pExt) (Set.Ioc 0 (criticalArea tl Q K A₀)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    ((continuousOn_digamma tl Q E K A₀ pExt hA₀).mono Set.Ioc_subset_Ioi_self) ?_
  intro x hx
  rw [interior_Ioc] at hx
  rw [(hasDerivAt_digamma tl hA₀ hx.1).deriv]
  exact (digammaDeriv_neg_iff_lt_criticalArea tl hK hA₀ hQ hx.1).mpr hx.2

/-- For `Q ≠ 0`, `digamma` is strictly increasing on `[A*, ∞)`. -/
theorem strictMonoOn_digamma_Ici (tl : TubeLaw) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) :
    StrictMonoOn (digamma tl Q E K A₀ pExt) (Set.Ici (criticalArea tl Q K A₀)) := by
  have hpos := criticalArea_pos tl hK hA₀ hQ
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    ((continuousOn_digamma tl Q E K A₀ pExt hA₀).mono fun _ hx ↦ lt_of_lt_of_le hpos hx) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hx_pos : 0 < x := hpos.trans hx
  rw [(hasDerivAt_digamma tl hA₀ hx_pos).deriv]
  exact (digammaDeriv_pos_iff_criticalArea_lt tl hK hA₀ hQ hx_pos).mpr hx

/-- For `Q ≠ 0`, `digamma` attains its global minimum on `(0, ∞)` at `criticalArea`. -/
theorem digamma_criticalArea_le (tl : TubeLaw) {Q E K A₀ pExt A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) (hA : 0 < A) :
    digamma tl Q E K A₀ pExt (criticalArea tl Q K A₀) ≤ digamma tl Q E K A₀ pExt A := by
  have hpos := criticalArea_pos tl hK hA₀ hQ
  rcases le_total A (criticalArea tl Q K A₀) with hle | hge
  · exact (strictAntiOn_digamma_Ioc tl hK hA₀ hQ).antitoneOn ⟨hA, hle⟩ ⟨hpos, le_rfl⟩ hle
  · exact (strictMonoOn_digamma_Ici tl hK hA₀ hQ).monotoneOn le_rfl hge hge

/-- For `Q ≠ 0`, `criticalArea` is the strict global minimizer of `digamma` on `(0, ∞)`. -/
theorem digamma_criticalArea_lt (tl : TubeLaw) {Q E K A₀ pExt A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) (hA : 0 < A)
    (hne : A ≠ criticalArea tl Q K A₀) :
    digamma tl Q E K A₀ pExt (criticalArea tl Q K A₀) < digamma tl Q E K A₀ pExt A := by
  have hpos := criticalArea_pos tl hK hA₀ hQ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictAntiOn_digamma_Ioc tl hK hA₀ hQ ⟨hA, hlt.le⟩ ⟨hpos, le_rfl⟩ hlt
  · exact strictMonoOn_digamma_Ici tl hK hA₀ hQ le_rfl hgt.le hgt

/-- For `Q ≠ 0`, `digamma(A) → +∞` as `A → 0+` because the kinetic term `Q^2 / (2 A^2)` dominates
`(A / A₀)^n` for every `n > -2`. -/
theorem tendsto_digamma_nhdsGT_zero_of_ne_zero (tl : TubeLaw) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) :
    Tendsto (digamma tl Q E K A₀ pExt) (𝓝[>] 0) atTop := by
  have hpow := tendsto_rpow_nhdsGT_zero (by linarith [tl.n_gt] : 0 < tl.n + 2)
  have hfactor : Tendsto
      (fun a : ℝ ↦ Q ^ 2 / 2 - K / tl.ρ / A₀ ^ tl.n * a ^ (tl.n + 2))
      (𝓝[>] 0) (𝓝 (Q ^ 2 / 2)) := by
    simpa using tendsto_const_nhds.sub (hpow.const_mul (K / tl.ρ / A₀ ^ tl.n))
  have hinv2 := tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-2 : ℝ) < 0)
  have hlow := (hinv2.atTop_mul_pos (by positivity : 0 < Q ^ 2 / 2) hfactor).atTop_add
    (tendsto_const_nhds (x := pExt / tl.ρ - E))
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hlow
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [Set.mem_Ioi] at ha
  rw [digamma_def, transmuralPressure_def, Real.div_rpow ha.le hA₀.le, Real.div_rpow ha.le hA₀.le]
  have hm_nonneg : 0 ≤ K / tl.ρ * (a ^ tl.m / A₀ ^ tl.m) :=
    mul_nonneg (div_pos hK tl.ρ_pos).le
      (div_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hA₀ _)).le
  have hrew1 : a ^ (-2 : ℝ) * (Q ^ 2 / 2) = Q ^ 2 / (2 * a ^ 2) := by
    rw [Real.rpow_neg ha.le, Real.rpow_two]; ring
  have hrew2 : a ^ (-2 : ℝ) * (K / tl.ρ / A₀ ^ tl.n * a ^ (tl.n + 2)) =
      K / tl.ρ * (a ^ tl.n / A₀ ^ tl.n) := by
    have hmul : a ^ (-2 : ℝ) * a ^ (tl.n + 2) = a ^ tl.n := by
      rw [← Real.rpow_add ha]; congr 1; ring
    calc a ^ (-2 : ℝ) * (K / tl.ρ / A₀ ^ tl.n * a ^ (tl.n + 2))
        = K / tl.ρ / A₀ ^ tl.n * (a ^ (-2 : ℝ) * a ^ (tl.n + 2)) := by ring
      _ = K / tl.ρ * (a ^ tl.n / A₀ ^ tl.n) := by rw [hmul]; ring
  have hmul_sub :
      a ^ (-2 : ℝ) * (Q ^ 2 / 2 - K / tl.ρ / A₀ ^ tl.n * a ^ (tl.n + 2)) =
        Q ^ 2 / (2 * a ^ 2) - K / tl.ρ * (a ^ tl.n / A₀ ^ tl.n) := by
    rw [mul_sub, hrew1, hrew2]
  have hdist : K / tl.ρ * (a ^ tl.m / A₀ ^ tl.m - a ^ tl.n / A₀ ^ tl.n) =
      K / tl.ρ * (a ^ tl.m / A₀ ^ tl.m) - K / tl.ρ * (a ^ tl.n / A₀ ^ tl.n) := by ring
  linarith

/-- For every discharge `Q : ℝ`, `digamma(A) → +∞` as `A → +∞` (for `K > 0`, `A₀ > 0`). -/
theorem tendsto_digamma_atTop (tl : TubeLaw) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) :
    Tendsto (digamma tl Q E K A₀ pExt) atTop atTop := by
  have hdiv : Tendsto (fun a : ℝ ↦ a / A₀) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using tendsto_id.const_mul_atTop (inv_pos.mpr hA₀)
  have hlow := (((tendsto_rpow_atTop tl.m_pos).comp hdiv).const_mul_atTop
    (div_pos hK tl.ρ_pos)).atTop_add (tendsto_const_nhds (x := -(K / tl.ρ) + pExt / tl.ρ - E))
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop A₀] with a ha
  rw [digamma_def, transmuralPressure_def]
  have hn_le1 : (a / A₀) ^ tl.n ≤ 1 := by
    calc (a / A₀) ^ tl.n ≤ (a / A₀) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ((one_le_div hA₀).mpr ha) tl.n_le
      _ = 1 := Real.rpow_zero _
  have hkin : 0 ≤ Q ^ 2 / (2 * a ^ 2) := by positivity
  have hpress : K / tl.ρ * ((a / A₀) ^ tl.m - 1) ≤
      K / tl.ρ * ((a / A₀) ^ tl.m - (a / A₀) ^ tl.n) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_pos hK tl.ρ_pos).le
  simp only [Function.comp_apply]
  linarith

/-- If the minimum value `digamma(A*)` is strictly positive, `digamma` has no positive zero. -/
theorem digamma_no_root_of_min_pos (tl : TubeLaw) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0)
    (hmin : 0 < digamma tl Q E K A₀ pExt (criticalArea tl Q K A₀)) :
    ∀ A : ℝ, 0 < A → digamma tl Q E K A₀ pExt A ≠ 0 :=
  fun _ hA ↦ (hmin.trans_le (digamma_criticalArea_le tl hK hA₀ hQ hA)).ne'

/-- For `Q ≠ 0`, when `digamma(A*) ≤ 0`, there is a unique root `A ≥ A*` (subcritical/sonic
branch). -/
theorem existsUnique_subcritical_root (tl : TubeLaw) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0)
    (hmin : digamma tl Q E K A₀ pExt (criticalArea tl Q K A₀) ≤ 0) :
    ∃! A : ℝ, criticalArea tl Q K A₀ ≤ A ∧ digamma tl Q E K A₀ pExt A = 0 := by
  have hcont : ContinuousOn (digamma tl Q E K A₀ pExt) (Set.Ici (criticalArea tl Q K A₀)) :=
    (continuousOn_digamma tl Q E K A₀ pExt hA₀).mono
      fun _ hx ↦ lt_of_lt_of_le (criticalArea_pos tl hK hA₀ hQ) hx
  obtain ⟨A, hA_ge, hA_eq⟩ := intermediate_value_Ici hcont (tendsto_digamma_atTop tl hK hA₀) hmin
  refine ⟨A, ⟨hA_ge, hA_eq⟩, fun B ⟨hB_ge, hB_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_digamma_Ici tl hK hA₀ hQ).injOn hB_ge hA_ge (hB_eq.trans hA_eq.symm)

/-- For `Q ≠ 0`, when `digamma(A*) < 0`, the unique root in `[A*, ∞)` is strictly subcritical
(`A* < A`). -/
theorem existsUnique_strict_subcritical_root (tl : TubeLaw) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0)
    (hmin : digamma tl Q E K A₀ pExt (criticalArea tl Q K A₀) < 0) :
    ∃! A : ℝ, criticalArea tl Q K A₀ < A ∧ digamma tl Q E K A₀ pExt A = 0 := by
  obtain ⟨A, ⟨hA_ge, hA_eq⟩, huniq⟩ := existsUnique_subcritical_root tl hK hA₀ hQ hmin.le
  have hA_gt : criticalArea tl Q K A₀ < A :=
    lt_of_le_of_ne hA_ge fun heq ↦ by rw [← heq] at hA_eq; linarith
  exact ⟨A, ⟨hA_gt, hA_eq⟩, fun B ⟨hB_gt, hB_eq⟩ ↦ huniq B ⟨hB_gt.le, hB_eq⟩⟩

/-- For `Q ≠ 0`, when `digamma(A*) ≤ 0`, there is a unique root `A ∈ (0, A*]` (supercritical/sonic
branch). -/
theorem existsUnique_supercritical_root (tl : TubeLaw) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0)
    (hmin : digamma tl Q E K A₀ pExt (criticalArea tl Q K A₀) ≤ 0) :
    ∃! A : ℝ, 0 < A ∧ A ≤ criticalArea tl Q K A₀ ∧ digamma tl Q E K A₀ pExt A = 0 := by
  have hpos := criticalArea_pos tl hK hA₀ hQ
  have hex : ∃ A : ℝ, 0 < A ∧ A ≤ criticalArea tl Q K A₀ ∧ digamma tl Q E K A₀ pExt A = 0 := by
    rcases eq_or_lt_of_le hmin with heq | hlt
    · exact ⟨criticalArea tl Q K A₀, hpos, le_rfl, heq⟩
    · have hev_pos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < digamma tl Q E K A₀ pExt a :=
        (tendsto_digamma_nhdsGT_zero_of_ne_zero tl hK hA₀ hQ).eventually (eventually_gt_atTop 0)
      have hev_lt : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < criticalArea tl Q K A₀ :=
        tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt (Iio_mem_nhds hpos)
      obtain ⟨a, ha_pos, ha_val, ha_lt⟩ := (Filter.Eventually.and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)) (hev_pos.and hev_lt)).exists
      have hcont : ContinuousOn (digamma tl Q E K A₀ pExt)
          (Set.Icc a (criticalArea tl Q K A₀)) :=
        (continuousOn_digamma tl Q E K A₀ pExt hA₀).mono fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1
      obtain ⟨A, hA_mem, hA_eq⟩ := intermediate_value_Icc' ha_lt.le hcont ⟨hlt.le, ha_val.le⟩
      exact ⟨A, lt_of_lt_of_le ha_pos hA_mem.1, hA_mem.2, hA_eq⟩
  obtain ⟨A, hA_pos, hA_le, hA_eq⟩ := hex
  refine ⟨A, ⟨hA_pos, hA_le, hA_eq⟩, fun B ⟨hB_pos, hB_le, hB_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_digamma_Ioc tl hK hA₀ hQ).injOn ⟨hB_pos, hB_le⟩ ⟨hA_pos, hA_le⟩
    (hB_eq.trans hA_eq.symm)

/-- For `Q ≠ 0`, when `digamma(A*) < 0`, the unique root in `(0, A*]` is strictly supercritical
(`0 < A < A*`). -/
theorem existsUnique_strict_supercritical_root (tl : TubeLaw) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0)
    (hmin : digamma tl Q E K A₀ pExt (criticalArea tl Q K A₀) < 0) :
    ∃! A : ℝ, 0 < A ∧ A < criticalArea tl Q K A₀ ∧ digamma tl Q E K A₀ pExt A = 0 := by
  obtain ⟨A, ⟨hA_pos, hA_le, hA_eq⟩, huniq⟩ :=
    existsUnique_supercritical_root tl hK hA₀ hQ hmin.le
  have hA_lt : A < criticalArea tl Q K A₀ :=
    lt_of_le_of_ne hA_le fun heq ↦ by rw [heq] at hA_eq; linarith
  exact ⟨A, ⟨hA_pos, hA_lt, hA_eq⟩,
    fun B ⟨hB_pos, hB_lt, hB_eq⟩ ↦ huniq B ⟨hB_pos, hB_lt.le, hB_eq⟩⟩

/-- For `Q ≠ 0`, `digamma` has a positive root iff its minimum value `digamma(A*)` is
nonpositive. -/
theorem exists_root_iff_digamma_criticalArea_le_zero (tl : TubeLaw) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0) :
    (∃ A : ℝ, 0 < A ∧ digamma tl Q E K A₀ pExt A = 0) ↔
      digamma tl Q E K A₀ pExt (criticalArea tl Q K A₀) ≤ 0 := by
  refine ⟨fun ⟨_, hA_pos, hA_eq⟩ ↦ hA_eq ▸ digamma_criticalArea_le tl hK hA₀ hQ hA_pos,
    fun hmin ↦ ?_⟩
  obtain ⟨A, ⟨hA_ge, hA_eq⟩, _⟩ := existsUnique_subcritical_root tl hK hA₀ hQ hmin
  exact ⟨A, lt_of_lt_of_le (criticalArea_pos tl hK hA₀ hQ) hA_ge, hA_eq⟩

/-! ## Zero-Discharge Analysis and Concrete Boundary Witnesses -/

/-- At zero discharge `Q = 0`, `digamma'(A)` is strictly positive for all `A > 0`. -/
theorem digammaDeriv_pos_of_Q_eq_zero (tl : TubeLaw) {K A₀ A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A) :
    0 < digammaDeriv tl 0 K A₀ A := by
  rw [digammaDeriv_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    zero_add]
  exact mul_pos (div_pos hK (mul_pos tl.ρ_pos hA₀))
    (transmuralPressureDeriv_pos tl (div_pos hA hA₀))

/-- At zero discharge `Q = 0`, `digamma` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_digamma_of_Q_eq_zero (tl : TubeLaw) {E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) :
    StrictMonoOn (digamma tl 0 E K A₀ pExt) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    (continuousOn_digamma tl 0 E K A₀ pExt hA₀) ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_digamma tl hA₀ hx).deriv]
  exact digammaDeriv_pos_of_Q_eq_zero tl hK hA₀ hx

private theorem tendsto_div_nhdsGT_zero {A₀ : ℝ} (hA₀ : 0 < A₀) :
    Tendsto (fun a : ℝ ↦ a / A₀) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa [zero_div] using tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.div_const A₀).continuousAt (x := (0 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with a ha; exact div_pos ha hA₀

/-- At zero discharge `Q = 0` with `n < 0`, `digamma(A) → -∞` as `A → 0+`. -/
theorem tendsto_digamma_nhdsGT_zero_of_Q_zero_n_neg (tl : TubeLaw) {E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hn : tl.n < 0) :
    Tendsto (digamma tl 0 E K A₀ pExt) (𝓝[>] 0) atBot := by
  have hdiv := tendsto_div_nhdsGT_zero hA₀
  have hm : Tendsto (fun a : ℝ ↦ K / tl.ρ * (a / A₀) ^ tl.m) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_rpow_nhdsGT_zero tl.m_pos).comp hdiv).const_mul (K / tl.ρ)
  have hnbot := ((tendsto_rpow_neg_nhdsGT_zero hn).comp hdiv).const_mul_atTop_of_neg
    (neg_lt_zero.mpr (div_pos hK tl.ρ_pos))
  have hsum := hnbot.atBot_add (by simpa using hm.add (tendsto_const_nhds (x := pExt / tl.ρ - E)))
  refine hsum.congr fun a ↦ ?_
  rw [digamma_def, transmuralPressure_def]
  simp only [Function.comp_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, zero_add]
  ring

/-- At zero discharge `Q = 0` with `n < 0`, `digamma` has a unique positive root for every
energy `E : ℝ`. -/
theorem existsUnique_root_of_Q_zero_n_neg (tl : TubeLaw) {E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hn : tl.n < 0) :
    ∃! A : ℝ, 0 < A ∧ digamma tl 0 E K A₀ pExt A = 0 := by
  have hev_neg : ∀ᶠ a in 𝓝[>] (0 : ℝ), digamma tl 0 E K A₀ pExt a < 0 :=
    (tendsto_digamma_nhdsGT_zero_of_Q_zero_n_neg tl hK hA₀ hn).eventually (eventually_lt_atBot 0)
  obtain ⟨a, ha_pos, ha_neg⟩ :=
    (Filter.Eventually.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)) hev_neg).exists
  obtain ⟨b, hab, hb_pos⟩ := ((eventually_ge_atTop a).and
    ((tendsto_digamma_atTop tl hK hA₀).eventually (eventually_gt_atTop 0))).exists
  have hcont : ContinuousOn (digamma tl 0 E K A₀ pExt) (Set.Icc a b) :=
    (continuousOn_digamma tl 0 E K A₀ pExt hA₀).mono fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1
  obtain ⟨A, hA_mem, hA_eq⟩ := intermediate_value_Icc hab hcont ⟨ha_neg.le, hb_pos.le⟩
  have hA_pos : 0 < A := lt_of_lt_of_le ha_pos hA_mem.1
  refine ⟨A, ⟨hA_pos, hA_eq⟩, fun B ⟨hB_pos, hB_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_digamma_of_Q_eq_zero tl hK hA₀).injOn hB_pos hA_pos (hB_eq.trans hA_eq.symm)

/-- Simplification of `digamma` at zero discharge `Q = 0` when `n = 0`. -/
theorem digamma_of_Q_zero_n_zero (tl : TubeLaw) (hn : tl.n = 0) (E K A₀ pExt A : ℝ) :
    digamma tl 0 E K A₀ pExt A = K / tl.ρ * (A / A₀) ^ tl.m + ((pExt - K) / tl.ρ - E) := by
  rw [digamma_def, transmuralPressure_def, hn, Real.rpow_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add]; ring

/-- At zero discharge `Q = 0` with `n = 0`, `digamma(A) → (pExt - K) / ρ - E` as `A → 0+`. -/
theorem tendsto_digamma_nhdsGT_zero_of_Q_zero_n_zero (tl : TubeLaw) {E K A₀ pExt : ℝ}
    (hA₀ : 0 < A₀) (hn : tl.n = 0) :
    Tendsto (digamma tl 0 E K A₀ pExt) (𝓝[>] 0) (𝓝 ((pExt - K) / tl.ρ - E)) := by
  have hcomp := (tendsto_rpow_nhdsGT_zero tl.m_pos).comp (tendsto_div_nhdsGT_zero hA₀)
  have hlim : Tendsto
      (fun a : ℝ ↦ K / tl.ρ * (a / A₀) ^ tl.m + ((pExt - K) / tl.ρ - E))
      (𝓝[>] 0) (𝓝 ((pExt - K) / tl.ρ - E)) := by
    simpa using (hcomp.const_mul (K / tl.ρ)).add tendsto_const_nhds
  exact hlim.congr fun a ↦ (digamma_of_Q_zero_n_zero tl hn E K A₀ pExt a).symm

/-- Explicit closed-form positive root `A = A₀ * (1 + (ρ E - pExt) / K) ^ (1 / m)` at `Q = 0`
and `n = 0` whenever `(pExt - K) / ρ - E < 0`. -/
theorem digamma_closedForm_of_Q_zero_n_zero (tl : TubeLaw) {E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hn : tl.n = 0) (hcond : (pExt - K) / tl.ρ - E < 0) :
    0 < A₀ * (1 + (tl.ρ * E - pExt) / K) ^ (1 / tl.m) ∧
      digamma tl 0 E K A₀ pExt (A₀ * (1 + (tl.ρ * E - pExt) / K) ^ (1 / tl.m)) = 0 := by
  have hρ0 : tl.ρ ≠ 0 := tl.ρ_ne_zero
  have hK0 : K ≠ 0 := hK.ne'
  have hc_pos : 0 < 1 + (tl.ρ * E - pExt) / K := by
    have h2 : pExt - K < tl.ρ * E := by
      have := mul_lt_mul_of_pos_left (sub_lt_zero.mp hcond) tl.ρ_pos
      rwa [mul_div_cancel₀ _ hρ0] at this
    rw [show 1 + (tl.ρ * E - pExt) / K = (K + (tl.ρ * E - pExt)) / K by field_simp]
    exact div_pos (by linarith) hK
  refine ⟨mul_pos hA₀ (Real.rpow_pos_of_pos hc_pos _), ?_⟩
  rw [digamma_of_Q_zero_n_zero tl hn, mul_div_cancel_left₀ _ hA₀.ne',
    ← Real.rpow_mul hc_pos.le, one_div_mul_cancel tl.m_pos.ne', Real.rpow_one]
  field_simp; ring

/-- At zero discharge `Q = 0` with `n = 0`, a positive root exists iff
`(pExt - K) / ρ - E < 0`. -/
theorem exists_root_iff_of_Q_zero_n_zero (tl : TubeLaw) {E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hn : tl.n = 0) :
    (∃ A : ℝ, 0 < A ∧ digamma tl 0 E K A₀ pExt A = 0) ↔ (pExt - K) / tl.ρ - E < 0 := by
  refine ⟨fun ⟨A, hA_pos, hA_eq⟩ ↦ ?_, fun hcond ↦
    ⟨_, digamma_closedForm_of_Q_zero_n_zero tl hK hA₀ hn hcond⟩⟩
  rw [digamma_of_Q_zero_n_zero tl hn] at hA_eq
  have hpos : 0 < K / tl.ρ * (A / A₀) ^ tl.m :=
    mul_pos (div_pos hK tl.ρ_pos) (Real.rpow_pos_of_pos (div_pos hA_pos hA₀) _)
  linarith

/-- At zero discharge `Q = 0` with `n = 0`, a unique positive root exists iff
`(pExt - K) / ρ - E < 0`. -/
theorem existsUnique_root_iff_of_Q_zero_n_zero (tl : TubeLaw) {E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hn : tl.n = 0) :
    (∃! A : ℝ, 0 < A ∧ digamma tl 0 E K A₀ pExt A = 0) ↔ (pExt - K) / tl.ρ - E < 0 := by
  rw [← exists_root_iff_of_Q_zero_n_zero tl hK hA₀ hn]
  refine ⟨fun h ↦ h.exists, fun ⟨A, hA_pos, hA_eq⟩ ↦ ⟨A, ⟨hA_pos, hA_eq⟩, fun B ⟨hB_pos, hB_eq⟩ ↦
    (strictMonoOn_digamma_of_Q_eq_zero tl hK hA₀).injOn hB_pos hA_pos (hB_eq.trans hA_eq.symm)⟩⟩

/-- For the arterial tube law (`m = 1 / 2`, `n = 0`) at zero discharge, `digamma'(A) → +∞` as
`A → 0+` (rather than tending to `0`). -/
theorem artery_digammaDeriv_tendsto_atTop_at_zero {ρ K A₀ : ℝ}
    (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) :
    Tendsto (digammaDeriv (arteryTubeLaw ρ hρ) 0 K A₀) (𝓝[>] 0) atTop := by
  have hrpow := (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 2 : ℝ) < 0)).comp
    (tendsto_div_nhdsGT_zero hA₀)
  refine (hrpow.const_mul_atTop (by positivity : 0 < K / (ρ * A₀) * (1 / 2))).congr fun a ↦ ?_
  rw [digammaDeriv_def, transmuralPressureDeriv_def, arteryTubeLaw_ρ, arteryTubeLaw_m,
    arteryTubeLaw_n]
  simp only [Function.comp_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, neg_zero, zero_add, zero_mul, sub_zero]
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]; ring

/-- For the arterial tube law (`m = 1 / 2`, `n = 0`) at `Q = 0` and boundary energy
`E = (pExt - K) / ρ`, the right-hand limit `lim_{A → 0+} digamma(A)` equals `0`. -/
theorem artery_digamma_boundary_tendsto_zero {ρ K A₀ pExt : ℝ}
    (hρ : 0 < ρ) (hA₀ : 0 < A₀) :
    Tendsto (digamma (arteryTubeLaw ρ hρ) 0 ((pExt - K) / ρ) K A₀ pExt) (𝓝[>] 0) (𝓝 0) := by
  simpa [arteryTubeLaw_ρ] using
    tendsto_digamma_nhdsGT_zero_of_Q_zero_n_zero (arteryTubeLaw ρ hρ)
      (E := (pExt - K) / ρ) (K := K) (pExt := pExt) hA₀ (arteryTubeLaw_n ρ hρ)

/-- For the arterial tube law at `Q = 0` and boundary energy `E = (pExt - K) / ρ` (where
`lim_{A → 0+} digamma(A) = 0 ≤ 0`), `digamma(A) > 0` for every `A > 0`, so no positive root
exists. -/
theorem artery_digamma_boundary_no_pos_root {ρ K A₀ pExt : ℝ}
    (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) :
    ∀ A : ℝ, 0 < A → 0 < digamma (arteryTubeLaw ρ hρ) 0 ((pExt - K) / ρ) K A₀ pExt A := by
  intro A hA
  rw [digamma_of_Q_zero_n_zero (arteryTubeLaw ρ hρ) (arteryTubeLaw_n ρ hρ), arteryTubeLaw_ρ,
    arteryTubeLaw_m, sub_self, add_zero]
  exact mul_pos (div_pos hK hρ) (Real.rpow_pos_of_pos (div_pos hA hA₀) _)

/-- For the venous tube law (`m = 10`, `n = -3 / 2`) at zero discharge, `digamma'(A) → +∞` as
`A → 0+`. -/
theorem vein_digammaDeriv_tendsto_atTop_at_zero {ρ K A₀ : ℝ}
    (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) :
    Tendsto (digammaDeriv (veinTubeLaw ρ hρ) 0 K A₀) (𝓝[>] 0) atTop := by
  have hrpow := (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(5 / 2 : ℝ) < 0)).comp
    (tendsto_div_nhdsGT_zero hA₀)
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_
    (hrpow.const_mul_atTop (by positivity : 0 < K / (ρ * A₀) * (3 / 2)))
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [Set.mem_Ioi] at ha
  rw [digammaDeriv_def, transmuralPressureDeriv_def, veinTubeLaw_ρ, veinTubeLaw_m, veinTubeLaw_n]
  simp only [Function.comp_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, neg_zero, zero_add]
  have hm_nonneg : 0 ≤ K / (ρ * A₀) * (10 * (a / A₀) ^ ((10 : ℝ) - 1)) :=
    mul_nonneg (div_pos hK (mul_pos hρ hA₀)).le
      (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (div_pos ha hA₀) _).le)
  rw [show (-3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; linarith

/-- For the venous tube law (`m = 10`, `n = -3 / 2`) at zero discharge, `digamma(A) → -∞` as
`A → 0+`. -/
theorem vein_digamma_tendsto_atBot_at_zero {ρ E K A₀ pExt : ℝ}
    (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) :
    Tendsto (digamma (veinTubeLaw ρ hρ) 0 E K A₀ pExt) (𝓝[>] 0) atBot :=
  tendsto_digamma_nhdsGT_zero_of_Q_zero_n_neg (veinTubeLaw ρ hρ) hK hA₀
    (by rw [veinTubeLaw_n]; norm_num)

/-- Concrete arterial example (`ρ = 1, K = 2, A₀ = 1, pExt = 0, Q = 1, E = 65 / 32`) with
critical area `A* = 1`, exact subcritical root `A_sub = 4`, and a distinct supercritical root
`A_sup ∈ (0, 1)`, witnessing two distinct positive solutions to the equilibrium equation. -/
theorem artery_two_distinct_roots_example :
    criticalArea (arteryTubeLaw 1 one_pos) 1 2 1 = 1 ∧
      digamma (arteryTubeLaw 1 one_pos) 1 (65 / 32) 2 1 0 4 = 0 ∧
      IsSubcritical (arteryTubeLaw 1 one_pos) 2 1 4 (1 / 4) ∧
      ∃ A_sup ∈ Set.Ioo (0 : ℝ) 1,
        digamma (arteryTubeLaw 1 one_pos) 1 (65 / 32) 2 1 0 A_sup = 0 ∧
        IsSupercritical (arteryTubeLaw 1 one_pos) 2 1 A_sup (1 / A_sup) ∧
        A_sup ≠ 4 := by
  have hK : (0 : ℝ) < 2 := by norm_num
  have hderiv1 : digammaDeriv (arteryTubeLaw 1 one_pos) 1 2 1 1 = 0 := by
    rw [digammaDeriv_def, transmuralPressureDeriv_def, arteryTubeLaw_ρ, arteryTubeLaw_m,
      arteryTubeLaw_n]
    norm_num
  have hcrit : criticalArea (arteryTubeLaw 1 one_pos) 1 2 1 = 1 :=
    (eq_criticalArea_of_digammaDeriv_eq_zero (arteryTubeLaw 1 one_pos) hK one_pos one_ne_zero
      one_pos hderiv1).symm
  have hroot4 : digamma (arteryTubeLaw 1 one_pos) 1 (65 / 32) 2 1 0 4 = 0 := by
    rw [digamma_def, arteryTubeLaw_transmuralPressure, arteryTubeLaw_ρ, div_one, div_one,
      zero_div, add_zero, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
    norm_num
  have hsub4 : IsSubcritical (arteryTubeLaw 1 one_pos) 2 1 4 (1 / 4) := by
    rw [isSubcritical_iff_criticalArea_lt (arteryTubeLaw 1 one_pos) hK one_pos one_ne_zero
      (by norm_num), hcrit]
    norm_num
  have hmin : digamma (arteryTubeLaw 1 one_pos) 1 (65 / 32) 2 1 0
      (criticalArea (arteryTubeLaw 1 one_pos) 1 2 1) < 0 := by
    rw [hcrit, digamma_def, arteryTubeLaw_transmuralPressure, arteryTubeLaw_ρ]; norm_num
  obtain ⟨A_sup, ⟨hA_pos, hA_lt, hA_eq⟩, _⟩ :=
    existsUnique_strict_supercritical_root (arteryTubeLaw 1 one_pos) hK one_pos one_ne_zero hmin
  have hsup := (isSupercritical_iff_lt_criticalArea (arteryTubeLaw 1 one_pos) hK one_pos
    one_ne_zero hA_pos).mpr hA_lt
  exact ⟨hcrit, hroot4, hsub4, A_sup, ⟨hA_pos, hcrit ▸ hA_lt⟩, hA_eq, hsup,
    by linarith [hcrit ▸ hA_lt]⟩

/-! ## Unified Admissibility, Reference-Index Search, and Canonical Branch Solvers -/

/-- Existence of a positive cross-sectional area solving `digamma(A) = 0`. -/
def HasEquilibriumRoot (tl : TubeLaw) (Q E K A₀ pExt : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ digamma tl Q E K A₀ pExt A = 0

/-- Definitional expansion of `HasEquilibriumRoot`. -/
theorem hasEquilibriumRoot_def (tl : TubeLaw) (Q E K A₀ pExt : ℝ) :
    HasEquilibriumRoot tl Q E K A₀ pExt ↔
      ∃ A : ℝ, 0 < A ∧ digamma tl Q E K A₀ pExt A = 0 := by
  rfl

/-- Exact unified solvability criterion covering nonzero discharge and both zero-discharge
exponent regimes (`n = 0` and `n < 0`). -/
theorem hasEquilibriumRoot_iff (tl : TubeLaw) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) :
    HasEquilibriumRoot tl Q E K A₀ pExt ↔
      (Q ≠ 0 → digamma tl Q E K A₀ pExt (criticalArea tl Q K A₀) ≤ 0) ∧
      (Q = 0 → tl.n = 0 → (pExt - K) / tl.ρ < E) := by
  rw [hasEquilibriumRoot_def]
  by_cases hQ : Q = 0
  · subst hQ
    simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_and, forall_const]
    rcases eq_or_lt_of_le tl.n_le with hn0 | hnneg
    · rw [exists_root_iff_of_Q_zero_n_zero tl hK hA₀ hn0, sub_lt_zero]
      exact ⟨fun h _ ↦ h, fun h ↦ h hn0⟩
    · have hne : tl.n ≠ 0 := hnneg.ne
      simp only [hne, IsEmpty.forall_iff, iff_true]
      exact (existsUnique_root_of_Q_zero_n_neg tl hK hA₀ hnneg).exists
  · have hiff := exists_root_iff_digamma_criticalArea_le_zero tl (E := E) (pExt := pExt) hK hA₀ hQ
    exact ⟨fun h ↦ ⟨fun _ ↦ hiff.mp h, fun h0 ↦ absurd h0 hQ⟩, fun h ↦ hiff.mpr (h.1 hQ)⟩

/-- Admissibility of a candidate reference node `ι`: the equilibrium pair `(Q ι, E ι)` admits a
positive equilibrium cross-sectional area at every quadrature node `k`. -/
def IsAdmissibleRefIndex (tl : TubeLaw) {r : ℕ}
    (Q E K A₀ pExt : Fin (r + 1) → ℝ) (ι : Fin (r + 1)) : Prop :=
  ∀ k : Fin (r + 1), HasEquilibriumRoot tl (Q ι) (E ι) (K k) (A₀ k) (pExt k)

/-- Characterization of `IsAdmissibleRefIndex`. -/
@[simp] theorem isAdmissibleRefIndex_iff (tl : TubeLaw) {r : ℕ}
    (Q E K A₀ pExt : Fin (r + 1) → ℝ) (ι : Fin (r + 1)) :
    IsAdmissibleRefIndex tl Q E K A₀ pExt ι ↔
      ∀ k : Fin (r + 1), HasEquilibriumRoot tl (Q ι) (E ι) (K k) (A₀ k) (pExt k) := by
  rfl

/-- If node `ι` itself admits a positive equilibrium root and every other node `k ≠ ι` does as
well, then `ι` is an admissible reference index. -/
theorem isAdmissibleRefIndex_of_ne (tl : TubeLaw) {r : ℕ}
    {Q E K A₀ pExt : Fin (r + 1) → ℝ} {ι : Fin (r + 1)}
    (hself : HasEquilibriumRoot tl (Q ι) (E ι) (K ι) (A₀ ι) (pExt ι))
    (hne : ∀ k : Fin (r + 1), k ≠ ι → HasEquilibriumRoot tl (Q ι) (E ι) (K k) (A₀ k) (pExt k)) :
    IsAdmissibleRefIndex tl Q E K A₀ pExt ι := fun k ↦ by
  by_cases hk : k = ι
  · exact hk ▸ hself
  · exact hne k hk

/-- Greedy search across the `r + 1` nodes `0, ..., r`, returning the first admissible reference
index `ι` or `none` if no node satisfies the solvability condition at all nodes. -/
def findRefIndex (tl : TubeLaw) {r : ℕ}
    (Q E K A₀ pExt : Fin (r + 1) → ℝ) : Option (Fin (r + 1)) :=
  (List.finRange (r + 1)).find?
    (fun ι ↦ @decide (IsAdmissibleRefIndex tl Q E K A₀ pExt ι) (Classical.propDecidable _))

/-- Definitional expansion of `findRefIndex`. -/
theorem findRefIndex_def (tl : TubeLaw) {r : ℕ}
    (Q E K A₀ pExt : Fin (r + 1) → ℝ) :
    findRefIndex tl Q E K A₀ pExt =
      (List.finRange (r + 1)).find?
        (fun ι ↦ @decide (IsAdmissibleRefIndex tl Q E K A₀ pExt ι)
          (Classical.propDecidable _)) := by
  rfl

/-- Any index returned by `findRefIndex` is admissible. -/
theorem findRefIndex_eq_some_spec (tl : TubeLaw) {r : ℕ}
    {Q E K A₀ pExt : Fin (r + 1) → ℝ} {ι : Fin (r + 1)}
    (h : findRefIndex tl Q E K A₀ pExt = some ι) :
    IsAdmissibleRefIndex tl Q E K A₀ pExt ι := by
  classical
  rw [findRefIndex_def] at h
  have hdec := List.find?_some h
  exact of_decide_eq_true hdec

/-- Any index returned by `findRefIndex` is minimal: no strictly smaller index is admissible. -/
theorem findRefIndex_eq_some_minimal (tl : TubeLaw) {r : ℕ}
    {Q E K A₀ pExt : Fin (r + 1) → ℝ} {ι : Fin (r + 1)}
    (h : findRefIndex tl Q E K A₀ pExt = some ι) {j : Fin (r + 1)} (hj : j < ι) :
    ¬ IsAdmissibleRefIndex tl Q E K A₀ pExt j := by
  classical
  rw [findRefIndex_def] at h
  obtain ⟨_, k, hk_lt, hk_eq, hk_prev⟩ := List.find?_eq_some_iff_getElem.mp h
  intro hadm
  have hlen : (List.finRange (r + 1)).length = r + 1 := List.length_finRange
  have hj_lt : (j : ℕ) < (List.finRange (r + 1)).length := by rw [hlen]; exact j.isLt
  have hk_val : k = (ι : ℕ) := by
    have hget : (List.finRange (r + 1))[k]'hk_lt = ⟨k, hlen ▸ hk_lt⟩ :=
      List.getElem_finRange hk_lt
    rw [hget] at hk_eq
    exact congrArg Fin.val hk_eq
  have hfalse := hk_prev (j : ℕ) (hk_val ▸ hj)
  have hgetj : (List.finRange (r + 1))[j.val]'hj_lt = j := List.getElem_finRange hj_lt
  rw [hgetj, decide_eq_true hadm] at hfalse
  exact Bool.noConfusion hfalse

/-- `findRefIndex` returns `none` iff no node is an admissible reference index. -/
theorem findRefIndex_eq_none_iff (tl : TubeLaw) {r : ℕ}
    (Q E K A₀ pExt : Fin (r + 1) → ℝ) :
    findRefIndex tl Q E K A₀ pExt = none ↔
      ∀ ι : Fin (r + 1), ¬ IsAdmissibleRefIndex tl Q E K A₀ pExt ι := by
  classical
  rw [findRefIndex_def, List.find?_eq_none]
  exact ⟨fun h ι hadm ↦ h ι (List.mem_finRange ι) (decide_eq_true hadm),
    fun h ι _ hdec ↦ h ι (of_decide_eq_true hdec)⟩

/-- If node `0` is admissible, `findRefIndex` returns `some 0`. -/
theorem findRefIndex_eq_some_zero_of_admissible (tl : TubeLaw) {r : ℕ}
    {Q E K A₀ pExt : Fin (r + 1) → ℝ}
    (h0 : IsAdmissibleRefIndex tl Q E K A₀ pExt 0) :
    findRefIndex tl Q E K A₀ pExt = some 0 := by
  classical
  rw [findRefIndex_def, List.finRange_succ]
  simp only [List.find?_cons, decide_eq_true h0]

/-- On any discrete steady state with positive areas and constant equilibrium variables
`(Q_s, E_s)`, `findRefIndex` immediately succeeds and returns `some 0`. -/
theorem findRefIndex_eq_some_of_steadyState (tl : TubeLaw) {r : ℕ}
    {A Q E K A₀ pExt : Fin (r + 1) → ℝ} {Q_s E_s : ℝ}
    (hA : ∀ k, 0 < A k) (hQ : ∀ k, Q k = Q_s) (hE : ∀ k, E k = E_s)
    (hdig : ∀ k, digamma tl (Q k) (E k) (K k) (A₀ k) (pExt k) (A k) = 0) :
    findRefIndex tl Q E K A₀ pExt = some 0 := by
  refine findRefIndex_eq_some_zero_of_admissible tl fun k ↦ ?_
  rw [hasEquilibriumRoot_def, hQ 0, hE 0]
  exact ⟨A k, hA k, by rw [← hQ k, ← hE k]; exact hdig k⟩

/-- Selection of the physical solution branch of the equilibrium equation `digamma(A) = 0`. -/
inductive FlowBranch : Type
  /-- Subcritical / sonic branch `A ≥ A*` (Shapiro number `S_h ≤ 1`). -/
  | subcritical
  /-- Supercritical / sonic branch `0 < A ≤ A*` (Shapiro number `S_h ≥ 1`). -/
  | supercritical
  deriving DecidableEq, Repr

/-- Canonical branch-resolved equilibrium area solver: returns the unique positive root of
`digamma(A) = 0` on the selected branch whenever `K > 0`, `A₀ > 0`, and a positive root exists
(and `0` otherwise). -/
def solveEquilibriumArea (tl : TubeLaw) (branch : FlowBranch) (Q E K A₀ pExt : ℝ) : ℝ :=
  @dite _ (0 < K ∧ 0 < A₀ ∧ HasEquilibriumRoot tl Q E K A₀ pExt) (Classical.propDecidable _)
    (fun h ↦
      if hQ : Q = 0 then
        h.2.2.choose
      else
        match branch with
        | .subcritical =>
            (existsUnique_subcritical_root tl h.1 h.2.1 hQ
              ((exists_root_iff_digamma_criticalArea_le_zero tl h.1 h.2.1 hQ).mp
                h.2.2)).exists.choose
        | .supercritical =>
            (existsUnique_supercritical_root tl h.1 h.2.1 hQ
              ((exists_root_iff_digamma_criticalArea_le_zero tl h.1 h.2.1 hQ).mp
                h.2.2)).exists.choose)
    (fun _ ↦ 0)

private theorem solveEquilibriumArea_eq (tl : TubeLaw) (branch : FlowBranch)
    (Q E K A₀ pExt : ℝ) :
    solveEquilibriumArea tl branch Q E K A₀ pExt =
      @dite _ (0 < K ∧ 0 < A₀ ∧ HasEquilibriumRoot tl Q E K A₀ pExt) (Classical.propDecidable _)
        (fun h ↦
          if hQ : Q = 0 then
            h.2.2.choose
          else
            match branch with
            | .subcritical =>
                (existsUnique_subcritical_root tl h.1 h.2.1 hQ
                  ((exists_root_iff_digamma_criticalArea_le_zero tl h.1 h.2.1 hQ).mp
                    h.2.2)).exists.choose
            | .supercritical =>
                (existsUnique_supercritical_root tl h.1 h.2.1 hQ
                  ((exists_root_iff_digamma_criticalArea_le_zero tl h.1 h.2.1 hQ).mp
                    h.2.2)).exists.choose)
        (fun _ ↦ 0) := rfl

private theorem solveEquilibriumArea_spec (tl : TubeLaw) (branch : FlowBranch)
    {Q E K A₀ pExt : ℝ} (hK : 0 < K) (hA₀ : 0 < A₀)
    (hroot : HasEquilibriumRoot tl Q E K A₀ pExt) :
    0 < solveEquilibriumArea tl branch Q E K A₀ pExt ∧
      digamma tl Q E K A₀ pExt (solveEquilibriumArea tl branch Q E K A₀ pExt) = 0 ∧
      (Q ≠ 0 → match branch with
        | .subcritical =>
            criticalArea tl Q K A₀ ≤ solveEquilibriumArea tl branch Q E K A₀ pExt
        | .supercritical =>
            solveEquilibriumArea tl branch Q E K A₀ pExt ≤ criticalArea tl Q K A₀) := by
  classical
  rw [solveEquilibriumArea_eq]
  split_ifs with h hQ
  · exact ⟨h.2.2.choose_spec.1, h.2.2.choose_spec.2, fun hne ↦ absurd hQ hne⟩
  · cases branch with
    | subcritical =>
        have hs := (existsUnique_subcritical_root tl h.1 h.2.1 hQ
          ((exists_root_iff_digamma_criticalArea_le_zero tl h.1 h.2.1 hQ).mp
            h.2.2)).exists.choose_spec
        exact ⟨lt_of_lt_of_le (criticalArea_pos tl hK hA₀ hQ) hs.1, hs.2, fun _ ↦ hs.1⟩
    | supercritical =>
        have hs := (existsUnique_supercritical_root tl h.1 h.2.1 hQ
          ((exists_root_iff_digamma_criticalArea_le_zero tl h.1 h.2.1 hQ).mp
            h.2.2)).exists.choose_spec
        exact ⟨hs.1, hs.2.2, fun _ ↦ hs.2.1⟩
  · exact absurd ⟨hK, hA₀, hroot⟩ h

/-- `solveEquilibriumArea` returns a strictly positive area whenever `K > 0`, `A₀ > 0`, and an
equilibrium root exists. -/
theorem solveEquilibriumArea_pos (tl : TubeLaw) (branch : FlowBranch) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hroot : HasEquilibriumRoot tl Q E K A₀ pExt) :
    0 < solveEquilibriumArea tl branch Q E K A₀ pExt :=
  (solveEquilibriumArea_spec tl branch hK hA₀ hroot).1

/-- `solveEquilibriumArea` satisfies `digamma = 0` whenever `K > 0`, `A₀ > 0`, and an equilibrium
root exists. -/
theorem digamma_solveEquilibriumArea_eq_zero (tl : TubeLaw) (branch : FlowBranch)
    {Q E K A₀ pExt : ℝ} (hK : 0 < K) (hA₀ : 0 < A₀)
    (hroot : HasEquilibriumRoot tl Q E K A₀ pExt) :
    digamma tl Q E K A₀ pExt (solveEquilibriumArea tl branch Q E K A₀ pExt) = 0 :=
  (solveEquilibriumArea_spec tl branch hK hA₀ hroot).2.1

/-- The state `![solveEquilibriumArea ..., Q]` recovers the target equilibrium energy `E`. -/
theorem equilibriumEnergy_solveEquilibriumArea (tl : TubeLaw) (branch : FlowBranch)
    {Q E K A₀ pExt : ℝ} (hK : 0 < K) (hA₀ : 0 < A₀)
    (hroot : HasEquilibriumRoot tl Q E K A₀ pExt) :
    equilibriumVarsOfCons tl K A₀ pExt
      ![solveEquilibriumArea tl branch Q E K A₀ pExt, Q] 1 = E :=
  (digamma_eq_zero_iff_equilibriumEnergy tl Q E K A₀ pExt _).mp
    (digamma_solveEquilibriumArea_eq_zero tl branch hK hA₀ hroot)

/-- For `Q ≠ 0`, the subcritical branch solver lies in `[A*, ∞)`. -/
theorem criticalArea_le_solveEquilibriumArea_subcritical (tl : TubeLaw) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0)
    (hroot : HasEquilibriumRoot tl Q E K A₀ pExt) :
    criticalArea tl Q K A₀ ≤ solveEquilibriumArea tl .subcritical Q E K A₀ pExt :=
  (solveEquilibriumArea_spec tl .subcritical hK hA₀ hroot).2.2 hQ

/-- For `Q ≠ 0`, the supercritical branch solver lies in `(0, A*]`. -/
theorem solveEquilibriumArea_supercritical_le_criticalArea (tl : TubeLaw) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hQ : Q ≠ 0)
    (hroot : HasEquilibriumRoot tl Q E K A₀ pExt) :
    solveEquilibriumArea tl .supercritical Q E K A₀ pExt ≤ criticalArea tl Q K A₀ :=
  (solveEquilibriumArea_spec tl .supercritical hK hA₀ hroot).2.2 hQ

/-- The subcritical branch solver always yields a state with Shapiro number `S_h ≤ 1`. -/
theorem shapiroNumber_solveEquilibriumArea_subcritical_le_one (tl : TubeLaw) {Q E K A₀ pExt : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hroot : HasEquilibriumRoot tl Q E K A₀ pExt) :
    shapiroNumber tl K A₀ (solveEquilibriumArea tl .subcritical Q E K A₀ pExt)
      (Q / solveEquilibriumArea tl .subcritical Q E K A₀ pExt) ≤ 1 := by
  have hA := solveEquilibriumArea_pos tl .subcritical hK hA₀ hroot
  by_cases hQ : Q = 0
  · subst hQ; rw [shapiroNumber_def]; simp
  · rw [shapiro_le_one_iff_criticalArea_le tl hK hA₀ hQ hA]
    exact criticalArea_le_solveEquilibriumArea_subcritical tl hK hA₀ hQ hroot

/-- Exact recovery on the subcritical/sonic branch: if `A > 0` solves `digamma(A) = 0` and either
`Q = 0` or `A* ≤ A`, then `solveEquilibriumArea .subcritical` returns `A`. -/
theorem solveEquilibriumArea_subcritical_eq_of_steady (tl : TubeLaw) {Q E K A₀ pExt A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A)
    (hdig : digamma tl Q E K A₀ pExt A = 0)
    (hbr : Q = 0 ∨ criticalArea tl Q K A₀ ≤ A) :
    solveEquilibriumArea tl .subcritical Q E K A₀ pExt = A := by
  have hroot : HasEquilibriumRoot tl Q E K A₀ pExt := ⟨A, hA, hdig⟩
  have hpos := solveEquilibriumArea_pos tl .subcritical hK hA₀ hroot
  have hzero := digamma_solveEquilibriumArea_eq_zero tl .subcritical hK hA₀ hroot
  by_cases hQ : Q = 0
  · subst hQ
    exact (strictMonoOn_digamma_of_Q_eq_zero tl hK hA₀).injOn hpos hA (hzero.trans hdig.symm)
  · exact (strictMonoOn_digamma_Ici tl hK hA₀ hQ).injOn
      (criticalArea_le_solveEquilibriumArea_subcritical tl hK hA₀ hQ hroot)
      (hbr.resolve_left hQ) (hzero.trans hdig.symm)

/-- Exact recovery on the subcritical/sonic branch stated directly in terms of the Shapiro number
`S_h ≤ 1`. -/
theorem solveEquilibriumArea_subcritical_eq_of_shapiro_le_one (tl : TubeLaw) {Q E K A₀ pExt A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A)
    (hdig : digamma tl Q E K A₀ pExt A = 0)
    (hsh : shapiroNumber tl K A₀ A (Q / A) ≤ 1) :
    solveEquilibriumArea tl .subcritical Q E K A₀ pExt = A := by
  refine solveEquilibriumArea_subcritical_eq_of_steady tl hK hA₀ hA hdig ?_
  by_cases hQ : Q = 0
  · exact Or.inl hQ
  · exact Or.inr ((shapiro_le_one_iff_criticalArea_le tl hK hA₀ hQ hA).mp hsh)

/-- Exact recovery on the supercritical/sonic branch: if `A > 0` solves `digamma(A) = 0` and
either `Q = 0` or `A ≤ A*`, then `solveEquilibriumArea .supercritical` returns `A`. -/
theorem solveEquilibriumArea_supercritical_eq_of_steady (tl : TubeLaw) {Q E K A₀ pExt A : ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A)
    (hdig : digamma tl Q E K A₀ pExt A = 0)
    (hbr : Q = 0 ∨ A ≤ criticalArea tl Q K A₀) :
    solveEquilibriumArea tl .supercritical Q E K A₀ pExt = A := by
  have hroot : HasEquilibriumRoot tl Q E K A₀ pExt := ⟨A, hA, hdig⟩
  have hpos := solveEquilibriumArea_pos tl .supercritical hK hA₀ hroot
  have hzero := digamma_solveEquilibriumArea_eq_zero tl .supercritical hK hA₀ hroot
  by_cases hQ : Q = 0
  · subst hQ
    exact (strictMonoOn_digamma_of_Q_eq_zero tl hK hA₀).injOn hpos hA (hzero.trans hdig.symm)
  · exact (strictAntiOn_digamma_Ioc tl hK hA₀ hQ).injOn
      ⟨hpos, solveEquilibriumArea_supercritical_le_criticalArea tl hK hA₀ hQ hroot⟩
      ⟨hA, hbr.resolve_left hQ⟩ (hzero.trans hdig.symm)

/-- Exact recovery on the supercritical/sonic branch stated directly in terms of the Shapiro
number (`Q = 0` or `1 ≤ S_h`). -/
theorem solveEquilibriumArea_supercritical_eq_of_shapiro_ge_one (tl : TubeLaw)
    {Q E K A₀ pExt A : ℝ} (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < A)
    (hdig : digamma tl Q E K A₀ pExt A = 0)
    (hbr : Q = 0 ∨ 1 ≤ shapiroNumber tl K A₀ A (Q / A)) :
    solveEquilibriumArea tl .supercritical Q E K A₀ pExt = A := by
  refine solveEquilibriumArea_supercritical_eq_of_steady tl hK hA₀ hA hdig ?_
  by_cases hQ : Q = 0
  · exact Or.inl hQ
  · exact Or.inr ((one_le_shapiro_iff_le_criticalArea tl hK hA₀ hQ hA).mp (hbr.resolve_left hQ))

/-- Because `solveEquilibriumArea` depends only on the tube law, branch, target equilibrium pair,
and nodal parameters `(K, A₀, pExt)`, constant nodal parameters produce a constant solved area. -/
theorem solveEquilibriumArea_congr_const (tl : TubeLaw) (branch : FlowBranch) {r : ℕ}
    (Q E Kc A₀c pc : ℝ) {K A₀ pExt : Fin (r + 1) → ℝ}
    (hK : ∀ k, K k = Kc) (hA₀ : ∀ k, A₀ k = A₀c) (hp : ∀ k, pExt k = pc)
    (k : Fin (r + 1)) :
    solveEquilibriumArea tl branch Q E (K k) (A₀ k) (pExt k) =
      solveEquilibriumArea tl branch Q E Kc A₀c pc := by
  rw [hK k, hA₀ k, hp k]

/-- Local reference steady-state vector `Û_k = ![Â_k, Q_ι]` across all `r + 1` nodes, returning
`none` when no admissible reference index exists. -/
def localRefState (tl : TubeLaw) (branch : FlowBranch) {r : ℕ}
    (Q E K A₀ pExt : Fin (r + 1) → ℝ) : Option (Fin (r + 1) → Fin 2 → ℝ) :=
  match findRefIndex tl Q E K A₀ pExt with
  | none => none
  | some ι =>
      some (fun k ↦ ![solveEquilibriumArea tl branch (Q ι) (E ι) (K k) (A₀ k) (pExt k), Q ι])

/-- Definitional expansion of `localRefState`. -/
theorem localRefState_def (tl : TubeLaw) (branch : FlowBranch) {r : ℕ}
    (Q E K A₀ pExt : Fin (r + 1) → ℝ) :
    localRefState tl branch Q E K A₀ pExt =
      match findRefIndex tl Q E K A₀ pExt with
      | none => none
      | some ι =>
          some (fun k ↦
            ![solveEquilibriumArea tl branch (Q ι) (E ι) (K k) (A₀ k) (pExt k), Q ι]) := by
  rfl

/-- `localRefState` returns `none` iff `findRefIndex` returns `none`. -/
theorem localRefState_eq_none_iff (tl : TubeLaw) (branch : FlowBranch) {r : ℕ}
    (Q E K A₀ pExt : Fin (r + 1) → ℝ) :
    localRefState tl branch Q E K A₀ pExt = none ↔
      findRefIndex tl Q E K A₀ pExt = none := by
  rw [localRefState_def]
  cases findRefIndex tl Q E K A₀ pExt <;> simp

/-- Explicit formula for `localRefState` when `findRefIndex` returns `some ι`. -/
theorem localRefState_of_findRefIndex_some (tl : TubeLaw) (branch : FlowBranch) {r : ℕ}
    {Q E K A₀ pExt : Fin (r + 1) → ℝ} {ι : Fin (r + 1)}
    (h : findRefIndex tl Q E K A₀ pExt = some ι) :
    localRefState tl branch Q E K A₀ pExt =
      some (fun k ↦
        ![solveEquilibriumArea tl branch (Q ι) (E ι) (K k) (A₀ k) (pExt k), Q ι]) := by
  rw [localRefState_def, h]

/-- Specification of a successful `localRefState` evaluation: every nodal reference state has
positive area, constant discharge `Q ι`, and constant total energy `E ι`. -/
theorem localRefState_eq_some_spec (tl : TubeLaw) (branch : FlowBranch) {r : ℕ}
    {Q E K A₀ pExt : Fin (r + 1) → ℝ} {Uhat : Fin (r + 1) → Fin 2 → ℝ}
    (hK : ∀ k, 0 < K k) (hA₀ : ∀ k, 0 < A₀ k)
    (h : localRefState tl branch Q E K A₀ pExt = some Uhat) :
    ∃ ι : Fin (r + 1), findRefIndex tl Q E K A₀ pExt = some ι ∧
      ∀ k : Fin (r + 1),
        0 < Uhat k 0 ∧
        Uhat k 1 = Q ι ∧
        equilibriumVarsOfCons tl (K k) (A₀ k) (pExt k) (Uhat k) 1 = E ι := by
  rw [localRefState_def] at h
  cases hfind : findRefIndex tl Q E K A₀ pExt with
  | none => simp [hfind] at h
  | some ι =>
      simp only [hfind, Option.some.injEq] at h
      subst h
      have hadm := findRefIndex_eq_some_spec tl hfind
      exact ⟨ι, rfl, fun k ↦
        ⟨solveEquilibriumArea_pos tl branch (hK k) (hA₀ k) (hadm k), rfl,
          equilibriumEnergy_solveEquilibriumArea tl branch (hK k) (hA₀ k) (hadm k)⟩⟩

/-- Exact recovery of subcritical/sonic steady states: if the nodal state `(A k, Q k)` has
positive areas, constant equilibrium variables `(Q_s, E_s)`, and Shapiro number `S_h ≤ 1` at
every node, then `localRefState .subcritical` recovers `fun k ↦ ![A k, Q k]` identically. -/
theorem localRefState_eq_of_subcritical_steadyState (tl : TubeLaw) {r : ℕ}
    {A Q E K A₀ pExt : Fin (r + 1) → ℝ} {Q_s E_s : ℝ}
    (hK : ∀ k, 0 < K k) (hA₀ : ∀ k, 0 < A₀ k) (hA : ∀ k, 0 < A k)
    (hQ : ∀ k, Q k = Q_s) (hE : ∀ k, E k = E_s)
    (hdig : ∀ k, digamma tl (Q k) (E k) (K k) (A₀ k) (pExt k) (A k) = 0)
    (hsh : ∀ k, shapiroNumber tl (K k) (A₀ k) (A k) (Q k / A k) ≤ 1) :
    localRefState tl .subcritical Q E K A₀ pExt = some (fun k ↦ ![A k, Q k]) := by
  rw [localRefState_of_findRefIndex_some tl .subcritical
    (findRefIndex_eq_some_of_steadyState tl hA hQ hE hdig)]
  congr 1; funext k
  rw [(hQ 0).trans (hQ k).symm, (hE 0).trans (hE k).symm,
    solveEquilibriumArea_subcritical_eq_of_shapiro_le_one tl (hK k) (hA₀ k) (hA k)
      (hdig k) (hsh k)]

/-- Exact recovery of supercritical/sonic steady states: if the nodal state `(A k, Q k)` has
positive areas, constant equilibrium variables `(Q_s, E_s)`, and `Q k = 0 ∨ 1 ≤ S_h` at every
node, then `localRefState .supercritical` recovers `fun k ↦ ![A k, Q k]` identically. -/
theorem localRefState_eq_of_supercritical_steadyState (tl : TubeLaw) {r : ℕ}
    {A Q E K A₀ pExt : Fin (r + 1) → ℝ} {Q_s E_s : ℝ}
    (hK : ∀ k, 0 < K k) (hA₀ : ∀ k, 0 < A₀ k) (hA : ∀ k, 0 < A k)
    (hQ : ∀ k, Q k = Q_s) (hE : ∀ k, E k = E_s)
    (hdig : ∀ k, digamma tl (Q k) (E k) (K k) (A₀ k) (pExt k) (A k) = 0)
    (hsh : ∀ k, Q k = 0 ∨ 1 ≤ shapiroNumber tl (K k) (A₀ k) (A k) (Q k / A k)) :
    localRefState tl .supercritical Q E K A₀ pExt = some (fun k ↦ ![A k, Q k]) := by
  rw [localRefState_of_findRefIndex_some tl .supercritical
    (findRefIndex_eq_some_of_steadyState tl hA hQ hE hdig)]
  congr 1; funext k
  rw [(hQ 0).trans (hQ k).symm, (hE 0).trans (hE k).symm,
    solveEquilibriumArea_supercritical_eq_of_shapiro_ge_one tl (hK k) (hA₀ k) (hA k)
      (hdig k) (hsh k)]

/-- Constant-parameter invariance: when `K`, `A₀`, and `pExt` are constant across all nodes,
`localRefState` either fails (`none`) or returns a spatially constant nodal state. -/
theorem localRefState_const_of_const_params (tl : TubeLaw) (branch : FlowBranch) {r : ℕ}
    {Q E K A₀ pExt : Fin (r + 1) → ℝ} {Kc A₀c pc : ℝ}
    (hK : ∀ k, K k = Kc) (hA₀ : ∀ k, A₀ k = A₀c) (hp : ∀ k, pExt k = pc) :
    localRefState tl branch Q E K A₀ pExt = none ∨
      ∃ Uhat : Fin 2 → ℝ, localRefState tl branch Q E K A₀ pExt = some (fun _ ↦ Uhat) := by
  rw [localRefState_def]
  cases findRefIndex tl Q E K A₀ pExt with
  | none => exact Or.inl rfl
  | some ι =>
      refine Or.inr ⟨![solveEquilibriumArea tl branch (Q ι) (E ι) Kc A₀c pc, Q ι], ?_⟩
      dsimp only; congr 1; funext k
      rw [solveEquilibriumArea_congr_const tl branch (Q ι) (E ι) Kc A₀c pc hK hA₀ hp k]

/-- Constant-parameter invariance in conditional form: if `localRefState = some Uhat` under
constant nodal parameters, then `Uhat k₁ = Uhat k₂` for all nodes `k₁, k₂`. -/
theorem localRefState_eq_const_of_some (tl : TubeLaw) (branch : FlowBranch) {r : ℕ}
    {Q E K A₀ pExt : Fin (r + 1) → ℝ} {Kc A₀c pc : ℝ} {Uhat : Fin (r + 1) → Fin 2 → ℝ}
    (hK : ∀ k, K k = Kc) (hA₀ : ∀ k, A₀ k = A₀c) (hp : ∀ k, pExt k = pc)
    (h : localRefState tl branch Q E K A₀ pExt = some Uhat) (k₁ k₂ : Fin (r + 1)) :
    Uhat k₁ = Uhat k₂ := by
  rcases localRefState_const_of_const_params tl branch hK hA₀ hp with hnone | ⟨U₀, hsome⟩
  · rw [hnone] at h; cases h
  · rw [hsome] at h; injection h with hU; rw [← hU]

end Papers.arxiv_2404_18124

end

end
