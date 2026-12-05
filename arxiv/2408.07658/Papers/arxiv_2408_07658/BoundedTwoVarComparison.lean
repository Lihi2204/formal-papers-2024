module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richárd Grünwald, Zsolt Páles, "Comparison
   of Gini means with fixed number of variables", arXiv:2408.07658,
   https://arxiv.org/abs/2408.07658v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07658.TwoVarDiagonalComparison

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Characterization of Two-Variable Gini Comparison on Bounded Intervals

This module establishes the explicit characterization of $\Gamma_2(I)$ on non-degenerate
bounded positive subintervals $I \subseteq (0, \infty)$ with $0 < \inf I < \sup I < \infty$,
following Section 2 of Richárd Grünwald and Zsolt Páles, *Comparison of Gini means with fixed
number of variables* (`arXiv:2408.07658v1`).

## Main declarations

* `Papers.arxiv_2408_07658.giniCompSet_two_of_bddAbove_sInf_pos`: equivalence between
  $((r, s), (p, q)) \in \Gamma_2(I)$ and the two inequalities $r + s \le p + q$ and
  $G_{r,s}^{[2]}(\inf I, \sup I) \le G_{p,q}^{[2]}(\inf I, \sup I)$.

## Source correspondence

* Section 2, Theorem 2, bounded-interval characterization of $\Gamma_2(I)$:
  `giniCompSet_two_of_bddAbove_sInf_pos`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2408_07658

private theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have heq : Real.tanh = fun u ↦ Real.sinh u / Real.cosh u :=
    funext fun u ↦ Real.tanh_eq_sinh_div_cosh u
  rw [heq]
  have hd := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  convert hd using 1
  have hsq := Real.cosh_sq_sub_sinh_sq x
  have hcne : Real.cosh x ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos x).ne'
  field_simp
  linarith

private theorem differentiable_tanh : Differentiable ℝ Real.tanh :=
  fun x ↦ (hasDerivAt_tanh x).differentiableAt

private theorem continuous_tanh : Continuous Real.tanh :=
  differentiable_tanh.continuous

private theorem strictMono_tanh : StrictMono Real.tanh := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  rw [(hasDerivAt_tanh x).deriv]
  exact div_pos zero_lt_one (pow_pos (Real.cosh_pos x) 2)

private theorem continuous_tanh_convexComb (a b : ℝ) :
    Continuous fun θ : ℝ ↦ Real.tanh ((1 - θ) * a + θ * b) :=
  continuous_tanh.comp
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))

/-- Endpoint-to-interior propagation of $\Phi(r u, s u) \le \Phi(p u, q u)$ on $(0, U]$ when
$0 < r + s \le p + q$ and the inequality holds at $u = U$. -/
theorem giniCompSet_two_Icc_of_pos_sum {r s p q U : ℝ} (hU_pos : 0 < U)
    (hrs_pos : 0 < r + s) (hsum : r + s ≤ p + q)
    (hU : phi (r * U) (s * U) ≤ phi (p * U) (q * U)) :
    ∀ u ∈ Set.Ioc 0 U, phi (r * u) (s * u) ≤ phi (p * u) (q * u) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀_mem, hu₀_gt⟩ := hnot
  have hU_mem : u₀ ≤ U := hu₀_mem.2
  have hu₀_pos : 0 < u₀ := hu₀_mem.1
  rcases eq_or_lt_of_le hsum with hsum_eq | hsum_lt
  · let m : ℝ := (r + s) / 2
    have hm_pos : 0 < m := by dsimp only [m]; linarith
    let d₁ : ℝ := |r - s| / 2
    let d₂ : ℝ := |p - q| / 2
    have hphi_rew : ∀ u > 0,
        phi (r * u) (s * u) = phi (m * u + d₁ * u) (m * u - d₁ * u) ∧
        phi (p * u) (q * u) = phi (m * u + d₂ * u) (m * u - d₂ * u) := by
      intro u _
      have hm2 : (p + q) / 2 = m := by dsimp only [m]; linarith
      constructor
      · rcases le_total s r with hsr | hrs
        · have hd : d₁ = (r - s) / 2 := by
            dsimp only [d₁]; rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
          rw [hd]; congr 1
          · dsimp only [m]; ring
          · dsimp only [m]; ring
        · have hd : d₁ = (s - r) / 2 := by
            dsimp only [d₁]; rw [abs_of_nonpos (sub_nonpos.mpr hrs)]
            ring
          rw [phi_symm, hd]; congr 1
          · dsimp only [m]; ring
          · dsimp only [m]; ring
      · rcases le_total q p with hqp | hpq
        · have hd : d₂ = (p - q) / 2 := by
            dsimp only [d₂]; rw [abs_of_nonneg (sub_nonneg.mpr hqp)]
          rw [hd]; congr 1
          · rw [← hm2]; ring
          · rw [← hm2]; ring
        · have hd : d₂ = (q - p) / 2 := by
            dsimp only [d₂]; rw [abs_of_nonpos (sub_nonpos.mpr hpq)]
            ring
          rw [phi_symm, hd]; congr 1
          · rw [← hm2]; ring
          · rw [← hm2]; ring
    have hd1_nn : 0 ≤ d₁ := div_nonneg (abs_nonneg _) zero_le_two
    have hd2_nn : 0 ≤ d₂ := div_nonneg (abs_nonneg _) zero_le_two
    rcases le_or_gt d₂ d₁ with h12 | h21
    · have hle_u₀ : phi (r * u₀) (s * u₀) ≤ phi (p * u₀) (q * u₀) := by
        rw [(hphi_rew u₀ hu₀_pos).1, (hphi_rew u₀ hu₀_pos).2]
        exact (phi_add_sub_strictAnti (mul_pos hm_pos hu₀_pos)).antitoneOn
          (mul_nonneg hd2_nn hu₀_pos.le) (mul_nonneg hd1_nn hu₀_pos.le)
          (mul_le_mul_of_nonneg_right h12 hu₀_pos.le)
      linarith
    · have hgt_U : phi (p * U) (q * U) < phi (r * U) (s * U) := by
        rw [(hphi_rew U hU_pos).1, (hphi_rew U hU_pos).2]
        exact phi_add_sub_strictAnti (mul_pos hm_pos hU_pos)
          (mul_nonneg hd1_nn hU_pos.le) (mul_nonneg hd2_nn hU_pos.le)
          (mul_lt_mul_of_pos_right h21 hU_pos)
      linarith
  · let F : ℝ → ℝ := fun u ↦ phi (r * u) (s * u) - phi (p * u) (q * u)
    have hF_cont : Continuous F :=
      (phi_continuous.comp ((continuous_const.mul continuous_id).prodMk
        (continuous_const.mul continuous_id))).sub
      (phi_continuous.comp ((continuous_const.mul continuous_id).prodMk
        (continuous_const.mul continuous_id)))
    have hF_deriv : ∀ u > 0, HasDerivAt F
        (((psi (r * u) (s * u) - phi (r * u) (s * u)) -
          (psi (p * u) (q * u) - phi (p * u) (q * u))) / u) u := by
      intro u hu
      exact ((hasDerivAt_phi_scale_only hu).sub (hasDerivAt_phi_scale_only hu)).congr_deriv
        (by ring)
    have hF_lim0 : Filter.Tendsto (fun u : ℝ ↦ F u / u) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((r + s) / 2 - (p + q) / 2)) := by
      have h := (tendsto_phi_scale_div_zero r s).sub (tendsto_phi_scale_div_zero p q)
      refine h.congr fun u ↦ (sub_div _ _ _).symm
    have hneg_lim : (r + s) / 2 - (p + q) / 2 < 0 := by linarith
    have hev_neg : ∀ᶠ u in nhdsWithin 0 (Set.Ioi 0), F u / u < 0 :=
      hF_lim0.eventually (Iio_mem_nhds hneg_lim)
    have hev_small : ∀ᶠ u in nhdsWithin 0 (Set.Ioi 0), u ∈ Set.Ioo 0 u₀ ∧ F u / u < 0 :=
      Filter.Eventually.and (Ioo_mem_nhdsGT hu₀_pos) hev_neg
    obtain ⟨u_s, ⟨hu_s_pos, hu_s_lt⟩, hF_div_neg⟩ := hev_small.exists
    have hF_small_neg : F u_s < 0 :=
      ((div_neg_iff.mp hF_div_neg).resolve_left fun h ↦ absurd h.2 (not_lt.mpr hu_s_pos.le)).1
    have hF_u0_pos : 0 < F u₀ := sub_pos.mpr hu₀_gt
    have hF_U_nonpos : F U ≤ 0 := sub_nonpos.mpr hU
    let S₁ : Set ℝ := { u ∈ Set.Icc u_s u₀ | F u ≤ 0 }
    have hS₁_ne : S₁.Nonempty := ⟨u_s, ⟨le_rfl, hu_s_lt.le⟩, hF_small_neg.le⟩
    have hS₁_bdd : BddAbove S₁ := ⟨u₀, fun _ h ↦ h.1.2⟩
    have hS₁_closed : IsClosed S₁ :=
      (isClosed_Icc.inter (isClosed_le hF_cont continuous_const))
    let u₁ : ℝ := sSup S₁
    have hu₁_mem : u₁ ∈ S₁ := hS₁_closed.csSup_mem hS₁_ne hS₁_bdd
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hu_s_pos hu₁_mem.1.1
    have hu₁_lt_u0 : u₁ < u₀ := by
      rcases eq_or_lt_of_le hu₁_mem.1.2 with heq | hlt
      · exfalso; have hle := hu₁_mem.2; rw [heq] at hle; linarith
      · exact hlt
    have hF_u1_gt : ∀ u ∈ Set.Ioc u₁ u₀, 0 < F u := by
      intro u hu
      by_contra hle
      push Not at hle
      have hu_mem : u ∈ S₁ := ⟨⟨hu₁_mem.1.1.trans hu.1.le, hu.2⟩, hle⟩
      have := le_csSup hS₁_bdd hu_mem
      linarith [hu.1]
    have hF_u1_eq : F u₁ = 0 := by
      rcases eq_or_lt_of_le hu₁_mem.2 with heq | hlt
      · exact heq
      · exfalso
        have hopen : ∀ᶠ u in nhds u₁, F u < 0 := hF_cont.continuousAt.eventually (Iio_mem_nhds hlt)
        have hboth : ∀ᶠ u in nhdsWithin u₁ (Set.Ioi u₁), u ∈ Set.Ioo u₁ u₀ ∧ F u < 0 :=
          Filter.Eventually.and (Ioo_mem_nhdsGT hu₁_lt_u0) (hopen.filter_mono nhdsWithin_le_nhds)
        obtain ⟨u', ⟨hgt1, hu'_lt⟩, hlt0⟩ := hboth.exists
        linarith [hF_u1_gt u' ⟨hgt1, hu'_lt.le⟩]
    have hpsi_u1 : psi (p * u₁) (q * u₁) ≤ psi (r * u₁) (s * u₁) := by
      have hd : HasDerivWithinAt F
          (((psi (r * u₁) (s * u₁) - phi (r * u₁) (s * u₁)) -
            (psi (p * u₁) (q * u₁) - phi (p * u₁) (q * u₁))) / u₁) (Set.Ioi u₁) u₁ :=
        (hF_deriv u₁ hu₁_pos).hasDerivWithinAt
      have hsl := hasDerivWithinAt_iff_tendsto_slope.mp hd
      rw [Set.sdiff_singleton_eq_self (Set.mem_Ioi.not.mpr (lt_irrefl u₁))] at hsl
      have hev_nonneg : ∀ᶠ u in nhdsWithin u₁ (Set.Ioi u₁), 0 ≤ slope F u₁ u := by
        filter_upwards [Ioo_mem_nhdsGT hu₁_lt_u0] with u hu
        rw [slope_def_field, hF_u1_eq, sub_zero]
        exact div_nonneg (hF_u1_gt u ⟨hu.1, hu.2.le⟩).le (sub_pos.mpr hu.1).le
      have hderiv_nonneg := ge_of_tendsto hsl hev_nonneg
      have hphi_u1 : phi (r * u₁) (s * u₁) = phi (p * u₁) (q * u₁) := sub_eq_zero.mp hF_u1_eq
      have hpos_den : 0 ≤ (psi (r * u₁) (s * u₁) - psi (p * u₁) (q * u₁)) / u₁ := by
        convert hderiv_nonneg using 2
        linarith
      have hsub_nn : 0 ≤ psi (r * u₁) (s * u₁) - psi (p * u₁) (q * u₁) :=
        (div_nonneg_iff.mp hpos_den).resolve_right (fun h ↦ by linarith) |>.1
      linarith
    let S₂ : Set ℝ := { u ∈ Set.Icc u₀ U | F u ≤ 0 }
    have hS₂_ne : S₂.Nonempty := ⟨U, ⟨hU_mem, le_rfl⟩, hF_U_nonpos⟩
    have hS₂_bdd : BddBelow S₂ := ⟨u₀, fun _ h ↦ h.1.1⟩
    have hS₂_closed : IsClosed S₂ :=
      (isClosed_Icc.inter (isClosed_le hF_cont continuous_const))
    let u₂ : ℝ := sInf S₂
    have hu₂_mem : u₂ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
    have hu₀_lt_u2 : u₀ < u₂ := by
      rcases eq_or_lt_of_le hu₂_mem.1.1 with heq | hlt
      · exfalso; have hle := hu₂_mem.2; rw [← heq] at hle; linarith
      · exact hlt
    have hu₂_pos : 0 < u₂ := hu₀_pos.trans hu₀_lt_u2
    have hF_u2_gt : ∀ u ∈ Set.Ico u₀ u₂, 0 < F u := by
      intro u hu
      by_contra hle
      push Not at hle
      have hu_mem : u ∈ S₂ := ⟨⟨hu.1, hu.2.le.trans hu₂_mem.1.2⟩, hle⟩
      have := csInf_le hS₂_bdd hu_mem
      linarith [hu.2]
    have hF_u2_eq : F u₂ = 0 := by
      rcases eq_or_lt_of_le hu₂_mem.2 with heq | hlt
      · exact heq
      · exfalso
        have hopen : ∀ᶠ u in nhds u₂, F u < 0 := hF_cont.continuousAt.eventually (Iio_mem_nhds hlt)
        have hboth : ∀ᶠ u in nhdsWithin u₂ (Set.Iio u₂), u ∈ Set.Ioo u₀ u₂ ∧ F u < 0 :=
          Filter.Eventually.and (Ioo_mem_nhdsLT hu₀_lt_u2) (hopen.filter_mono nhdsWithin_le_nhds)
        obtain ⟨u', ⟨hu0_le, hlt2⟩, hlt_F⟩ := hboth.exists
        linarith [hF_u2_gt u' ⟨hu0_le.le, hlt2⟩]
    have hpsi_u2 : psi (r * u₂) (s * u₂) ≤ psi (p * u₂) (q * u₂) := by
      have hd : HasDerivWithinAt F
          (((psi (r * u₂) (s * u₂) - phi (r * u₂) (s * u₂)) -
            (psi (p * u₂) (q * u₂) - phi (p * u₂) (q * u₂))) / u₂) (Set.Iio u₂) u₂ :=
        (hF_deriv u₂ hu₂_pos).hasDerivWithinAt
      have hsl' := hasDerivWithinAt_iff_tendsto_slope.mp hd
      rw [Set.sdiff_singleton_eq_self (Set.mem_Iio.not.mpr (lt_irrefl u₂))] at hsl'
      have hev_nonpos : ∀ᶠ u in nhdsWithin u₂ (Set.Iio u₂), slope F u₂ u ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT hu₀_lt_u2] with u hu
        rw [slope_def_field, hF_u2_eq]
        exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hF_u2_gt u ⟨hu.1.le, hu.2⟩).le)
          (sub_neg.mpr hu.2).le
      have hderiv_nonpos := le_of_tendsto hsl' hev_nonpos
      have hphi_u2 : phi (r * u₂) (s * u₂) = phi (p * u₂) (q * u₂) := sub_eq_zero.mp hF_u2_eq
      have hneg_den : (psi (r * u₂) (s * u₂) - psi (p * u₂) (q * u₂)) / u₂ ≤ 0 := by
        convert hderiv_nonpos using 2
        linarith
      have hsub_np : psi (r * u₂) (s * u₂) - psi (p * u₂) (q * u₂) ≤ 0 :=
        (div_nonpos_iff.mp hneg_den).resolve_left (fun h ↦ by linarith) |>.1
      linarith
    let x₁ : ℝ := max r s
    let y₁ : ℝ := min r s
    let x₂ : ℝ := max p q
    let y₂ : ℝ := min p q
    have hphi_xy_1 : phi (x₁ * u₁) (y₁ * u₁) = phi (x₂ * u₁) (y₂ * u₁) := by
      have hr1 : phi (r * u₁) (s * u₁) = phi (x₁ * u₁) (y₁ * u₁) := by
        rcases le_total r s with hrs | hsr
        · rw [show x₁ = s from max_eq_right hrs, show y₁ = r from min_eq_left hrs, phi_symm]
        · rw [show x₁ = r from max_eq_left hsr, show y₁ = s from min_eq_right hsr]
      have hp1 : phi (p * u₁) (q * u₁) = phi (x₂ * u₁) (y₂ * u₁) := by
        rcases le_total p q with hpq | hqp
        · rw [show x₂ = q from max_eq_right hpq, show y₂ = p from min_eq_left hpq, phi_symm]
        · rw [show x₂ = p from max_eq_left hqp, show y₂ = q from min_eq_right hqp]
      rw [← hr1, ← hp1]
      exact sub_eq_zero.mp hF_u1_eq
    have hphi_xy_2 : phi (x₁ * u₂) (y₁ * u₂) = phi (x₂ * u₂) (y₂ * u₂) := by
      have hr2 : phi (r * u₂) (s * u₂) = phi (x₁ * u₂) (y₁ * u₂) := by
        rcases le_total r s with hrs | hsr
        · rw [show x₁ = s from max_eq_right hrs, show y₁ = r from min_eq_left hrs, phi_symm]
        · rw [show x₁ = r from max_eq_left hsr, show y₁ = s from min_eq_right hsr]
      have hp2 : phi (p * u₂) (q * u₂) = phi (x₂ * u₂) (y₂ * u₂) := by
        rcases le_total p q with hpq | hqp
        · rw [show x₂ = q from max_eq_right hpq, show y₂ = p from min_eq_left hpq, phi_symm]
        · rw [show x₂ = p from max_eq_left hqp, show y₂ = q from min_eq_right hqp]
      rw [← hr2, ← hp2]
      exact sub_eq_zero.mp hF_u2_eq
    have hpsi_xy_1 : psi (x₂ * u₁) (y₂ * u₁) ≤ psi (x₁ * u₁) (y₁ * u₁) := by
      have hr1 : psi (r * u₁) (s * u₁) = psi (x₁ * u₁) (y₁ * u₁) := by
        rcases le_total r s with hrs | hsr
        · rw [show x₁ = s from max_eq_right hrs, show y₁ = r from min_eq_left hrs, psi_symm]
        · rw [show x₁ = r from max_eq_left hsr, show y₁ = s from min_eq_right hsr]
      have hp1 : psi (p * u₁) (q * u₁) = psi (x₂ * u₁) (y₂ * u₁) := by
        rcases le_total p q with hpq | hqp
        · rw [show x₂ = q from max_eq_right hpq, show y₂ = p from min_eq_left hpq, psi_symm]
        · rw [show x₂ = p from max_eq_left hqp, show y₂ = q from min_eq_right hqp]
      rwa [← hr1, ← hp1]
    have hpsi_xy_2 : psi (x₁ * u₂) (y₁ * u₂) ≤ psi (x₂ * u₂) (y₂ * u₂) := by
      have hr2 : psi (r * u₂) (s * u₂) = psi (x₁ * u₂) (y₁ * u₂) := by
        rcases le_total r s with hrs | hsr
        · rw [show x₁ = s from max_eq_right hrs, show y₁ = r from min_eq_left hrs, psi_symm]
        · rw [show x₁ = r from max_eq_left hsr, show y₁ = s from min_eq_right hsr]
      have hp2 : psi (p * u₂) (q * u₂) = psi (x₂ * u₂) (y₂ * u₂) := by
        rcases le_total p q with hpq | hqp
        · rw [show x₂ = q from max_eq_right hpq, show y₂ = p from min_eq_left hpq, psi_symm]
        · rw [show x₂ = p from max_eq_left hqp, show y₂ = q from min_eq_right hqp]
      rwa [← hr2, ← hp2]
    have hsum_1a : 0 < x₁ * u₁ + y₁ * u₁ := by
      have heq : x₁ + y₁ = r + s := max_add_min r s
      nlinarith
    have hsum_2a : 0 < x₂ * u₁ + y₂ * u₁ := by
      have heq : x₂ + y₂ = p + q := max_add_min p q
      nlinarith
    have hsum_1b : 0 < x₁ * u₂ + y₁ * u₂ := by
      have heq : x₁ + y₁ = r + s := max_add_min r s
      nlinarith
    have hsum_2b : 0 < x₂ * u₂ + y₂ * u₂ := by
      have heq : x₂ + y₂ = p + q := max_add_min p q
      nlinarith
    have hlt_x : x₁ < x₂ := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hgt
      · have hphi_eq_x2 : phi (x₂ * u₁) (y₁ * u₁) = phi (x₂ * u₁) (y₂ * u₁) := by
          simpa only [heq] using hphi_xy_1
        have hy_eq : y₁ * u₁ = y₂ * u₁ := by
          have hm : StrictMono (fun z ↦ phi (x₂ * u₁) z) := fun a b hab ↦ by
            dsimp only
            rw [phi_symm (x₂ * u₁) a, phi_symm (x₂ * u₁) b]
            exact phi_strictMono_left (x₂ * u₁) hab
          exact hm.injective hphi_eq_x2
        have hy_eq' : y₁ = y₂ := mul_right_cancel₀ hu₁_pos.ne' hy_eq
        have hs1 : x₁ + y₁ = r + s := max_add_min r s
        have hs2 : x₂ + y₂ = p + q := max_add_min p q
        linarith
      · have hy1 : y₁ < x₁ := by
          rcases lt_trichotomy r s with hrs | rfl | hsr
          · simp [x₁, y₁, max_eq_right hrs.le, min_eq_left hrs.le, hrs]
          · exfalso
            have hx_eq : x₁ = y₁ := by simp [x₁, y₁]
            rw [hx_eq, phi_self] at hphi_xy_1
            have hlt1 : phi (x₂ * u₁) (y₂ * u₁) ≤ Real.tanh (x₂ * u₁) := by
              rcases eq_or_lt_of_le (min_le_max : y₂ ≤ x₂) with hy2 | hy2
              · have h1 : y₂ * u₁ = x₂ * u₁ := by dsimp only [x₂, y₂] at hy2 ⊢; rw [hy2]
                rw [h1, phi_self]
              · exact (phi_lt_tanh_left (mul_lt_mul_of_pos_right hy2 hu₁_pos)).le
            have hlt2 : Real.tanh (x₂ * u₁) < Real.tanh (y₁ * u₁) :=
              strictMono_tanh (mul_lt_mul_of_pos_right (by rw [← hx_eq]; exact hgt) hu₁_pos)
            linarith
          · simp [x₁, y₁, max_eq_left hsr.le, min_eq_right hsr.le, hsr]
        rcases eq_or_lt_of_le (min_le_max : y₂ ≤ x₂) with heq2 | hy2
        · have hx2_eq : y₂ * u₁ = x₂ * u₁ := by dsimp only [x₂, y₂] at heq2 ⊢; rw [heq2]
          have hx2_pos : 0 < x₂ * u₁ := by
            have : x₂ + y₂ = p + q := max_add_min p q
            linarith
          rw [hx2_eq] at hphi_xy_1
          have hcontra := psi_lt_psi_of_phi_eq_left_self hx2_pos
            (mul_lt_mul_of_pos_right hy1 hu₁_pos) hphi_xy_1.symm
          have hpsi_xy_1' : psi (x₂ * u₁) (x₂ * u₁) ≤ psi (x₁ * u₁) (y₁ * u₁) := by
            rwa [hx2_eq] at hpsi_xy_1
          linarith only [hcontra, hpsi_xy_1']
        · have hcontra := psi_lt_psi_of_phi_eq (mul_lt_mul_of_pos_right hy2 hu₁_pos)
            hsum_2a hphi_xy_1.symm (mul_lt_mul_of_pos_right hgt hu₁_pos)
          linarith only [hcontra, hpsi_xy_1]
    have hy2 : y₂ < x₂ := by
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · simp [x₂, y₂, max_eq_right hpq.le, min_eq_left hpq.le, hpq]
      · exfalso
        have hx2_eq : x₂ = y₂ := by simp [x₂, y₂]
        rw [hx2_eq, phi_self] at hphi_xy_2
        have hlt1 : phi (x₁ * u₂) (y₁ * u₂) ≤ Real.tanh (x₁ * u₂) := by
          rcases eq_or_lt_of_le (min_le_max : y₁ ≤ x₁) with hy1 | hy1
          · have h1 : y₁ * u₂ = x₁ * u₂ := by dsimp only [x₁, y₁] at hy1 ⊢; rw [hy1]
            rw [h1, phi_self]
          · exact (phi_lt_tanh_left (mul_lt_mul_of_pos_right hy1 hu₂_pos)).le
        have hlt2 : Real.tanh (x₁ * u₂) < Real.tanh (y₂ * u₂) :=
          strictMono_tanh (mul_lt_mul_of_pos_right (by rw [← hx2_eq]; exact hlt_x) hu₂_pos)
        linarith
      · simp [x₂, y₂, max_eq_left hqp.le, min_eq_right hqp.le, hqp]
    rcases eq_or_lt_of_le (min_le_max : y₁ ≤ x₁) with heq1 | hy1
    · have hx1_eq : y₁ * u₂ = x₁ * u₂ := by dsimp only [x₁, y₁] at heq1 ⊢; rw [heq1]
      have hx1_pos : 0 < x₁ * u₂ := by
        have : x₁ + y₁ = r + s := max_add_min r s
        linarith
      rw [hx1_eq] at hphi_xy_2
      have hcontra := psi_lt_psi_of_phi_eq_left_self hx1_pos
        (mul_lt_mul_of_pos_right hy2 hu₂_pos) hphi_xy_2
      have hpsi_xy_2' : psi (x₁ * u₂) (x₁ * u₂) ≤ psi (x₂ * u₂) (y₂ * u₂) := by
        rwa [hx1_eq] at hpsi_xy_2
      linarith only [hcontra, hpsi_xy_2']
    · have hcontra := psi_lt_psi_of_phi_eq (mul_lt_mul_of_pos_right hy1 hu₂_pos)
        hsum_1b hphi_xy_2 (mul_lt_mul_of_pos_right hlt_x hu₂_pos)
      linarith only [hcontra, hpsi_xy_2]

/-- Explicit characterization of $\Gamma_2(I)$ on a bounded-above positive interval $I$ with
$0 < \inf I < \sup I$: a parameter pair $((r, s), (p, q))$ belongs to $\Gamma_2(I)$ if and only if
$r + s \le p + q$ and $G_{r,s}^{[2]}(\inf I, \sup I) \le G_{p,q}^{[2]}(\inf I, \sup I)$. -/
theorem giniCompSet_two_of_bddAbove_sInf_pos {I : Set ℝ}
    (hIpos : I ⊆ Set.Ioi 0) (hIint : I.OrdConnected) (hbdd : BddAbove I)
    (ha : 0 < sInf I) (hab : sInf I < sSup I) :
    giniCompSet 2 I =
      { param | param.1.1 + param.1.2 ≤ param.2.1 + param.2.2 ∧
          giniMean 2 param.1.1 param.1.2 ![sInf I, sSup I] ≤
            giniMean 2 param.2.1 param.2.2 ![sInf I, sSup I] } := by
  let a : ℝ := sInf I
  let b : ℝ := sSup I
  let U : ℝ := (1 / 2) * Real.log (b / a)
  have hb : 0 < b := lt_trans ha hab
  have hU_pos : 0 < U := mul_pos (by norm_num) (Real.log_pos ((one_lt_div ha).mpr hab))
  have hIcc_eq : giniCompSet 2 I = giniCompSet 2 (Set.Icc a b) :=
    giniCompSet_eq_Icc_of_bddAbove_sInf_pos hIpos hIint hbdd ha hab.le (by omega)
  have ha_exp : ![a, b] = fun i ↦ (a * Real.exp U) * ![Real.exp (-U), Real.exp U] i := by
    ext i; fin_cases i
    · change a = a * Real.exp U * Real.exp (-U)
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    · change b = a * Real.exp U * Real.exp U
      rw [mul_assoc, ← Real.exp_add]
      have h2U : U + U = Real.log (b / a) := by dsimp only [U]; ring
      rw [h2U, Real.exp_log (div_pos hb ha), mul_div_cancel₀ _ ha.ne']
  have hab_gini_iff : ∀ r s p q : ℝ,
      giniMean 2 r s ![a, b] ≤ giniMean 2 p q ![a, b] ↔
        phi (r * U) (s * U) ≤ phi (p * U) (q * U) := by
    intro r s p q
    let t : ℝ := a * Real.exp U
    have ht_pos : 0 < t := mul_pos ha (Real.exp_pos U)
    have hy_pos : ∀ i : Fin 2, 0 < ![Real.exp (-U), Real.exp U] i := by
      intro i; fin_cases i <;> exact Real.exp_pos _
    rw [ha_exp, giniMean_homog (by omega) ht_pos hy_pos, giniMean_homog (by omega) ht_pos hy_pos,
      mul_le_mul_iff_right₀ ht_pos,
      ← Real.log_le_log_iff (giniMean_pos (by omega) hy_pos) (giniMean_pos (by omega) hy_pos),
      giniMean_two_exp_neg_pos, giniMean_two_exp_neg_pos]
    exact mul_le_mul_iff_right₀ hU_pos
  rw [hIcc_eq]
  ext ⟨⟨r, s⟩, ⟨p, q⟩⟩
  change ((r, s), (p, q)) ∈ giniCompSet 2 (Set.Icc a b) ↔
    r + s ≤ p + q ∧ giniMean 2 r s ![a, b] ≤ giniMean 2 p q ![a, b]
  rw [giniCompSet_two_Icc_iff_forall_phi ha hab, hab_gini_iff]
  constructor
  · intro h
    refine ⟨?_, h U ⟨hU_pos, le_rfl⟩⟩
    have hdiv : ∀ u ∈ Set.Ioc 0 U, phi (r * u) (s * u) / u ≤ phi (p * u) (q * u) / u :=
      fun u hu ↦ div_le_div_of_nonneg_right (h u hu) hu.1.le
    have hev : ∀ᶠ u in nhdsWithin 0 (Set.Ioi 0),
        phi (r * u) (s * u) / u ≤ phi (p * u) (q * u) / u := by
      filter_upwards [Ioo_mem_nhdsGT hU_pos] with u hu
      exact hdiv u ⟨hu.1, hu.2.le⟩
    have hlim := le_of_tendsto_of_tendsto (tendsto_phi_scale_div_zero r s)
      (tendsto_phi_scale_div_zero p q) hev
    linarith
  · rintro ⟨hsum, hU⟩ u hu
    rcases lt_or_ge 0 (r + s) with hrs_pos | hrs_nonpos
    · exact giniCompSet_two_Icc_of_pos_sum hU_pos hrs_pos hsum hU u hu
    · rcases le_or_gt 0 (p + q) with hpq_nonneg | hpq_neg
      · have hphi_nonpos : ∀ a b : ℝ, a + b ≤ 0 → phi a b ≤ 0 := by
          intro a b hab_sum
          rcases eq_or_lt_of_le hab_sum with h0 | hlt
          · have hb_eq : b = -a := by linarith
            subst hb_eq
            rw [phi_eq_integral_tanh]
            have hrev : (∫ θ in (0 : ℝ)..1, Real.tanh ((1 - θ) * -a + θ * a)) =
                ∫ θ in (0 : ℝ)..1, Real.tanh ((1 - (1 - θ)) * -a + (1 - θ) * a) := by
              calc (∫ θ in (0 : ℝ)..1, Real.tanh ((1 - θ) * -a + θ * a))
                  = ∫ θ in (1 - 1 : ℝ)..1 - 0, Real.tanh ((1 - θ) * -a + θ * a) := by norm_num
                _ = ∫ θ in (0 : ℝ)..1, Real.tanh ((1 - (1 - θ)) * -a + (1 - θ) * a) :=
                      (intervalIntegral.integral_comp_sub_left
                        (fun θ ↦ Real.tanh ((1 - θ) * -a + θ * a)) 1).symm
            have hzero : ∀ θ : ℝ, Real.tanh ((1 - θ) * -a + θ * a) +
                Real.tanh ((1 - (1 - θ)) * -a + (1 - θ) * a) = 0 := fun θ ↦ by
              have harg : (1 - (1 - θ)) * -a + (1 - θ) * a =
                  -((1 - θ) * -a + θ * a) := by ring
              rw [harg, Real.tanh_neg, add_neg_cancel]
            have hint1 : Continuous fun θ : ℝ ↦ Real.tanh ((1 - θ) * -a + θ * a) :=
              continuous_tanh_convexComb _ _
            have hint2 : Continuous fun θ : ℝ ↦ Real.tanh ((1 - (1 - θ)) * -a + (1 - θ) * a) :=
              continuous_tanh.comp
                (((continuous_const.sub (continuous_const.sub continuous_id)).mul
                  continuous_const).add ((continuous_const.sub continuous_id).mul continuous_const))
            have hadd : (∫ θ in (0 : ℝ)..1, Real.tanh ((1 - θ) * -a + θ * a)) +
                (∫ θ in (0 : ℝ)..1, Real.tanh ((1 - (1 - θ)) * -a + (1 - θ) * a)) =
                ∫ θ in (0 : ℝ)..1,
                  (Real.tanh ((1 - θ) * -a + θ * a) +
                    Real.tanh ((1 - (1 - θ)) * -a + (1 - θ) * a)) :=
              (intervalIntegral.integral_add (hint1.intervalIntegrable 0 1)
                (hint2.intervalIntegrable 0 1)).symm
            simp_rw [hzero, intervalIntegral.integral_zero] at hadd
            linarith
          · have hpos : 0 < phi (-a) (-b) := phi_pos_of_add_pos (-a) (-b) (by linarith)
            rw [phi_neg_neg] at hpos
            linarith
        have h1 : phi (r * u) (s * u) ≤ 0 := hphi_nonpos (r * u) (s * u) (by nlinarith [hu.1])
        have h2 : 0 ≤ phi (p * u) (q * u) := by
          have h := hphi_nonpos (-(p * u)) (-(q * u)) (by nlinarith [hu.1])
          rw [phi_neg_neg] at h
          linarith
        exact h1.trans h2
      · have hneg_sum : 0 < -p + -q := by linarith
        have hsum' : -p + -q ≤ -r + -s := by linarith
        have hU' : phi (-p * U) (-q * U) ≤ phi (-r * U) (-s * U) := by
          have h1 : phi (-p * U) (-q * U) = -phi (p * U) (q * U) := by
            simp_rw [neg_mul, phi_neg_neg]
          have h2 : phi (-r * U) (-s * U) = -phi (r * U) (s * U) := by
            simp_rw [neg_mul, phi_neg_neg]
          rw [h1, h2]
          linarith
        have hres := giniCompSet_two_Icc_of_pos_sum hU_pos hneg_sum hsum' hU' u hu
        have h1 : phi (-p * u) (-q * u) = -phi (p * u) (q * u) := by
          simp_rw [neg_mul, phi_neg_neg]
        have h2 : phi (-r * u) (-s * u) = -phi (r * u) (s * u) := by
          simp_rw [neg_mul, phi_neg_neg]
        rw [h1, h2] at hres
        linarith


end Papers.arxiv_2408_07658
