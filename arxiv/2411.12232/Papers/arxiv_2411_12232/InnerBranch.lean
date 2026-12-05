module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhui Chen, Michael C. Dallaston,
   "Wavespeed selection and interstitial gap formation in an acid-mediated cancer invasion
   model", arXiv:2411.12232 (v1), https://arxiv.org/abs/2411.12232v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12232.InnerProblem

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Physical Fast-Mode Inner Branch: Existence, Global Continuation, and `-∞` Asymptotics

This module establishes the global existence, sign-and-barrier preservation, and `z → -∞`
matching asymptotics for the repaired `-1`-signed fast-mode stable branch of the inner ODE
system `\eqref{eq:innerProblem}` (`article.tex:416--458`):

1. **Local existence at `+∞` (`exists_innerFastBranch_Ici`)**: via Banach contraction
   (`ContractingWith.exists_fixedPoint'`) on `BoundedContinuousFunction (Ici 0) (Fin 3 → ℝ)` for
   the variation-of-constants integral operator `y(s) = e^{-Λ(z₀ + s)} w(z₀ + s)`, proving the
   existence of a solution on `[z₊, ∞)` satisfying
   `![U_hat z, V z, W_hat z] = ![0, V_∞, 0] - e^{Λ z} [Λ, V_∞ / 2, Λ²]^T + o(e^{Λ z})`.
2. **Global backward continuation on `ℝ` (`exists_global_innerFastBranch`)**: combining
   `ODE.exists_maximalSolutionOn_open` on the non-degenerate open domain `{p : Fin 3 → ℝ | p 1 < 1}`
   with the backward Lyapunov/invariant quantity `Q(t) = (1 - v(t)) w(t) + u(t) < 0` and the
   linear bound `(1 - v(t)) w(t) ≥ (1 - v(0)) w(0) exp(2 t / (1 - v(0)))`, we rule out finite-time
   blowup or `V → 1⁻` barrier crossing and glue the backward trajectory with the `+∞` branch to
   obtain a global `IsInnerODESolution` on `ℝ` satisfying `0 < U_hat z`, `0 < V z < V_∞ < 1`, and
   `W_hat z < 0` on `ℝ`, with `(1 - V z) * W_hat z + U_hat z < 0` on `(-∞, z_ref]`.

The `z → -∞` matching asymptotics and prefactor `A_I(V_∞) > 0` are established in
`Papers.arxiv_2411_12232.InnerAsymptotics`.

## Source correspondence

- `article.tex:423--435`: repaired `-1`-signed boundary condition at `+∞` and global backward
  continuation (`exists_innerFastBranch_Ici`, `exists_global_innerFastBranch`).
-/

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2411_12232

public section

/-! ### 1. Improper Exponential Integral & Moving-Endpoint Derivative Helpers -/

section ContractionHelpers

private lemma integral_Ioi_exp_mul_const {lam : ℝ} (hlam : lam < 0) :
    ∫ u in Ioi (0 : ℝ), Real.exp (lam * u) = (-lam)⁻¹ := by
  have hlam_ne : lam ≠ 0 := hlam.ne
  let f : ℝ → ℝ := fun u ↦ lam⁻¹ * Real.exp (lam * u)
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (Real.exp (lam * u)) u := by
    intro u
    refine (((hasDerivAt_id u).const_mul lam).exp.const_mul lam⁻¹).congr_deriv ?_
    simp only [id_eq, mul_one]; field_simp [hlam_ne]
  have hf_lim : Filter.Tendsto f Filter.atTop (𝓝 0) := by
    have hmul : Filter.Tendsto (fun u : ℝ ↦ lam * u) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg hlam Filter.tendsto_id
    simpa [f] using (Real.tendsto_exp_atBot.comp hmul).const_mul lam⁻¹
  have hint : MeasureTheory.IntegrableOn (fun u : ℝ ↦ Real.exp (lam * u)) (Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
      (hf_deriv 0).continuousAt.continuousWithinAt
      (fun u _ ↦ hf_deriv u)
      (fun u _ ↦ (Real.exp_pos _).le)
      hf_lim
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun u _ ↦ hf_deriv u) hint hf_lim]
  simp only [f, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_inv]

private lemma hasDerivAt_exp_clm_integral_Ioi
    (A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) {z₀ z : ℝ} (hz : z₀ < z)
    {h : ℝ → Fin 3 → ℝ} (hh_cont : ContinuousOn h (Ici z₀))
    (hh_int : MeasureTheory.IntegrableOn h (Ioi z₀)) :
    HasDerivAt (fun t ↦ NormedSpace.exp (t • A) (∫ r in Ioi t, h r))
      (A (NormedSpace.exp (z • A) (∫ r in Ioi z, h r)) -
        NormedSpace.exp (z • A) (h z)) z := by
  let I_tot : Fin 3 → ℝ := ∫ r in Ioi z₀, h r
  let J : ℝ → Fin 3 → ℝ := fun t ↦ I_tot - ∫ r in z₀..t, h r
  have hJ_eq : ∀ᶠ t in 𝓝 z, ∫ r in Ioi t, h r = J t := by
    filter_upwards [eventually_gt_nhds hz] with t ht
    have hunion : Ioc z₀ t ∪ Ioi t = Ioi z₀ := Ioc_union_Ioi_eq_Ioi ht.le
    have hdisj : Disjoint (Ioc z₀ t) (Ioi t) := Ioc_disjoint_Ioi le_rfl
    have hint1 : MeasureTheory.IntegrableOn h (Ioc z₀ t) :=
      hh_int.mono_set Ioc_subset_Ioi_self
    have hint2 : MeasureTheory.IntegrableOn h (Ioi t) :=
      hh_int.mono_set (Ioi_subset_Ioi ht.le)
    have hsum : I_tot = (∫ r in Ioc z₀ t, h r) + ∫ r in Ioi t, h r := by
      dsimp only [I_tot]
      rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
    have hinterval : ∫ r in z₀..t, h r = ∫ r in Ioc z₀ t, h r :=
      intervalIntegral.integral_of_le ht.le
    dsimp only [J]; rw [hinterval, hsum]; abel
  have hJ_deriv : HasDerivAt J (-h z) z := by
    have hcont_at : ContinuousAt h z := hh_cont.continuousAt (Ici_mem_nhds hz)
    have hmeas : StronglyMeasurableAtFilter h (𝓝 z) :=
      ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
        (fun r hr ↦ hh_cont.continuousAt (Ici_mem_nhds hr)) z hz
    have hint_ab : IntervalIntegrable h MeasureTheory.volume z₀ z :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mpr
        (hh_int.mono_set Ioc_subset_Ioi_self)
    have hright := intervalIntegral.integral_hasDerivAt_right hint_ab hmeas hcont_at
    simpa [J] using hright.const_sub I_tot
  have hint_deriv : HasDerivAt (fun t ↦ ∫ r in Ioi t, h r) (-h z) z :=
    hJ_deriv.congr_of_eventuallyEq hJ_eq
  have hexp_deriv : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A))
      (NormedSpace.exp (z • A) * A) z :=
    hasDerivAt_exp_smul_const A z
  have hcomm : NormedSpace.exp (z • A) * A = A * NormedSpace.exp (z • A) :=
    ((Commute.refl A).smul_left z).exp_left
  refine (hexp_deriv.clm_apply hint_deriv).congr_deriv ?_
  change (NormedSpace.exp (z • A) * A) (∫ r in Ioi z, h r) + (NormedSpace.exp (z • A)) (-h z) =
    A ((NormedSpace.exp (z • A)) (∫ r in Ioi z, h r)) - (NormedSpace.exp (z • A)) (h z)
  rw [hcomm, mul_apply_eq_comp, map_neg, sub_eq_add_neg]

private lemma exp_smul_add_apply (A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) (a b : ℝ) (x : Fin 3 → ℝ) :
    NormedSpace.exp ((a + b) • A) x = NormedSpace.exp (a • A) (NormedSpace.exp (b • A) x) := by
  have hnonneg : ∀ (u v t : ℝ), 0 ≤ t →
      NormedSpace.exp ((u + t) • A) (NormedSpace.exp ((v - t) • A) x) =
        NormedSpace.exp (u • A) (NormedSpace.exp (v • A) x) := by
    intro u v t ht
    let f : ℝ → Fin 3 → ℝ := fun s ↦
      NormedSpace.exp ((u + s) • A) (NormedSpace.exp ((v - s) • A) x)
    have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := by
      intro s
      have hd1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((u + r) • A))
          (NormedSpace.exp ((u + s) • A) * A) s := by
        have hc := (hasDerivAt_exp_smul_const A (u + s)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id' s).const_add u)
        exact hc.congr_deriv (by simp)
      have hd2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((v - r) • A) x)
          ((-(NormedSpace.exp ((v - s) • A) * A)) x) s := by
        have hc := (hasDerivAt_exp_smul_const A (v - s)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id' s).const_sub v)
        exact (hc.clm_apply (hasDerivAt_const s x)).congr_deriv (by simp)
      have hcomm : NormedSpace.exp ((v - s) • A) * A = A * NormedSpace.exp ((v - s) • A) :=
        ((Commute.refl A).smul_left (v - s)).exp_left
      refine (hd1.clm_apply hd2).congr_deriv ?_
      rw [hcomm, neg_apply, map_neg, mul_apply_eq_comp, mul_apply_eq_comp, add_neg_cancel]
    have h0 : f t = NormedSpace.exp (t • (0 : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)) (f 0) :=
      ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt (A := 0)
        (continuous_iff_continuousAt.mpr fun s ↦ (hf_deriv s).continuousAt).continuousOn
        (fun s _ ↦ by
          have := (hf_deriv s).hasDerivWithinAt (s := Ici s)
          simpa only [zero_apply] using this)
        ht
    simpa [f, smul_zero, NormedSpace.exp_zero, one_apply_eq_self] using h0
  rcases le_total 0 b with hb | hb
  · have h := hnonneg a b b hb
    simpa [sub_self, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] using h
  · have h := hnonneg (a + b) 0 (-b) (neg_nonneg.mpr hb)
    simpa [add_add_sub_cancel, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] using h.symm

end ContractionHelpers

/-! ### 2. Local Existence of the Physical Fast-Mode Stable Branch at `+∞` -/

/-- **Existence of the physical fast-mode stable branch (`-1` sign) on `[z₊, ∞)`
(`article.tex:423`)**:
for any `V_∞ ∈ (0, 1)`, there exist `z₊ : ℝ` and a solution `(U_hat, V, W_hat)` of
`\eqref{eq:innerProblem}` on `Ici z₊` with `V z < 1` on `Ici z₊` and
`![U_hat z, V z, W_hat z] = ![0, V_∞, 0] - e^{Λ z} [Λ, V_∞ / 2, Λ²]^T + o(e^{Λ z})` as `z → +∞`. -/
theorem exists_innerFastBranch_Ici {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    ∃ z_plus : ℝ, ∃ U_hat V W_hat : ℝ → ℝ,
      IsInnerODESolutionOn (Ici z_plus) U_hat V W_hat ∧
        (fun z ↦ ![U_hat z, V z, W_hat z] -
          (residentEquilibrium V_inf -
            Real.exp (innerFastEigenvalue V_inf * z) • innerFastEigenvector V_inf)) =o[atTop]
          fun z ↦ Real.exp (innerFastEigenvalue V_inf * z) := by
  classical
  let A := innerLinearMap V_inf
  let lam := innerFastEigenvalue V_inf
  let E3 := innerFastEigenvector V_inf
  let N := innerNonlin V_inf
  have hlam_lt : lam < -1 := innerFastEigenvalue_lt_neg_one hV0 hV1
  have hlam_neg : lam < 0 := by linarith
  have hmlam_pos : 0 < -lam := neg_pos.mpr hlam_neg
  let δ₀ : ℝ := (1 - V_inf) / 2
  have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr hV1)
  obtain ⟨L, hL_pos, hN_lip⟩ := innerNonlin_lipschitz_const hV0 hV1
  obtain ⟨K, hK_pos, hexp_bound⟩ := norm_exp_innerLinearMap_le hV0 hV1
  let R : ℝ := ‖E3‖ + 1
  have hR_pos : 0 < R := by positivity
  let ε_max : ℝ := min (δ₀ / R) (min ((-lam) / (4 * K * L * R ^ 2)) ((-lam) / (4 * K * L * R)))
  have hε_pos : 0 < ε_max := by
    dsimp only [ε_max]
    refine lt_min (div_pos hδ₀ hR_pos) (lt_min ?_ ?_) <;> positivity
  let z₀ : ℝ := max 0 (Real.log ε_max / lam)
  have hε_le : Real.exp (lam * z₀) ≤ ε_max := by
    have hlog_le : Real.log ε_max / lam ≤ z₀ := le_max_right _ _
    have hmul : lam * z₀ ≤ Real.log ε_max := by
      have := mul_le_mul_of_nonpos_left hlog_le hlam_neg.le
      rwa [mul_div_cancel₀ _ hlam_neg.ne] at this
    calc Real.exp (lam * z₀) ≤ Real.exp (Real.log ε_max) := Real.exp_le_exp.mpr hmul
      _ = ε_max := Real.exp_log hε_pos
  have hRε_le : R * Real.exp (lam * z₀) ≤ δ₀ := by
    calc R * Real.exp (lam * z₀) ≤ R * ε_max := mul_le_mul_of_nonneg_left hε_le hR_pos.le
      _ ≤ R * (δ₀ / R) := mul_le_mul_of_nonneg_left (min_le_left _ _) hR_pos.le
      _ = δ₀ := mul_div_cancel₀ _ hR_pos.ne'
  have hC1_le : K * L * R ^ 2 * Real.exp (lam * z₀) * (-lam)⁻¹ ≤ 1 / 4 := by
    have h1 : Real.exp (lam * z₀) ≤ (-lam) / (4 * K * L * R ^ 2) :=
      hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc K * L * R ^ 2 * Real.exp (lam * z₀) * (-lam)⁻¹
        ≤ K * L * R ^ 2 * ((-lam) / (4 * K * L * R ^ 2)) * (-lam)⁻¹ := by gcongr
      _ = 1 / 4 := by field_simp [hK_pos.ne', hL_pos.ne', hR_pos.ne', hlam_neg.ne]
  have hC2_le : K * L * R * Real.exp (lam * z₀) * (-lam)⁻¹ ≤ 1 / 4 := by
    have h2 : Real.exp (lam * z₀) ≤ (-lam) / (4 * K * L * R) :=
      hε_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc K * L * R * Real.exp (lam * z₀) * (-lam)⁻¹
        ≤ K * L * R * ((-lam) / (4 * K * L * R)) * (-lam)⁻¹ := by gcongr
      _ = 1 / 4 := by field_simp [hK_pos.ne', hL_pos.ne', hR_pos.ne', hlam_neg.ne]
  let X := BoundedContinuousFunction (Ici (0 : ℝ)) (Fin 3 → ℝ)
  let y₀ : X := BoundedContinuousFunction.const (Ici (0 : ℝ)) (-E3)
  let S : Set X := Metric.closedBall y₀ 1
  have hS_ball : ∀ y ∈ S, ∀ s : Ici (0 : ℝ), ‖y s‖ ≤ R := by
    intro y hy s
    have hdist : ‖y - y₀‖ ≤ 1 := by simpa [S, dist_eq_norm] using hy
    calc ‖y s‖ = ‖(y s - y₀ s) + y₀ s‖ := by rw [sub_add_cancel]
      _ ≤ ‖y s - y₀ s‖ + ‖y₀ s‖ := norm_add_le _ _
      _ ≤ ‖y - y₀‖ + ‖-E3‖ :=
          add_le_add (BoundedContinuousFunction.norm_coe_le_norm (y - y₀) s) le_rfl
      _ ≤ 1 + ‖E3‖ := by rw [norm_neg]; linarith
      _ = R := by dsimp [R]; ring
  let yExt : X → ℝ → Fin 3 → ℝ := fun y t ↦ y ⟨max t 0, le_max_right t 0⟩
  have hyExt_cont : ∀ y : X, Continuous (yExt y) := fun y ↦
    y.continuous.comp ((continuous_id.max continuous_const).subtype_mk _)
  have hyExt_of_nonneg : ∀ (y : X) {t : ℝ} (ht : 0 ≤ t), yExt y t = y ⟨t, ht⟩ := by
    intro y t ht; dsimp [yExt]; congr 1; exact Subtype.ext (max_eq_left ht)
  have hyExt_norm : ∀ y ∈ S, ∀ t : ℝ, ‖yExt y t‖ ≤ R := fun y hy t ↦ hS_ball y hy _
  have hw_small : ∀ y ∈ S, ∀ r ≥ z₀, ‖Real.exp (lam * r) • yExt y (r - z₀)‖ ≤ δ₀ := by
    intro y hy r hr_ge
    have hexp_le : Real.exp (lam * r) ≤ Real.exp (lam * z₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr_ge hlam_neg.le)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
    exact (mul_le_mul_of_nonneg_right (hyExt_norm y hy _) (Real.exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_left hexp_le hR_pos.le).trans hRε_le)
  have hN_cont : ContinuousOn N (Metric.closedBall (0 : Fin 3 → ℝ) δ₀) := by
    have hN_eq : N = fun x ↦ innerODEField (residentEquilibrium V_inf + x) - A x :=
      funext fun x ↦ innerNonlin_def V_inf x
    rw [hN_eq]
    intro w hw
    have hw1 : |w 1| ≤ δ₀ := (norm_le_pi_norm w 1).trans (mem_closedBall_zero_iff.mp hw)
    have hne : (residentEquilibrium V_inf + w) 1 ≠ 1 := by
      simp only [Pi.add_apply, residentEquilibrium_one]
      have : V_inf + w 1 ≤ V_inf + δ₀ := by linarith [(abs_le.mp hw1).2]
      dsimp [δ₀] at this; linarith
    have hc := (contDiffAt_innerODEField 1 hne).comp w (contDiffAt_const.add contDiffAt_id)
    exact (hc.sub A.contDiff.contDiffAt).continuousAt.continuousWithinAt
  have hexp_op_cont : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • A)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt
  let G : X → ℝ → ℝ → Fin 3 → ℝ := fun y s u ↦
    Real.exp (-lam * (z₀ + s)) •
      NormedSpace.exp ((-u) • A) (N (Real.exp (lam * (z₀ + s + u)) • yExt y (s + u)))
  have hG_cont_on : ∀ y ∈ S, ContinuousOn (fun p : ℝ × ℝ ↦ G y p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
    intro y hy
    have h1 : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-lam * (z₀ + p.1))) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.add continuous_fst))
    have h2 : Continuous (fun p : ℝ × ℝ ↦ NormedSpace.exp ((-p.2) • A)) :=
      hexp_op_cont.comp continuous_snd.neg
    have h3 : Continuous (fun p : ℝ × ℝ ↦
        Real.exp (lam * (z₀ + p.1 + p.2)) • yExt y (p.1 + p.2)) :=
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_const.add continuous_fst).add continuous_snd))).smul
        ((hyExt_cont y).comp (continuous_fst.add continuous_snd))
    have hN_comp : ContinuousOn
        (fun p : ℝ × ℝ ↦ N (Real.exp (lam * (z₀ + p.1 + p.2)) • yExt y (p.1 + p.2)))
        (Ici 0 ×ˢ Ici 0) := by
      refine hN_cont.comp h3.continuousOn fun p hp ↦ mem_closedBall_zero_iff.mpr ?_
      have hp' := Set.mem_prod.mp hp
      have hr : z₀ ≤ z₀ + p.1 + p.2 := by linarith [hp'.1.out, hp'.2.out]
      have hsub : z₀ + p.1 + p.2 - z₀ = p.1 + p.2 := by ring
      simpa [hsub] using hw_small y hy (z₀ + p.1 + p.2) hr
    exact h1.continuousOn.smul (h2.continuousOn.clm_apply hN_comp)
  have hG_bound : ∀ y ∈ S, ∀ s ≥ 0, ∀ u ≥ 0,
      ‖G y s u‖ ≤ K * L * R ^ 2 * Real.exp (lam * (z₀ + s)) * Real.exp (lam * u) := by
    intro y hy s hs u hu
    dsimp only [G]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    set w := Real.exp (lam * (z₀ + s + u)) • yExt y (s + u)
    have hw_norm : ‖w‖ ≤ R * Real.exp (lam * (z₀ + s + u)) := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hyExt_norm y hy _) (Real.exp_pos _).le
    have hw_δ : ‖w‖ ≤ δ₀ := by
      have hsub : z₀ + s + u - z₀ = s + u := by ring
      simpa [w, hsub] using hw_small y hy (z₀ + s + u) (by linarith)
    have hNw : ‖N w‖ ≤ L * ‖w‖ ^ 2 := by
      have hlip := hN_lip w 0 hw_δ (by simp only [norm_zero]; exact hδ₀.le)
      rw [innerNonlin_zero, sub_zero, sub_zero, norm_zero, max_eq_left (norm_nonneg w)] at hlip
      nlinarith [norm_nonneg w]
    have hNw' : ‖N w‖ ≤ L * (R ^ 2 * Real.exp (2 * lam * (z₀ + s + u))) := by
      refine hNw.trans (mul_le_mul_of_nonneg_left ?_ hL_pos.le)
      calc ‖w‖ ^ 2 ≤ (R * Real.exp (lam * (z₀ + s + u))) ^ 2 := by gcongr
        _ = R ^ 2 * Real.exp (2 * lam * (z₀ + s + u)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    have hexp := hexp_bound (-u) (neg_nonpos.mpr hu) (N w)
    calc Real.exp (-lam * (z₀ + s)) * ‖NormedSpace.exp ((-u) • A) (N w)‖
        ≤ Real.exp (-lam * (z₀ + s)) * (K * Real.exp (lam * (-u)) * ‖N w‖) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ ≤ Real.exp (-lam * (z₀ + s)) *
            (K * Real.exp (lam * (-u)) * (L * (R ^ 2 * Real.exp (2 * lam * (z₀ + s + u))))) := by
          gcongr
      _ = K * L * R ^ 2 *
            (Real.exp (-lam * (z₀ + s)) * Real.exp (lam * (-u)) *
              Real.exp (2 * lam * (z₀ + s + u))) := by ring
      _ = K * L * R ^ 2 * Real.exp (lam * (z₀ + s)) * Real.exp (lam * u) := by
          rw [← Real.exp_add, ← Real.exp_add, mul_assoc (K * L * R ^ 2), ← Real.exp_add]
          congr 2; ring
  have hG_diff_bound : ∀ y₁ ∈ S, ∀ y₂ ∈ S, ∀ s ≥ 0, ∀ u ≥ 0,
      ‖G y₁ s u - G y₂ s u‖ ≤
        K * L * R * Real.exp (lam * z₀) * Real.exp (lam * u) * ‖y₁ - y₂‖ := by
    intro y₁ hy₁ y₂ hy₂ s hs u hu
    dsimp only [G]
    rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    set w₁ := Real.exp (lam * (z₀ + s + u)) • yExt y₁ (s + u)
    set w₂ := Real.exp (lam * (z₀ + s + u)) • yExt y₂ (s + u)
    have hsub : z₀ + s + u - z₀ = s + u := by ring
    have hw₁_δ : ‖w₁‖ ≤ δ₀ := by simpa [w₁, hsub] using hw_small y₁ hy₁ (z₀ + s + u) (by linarith)
    have hw₂_δ : ‖w₂‖ ≤ δ₀ := by simpa [w₂, hsub] using hw_small y₂ hy₂ (z₀ + s + u) (by linarith)
    have hw₁_n : ‖w₁‖ ≤ R * Real.exp (lam * (z₀ + s + u)) := by
      dsimp only [w₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hyExt_norm y₁ hy₁ _) (Real.exp_pos _).le
    have hw₂_n : ‖w₂‖ ≤ R * Real.exp (lam * (z₀ + s + u)) := by
      dsimp only [w₂]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hyExt_norm y₂ hy₂ _) (Real.exp_pos _).le
    have hw_diff : ‖w₁ - w₂‖ ≤ Real.exp (lam * (z₀ + s + u)) * ‖y₁ - y₂‖ := by
      dsimp only [w₁, w₂]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      dsimp only [yExt]; exact BoundedContinuousFunction.norm_coe_le_norm (y₁ - y₂) _
    have hN_diff : ‖N w₁ - N w₂‖ ≤
        L * (R * Real.exp (lam * (z₀ + s + u))) * (Real.exp (lam * (z₀ + s + u)) * ‖y₁ - y₂‖) := by
      refine (hN_lip w₁ w₂ hw₁_δ hw₂_δ).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (max_le hw₁_n hw₂_n) hL_pos.le)
        hw_diff (norm_nonneg _) (by positivity)
    have hexp := hexp_bound (-u) (neg_nonpos.mpr hu) (N w₁ - N w₂)
    have hs_le : Real.exp (lam * (z₀ + s)) ≤ Real.exp (lam * z₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) hlam_neg.le)
    calc Real.exp (-lam * (z₀ + s)) * ‖NormedSpace.exp ((-u) • A) (N w₁ - N w₂)‖
        ≤ Real.exp (-lam * (z₀ + s)) * (K * Real.exp (lam * (-u)) * ‖N w₁ - N w₂‖) :=
          mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ ≤ Real.exp (-lam * (z₀ + s)) *
            (K * Real.exp (lam * (-u)) *
              (L * (R * Real.exp (lam * (z₀ + s + u))) *
                (Real.exp (lam * (z₀ + s + u)) * ‖y₁ - y₂‖))) := by gcongr
      _ = K * L * R *
            (Real.exp (-lam * (z₀ + s)) * Real.exp (lam * (-u)) *
              Real.exp (lam * (z₀ + s + u)) * Real.exp (lam * (z₀ + s + u))) * ‖y₁ - y₂‖ := by ring
      _ = K * L * R * Real.exp (lam * (z₀ + s)) * Real.exp (lam * u) * ‖y₁ - y₂‖ := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
            mul_assoc (K * L * R) (Real.exp (lam * (z₀ + s))) (Real.exp (lam * u)),
            ← Real.exp_add]
          congr 3; ring
      _ ≤ K * L * R * Real.exp (lam * z₀) * Real.exp (lam * u) * ‖y₁ - y₂‖ := by gcongr
  have hint_exp : MeasureTheory.IntegrableOn (fun u : ℝ ↦ Real.exp (lam * u)) (Ioi 0) := by
    have hlam_ne : lam ≠ 0 := hlam_neg.ne
    let f : ℝ → ℝ := fun u ↦ lam⁻¹ * Real.exp (lam * u)
    have hf_deriv : ∀ u : ℝ, HasDerivAt f (Real.exp (lam * u)) u := fun u ↦
      (((hasDerivAt_id u).const_mul lam).exp.const_mul lam⁻¹).congr_deriv
        (by simp only [id_eq, mul_one]; field_simp [hlam_ne])
    have hf_lim : Filter.Tendsto f Filter.atTop (𝓝 0) := by
      have hmul : Filter.Tendsto (fun u : ℝ ↦ lam * u) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg hlam_neg Filter.tendsto_id
      simpa [f] using (Real.tendsto_exp_atBot.comp hmul).const_mul lam⁻¹
    exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
      (hf_deriv 0).continuousAt.continuousWithinAt (fun u _ ↦ hf_deriv u)
      (fun u _ ↦ (Real.exp_pos _).le) hf_lim
  have hG_int : ∀ y ∈ S, ∀ s ≥ 0, MeasureTheory.IntegrableOn (G y s) (Ioi 0) := by
    intro y hy s hs
    have hcont_u : ContinuousOn (G y s) (Ioi 0) :=
      (hG_cont_on y hy).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun u (hu : u ∈ Ioi 0) ↦ ⟨hs, hu.le⟩)
    refine (hint_exp.const_mul (K * L * R ^ 2 * Real.exp (lam * (z₀ + s)))).mono'
      (hcont_u.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    exact hG_bound y hy s hs u hu.le
  have hI_cont : ∀ y ∈ S, ContinuousOn (fun s : ℝ ↦ ∫ u in Ioi 0, G y s u) (Ici 0) := by
    intro y hy
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_seqContinuous.mpr fun sn s_lim hsn ↦ ?_
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ K * L * R ^ 2 * Real.exp (lam * z₀) * Real.exp (lam * u))
      (Filter.Eventually.of_forall fun n ↦
        ((hG_cont_on y hy).comp (continuous_const.prodMk continuous_id).continuousOn
          (fun u (hu : u ∈ Ioi 0) ↦ ⟨(sn n).2, hu.le⟩)).aestronglyMeasurable measurableSet_Ioi)
      (Filter.Eventually.of_forall fun n ↦ ?_)
      (hint_exp.const_mul _)
      (?_)
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hs0 : 0 ≤ (sn n).1 := (sn n).2.out
      have hs_le : Real.exp (lam * (z₀ + (sn n).1)) ≤ Real.exp (lam * z₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) hlam_neg.le)
      exact (hG_bound y hy _ hs0 u hu.le).trans (by gcongr)
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hcont_s : ContinuousOn (fun s : ℝ ↦ G y s u) (Ici 0) :=
        (hG_cont_on y hy).comp (continuous_id.prodMk continuous_const).continuousOn
          (fun s (hs : s ∈ Ici 0) ↦ ⟨hs, hu.le⟩)
      have hsn_within : Filter.Tendsto (fun n ↦ (sn n).1) Filter.atTop (𝓝[Ici 0] s_lim.1) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_subtype_rng.mp hsn, Filter.Eventually.of_forall fun n ↦ (sn n).2⟩
      exact (hcont_s.continuousWithinAt s_lim.2).tendsto.comp hsn_within
  have hI_norm_bound : ∀ y ∈ S, ∀ s ≥ 0,
      ‖∫ u in Ioi 0, G y s u‖ ≤ (1 / 4) * Real.exp (lam * s) := by
    intro y hy s hs
    have hint_le : ∫ u in Ioi 0, ‖G y s u‖ ≤
        ∫ u in Ioi 0, K * L * R ^ 2 * Real.exp (lam * (z₀ + s)) * Real.exp (lam * u) :=
      MeasureTheory.integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hint_exp.const_mul _)
        (by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
          exact hG_bound y hy s hs u hu.le)
    rw [MeasureTheory.integral_const_mul, integral_Ioi_exp_mul_const hlam_neg] at hint_le
    have hsplit : Real.exp (lam * (z₀ + s)) = Real.exp (lam * z₀) * Real.exp (lam * s) := by
      rw [mul_add, Real.exp_add]
    calc ‖∫ u in Ioi 0, G y s u‖
        ≤ ∫ u in Ioi 0, ‖G y s u‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ (K * L * R ^ 2 * Real.exp (lam * z₀) * (-lam)⁻¹) * Real.exp (lam * s) := by
          rw [hsplit] at hint_le; linarith
      _ ≤ (1 / 4) * Real.exp (lam * s) :=
          mul_le_mul_of_nonneg_right hC1_le (Real.exp_pos _).le
  let Φ : X → X := fun y ↦
    if hy : y ∈ S then
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun s : Ici (0 : ℝ) ↦ -E3 - ∫ u in Ioi 0, G y s.1 u)
        (continuous_const.sub (continuousOn_iff_continuous_domRestrict.mp (hI_cont y hy)))
        (‖E3‖ + 1)
        (fun s ↦ by
          calc ‖-E3 - ∫ u in Ioi 0, G y s.1 u‖
              ≤ ‖-E3‖ + ‖∫ u in Ioi 0, G y s.1 u‖ := norm_sub_le _ _
            _ ≤ ‖E3‖ + (1 / 4) * Real.exp (lam * s.1) := by
                rw [norm_neg]; exact add_le_add le_rfl (hI_norm_bound y hy s.1 s.2)
            _ ≤ ‖E3‖ + (1 / 4) * 1 := by
                gcongr
                exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlam_neg.le s.2)
            _ ≤ ‖E3‖ + 1 := by linarith)
    else y₀
  have hΦ_apply : ∀ y ∈ S, ∀ s : Ici (0 : ℝ), Φ y s = -E3 - ∫ u in Ioi 0, G y s.1 u := by
    intro y hy s; simp only [Φ, hy, ↓reduceDIte]; rfl
  have hΦ_maps : Set.MapsTo Φ S S := by
    intro y hy
    change dist (Φ y) y₀ ≤ 1
    rw [dist_eq_norm, BoundedContinuousFunction.norm_le zero_le_one]
    intro s
    change ‖Φ y s - y₀ s‖ ≤ 1
    rw [hΦ_apply y hy s]
    have hy₀ : y₀ s = -E3 := rfl
    rw [hy₀, sub_neg_eq_add, sub_eq_add_neg, neg_add_cancel_comm, norm_neg]
    calc ‖∫ u in Ioi 0, G y s.1 u‖
        ≤ (1 / 4) * Real.exp (lam * s.1) := hI_norm_bound y hy s.1 s.2
      _ ≤ (1 / 4) * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hlam_neg.le s.2)) (by norm_num)
      _ ≤ 1 := by norm_num
  have hΦ_lip : ContractingWith (1 / 4 : ℝ≥0) (hΦ_maps.restrict Φ S S) := by
    refine ⟨by norm_num, fun y₁ y₂ ↦ ?_⟩
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (1 / 4 : ℝ≥0))]
    refine ENNReal.ofReal_le_ofReal ?_
    change dist (Φ y₁.1) (Φ y₂.1) ≤ (1 / 4 : ℝ) * dist y₁.1 y₂.1
    rw [dist_eq_norm, dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
    intro s
    change ‖Φ y₁.1 s - Φ y₂.1 s‖ ≤ (1 / 4 : ℝ) * ‖y₁.1 - y₂.1‖
    rw [hΦ_apply y₁.1 y₁.2 s, hΦ_apply y₂.1 y₂.2 s,
      sub_sub_sub_cancel_left, norm_sub_rev,
      ← MeasureTheory.integral_sub (hG_int y₁.1 y₁.2 s.1 s.2) (hG_int y₂.1 y₂.2 s.1 s.2)]
    have hint_le : ∫ u in Ioi 0, ‖G y₁.1 s.1 u - G y₂.1 s.1 u‖ ≤
        ∫ u in Ioi 0, K * L * R * Real.exp (lam * z₀) * Real.exp (lam * u) * ‖y₁.1 - y₂.1‖ :=
      MeasureTheory.integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hint_exp.const_mul _).mul_const _)
        (by
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
          exact hG_diff_bound y₁.1 y₁.2 y₂.1 y₂.2 s.1 s.2 u hu.le)
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
      integral_Ioi_exp_mul_const hlam_neg] at hint_le
    calc ‖∫ u in Ioi 0, (G y₁.1 s.1 u - G y₂.1 s.1 u)‖
        ≤ ∫ u in Ioi 0, ‖G y₁.1 s.1 u - G y₂.1 s.1 u‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ (K * L * R * Real.exp (lam * z₀) * (-lam)⁻¹) * ‖y₁.1 - y₂.1‖ := hint_le
      _ ≤ (1 / 4) * ‖y₁.1 - y₂.1‖ :=
          mul_le_mul_of_nonneg_right hC2_le (norm_nonneg _)
  have hS_complete : IsComplete S := Metric.isClosed_closedBall.isComplete
  have hy₀_mem : y₀ ∈ S := Metric.mem_closedBall_self zero_le_one
  have hy₀_edist : edist y₀ (Φ y₀) ≠ ⊤ := edist_ne_top _ _
  obtain ⟨y_fix, hy_fix_mem, hy_fix_pt, _, _⟩ :=
    hΦ_lip.exists_fixedPoint' hS_complete hΦ_maps hy₀_mem hy₀_edist
  let w : ℝ → Fin 3 → ℝ := fun z ↦ Real.exp (lam * z) • yExt y_fix (z - z₀)
  let U_hat : ℝ → ℝ := fun z ↦ w z 0
  let V : ℝ → ℝ := fun z ↦ V_inf + w z 1
  let W_hat : ℝ → ℝ := fun z ↦ w z 2
  have hw_vec : ∀ z : ℝ, ![U_hat z, V z, W_hat z] = residentEquilibrium V_inf + w z := by
    intro z; ext i; fin_cases i <;>
      simp [U_hat, V, W_hat, residentEquilibrium_zero, residentEquilibrium_one,
        residentEquilibrium_two]
  have hw_cont : Continuous w :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      ((hyExt_cont y_fix).comp (continuous_id.sub continuous_const))
  have hw_δ₀ : ∀ z ≥ z₀, ‖w z‖ ≤ δ₀ := fun z hz ↦ hw_small y_fix hy_fix_mem z hz
  have hV_lt_one : ∀ z ∈ Ici (z₀ + 1), V z < 1 := by
    intro z hz
    have hw1 : |w z 1| ≤ δ₀ := (norm_le_pi_norm (w z) 1).trans (hw_δ₀ z (by linarith [hz.out]))
    have hle : w z 1 ≤ (1 - V_inf) / 2 := (abs_le.mp hw1).2
    dsimp only [V]; linarith
  let h : ℝ → Fin 3 → ℝ := fun r ↦ NormedSpace.exp ((-r) • A) (N (w r))
  have hh_cont : ContinuousOn h (Ici z₀) := by
    have hexp_c : Continuous (fun r : ℝ ↦ NormedSpace.exp ((-r) • A)) :=
      hexp_op_cont.comp continuous_id.neg
    have hNw_c : ContinuousOn (fun r : ℝ ↦ N (w r)) (Ici z₀) :=
      hN_cont.comp hw_cont.continuousOn fun r hr ↦ mem_closedBall_zero_iff.mpr (hw_δ₀ r hr)
    exact hexp_c.continuousOn.clm_apply hNw_c
  have hh_int : MeasureTheory.IntegrableOn h (Ioi z₀) := by
    have hG_eq_h : Set.EqOn (G y_fix 0)
        (fun u ↦ Real.exp (-lam * z₀) •
          NormedSpace.exp (z₀ • A) (h (z₀ + u))) (Ioi 0) := by
      intro u _
      dsimp only [G, h, w]
      have hadd0 : z₀ + 0 = z₀ := add_zero z₀
      have h0u : 0 + u = u := zero_add u
      have hsub : z₀ + u - z₀ = u := add_sub_cancel_left z₀ u
      rw [hadd0, h0u, hsub, ← exp_smul_add_apply]
      congr 3; ring
    have hint0 : MeasureTheory.IntegrableOn (fun u ↦ h (z₀ + u)) (Ioi 0) := by
      have h1 : MeasureTheory.IntegrableOn
          (fun u ↦ Real.exp (-lam * z₀) • NormedSpace.exp (z₀ • A) (h (z₀ + u))) (Ioi 0) :=
        (hG_int y_fix hy_fix_mem 0 le_rfl).congr_fun hG_eq_h measurableSet_Ioi
      have h2 : MeasureTheory.IntegrableOn
          (fun u ↦ NormedSpace.exp ((-z₀) • A)
            (Real.exp (lam * z₀) • (Real.exp (-lam * z₀) •
              NormedSpace.exp (z₀ • A) (h (z₀ + u))))) (Ioi 0) :=
        (NormedSpace.exp ((-z₀) • A)).integrable_comp (h1.smul (Real.exp (lam * z₀)))
      refine h2.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      dsimp only
      have hexp_id : NormedSpace.exp ((-z₀) • A) (NormedSpace.exp (z₀ • A) (h (z₀ + u))) =
          h (z₀ + u) := by
        rw [← exp_smul_add_apply, neg_add_cancel, zero_smul, NormedSpace.exp_zero,
          one_apply_eq_self]
      rw [map_smul, map_smul, hexp_id, smul_smul, ← Real.exp_add]
      have h0 : lam * z₀ + -lam * z₀ = 0 := by ring
      rw [h0, Real.exp_zero, one_smul]
    rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi] at hint0 ⊢
    have hemp : MeasureTheory.MeasurePreserving (fun u : ℝ ↦ z₀ + u)
        MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.measurePreserving_add_left MeasureTheory.volume z₀
    rw [← hemp.integrable_comp_emb (Homeomorph.addLeft z₀).measurableEmbedding]
    refine hint0.congr (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_def]
    by_cases hu : 0 < u
    · have hzu : z₀ < z₀ + u := by linarith
      simp [Set.indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu),
        Set.indicator_of_mem (show z₀ + u ∈ Ioi z₀ from hzu)]
    · have hzu : ¬ z₀ + u ∈ Ioi z₀ := by simp only [mem_Ioi]; linarith [show u ≤ 0 by linarith]
      simp [Set.indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu),
        Set.indicator_of_notMem hzu]
  have hw_integral_eq : ∀ z ≥ z₀,
      w z = -Real.exp (lam * z) • E3 -
        NormedSpace.exp (z • A) (∫ r in Ioi z, h r) := by
    intro z hz
    have hs : 0 ≤ z - z₀ := sub_nonneg.mpr hz
    have hfix_val : y_fix ⟨z - z₀, hs⟩ = -E3 - ∫ u in Ioi 0, G y_fix (z - z₀) u := by
      have := congrArg (fun f : X ↦ f ⟨z - z₀, hs⟩) hy_fix_pt
      rw [hΦ_apply y_fix hy_fix_mem ⟨z - z₀, hs⟩] at this
      exact this.symm
    have hw_z : w z = Real.exp (lam * z) • (-E3 - ∫ u in Ioi 0, G y_fix (z - z₀) u) := by
      dsimp only [w]; rw [hyExt_of_nonneg y_fix hs, hfix_val]
    have hG_shift : ∀ u : ℝ,
        Real.exp (lam * z) • G y_fix (z - z₀) u =
          NormedSpace.exp (z • A) (h (z + u)) := by
      intro u
      dsimp only [G, h, w]
      have hz0s : z₀ + (z - z₀) = z := add_sub_cancel z₀ z
      have hsub : z + u - z₀ = z - z₀ + u := by ring
      rw [hz0s, hsub, smul_smul, ← Real.exp_add]
      have hexp0 : lam * z + -lam * z = 0 := by ring
      rw [hexp0, Real.exp_zero, one_smul, ← exp_smul_add_apply]
      congr 2; ring
    have hint_shift :
        (∫ u in Ioi 0, NormedSpace.exp (z • A) (h (z + u))) =
          NormedSpace.exp (z • A) (∫ r in Ioi z, h r) := by
      have hint_z : MeasureTheory.IntegrableOn h (Ioi z) :=
        hh_int.mono_set (Ioi_subset_Ioi hz)
      rw [← ContinuousLinearMap.integral_comp_comm (NormedSpace.exp (z • A)) hint_z]
      have hemp : MeasureTheory.MeasurePreserving (fun u : ℝ ↦ z + u)
          MeasureTheory.volume MeasureTheory.volume :=
        MeasureTheory.measurePreserving_add_left MeasureTheory.volume z
      have hpre : (fun u : ℝ ↦ z + u) ⁻¹' Ioi z = Ioi 0 := by
        ext u; simp [mem_Ioi]
      have hchange := hemp.setIntegral_preimage_emb (Homeomorph.addLeft z).measurableEmbedding
        (fun r ↦ NormedSpace.exp (z • A) (h r)) (Ioi z)
      rw [hpre] at hchange
      exact hchange
    have hsmul_int :
        Real.exp (lam * z) • ∫ u in Ioi 0, G y_fix (z - z₀) u =
          ∫ u in Ioi 0, Real.exp (lam * z) • G y_fix (z - z₀) u :=
      (ContinuousLinearMap.integral_comp_comm
        (Real.exp (lam * z) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
        (hG_int y_fix hy_fix_mem (z - z₀) hs)).symm
    rw [hw_z, smul_sub, smul_neg, ← neg_smul, hsmul_int]
    congr 1
    have hcongr : ∫ u in Ioi 0, Real.exp (lam * z) • G y_fix (z - z₀) u =
        ∫ u in Ioi 0, NormedSpace.exp (z • A) (h (z + u)) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hG_shift u
    exact hcongr.trans hint_shift
  have hw_deriv : ∀ z ∈ Ici (z₀ + 1), HasDerivAt w (A (w z) + N (w z)) z := by
    intro z hz
    have hz_gt : z₀ < z := by linarith [hz.out]
    have heq_nhds : w =ᶠ[𝓝 z] fun t ↦
        -Real.exp (lam * t) • E3 - NormedSpace.exp (t • A) (∫ r in Ioi t, h r) := by
      filter_upwards [eventually_gt_nhds hz_gt] with t ht
      exact hw_integral_eq t ht.le
    have hE3_eig : A E3 = lam • E3 := by
      dsimp only [A, E3]; ext i
      rw [innerLinearMap_apply]
      exact congrFun (innerResidentJacobian_mulVec_fast hV0 hV1) i
    have h1 : HasDerivAt (fun t : ℝ ↦ -Real.exp (lam * t) • E3)
        (A (-Real.exp (lam * z) • E3)) z := by
      have hd : HasDerivAt (fun t : ℝ ↦ (-Real.exp (lam * t)) • E3)
          ((-(Real.exp (lam * z) * (1 * lam))) • E3) z :=
        (((hasDerivAt_id z).const_mul lam).exp.neg.smul_const E3).congr_deriv
          (by simp [neg_smul])
      refine hd.congr_deriv ?_
      rw [map_smul, hE3_eig, smul_smul]; congr 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) (∫ r in Ioi t, h r))
        (A (NormedSpace.exp (z • A) (∫ r in Ioi z, h r)) -
          NormedSpace.exp (z • A) (h z)) z :=
      hasDerivAt_exp_clm_integral_Ioi A hz_gt hh_cont hh_int
    have hexp_cancel : NormedSpace.exp (z • A) (h z) = N (w z) := by
      dsimp only [h]
      rw [← exp_smul_add_apply, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
        one_apply_eq_self]
    refine ((h1.sub h2).congr_of_eventuallyEq heq_nhds).congr_deriv ?_
    rw [hexp_cancel, hw_integral_eq z hz_gt.le, map_sub]
    abel
  refine ⟨z₀ + 1, U_hat, V, W_hat, ?_, ?_⟩
  · rw [isInnerODESolutionOn_def]
    refine ⟨hV_lt_one, fun z hz ↦ ?_⟩
    have hd_vec : HasDerivAt (fun s ↦ ![U_hat s, V s, W_hat s]) (A (w z) + N (w z)) z := by
      have heq_f : (fun s ↦ ![U_hat s, V s, W_hat s]) =
          fun s ↦ residentEquilibrium V_inf + w s := funext hw_vec
      rw [heq_f]; exact (hw_deriv z hz).const_add (residentEquilibrium V_inf)
    have hfield : A (w z) + N (w z) = innerODEField ![U_hat z, V z, W_hat z] := by
      rw [hw_vec z]; dsimp only [N]; rw [innerNonlin_def]; abel
    rw [← hfield]; exact hd_vec.hasDerivWithinAt
  · have hasymp_norm : (fun z ↦ ‖![U_hat z, V z, W_hat z] -
        (residentEquilibrium V_inf - Real.exp (lam * z) • E3)‖) =o[atTop]
        fun z ↦ Real.exp (lam * z) := by
      rw [Asymptotics.isLittleO_iff_tendsto'
        (Eventually.of_forall fun z h0 ↦ absurd h0 (Real.exp_ne_zero (lam * z)))]
      have hbound_tail : ∀ᶠ z in atTop,
          ‖![U_hat z, V z, W_hat z] - (residentEquilibrium V_inf - Real.exp (lam * z) • E3)‖ /
            Real.exp (lam * z) ≤ (1 / 4) * Real.exp (-lam * z₀) * Real.exp (lam * z) := by
        filter_upwards [Ici_mem_atTop z₀] with z hz
        have hs : 0 ≤ z - z₀ := sub_nonneg.mpr hz
        have hfix_val : y_fix ⟨z - z₀, hs⟩ + E3 = -∫ u in Ioi 0, G y_fix (z - z₀) u := by
          have := congrArg (fun f : X ↦ f ⟨z - z₀, hs⟩) hy_fix_pt
          rw [hΦ_apply y_fix hy_fix_mem ⟨z - z₀, hs⟩] at this
          rw [← this]; abel
        have hdiff_eq :
            ![U_hat z, V z, W_hat z] - (residentEquilibrium V_inf - Real.exp (lam * z) • E3) =
              Real.exp (lam * z) • (-∫ u in Ioi 0, G y_fix (z - z₀) u) := by
          rw [hw_vec z]; dsimp only [w]; rw [hyExt_of_nonneg y_fix hs, ← hfix_val, smul_add]; abel
        rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          mul_div_cancel_left₀ _ (Real.exp_pos _).ne', norm_neg]
        calc ‖∫ u in Ioi 0, G y_fix (z - z₀) u‖
            ≤ (1 / 4) * Real.exp (lam * (z - z₀)) := hI_norm_bound y_fix hy_fix_mem (z - z₀) hs
          _ = (1 / 4) * Real.exp (-lam * z₀) * Real.exp (lam * z) := by
            have : lam * (z - z₀) = -lam * z₀ + lam * z := by ring
            rw [this, Real.exp_add]; ring
      have hlim_zero : Filter.Tendsto
          (fun z : ℝ ↦ (1 / 4) * Real.exp (-lam * z₀) * Real.exp (lam * z)) Filter.atTop (𝓝 0) := by
        have hmul : Filter.Tendsto (fun z : ℝ ↦ lam * z) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg hlam_neg Filter.tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul ((1 / 4) * Real.exp (-lam * z₀))
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
        div_nonneg (norm_nonneg _) (Real.exp_pos _).le) hbound_tail hlim_zero
    exact hasymp_norm.of_norm_left

/-! ### 3. Global Backward Continuation and Invariant Barrier Preservation on `ℝ` -/

private theorem exists_backward_innerODE_Ici {V_inf u₀ v₀ w₀ : ℝ}
    (hu₀ : 0 < u₀) (hv₀_pos : 0 < v₀) (hv₀_lt : v₀ < V_inf) (hV1 : V_inf < 1)
    (hw₀ : w₀ < 0) (hq₀ : (1 - v₀) * w₀ + u₀ < 0) :
    ∃ γ : ℝ → Fin 3 → ℝ,
      γ 0 = ![u₀, v₀, w₀] ∧
      (∀ t ≥ 0, γ t 1 < 1 ∧ HasDerivAt γ (-innerODEField (γ t)) t) ∧
      (∀ t ≥ 0, 0 < γ t 0 ∧ 0 < γ t 1 ∧ γ t 1 < V_inf ∧ γ t 2 < 0 ∧
        (1 - γ t 1) * γ t 2 + γ t 0 < 0) := by
  let U_open : Set (Fin 3 → ℝ) := {p | p 1 < 1}
  have hU_open : IsOpen U_open := isOpen_lt (continuous_apply 1) continuous_const
  let v_back : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun p ↦ -innerODEField p
  have hv_back_cd : ContDiffOn ℝ 1 v_back U_open := by
    intro p hp
    exact (contDiffAt_innerODEField 1 (ne_of_lt hp)).neg.contDiffWithinAt
  let x₀ : Fin 3 → ℝ := ![u₀, v₀, w₀]
  have hx₀_mem : x₀ ∈ U_open := by
    change v₀ < 1; linarith
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, _, _, hγ_escape⟩ :=
    ODE.exists_maximalSolutionOn_open hU_open hv_back_cd hx₀_mem
  have hγ_comp_deriv : ∀ t ∈ J,
      HasDerivAt (fun s ↦ γ s 0) (-γ t 2) t ∧
      HasDerivAt (fun s ↦ γ s 1) (-(1 / 2) * γ t 0 * γ t 1) t ∧
      HasDerivAt (fun s ↦ γ s 2)
        (-(1 / (1 - γ t 1)) *
          ((1 / 2) * γ t 0 * γ t 1 * γ t 2 - 2 * γ t 2 - γ t 0 * (1 - γ t 1))) t := by
    intro t ht
    have hd := (hγ_sol t ht).2
    refine ⟨?_, ?_, ?_⟩
    · simpa [Function.comp_def, v_back, innerODEField_apply_zero] using
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3)
          (φ := fun _ ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t hd
    · simpa [Function.comp_def, v_back, innerODEField_apply_one] using
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3)
          (φ := fun _ ↦ ℝ) 1).hasFDerivAt.comp_hasDerivAt t hd
    · simpa [Function.comp_def, v_back, innerODEField_apply_two] using
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3)
          (φ := fun _ ↦ ℝ) 2).hasFDerivAt.comp_hasDerivAt t hd
  have hγ_inv : ∀ t ∈ J, 0 ≤ t →
      0 < γ t 0 ∧ 0 < γ t 1 ∧ γ t 1 < V_inf ∧ γ t 2 < 0 ∧
        (1 - γ t 1) * γ t 2 + γ t 0 < 0 := by
    let B : Set ℝ := {t : ℝ | t ∈ J ∧ 0 ≤ t ∧
      ¬(0 < γ t 0 ∧ 0 < γ t 1 ∧ γ t 1 < V_inf ∧ γ t 2 < 0 ∧
        (1 - γ t 1) * γ t 2 + γ t 0 < 0)}
    by_contra hnot
    simp only [not_forall] at hnot
    obtain ⟨t_bad, ht_bad_J, ht_bad_0, ht_bad_prop⟩ := hnot
    have hB_ne : B.Nonempty := ⟨t_bad, ht_bad_J, ht_bad_0, ht_bad_prop⟩
    have hB_bdd : BddBelow B := ⟨0, fun t ht ↦ ht.2.1⟩
    let t_star : ℝ := sInf B
    have ht_star_0 : 0 ≤ t_star := Real.sInf_nonneg fun t ht ↦ ht.2.1
    have ht_star_le_bad : t_star ≤ t_bad := csInf_le hB_bdd ⟨ht_bad_J, ht_bad_0, ht_bad_prop⟩
    have ht_star_J : t_star ∈ J :=
      hJ_ord.out h0J ht_bad_J ⟨ht_star_0, ht_star_le_bad⟩
    have hIcc_J : Icc 0 t_star ⊆ J := hJ_ord.out h0J ht_star_J
    have hγ_cont : ContinuousOn γ (Icc 0 t_star) :=
      fun t ht ↦ (hγ_sol t (hIcc_J ht)).2.continuousAt.continuousWithinAt
    have hIco_good : ∀ t ∈ Ico 0 t_star,
        0 < γ t 0 ∧ 0 < γ t 1 ∧ γ t 1 < V_inf ∧ γ t 2 < 0 ∧
          (1 - γ t 1) * γ t 2 + γ t 0 < 0 := by
      intro t ht
      by_contra hbad
      have hlt : t_star ≤ t := csInf_le hB_bdd ⟨hIcc_J (Ico_subset_Icc_self ht), ht.1, hbad⟩
      linarith [ht.2]
    have hstar_le : 0 ≤ γ t_star 0 ∧ 0 ≤ γ t_star 1 ∧ γ t_star 1 ≤ V_inf ∧
        γ t_star 2 ≤ 0 ∧ (1 - γ t_star 1) * γ t_star 2 + γ t_star 0 ≤ 0 := by
      rcases eq_or_lt_of_le ht_star_0 with h0 | hpos
      · rw [← h0, hγ0]
        simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons]
        exact ⟨hu₀.le, hv₀_pos.le, hv₀_lt.le, hw₀.le, hq₀.le⟩
      · have hne : (𝓝[<] t_star).NeBot := nhdsWithin_Iio_neBot le_rfl
        have hlim_γ : Filter.Tendsto γ (𝓝[<] t_star) (𝓝 (γ t_star)) := by
          rw [← nhdsWithin_Ioo_eq_nhdsLT hpos]
          exact (hγ_cont t_star (right_mem_Icc.mpr hpos.le)).mono_left
            (nhdsWithin_mono t_star Ioo_subset_Icc_self)
        have hev_Ico : ∀ᶠ t in 𝓝[<] t_star, t ∈ Ico 0 t_star := by
          filter_upwards [Ioo_mem_nhdsLT hpos] with t ht; exact ⟨ht.1.le, ht.2⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact ge_of_tendsto ((continuous_apply 0).continuousAt.tendsto.comp hlim_γ)
            (hev_Ico.mono fun t ht ↦ (hIco_good t ht).1.le)
        · exact ge_of_tendsto ((continuous_apply 1).continuousAt.tendsto.comp hlim_γ)
            (hev_Ico.mono fun t ht ↦ (hIco_good t ht).2.1.le)
        · exact le_of_tendsto ((continuous_apply 1).continuousAt.tendsto.comp hlim_γ)
            (hev_Ico.mono fun t ht ↦ (hIco_good t ht).2.2.1.le)
        · exact le_of_tendsto ((continuous_apply 2).continuousAt.tendsto.comp hlim_γ)
            (hev_Ico.mono fun t ht ↦ (hIco_good t ht).2.2.2.1.le)
        · have hq_cont : Continuous (fun p : Fin 3 → ℝ ↦ (1 - p 1) * p 2 + p 0) :=
            ((continuous_const.sub (continuous_apply 1)).mul (continuous_apply 2)).add
              (continuous_apply 0)
          exact le_of_tendsto (hq_cont.continuousAt.tendsto.comp hlim_γ)
            (hev_Ico.mono fun t ht ↦ (hIco_good t ht).2.2.2.2.le)
    have hu_mono : MonotoneOn (fun t ↦ γ t 0) (Icc 0 t_star) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t_star)
        ((continuous_apply 0).comp_continuousOn hγ_cont)
        (fun t ht ↦ ((hγ_comp_deriv t
          (hIcc_J (interior_subset ht))).1).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      rw [interior_Icc] at ht
      rw [((hγ_comp_deriv t (hIcc_J (Ioo_subset_Icc_self ht))).1).deriv]
      linarith [(hIco_good t ⟨ht.1.le, ht.2⟩).2.2.2.1]
    have hv_anti : AntitoneOn (fun t ↦ γ t 1) (Icc 0 t_star) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t_star)
        ((continuous_apply 1).comp_continuousOn hγ_cont)
        (fun t ht ↦ ((hγ_comp_deriv t
          (hIcc_J (interior_subset ht))).2.1).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      rw [interior_Icc] at ht
      rw [((hγ_comp_deriv t (hIcc_J (Ioo_subset_Icc_self ht))).2.1).deriv]
      have hg := hIco_good t ⟨ht.1.le, ht.2⟩
      nlinarith [hg.1, hg.2.1]
    let q_fn : ℝ → ℝ := fun t ↦ (1 - γ t 1) * γ t 2 + γ t 0
    have hq_deriv : ∀ t ∈ Icc 0 t_star, HasDerivAt q_fn (γ t 2 + γ t 0 * (1 - γ t 1)) t := by
      intro t ht
      have h1V : 1 - γ t 1 ≠ 0 := sub_ne_zero.mpr (hγ_sol t (hIcc_J ht)).1.ne'
      obtain ⟨hdu, hdv, hdw⟩ := hγ_comp_deriv t (hIcc_J ht)
      have hd : HasDerivAt q_fn
          ((0 - -(1 / 2) * γ t 0 * γ t 1) * γ t 2 +
            (1 - γ t 1) * (-(1 / (1 - γ t 1)) *
              ((1 / 2) * γ t 0 * γ t 1 * γ t 2 - 2 * γ t 2 - γ t 0 * (1 - γ t 1))) +
            -γ t 2) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub hdv).mul hdw).add hdu
      refine hd.congr_deriv ?_
      field_simp [h1V]
      ring
    let eq_fn : ℝ → ℝ := fun t ↦ Real.exp (-t) * q_fn t
    have heq_anti : AntitoneOn eq_fn (Icc 0 t_star) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t_star)
        ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
          (((continuousOn_const.sub ((continuous_apply 1).comp_continuousOn hγ_cont)).mul
            ((continuous_apply 2).comp_continuousOn hγ_cont)).add
            ((continuous_apply 0).comp_continuousOn hγ_cont)))
        (fun t ht ↦ (((hasDerivAt_id t).neg.exp).mul
          (hq_deriv t (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      rw [interior_Icc] at ht
      have hd := ((hasDerivAt_id t).neg.exp).mul (hq_deriv t (Ioo_subset_Icc_self ht))
      have hfn : eq_fn = (fun x ↦ Real.exp ((-id) x)) * q_fn := by ext x; simp [eq_fn]
      rw [hfn, hd.deriv]
      have hg := hIco_good t ⟨ht.1.le, ht.2⟩
      have hcalc : Real.exp ((-id) t) * (-1) * q_fn t +
          Real.exp ((-id) t) * (γ t 2 + γ t 0 * (1 - γ t 1)) =
          Real.exp (-t) * (γ t 1 * γ t 2 - γ t 0 * γ t 1) := by
        dsimp only [q_fn, Pi.neg_apply, id]; ring
      rw [hcalc]
      have hprod1 : 0 < γ t 1 * (-γ t 2) := mul_pos hg.2.1 (by linarith [hg.2.2.2.1])
      have hprod2 : 0 < γ t 0 * γ t 1 := mul_pos hg.1 hg.2.1
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    have hu_star_pos : 0 < γ t_star 0 := by
      have hle := hu_mono (left_mem_Icc.mpr ht_star_0) (right_mem_Icc.mpr ht_star_0) ht_star_0
      dsimp only at hle; rw [hγ0] at hle
      exact lt_of_lt_of_le hu₀ hle
    have hv_star_lt : γ t_star 1 < V_inf := by
      have hle := hv_anti (left_mem_Icc.mpr ht_star_0) (right_mem_Icc.mpr ht_star_0) ht_star_0
      dsimp only at hle; rw [hγ0] at hle
      exact lt_of_le_of_lt hle hv₀_lt
    have hq_star_neg : q_fn t_star < 0 := by
      have hle := heq_anti (left_mem_Icc.mpr ht_star_0) (right_mem_Icc.mpr ht_star_0) ht_star_0
      dsimp only [eq_fn, q_fn] at hle
      rw [neg_zero, Real.exp_zero, one_mul, hγ0] at hle
      have h0_neg : Real.exp (-t_star) * ((1 - γ t_star 1) * γ t_star 2 + γ t_star 0) < 0 :=
        lt_of_le_of_lt hle hq₀
      nlinarith [Real.exp_pos (-t_star)]
    have hw_star_neg : γ t_star 2 < 0 := by
      have h1V : 0 < 1 - γ t_star 1 := by linarith
      dsimp only [q_fn] at hq_star_neg
      nlinarith
    have hv_star_pos : 0 < γ t_star 1 := by
      obtain ⟨M_u, hM_u⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := t_star)).exists_bound_of_continuousOn
          ((continuous_apply 0).comp_continuousOn hγ_cont)
      let M_pos : ℝ := max M_u 1
      let φ : ℝ → ℝ := fun t ↦ Real.exp ((1 / 2) * M_pos * t) * γ t 1
      have hφ_mono : MonotoneOn φ (Icc 0 t_star) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t_star)
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
            ((continuous_apply 1).comp_continuousOn hγ_cont))
          (fun t ht ↦ ?_)
          (fun t ht ↦ ?_)
        · exact ((((hasDerivAt_id t).const_mul ((1 / 2) * M_pos)).exp).mul
            (hγ_comp_deriv t
              (hIcc_J (interior_subset ht))).2.1).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at ht
          have hd := (((hasDerivAt_id t).const_mul ((1 / 2) * M_pos)).exp).mul
            (hγ_comp_deriv t (hIcc_J (Ioo_subset_Icc_self ht))).2.1
          have hfn : φ = (fun x ↦ Real.exp ((1 / 2) * M_pos * id x)) * fun s ↦ γ s 1 := by
            ext x; simp [φ]
          rw [hfn, hd.deriv]
          have hg := hIco_good t ⟨ht.1.le, ht.2⟩
          have hu_le : γ t 0 ≤ M_pos :=
            (le_abs_self _).trans ((hM_u t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
          have hcalc : Real.exp ((1 / 2) * M_pos * id t) * ((1 / 2) * M_pos * 1) * γ t 1 +
              Real.exp ((1 / 2) * M_pos * id t) * (-(1 / 2) * γ t 0 * γ t 1) =
              Real.exp ((1 / 2) * M_pos * t) * ((1 / 2) * (M_pos - γ t 0) * γ t 1) := by
            dsimp only [id]; ring
          rw [hcalc]
          exact mul_nonneg (Real.exp_pos _).le (by nlinarith [hg.2.1])
      have hφ_ge := hφ_mono (left_mem_Icc.mpr ht_star_0) (right_mem_Icc.mpr ht_star_0) ht_star_0
      dsimp only [φ] at hφ_ge
      rw [mul_zero, Real.exp_zero, one_mul, hγ0] at hφ_ge
      exact pos_of_mul_pos_right (lt_of_lt_of_le hv₀_pos hφ_ge) (Real.exp_pos _).le
    have hev_star : ∀ᶠ t in 𝓝 t_star,
        0 < γ t 0 ∧ 0 < γ t 1 ∧ γ t 1 < V_inf ∧ γ t 2 < 0 ∧
          (1 - γ t 1) * γ t 2 + γ t 0 < 0 := by
      have hcont_at : ContinuousAt γ t_star := (hγ_sol t_star ht_star_J).2.continuousAt
      have h0 := ((continuous_apply 0).continuousAt.comp hcont_at).eventually
        (Ioi_mem_nhds hu_star_pos)
      have h1a := ((continuous_apply 1).continuousAt.comp hcont_at).eventually
        (Ioi_mem_nhds hv_star_pos)
      have h1b := ((continuous_apply 1).continuousAt.comp hcont_at).eventually
        (Iio_mem_nhds hv_star_lt)
      have h2 := ((continuous_apply 2).continuousAt.comp hcont_at).eventually
        (Iio_mem_nhds hw_star_neg)
      have hq_cont : Continuous (fun p : Fin 3 → ℝ ↦ (1 - p 1) * p 2 + p 0) :=
        ((continuous_const.sub (continuous_apply 1)).mul (continuous_apply 2)).add
          (continuous_apply 0)
      have hq := (hq_cont.continuousAt.comp hcont_at).eventually (Iio_mem_nhds hq_star_neg)
      filter_upwards [h0, h1a, h1b, h2, hq] with t ht0 ht1a ht1b ht2 htq
      exact ⟨ht0, ht1a, ht1b, ht2, htq⟩
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev_star
    obtain ⟨b, hb_mem, hb_lt⟩ := exists_lt_of_csInf_lt hB_ne (lt_add_of_pos_right t_star hδ_pos)
    have hb_le : t_star ≤ b := csInf_le hB_bdd hb_mem
    have hb_dist : dist b t_star < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hb_le)]; linarith
    exact hb_mem.2.2 (hδ_ball hb_dist)
  have hIci_sub_J : Ici (0 : ℝ) ⊆ J := by
    by_contra hnot_sub
    have hbdd : BddAbove J := by
      rw [Set.not_subset] at hnot_sub
      obtain ⟨t_out, ht_out_0, ht_out_nJ⟩ := hnot_sub
      refine ⟨t_out, fun t ht ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      exact ht_out_nJ (hJ_ord.out h0J ht ⟨ht_out_0, hgt.le⟩)
    let T : ℝ := sSup J
    obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
    have hδ₀_mem : δ₀ / 2 ∈ J := by
      apply hδ₀_sub
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ₀_pos)]
      linarith
    have hT_pos : 0 < T := lt_of_lt_of_le (half_pos hδ₀_pos) (le_csSup hbdd hδ₀_mem)
    have hIco_J : Ico 0 T ⊆ J := by
      intro t ht
      obtain ⟨s, hsJ, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0J⟩ ht.2
      exact hJ_ord.out h0J hsJ ⟨ht.1, hts.le⟩
    let μ : ℝ := 2 / (1 - v₀)
    have h1v₀_pos : 0 < 1 - v₀ := by linarith
    have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
    have hv_anti_Ico : AntitoneOn (fun s ↦ γ s 1) (Ico 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ico 0 T)
        ((continuous_apply 1).comp_continuousOn
          (fun s hs ↦ (hγ_sol s (hIco_J hs)).2.continuousAt.continuousWithinAt))
        (fun s hs ↦
          have hd1 := (hγ_comp_deriv s (hIco_J (interior_subset hs))).2.1
          hd1.differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      rw [interior_Ico] at hs
      rw [((hγ_comp_deriv s (hIco_J (Ioo_subset_Ico_self hs))).2.1).deriv]
      have hgs := hγ_inv s (hIco_J (Ioo_subset_Ico_self hs)) hs.1.le
      nlinarith [hgs.1, hgs.2.1]
    let S_fn : ℝ → ℝ := fun t ↦ Real.exp (-μ * t) * ((1 - γ t 1) * γ t 2)
    have hS_mono : MonotoneOn S_fn (Ico 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 T) ?_ ?_ ?_
      · intro t ht
        have hc_exp : ContinuousOn (fun s ↦ Real.exp (-μ * s)) (Ico 0 T) :=
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
        have hc_v : ContinuousOn (fun s ↦ 1 - γ s 1) (Ico 0 T) :=
          continuousOn_const.sub ((continuous_apply 1).comp_continuousOn
            (fun s hs ↦ (hγ_sol s (hIco_J hs)).2.continuousAt.continuousWithinAt))
        have hc_w : ContinuousOn (fun s ↦ γ s 2) (Ico 0 T) :=
          (continuous_apply 2).comp_continuousOn
            (fun s hs ↦ (hγ_sol s (hIco_J hs)).2.continuousAt.continuousWithinAt)
        exact (hc_exp.mul (hc_v.mul hc_w)) t ht
      · intro t ht
        rw [interior_Ico] at ht
        obtain ⟨_, hdv, hdw⟩ := hγ_comp_deriv t (hIco_J (Ioo_subset_Ico_self ht))
        exact (((hasDerivAt_id t).const_mul (-μ)).exp.mul
          (((hasDerivAt_const t (1 : ℝ)).sub hdv).mul hdw)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        have ht_ico := Ioo_subset_Ico_self ht
        have h1V : 1 - γ t 1 ≠ 0 := sub_ne_zero.mpr (hγ_sol t (hIco_J ht_ico)).1.ne'
        obtain ⟨_, hdv, hdw⟩ := hγ_comp_deriv t (hIco_J ht_ico)
        have hd := ((hasDerivAt_id t).const_mul (-μ)).exp.mul
          (((hasDerivAt_const t (1 : ℝ)).sub hdv).mul hdw)
        have hfn : S_fn =
            (fun x ↦ Real.exp (-μ * id x)) *
              (((fun _ ↦ (1 : ℝ)) - fun s ↦ γ s 1) * fun s ↦ γ s 2) := by
          ext x; simp [S_fn]
        rw [hfn, hd.deriv]
        have hinv := hγ_inv t (hIco_J ht_ico) ht_ico.1
        have hv_le_v₀ : γ t 1 ≤ v₀ := by
          have := hv_anti_Ico (left_mem_Ico.mpr hT_pos) ht_ico ht_ico.1
          simpa [hγ0, x₀] using this
        have h1V_ge : 1 - v₀ ≤ 1 - γ t 1 := by linarith
        dsimp only [id, Pi.mul_apply, Pi.sub_apply]
        have hderiv_simp :
            Real.exp (-μ * t) * (-μ * 1) * ((1 - γ t 1) * γ t 2) +
              Real.exp (-μ * t) * ((0 - -(1 / 2) * γ t 0 * γ t 1) * γ t 2 +
                (1 - γ t 1) * (-(1 / (1 - γ t 1)) *
                  ((1 / 2) * γ t 0 * γ t 1 * γ t 2 - 2 * γ t 2 - γ t 0 * (1 - γ t 1)))) =
              Real.exp (-μ * t) *
                (2 * γ t 2 - μ * ((1 - γ t 1) * γ t 2) + γ t 0 * (1 - γ t 1)) := by
          field_simp [h1V]
          ring
        rw [hderiv_simp]
        have hμ_eq : μ * (1 - v₀) = 2 := div_mul_cancel₀ 2 h1v₀_pos.ne'
        have hw_ineq : 2 * γ t 2 - μ * ((1 - γ t 1) * γ t 2) ≥ 0 := by
          have h1 : (1 - γ t 1) * γ t 2 ≤ (1 - v₀) * γ t 2 :=
            mul_le_mul_of_nonpos_right h1V_ge hinv.2.2.2.1.le
          have h2 : μ * ((1 - γ t 1) * γ t 2) ≤ μ * ((1 - v₀) * γ t 2) :=
            mul_le_mul_of_nonneg_left h1 hμ_pos.le
          have h3 : μ * ((1 - v₀) * γ t 2) = 2 * γ t 2 := by
            rw [← mul_assoc, hμ_eq]
          linarith
        exact mul_nonneg (Real.exp_pos _).le (by nlinarith [hinv.1, h1v₀_pos])
    obtain ⟨M_w, hM_w_eq⟩ : ∃ M_w : ℝ, M_w = Real.exp (μ * T) * (-w₀) + 1 := ⟨_, rfl⟩
    have hM_w_pos : 0 < M_w := by
      have : 0 < -w₀ := by linarith
      have : 0 < Real.exp (μ * T) * (-w₀) := mul_pos (Real.exp_pos _) this
      linarith
    have hw_lower : ∀ t ∈ Ico 0 T, -M_w ≤ γ t 2 := by
      intro t ht
      have hS_ge := hS_mono (left_mem_Ico.mpr hT_pos) ht ht.1
      dsimp only [S_fn] at hS_ge
      rw [mul_zero, Real.exp_zero, one_mul, hγ0] at hS_ge
      have h0_eq : (1 - (![u₀, v₀, w₀] : Fin 3 → ℝ) 1) *
          (![u₀, v₀, w₀] : Fin 3 → ℝ) 2 = (1 - v₀) * w₀ := rfl
      rw [h0_eq] at hS_ge
      have hinv := hγ_inv t (hIco_J ht) ht.1
      have h1V_pos : 0 < 1 - γ t 1 := by linarith [hinv.2.2.1]
      have hprod_ge : (1 - γ t 1) * γ t 2 ≥ Real.exp (μ * t) * ((1 - v₀) * w₀) := by
        have hm := mul_le_mul_of_nonneg_left hS_ge (Real.exp_pos (μ * t)).le
        rw [← mul_assoc (Real.exp (μ * t)) (Real.exp (-μ * t)), ← Real.exp_add] at hm
        have h0 : μ * t + -μ * t = 0 := by ring
        rwa [h0, Real.exp_zero, one_mul] at hm
      have hexp_le : Real.exp (μ * t) ≤ Real.exp (μ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hμ_pos.le)
      have hprod_ge' : (1 - γ t 1) * γ t 2 ≥ (1 - v₀) * (Real.exp (μ * T) * w₀) := by
        have := mul_le_mul_of_nonpos_right hexp_le
          (mul_nonpos_of_nonneg_of_nonpos h1v₀_pos.le hw₀.le)
        linarith
      have hv_le_v₀ : γ t 1 ≤ v₀ := by
        have := hv_anti_Ico (left_mem_Ico.mpr hT_pos) ht ht.1
        simpa [hγ0, x₀] using this
      have h1V_ge : 1 - v₀ ≤ 1 - γ t 1 := by linarith
      have hw_mul : (1 - γ t 1) * γ t 2 ≤ (1 - v₀) * γ t 2 :=
        mul_le_mul_of_nonpos_right h1V_ge hinv.2.2.2.1.le
      have hw_ge_exp : Real.exp (μ * T) * w₀ ≤ γ t 2 := by
        nlinarith [h1v₀_pos]
      linarith
    obtain ⟨M_u, hM_u_eq⟩ : ∃ M_u : ℝ, M_u = u₀ + M_w * T + 1 := ⟨_, rfl⟩
    have hu_upper : ∀ t ∈ Ico 0 T, γ t 0 ≤ M_u := by
      intro t ht
      have hsub_u : ∀ s ∈ Icc 0 t,
          HasDerivWithinAt (fun r ↦ γ r 0 - M_w * r) (-γ s 2 - M_w) (Icc 0 t) s := by
        intro s hs
        have hs_ico : s ∈ Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
        exact ((hγ_comp_deriv s (hIco_J hs_ico)).1.sub
          ((hasDerivAt_id s).const_mul M_w)).hasDerivWithinAt.congr_deriv (by simp)
      have hanti_u : AntitoneOn (fun r ↦ γ r 0 - M_w * r) (Icc 0 t) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
          (((continuous_apply 0).comp_continuousOn
            (fun (s : ℝ) (hs : s ∈ Icc 0 t) ↦
              let hs' : s ∈ Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
              (hγ_sol s (hIco_J hs')).2.continuousAt.continuousWithinAt)).sub
            (continuous_const.mul continuous_id).continuousOn)
          (fun s hs ↦ (hsub_u s (interior_subset hs)).mono interior_subset)
          (fun s hs ↦ ?_)
        have hs_icc := interior_subset hs
        have hs_ico : s ∈ Ico 0 T := ⟨hs_icc.1, lt_of_le_of_lt hs_icc.2 ht.2⟩
        linarith [hw_lower s hs_ico]
      have hle := hanti_u (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
      dsimp only at hle
      rw [mul_zero, sub_zero, hγ0] at hle
      have hle' : γ t 0 - M_w * t ≤ u₀ := hle
      have hMt : M_w * t ≤ M_w * T := mul_le_mul_of_nonneg_left ht.2.le hM_w_pos.le
      linarith
    let K_box : Set (Fin 3 → ℝ) := Set.pi Set.univ
      (Fin.cases (Icc 0 M_u) (Fin.cases (Icc 0 v₀) (fun _ ↦ Icc (-M_w) 0)))
    have hK_compact : IsCompact K_box := by
      refine isCompact_univ_pi fun i ↦ ?_
      fin_cases i <;> exact isCompact_Icc
    have hK_sub : K_box ⊆ U_open := by
      intro p hp
      have hp1 : p 1 ∈ Icc 0 v₀ := hp 1 (mem_univ 1)
      have h1 : p 1 ≤ v₀ := hp1.2
      have h2 : v₀ < 1 := by linarith [hv₀_lt]
      change p 1 < 1; linarith
    have hev_not_K := hγ_escape hbdd K_box hK_compact hK_sub
    have hev_in_K : ∀ᶠ t in 𝓝[<] T, γ t ∈ K_box := by
      filter_upwards [Ioo_mem_nhdsLT hT_pos] with t ht
      have ht_ico : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
      have hinv := hγ_inv t (hIco_J ht_ico) ht_ico.1
      intro i _
      fin_cases i
      · exact ⟨hinv.1.le, hu_upper t ht_ico⟩
      · have hv_le := hv_anti_Ico (left_mem_Ico.mpr hT_pos) ht_ico ht_ico.1
        dsimp only at hv_le
        rw [hγ0] at hv_le
        exact ⟨hinv.2.1.le, hv_le⟩
      · exact ⟨hw_lower t ht_ico, hinv.2.2.2.1.le⟩
    have hne_lt : (𝓝[<] T).NeBot := nhdsWithin_Iio_neBot le_rfl
    obtain ⟨t_hit, ht_not, ht_in⟩ := (hev_not_K.and hev_in_K).exists
    exact ht_not ht_in
  exact ⟨γ, hγ0, fun t ht ↦ hγ_sol t (hIci_sub_J ht), fun t ht ↦ hγ_inv t (hIci_sub_J ht) ht⟩

/-- **Global existence and sign/barrier invariants of the repaired `-1`-signed inner branch
(`article.tex:423--435`)**:
for any `V_∞ ∈ (0, 1)`, the local fast-mode stable branch of `exists_innerFastBranch_Ici`
extends uniquely to a global `IsInnerODESolution U_hat V W_hat` on all of `ℝ` satisfying
`0 < U_hat z`, `0 < V z < V_∞ < 1`, and `W_hat z < 0` for every `z : ℝ`, together with
`(1 - V z) * W_hat z + U_hat z < 0` for all `z ≤ z_ref`. -/
theorem exists_global_innerFastBranch {V_inf : ℝ} (hV0 : 0 < V_inf) (hV1 : V_inf < 1) :
    ∃ (z_ref : ℝ) (U_hat V W_hat : ℝ → ℝ),
      IsInnerODESolution U_hat V W_hat ∧
        (∀ z : ℝ, 0 < U_hat z ∧ 0 < V z ∧ V z < V_inf ∧ W_hat z < 0) ∧
        (∀ z ≤ z_ref, (1 - V z) * W_hat z + U_hat z < 0) ∧
        (fun z ↦ ![U_hat z, V z, W_hat z] -
          (residentEquilibrium V_inf -
            Real.exp (innerFastEigenvalue V_inf * z) • innerFastEigenvector V_inf)) =o[atTop]
          fun z ↦ Real.exp (innerFastEigenvalue V_inf * z) := by
  classical
  obtain ⟨z_plus, U_plus, V_plus, W_plus, hsol_plus, hasymp_plus⟩ :=
    exists_innerFastBranch_Ici hV0 hV1
  let lam := innerFastEigenvalue V_inf
  let E3 := innerFastEigenvector V_inf
  have hlam_lt : lam < -1 := innerFastEigenvalue_lt_neg_one hV0 hV1
  have hlam_neg : lam < 0 := by linarith
  have hE3_0 : E3 0 = lam := by simp [E3, lam, innerFastEigenvector_def]
  have hE3_1 : E3 1 = V_inf / 2 := by simp [E3, innerFastEigenvector_def]
  have hE3_2 : E3 2 = lam ^ 2 := by simp [E3, lam, innerFastEigenvector_def]
  have hchar_q : (1 - V_inf) * (-lam ^ 2) + (-lam) = lam + 1 - V_inf := by
    have h1V : 1 - V_inf ≠ 0 := sub_ne_zero.mpr hV1.ne'
    have hdisc : 0 ≤ 1 - (1 - V_inf) ^ 2 := by nlinarith
    have hsq : Real.sqrt (1 - (1 - V_inf) ^ 2) ^ 2 = 1 - (1 - V_inf) ^ 2 := Real.sq_sqrt hdisc
    have hlam_def : (1 - V_inf) * lam = -(1 + Real.sqrt (1 - (1 - V_inf) ^ 2)) := by
      rw [show lam = innerFastEigenvalue V_inf from rfl, innerFastEigenvalue_def]; field_simp [h1V]
    have hpoly : (1 - V_inf) * lam ^ 2 + 2 * lam + (1 - V_inf) = 0 := by
      have hm :=
        (show (1 - V_inf) * ((1 - V_inf) * lam ^ 2 + 2 * lam + (1 - V_inf)) =
          ((1 - V_inf) * lam + 1) ^ 2 - (1 - (1 - V_inf) ^ 2) by ring)
      have h1 : (1 - V_inf) * lam + 1 = -Real.sqrt (1 - (1 - V_inf) ^ 2) := by linarith
      rw [h1, neg_sq, hsq, sub_self] at hm
      exact (mul_eq_zero.mp hm).resolve_left h1V
    linarith
  have hasymp_lam : (fun z ↦
      ![U_plus z, V_plus z, W_plus z] -
        (residentEquilibrium V_inf - Real.exp (lam * z) • E3)) =o[atTop]
      fun z ↦ Real.exp (lam * z) := hasymp_plus
  have hasymp_comp : ∀ i : Fin 3,
      Filter.Tendsto (fun z ↦ Real.exp (-lam * z) *
        (![U_plus z, V_plus z, W_plus z] i -
          (residentEquilibrium V_inf i - Real.exp (lam * z) * E3 i)))
        Filter.atTop (𝓝 0) := by
    intro i
    have h0 : Filter.Tendsto (fun z ↦
        ‖![U_plus z, V_plus z, W_plus z] -
          (residentEquilibrium V_inf - Real.exp (lam * z) • E3)‖ /
            Real.exp (lam * z)) Filter.atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hasymp_lam.def (half_pos hε)] with z hz
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) (Real.exp_pos _).le),
        div_lt_iff₀ (Real.exp_pos _)]
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hz
      have hhalf : ε / 2 * Real.exp (lam * z) < ε * Real.exp (lam * z) :=
        mul_lt_mul_of_pos_right (half_lt_self hε) (Real.exp_pos _)
      linarith
    have hnorm0 : Filter.Tendsto (fun z ↦
        ‖![U_plus z, V_plus z, W_plus z] i -
          (residentEquilibrium V_inf i - Real.exp (lam * z) * E3 i)‖ /
            Real.exp (lam * z)) Filter.atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ div_nonneg (norm_nonneg _) (Real.exp_pos _).le)
        (fun z ↦ div_le_div_of_nonneg_right ?_ (Real.exp_pos _).le) h0
      exact norm_le_pi_norm
        (![U_plus z, V_plus z, W_plus z] -
          (residentEquilibrium V_inf - Real.exp (lam * z) • E3)) i
    have habs0 : Filter.Tendsto (fun z ↦
        ‖Real.exp (-lam * z) * (![U_plus z, V_plus z, W_plus z] i -
          (residentEquilibrium V_inf i - Real.exp (lam * z) * E3 i))‖) Filter.atTop (𝓝 0) := by
      refine hnorm0.congr fun z ↦ ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), div_eq_mul_inv,
        ← Real.exp_neg, mul_comm]
      congr 2; ring
    exact tendsto_zero_iff_norm_tendsto_zero.mpr habs0
  have hQ_lim : Filter.Tendsto (fun z ↦
      Real.exp (-lam * z) * ((1 - V_plus z) * W_plus z + U_plus z))
      Filter.atTop (𝓝 (lam + 1 - V_inf)) := by
    let e0 : ℝ → ℝ := fun z ↦ Real.exp (-lam * z) * (U_plus z + Real.exp (lam * z) * E3 0)
    let e1 : ℝ → ℝ := fun z ↦ Real.exp (-lam * z) * (V_plus z - V_inf + Real.exp (lam * z) * E3 1)
    let e2 : ℝ → ℝ := fun z ↦ Real.exp (-lam * z) * (W_plus z + Real.exp (lam * z) * E3 2)
    have he0 : Filter.Tendsto e0 Filter.atTop (𝓝 0) := by
      simpa [e0, residentEquilibrium_zero] using hasymp_comp 0
    have he1 : Filter.Tendsto e1 Filter.atTop (𝓝 0) := by
      refine (hasymp_comp 1).congr fun z ↦ ?_
      simp only [e1, Matrix.cons_val_one, Matrix.cons_val_zero, residentEquilibrium_one]
      ring
    have he2 : Filter.Tendsto e2 Filter.atTop (𝓝 0) := by
      simpa [e2, residentEquilibrium_two] using hasymp_comp 2
    have hV_lim : Filter.Tendsto V_plus Filter.atTop (𝓝 V_inf) := by
      have hsub : Filter.Tendsto (fun z ↦ V_plus z - V_inf) Filter.atTop (𝓝 0) := by
        have hmul : Filter.Tendsto (fun z ↦ Real.exp (lam * z) * (e1 z - E3 1))
            Filter.atTop (𝓝 0) := by
          have hexp0 : Filter.Tendsto (fun z ↦ Real.exp (lam * z)) Filter.atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp
              (Filter.Tendsto.const_mul_atTop_of_neg hlam_neg Filter.tendsto_id)
          simpa using hexp0.mul (he1.sub tendsto_const_nhds)
        refine hmul.congr fun z ↦ ?_
        dsimp only [e1]
        rw [mul_sub, ← mul_assoc, ← Real.exp_add]
        have h0 : lam * z + -lam * z = 0 := by ring
        rw [h0, Real.exp_zero, one_mul]; ring
      simpa using hsub.add (tendsto_const_nhds (x := V_inf))
    have hdecomp : (fun z ↦ Real.exp (-lam * z) * ((1 - V_plus z) * W_plus z + U_plus z)) =
        fun z ↦ (1 - V_plus z) * (e2 z - E3 2) + (e0 z - E3 0) := by
      ext z
      dsimp only [e0, e2]
      have hexp1 : Real.exp (-lam * z) * Real.exp (lam * z) = 1 := by
        rw [← Real.exp_add]
        have h0 : -lam * z + lam * z = 0 := by ring
        rw [h0, Real.exp_zero]
      calc Real.exp (-lam * z) * ((1 - V_plus z) * W_plus z + U_plus z)
          = (1 - V_plus z) * (Real.exp (-lam * z) * W_plus z) +
              Real.exp (-lam * z) * U_plus z := by ring
        _ = (1 - V_plus z) * (Real.exp (-lam * z) * W_plus z +
              (Real.exp (-lam * z) * Real.exp (lam * z)) * E3 2 - E3 2) +
              (Real.exp (-lam * z) * U_plus z +
                (Real.exp (-lam * z) * Real.exp (lam * z)) * E3 0 - E3 0) := by
              rw [hexp1]; ring
        _ = (1 - V_plus z) * (e2 z - E3 2) + (e0 z - E3 0) := by ring
    rw [hdecomp]
    have hlim' := (((tendsto_const_nhds (x := (1 : ℝ))).sub hV_lim).mul
      (he2.sub (tendsto_const_nhds (x := E3 2)))).add
      (he0.sub (tendsto_const_nhds (x := E3 0)))
    have hchar_q' : -((1 - V_inf) * lam ^ 2) + -lam = lam + 1 - V_inf := by linarith
    simpa [hE3_0, hE3_2, hchar_q'] using hlim'
  have hev_signs : ∀ᶠ z in Filter.atTop,
      0 < U_plus z ∧ 0 < V_plus z ∧ V_plus z < V_inf ∧ W_plus z < 0 ∧
        (1 - V_plus z) * W_plus z + U_plus z < 0 := by
    have h0_pos : 0 < -E3 0 := by rw [hE3_0]; linarith
    have h1_pos : 0 < E3 1 := by rw [hE3_1]; positivity
    have h2_pos : 0 < E3 2 := by rw [hE3_2]; exact sq_pos_of_neg hlam_neg
    have hq_neg : lam + 1 - V_inf < 0 := by linarith
    have hev0 : ∀ᶠ z in Filter.atTop, 0 < U_plus z := by
      filter_upwards [Metric.tendsto_nhds.mp (hasymp_comp 0) (-E3 0 / 2) (by positivity)] with z hz
      rw [Real.dist_eq, sub_zero, abs_lt, residentEquilibrium_zero] at hz
      have hz1 : -(-E3 0 / 2) <
          Real.exp (-lam * z) * (U_plus z - (0 - Real.exp (lam * z) * E3 0)) :=
        hz.1
      have hexp1 : Real.exp (-lam * z) * Real.exp (lam * z) = 1 := by
        rw [← Real.exp_add]
        have h0 : -lam * z + lam * z = 0 := by ring
        rw [h0, Real.exp_zero]
      have hmul : 0 < Real.exp (-lam * z) * U_plus z := by
        have hlin : Real.exp (-lam * z) * (U_plus z - (0 - Real.exp (lam * z) * E3 0)) =
            Real.exp (-lam * z) * U_plus z + E3 0 := by
          calc Real.exp (-lam * z) * (U_plus z - (0 - Real.exp (lam * z) * E3 0))
              = Real.exp (-lam * z) * U_plus z +
                  (Real.exp (-lam * z) * Real.exp (lam * z)) * E3 0 := by ring
            _ = Real.exp (-lam * z) * U_plus z + E3 0 := by rw [hexp1, one_mul]
        linarith
      exact pos_of_mul_pos_right hmul (Real.exp_pos _).le
    have hev1 : ∀ᶠ z in Filter.atTop, 0 < V_plus z ∧ V_plus z < V_inf := by
      filter_upwards [Metric.tendsto_nhds.mp (hasymp_comp 1) (E3 1 / 2) (by positivity),
        Ioi_mem_atTop (max 0 (Real.log (V_inf / (3 * E3 1)) / lam))] with z hz hz_big
      rw [Real.dist_eq, sub_zero, abs_lt, residentEquilibrium_one] at hz
      have hz1 : -(E3 1 / 2) <
          Real.exp (-lam * z) * (V_plus z - (V_inf - Real.exp (lam * z) * E3 1)) :=
        hz.1
      have hz2 :
          Real.exp (-lam * z) * (V_plus z - (V_inf - Real.exp (lam * z) * E3 1)) < E3 1 / 2 :=
        hz.2
      have hexp1 : Real.exp (-lam * z) * Real.exp (lam * z) = 1 := by
        rw [← Real.exp_add]
        have h0 : -lam * z + lam * z = 0 := by ring
        rw [h0, Real.exp_zero]
      have hlin : Real.exp (-lam * z) * (V_plus z - (V_inf - Real.exp (lam * z) * E3 1)) =
          Real.exp (-lam * z) * (V_plus z - V_inf) + E3 1 := by
        calc Real.exp (-lam * z) * (V_plus z - (V_inf - Real.exp (lam * z) * E3 1))
            = Real.exp (-lam * z) * (V_plus z - V_inf) +
                (Real.exp (-lam * z) * Real.exp (lam * z)) * E3 1 := by ring
          _ = Real.exp (-lam * z) * (V_plus z - V_inf) + E3 1 := by rw [hexp1, one_mul]
      have hz_hi : Real.exp (-lam * z) * (V_plus z - V_inf) < -E3 1 / 2 := by linarith
      have hV_lt : V_plus z < V_inf := by
        have hneg : Real.exp (-lam * z) * (V_plus z - V_inf) < 0 := by linarith
        nlinarith [Real.exp_pos (-lam * z)]
      have hz_lo : -3 * E3 1 / 2 < Real.exp (-lam * z) * (V_plus z - V_inf) := by linarith
      have hexp_bound : Real.exp (lam * z) < V_inf / (3 * E3 1) := by
        have hlog_lt : Real.log (V_inf / (3 * E3 1)) / lam < z :=
          lt_of_le_of_lt (le_max_right _ _) hz_big
        have hmul_lt : lam * z < Real.log (V_inf / (3 * E3 1)) := by
          have := mul_lt_mul_of_neg_left hlog_lt hlam_neg
          rwa [mul_div_cancel₀ _ hlam_neg.ne] at this
        calc Real.exp (lam * z) < Real.exp (Real.log (V_inf / (3 * E3 1))) :=
              Real.exp_lt_exp.mpr hmul_lt
          _ = V_inf / (3 * E3 1) := Real.exp_log (div_pos hV0 (by positivity))
      have hmul_pos : Real.exp (lam * z) * (Real.exp (-lam * z) * (V_plus z - V_inf)) >
          Real.exp (lam * z) * (-3 * E3 1) :=
        mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
      have hexp1' : Real.exp (lam * z) * Real.exp (-lam * z) = 1 := by
        rw [← Real.exp_add]
        have h0 : lam * z + -lam * z = 0 := by ring
        rw [h0, Real.exp_zero]
      rw [← mul_assoc, hexp1', one_mul] at hmul_pos
      have h3E1 : Real.exp (lam * z) * (3 * E3 1) < V_inf := by
        have := mul_lt_mul_of_pos_right hexp_bound (by positivity : 0 < 3 * E3 1)
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      exact ⟨by linarith, hV_lt⟩
    have hev2 : ∀ᶠ z in Filter.atTop, W_plus z < 0 := by
      filter_upwards [Metric.tendsto_nhds.mp (hasymp_comp 2) (E3 2 / 2) (by positivity)] with z hz
      rw [Real.dist_eq, sub_zero, abs_lt, residentEquilibrium_two] at hz
      have hz' : Real.exp (-lam * z) * (W_plus z - (0 - Real.exp (lam * z) * E3 2)) < E3 2 / 2 :=
        hz.2
      have hexp1 : Real.exp (-lam * z) * Real.exp (lam * z) = 1 := by
        rw [← Real.exp_add]
        have h0 : -lam * z + lam * z = 0 := by ring
        rw [h0, Real.exp_zero]
      have hlin : Real.exp (-lam * z) * (W_plus z - (0 - Real.exp (lam * z) * E3 2)) =
          Real.exp (-lam * z) * W_plus z + E3 2 := by
        calc Real.exp (-lam * z) * (W_plus z - (0 - Real.exp (lam * z) * E3 2))
            = Real.exp (-lam * z) * W_plus z +
                (Real.exp (-lam * z) * Real.exp (lam * z)) * E3 2 := by ring
          _ = Real.exp (-lam * z) * W_plus z + E3 2 := by rw [hexp1, one_mul]
      have hmul : Real.exp (-lam * z) * W_plus z < 0 := by linarith
      nlinarith [Real.exp_pos (-lam * z)]
    have hevq : ∀ᶠ z in Filter.atTop, (1 - V_plus z) * W_plus z + U_plus z < 0 := by
      filter_upwards [Metric.tendsto_nhds.mp hQ_lim (-(lam + 1 - V_inf) / 2) (by linarith)]
        with z hz
      rw [Real.dist_eq, abs_lt] at hz
      have hq_mul : Real.exp (-lam * z) * ((1 - V_plus z) * W_plus z + U_plus z) < 0 := by linarith
      nlinarith [Real.exp_pos (-lam * z)]
    filter_upwards [hev0, hev1, hev2, hevq] with z h0 h1 h2 hq
    exact ⟨h0, h1.1, h1.2, h2, hq⟩
  obtain ⟨z_good, hz_good⟩ := eventually_atTop.mp hev_signs
  let z₁ : ℝ := max (z_plus + 1) z_good
  have hz₁_plus : z_plus + 1 ≤ z₁ := le_max_left _ _
  have hz₁_good : ∀ z ≥ z₁, 0 < U_plus z ∧ 0 < V_plus z ∧ V_plus z < V_inf ∧ W_plus z < 0 ∧
      (1 - V_plus z) * W_plus z + U_plus z < 0 := fun z hz ↦
    hz_good z ((le_max_right _ _).trans hz)
  obtain ⟨hu₀, hv₀_pos, hv₀_lt, hw₀, hq₀⟩ := hz₁_good z₁ le_rfl
  obtain ⟨γ, hγ0, hγ_sol_ge, hγ_inv_ge⟩ :=
    exists_backward_innerODE_Ici hu₀ hv₀_pos hv₀_lt hV1 hw₀ hq₀
  let U_hat : ℝ → ℝ := fun z ↦ if z ≤ z₁ then γ (z₁ - z) 0 else U_plus z
  let V : ℝ → ℝ := fun z ↦ if z ≤ z₁ then γ (z₁ - z) 1 else V_plus z
  let W_hat : ℝ → ℝ := fun z ↦ if z ≤ z₁ then γ (z₁ - z) 2 else W_plus z
  have hvec_le : ∀ z ≤ z₁, ![U_hat z, V z, W_hat z] = γ (z₁ - z) := by
    intro z hz; ext i; fin_cases i <;> dsimp only [U_hat, V, W_hat] <;> split_ifs <;> rfl
  have hvec_gt : ∀ z > z₁, ![U_hat z, V z, W_hat z] = ![U_plus z, V_plus z, W_plus z] := by
    intro z hz
    have hnot : ¬(z ≤ z₁) := not_le.mpr hz
    ext i; fin_cases i <;> dsimp only [U_hat, V, W_hat] <;> split_ifs <;> rfl
  have hsol_global : IsInnerODESolution U_hat V W_hat := by
    rw [isInnerODESolution_def]
    refine ⟨?_, ?_⟩
    · intro z
      by_cases hz : z ≤ z₁
      · have hV : V z = γ (z₁ - z) 1 := by dsimp only [V]; split_ifs; rfl
        rw [hV]
        exact (hγ_sol_ge (z₁ - z) (sub_nonneg.mpr hz)).1
      · have hV : V z = V_plus z := by dsimp only [V]; split_ifs; rfl
        rw [hV]
        have h1 : z_plus + 1 ≤ z₁ := hz₁_plus
        have h2 : z₁ < z := not_le.mp hz
        have hz_plus : z ∈ Ici z_plus := by change z_plus ≤ z; linarith
        exact ((isInnerODESolutionOn_def (Ici z_plus) U_plus V_plus W_plus).mp hsol_plus).1
          z hz_plus
    · intro z
      have hd_left : HasDerivWithinAt (fun s ↦ ![U_hat s, V s, W_hat s])
          (innerODEField ![U_hat z, V z, W_hat z]) (Iic z₁) z := by
        have heq_on : Set.EqOn (fun s ↦ ![U_hat s, V s, W_hat s]) (fun s ↦ γ (z₁ - s)) (Iic z₁) :=
          fun s hs ↦ hvec_le s hs
        by_cases hz : z ≤ z₁
        · have hcomp : HasDerivAt (fun s ↦ γ (z₁ - s)) (innerODEField (γ (z₁ - z))) z := by
            have hc := (hγ_sol_ge (z₁ - z) (sub_nonneg.mpr hz)).2.hasFDerivAt.comp_hasDerivAt z
              ((hasDerivAt_id' z).const_sub z₁)
            refine hc.congr_deriv ?_
            simp [neg_smul]
          rw [hvec_le z hz]
          exact hcomp.hasDerivWithinAt.congr_of_eventuallyEq
            (eventuallyEq_nhdsWithin_of_eqOn heq_on) (hvec_le z hz)
        · have hdisj : Iic z₁ ∩ Ioi z₁ = ∅ := by ext x; simp
          have hemp : (∅ : Set ℝ) ∈ 𝓝[Iic z₁] z := hdisj ▸
            inter_mem (self_mem_nhdsWithin (s := Iic z₁) (a := z))
              (nhdsWithin_le_nhds (Ioi_mem_nhds (not_le.mp hz)))
          have hbot : 𝓝[Iic z₁] z = ⊥ := empty_mem_iff_bot.mp hemp
          rw [hasDerivWithinAt_iff_tendsto, hbot]
          exact tendsto_bot
      have hd_right : HasDerivWithinAt (fun s ↦ ![U_hat s, V s, W_hat s])
          (innerODEField ![U_hat z, V z, W_hat z]) (Ici z₁) z := by
        have heq_on : Set.EqOn (fun s ↦ ![U_hat s, V s, W_hat s])
            (fun s ↦ ![U_plus s, V_plus s, W_plus s]) (Ici z₁) := by
          intro s hs
          rcases eq_or_lt_of_le hs with rfl | hgt
          · dsimp only; rw [hvec_le z₁ le_rfl, sub_self, hγ0]
          · exact hvec_gt s hgt
        by_cases hz : z₁ ≤ z
        · have h1 : z_plus + 1 ≤ z₁ := hz₁_plus
          have h2 : z₁ ≤ z := hz
          have hz_plus : z ∈ Ici z_plus := by change z_plus ≤ z; linarith
          have hd_p :=
            ((isInnerODESolutionOn_def (Ici z_plus) U_plus V_plus W_plus).mp hsol_plus).2 z hz_plus
          have hz_gt_plus : z_plus < z := by linarith
          have hd_p' : HasDerivWithinAt (fun s ↦ ![U_plus s, V_plus s, W_plus s])
              (innerODEField ![U_plus z, V_plus z, W_plus z]) (Ici z₁) z :=
            (hd_p.hasDerivAt (Ici_mem_nhds hz_gt_plus)).hasDerivWithinAt
          have hval_z : ![U_hat z, V z, W_hat z] = ![U_plus z, V_plus z, W_plus z] := heq_on hz
          rw [hval_z]
          exact hd_p'.congr_of_eventuallyEq
            (eventuallyEq_nhdsWithin_of_eqOn heq_on) hval_z
        · have hdisj : Ici z₁ ∩ Iio z₁ = ∅ := by ext x; simp
          have hemp : (∅ : Set ℝ) ∈ 𝓝[Ici z₁] z := hdisj ▸
            inter_mem (self_mem_nhdsWithin (s := Ici z₁) (a := z))
              (nhdsWithin_le_nhds (Iio_mem_nhds (not_le.mp hz)))
          have hbot : 𝓝[Ici z₁] z = ⊥ := empty_mem_iff_bot.mp hemp
          rw [hasDerivWithinAt_iff_tendsto, hbot]
          exact tendsto_bot
      have hunion := hd_left.union hd_right
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  refine ⟨z₁, U_hat, V, W_hat, hsol_global, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ≤ z₁
    · have hinv := hγ_inv_ge (z₁ - z) (sub_nonneg.mpr hz)
      have hU : U_hat z = γ (z₁ - z) 0 := by dsimp only [U_hat]; split_ifs; rfl
      have hV : V z = γ (z₁ - z) 1 := by dsimp only [V]; split_ifs; rfl
      have hW : W_hat z = γ (z₁ - z) 2 := by dsimp only [W_hat]; split_ifs; rfl
      rw [hU, hV, hW]
      exact ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1⟩
    · have hz_gt := not_le.mp hz
      have hg := hz₁_good z hz_gt.le
      have hU : U_hat z = U_plus z := by dsimp only [U_hat]; split_ifs; rfl
      have hV : V z = V_plus z := by dsimp only [V]; split_ifs; rfl
      have hW : W_hat z = W_plus z := by dsimp only [W_hat]; split_ifs; rfl
      rw [hU, hV, hW]
      exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1⟩
  · intro z hz
    have hinv := hγ_inv_ge (z₁ - z) (sub_nonneg.mpr hz)
    have hU : U_hat z = γ (z₁ - z) 0 := by dsimp only [U_hat]; split_ifs; rfl
    have hV : V z = γ (z₁ - z) 1 := by dsimp only [V]; split_ifs; rfl
    have hW : W_hat z = γ (z₁ - z) 2 := by dsimp only [W_hat]; split_ifs; rfl
    rw [hU, hV, hW]
    exact hinv.2.2.2.2
  · refine hasymp_plus.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioi_mem_atTop z₁] with z hz
    exact congrArg (fun p ↦ p - _) (hvec_gt z hz).symm

end

end Papers.arxiv_2411_12232
