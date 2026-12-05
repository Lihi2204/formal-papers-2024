module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section3RobinKernel
public import Papers.arxiv_2408_08748.Section3RobinSolution
public import Papers.arxiv_2408_08748.Section3ParabolicBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact

/-!
# Section 3 (Part III-D1): Positivity, Uniform Viscous Bounds, and Parabolic Robin BC

This module establishes:
1. Nonnegativity (`robinHeatSolution_nonneg`) and strict positivity (`robinHeatSolution_pos`) on
   `[0, ∞) × [0, ∞)` via `robin_comparison_nonneg`.
2. Uniform Hopf–Cole velocity and viscous elastodynamics strip bounds
   (`robinHeatSolution_hopfColeVelocity_bound`, `robinHeatSolution_viscousVelocity_strip_bound`)
   via `heat_dirichlet_corner_nonneg`.
3. Packaged parabolic elastodynamics PDE and Robin boundary condition
   (`robinHeatSolution_parabolic_and_robinBC`).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory

/-! ### 1. Nonnegativity and strict positivity of `robinHeatSolution` -/

private lemma exists_shiftedBurgersVel_bound {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ}
    (hub : Continuous u_b) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M_b ≥ 0, ∀ t ∈ Icc 0 T, |shiftedBurgersVel k j (u_b t)| ≤ M_b := by
  have hcont : Continuous (fun t ↦ |shiftedBurgersVel k j (u_b t)|) :=
    (hub.sub continuous_const).abs
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hcont.continuousOn
  exact ⟨|shiftedBurgersVel k j (u_b t₀)|, abs_nonneg _, fun t ht ↦ ht₀ ht⟩

/-- Nonnegativity of `robinHeatSolution` on `[0, ∞) × [0, ∞)` via `robin_comparison_nonneg`. -/
theorem robinHeatSolution_nonneg {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 ≤ robinHeatSolution k j u₀ u_b ε x t := by
  let T : ℝ := max 1 t
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left 1 t)
  obtain ⟨M_b, hMb, hβ_bd⟩ := exists_shiftedBurgersVel_bound (k := k) (j := j) hub hT.le
  obtain ⟨C, A, hC, hA, hgrowth⟩ := robinHeatSolution_exp_growth (k := k) (j := j) hu₀ hub hε hT
  have hcont : ContinuousOn (Function.uncurry (robinHeatSolution k j u₀ u_b ε))
      (Ici 0 ×ˢ Icc 0 T) :=
    (continuousOn_robinHeatSolution hu₀ hub hε).mono (prod_mono_right Icc_subset_Ici_self)
  refine robin_comparison_nonneg hε hT hMb (fun s hs ↦ hβ_bd s ⟨hs.1.le, hs.2⟩) hcont
    (fun z hz s hs ↦ (robinHeatSolution_smooth_heat hu₀ hub hε).2 z hz s hs.1)
    ⟨C, A, hC.le, hA.le, fun z hz s hs ↦ (neg_le_abs _).trans (hgrowth z hz s hs)⟩
    (fun z hz ↦ by
      rw [robinHeatSolution_initial k j u₀ u_b ε z hz]
      exact (initialHeatExtension_pos k j u₀ ε z).le)
    (fun s hs ↦ by
      obtain ⟨hd, _⟩ := robinHeatSolution_hasDerivWithinAt_zero (k := k) (j := j) hu₀ hub hε
        s hs.1
      refine ⟨-(shiftedBurgersVel k j (u_b s) / (2 * ε)) * robinHeatSolution k j u₀ u_b ε 0 s,
        hd, le_of_eq (by field_simp [hε.ne']; ring)⟩)
    x hx t ⟨ht, le_max_right 1 t⟩

private lemma constCombinedAction_nonneg_of_nonpos {β x y t : ℝ}
    (hβ : β ≤ 0) (ht : 0 < t) :
    0 ≤ constCombinedAction β x y t := by
  rw [constCombinedAction_def, constBoundaryMinAction_def]
  have hnot : ¬ (0 < β ∧ x + y < β * t) := fun h ↦ h.1.not_ge hβ
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, interiorAction_def]
  exact le_min (div_nonneg (sq_nonneg _) (by positivity)) (div_nonneg (sq_nonneg _) (by positivity))

private lemma constCombinedAction_zero_one_of_nonpos {β x : ℝ} (hβ : β ≤ 0) :
    constCombinedAction β x 0 1 = x ^ 2 / 2 := by
  rw [constCombinedAction_def, constBoundaryMinAction_def]
  have hnot : ¬ (0 < β ∧ x + 0 < β * 1) := fun h ↦ h.1.not_ge hβ
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, interiorAction_def, add_zero, sub_zero,
    mul_one, min_self]

private lemma heat_linear_comb_pde {ε x t a b : ℝ} {f g : ℝ → ℝ → ℝ}
    (hf_ev : ∀ᶠ z in 𝓝 x, HasDerivAt (fun w ↦ f w t) (deriv (fun w ↦ f w t) z) z)
    (hg_ev : ∀ᶠ z in 𝓝 x, HasDerivAt (fun w ↦ g w t) (deriv (fun w ↦ g w t) z) z)
    (hf : HasDerivAt (fun s ↦ f x s) (deriv (fun s ↦ f x s) t) t ∧
      HasDerivAt (fun z ↦ f z t) (deriv (fun z ↦ f z t) x) x ∧
      HasDerivAt (fun z ↦ deriv (fun w ↦ f w t) z)
        (deriv (fun z ↦ deriv (fun w ↦ f w t) z) x) x ∧
      deriv (fun s ↦ f x s) t = ε * deriv (fun z ↦ deriv (fun w ↦ f w t) z) x)
    (hg : HasDerivAt (fun s ↦ g x s) (deriv (fun s ↦ g x s) t) t ∧
      HasDerivAt (fun z ↦ g z t) (deriv (fun z ↦ g z t) x) x ∧
      HasDerivAt (fun z ↦ deriv (fun w ↦ g w t) z)
        (deriv (fun z ↦ deriv (fun w ↦ g w t) z) x) x ∧
      deriv (fun s ↦ g x s) t = ε * deriv (fun z ↦ deriv (fun w ↦ g w t) z) x) :
    let D : ℝ → ℝ → ℝ := fun z s ↦ a * f z s - b * g z s
    HasDerivAt (fun s ↦ D x s) (deriv (fun s ↦ D x s) t) t ∧
    HasDerivAt (fun z ↦ D z t) (deriv (fun z ↦ D z t) x) x ∧
    HasDerivAt (fun z ↦ deriv (fun w ↦ D w t) z)
      (deriv (fun z ↦ deriv (fun w ↦ D w t) z) x) x ∧
    deriv (fun s ↦ D x s) t = ε * deriv (fun z ↦ deriv (fun w ↦ D w t) z) x := by
  intro D
  have hDt := (hf.1.const_mul a).fun_sub (hg.1.const_mul b)
  have hDx := (hf.2.1.const_mul a).fun_sub (hg.2.1.const_mul b)
  have hDxx := ((hf.2.2.1.const_mul a).fun_sub (hg.2.2.1.const_mul b)).congr_of_eventuallyEq
    ((hf_ev.and hg_ev).mono fun _ ⟨hwf, hwg⟩ ↦ ((hwf.const_mul a).fun_sub (hwg.const_mul b)).deriv)
  refine ⟨hDt.differentiableAt.hasDerivAt, hDx.differentiableAt.hasDerivAt,
    hDxx.differentiableAt.hasDerivAt, ?_⟩
  rw [hDt.deriv, hDxx.deriv, hf.2.2.2, hg.2.2.2]; ring

/-- Strict positivity of `robinHeatSolution` on `[0, ∞) × [0, ∞)` by comparison against a
constant-Robin fundamental solution. -/
theorem robinHeatSolution_pos {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {ε : ℝ} (hε : 0 < ε) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    0 < robinHeatSolution k j u₀ u_b ε x t := by
  let T : ℝ := max 1 t
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left 1 t)
  obtain ⟨M_b, hMb, hβ_bd⟩ := exists_shiftedBurgersVel_bound (k := k) (j := j) hub hT.le
  let C_K : ℝ := 2 / Real.sqrt (4 * Real.pi * ε) + M_b / ε
  let L : ℝ := (M₀ + |k|) / (2 * ε)
  have hCK : 0 < C_K := by
    have : 0 < 2 / Real.sqrt (4 * Real.pi * ε) := by positivity
    linarith [div_nonneg hMb hε.le]
  have hL : 0 ≤ L := div_nonneg (add_nonneg hu₀.1 (abs_nonneg k)) (by positivity)
  let c₀ : ℝ := (C_K * Real.exp (ε * L ^ 2))⁻¹
  have hc₀ : 0 < c₀ := by positivity
  let R : ℝ → ℝ → ℝ := fun z s ↦ constRobinHeatKernel ε (-M_b) z 0 (s + 1)
  let D : ℝ → ℝ → ℝ := fun z s ↦ 1 * robinHeatSolution k j u₀ u_b ε z s - c₀ * R z s
  have hR_smooth := constRobinHeatKernel_smooth_heat_robin hε (-M_b) 0
  have hD_cont : ContinuousOn (Function.uncurry D) (Ici 0 ×ˢ Icc 0 T) := by
    refine (((continuousOn_const.mul (continuousOn_robinHeatSolution hu₀ hub hε)).mono
      (prod_mono_right Icc_subset_Ici_self))).sub (continuousOn_const.mul ?_)
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2 + 1)) :=
      continuous_fst.prodMk (continuous_snd.add continuous_const)
    exact hR_smooth.1.continuousOn.comp hmap.continuousOn
      fun p hp ↦ ⟨mem_univ _, add_pos_of_nonneg_of_pos hp.2.1 zero_lt_one⟩
  have hD_pde : ∀ z > 0, ∀ s ∈ Ioc 0 T,
      HasDerivAt (fun r ↦ D z r) (deriv (fun r ↦ D z r) s) s ∧
      HasDerivAt (fun w ↦ D w s) (deriv (fun w ↦ D w s) z) z ∧
      HasDerivAt (fun w ↦ deriv (fun y ↦ D y s) w)
        (deriv (fun w ↦ deriv (fun y ↦ D y s) w) z) z ∧
      deriv (fun r ↦ D z r) s = ε * deriv (fun w ↦ deriv (fun y ↦ D y s) w) z := by
    intro z hz s hs
    have hs1 : 0 < s + 1 := by linarith [hs.1]
    obtain ⟨hRt_raw, hRx, hRxx, hReq⟩ := hR_smooth.2.1 z (s + 1) hs1
    have h1 : HasDerivAt (fun r ↦ constRobinHeatKernel ε (-M_b) z 0 (r + 1))
        (deriv (fun r ↦ constRobinHeatKernel ε (-M_b) z 0 r) (s + 1)) s :=
      (hRt_raw.comp s ((hasDerivAt_id' s).add_const 1)).congr_deriv (mul_one _)
    exact heat_linear_comb_pde
      (Eventually.mono (Ioi_mem_nhds hz) fun w hw ↦
        ((robinHeatSolution_smooth_heat hu₀ hub hε).2 w hw s hs.1).2.1)
      (Eventually.of_forall fun w ↦ (hR_smooth.2.1 w (s + 1) hs1).2.1)
      ((robinHeatSolution_smooth_heat hu₀ hub hε).2 z hz s hs.1)
      ⟨h1.differentiableAt.hasDerivAt, hRx, hRxx, h1.deriv.trans hReq⟩
  have hD_growth : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      ∀ z ≥ 0, ∀ s ∈ Icc 0 T, -D z s ≤ C * Real.exp (A * z) := by
    refine ⟨c₀ * C_K, 0, mul_nonneg hc₀.le hCK.le, le_rfl, fun z hz s hs ↦ ?_⟩
    have hs1 : 0 < s + 1 := by linarith [hs.1]
    have hQ_nn := constCombinedAction_nonneg_of_nonpos (neg_nonpos.mpr hMb) (x := z) (y := 0) hs1
    have hexp_le : Real.exp (-constCombinedAction (-M_b) z 0 (s + 1) / (2 * ε)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hQ_nn) (by positivity))
    have hsqrt_le : (Real.sqrt (4 * Real.pi * ε * (s + 1)))⁻¹ ≤ (Real.sqrt (4 * Real.pi * ε))⁻¹ :=
      (inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_pos.mpr (by positivity))).mpr (Real.sqrt_le_sqrt
        (by nlinarith [mul_pos Real.pi_pos hε, hs.1]))
    have hfac_le : 2 / Real.sqrt (4 * Real.pi * ε * (s + 1)) + |-M_b| / ε ≤ C_K := by
      rw [abs_neg, abs_of_nonneg hMb]; dsimp only [C_K, div_eq_mul_inv]
      exact add_le_add (mul_le_mul_of_nonneg_left hsqrt_le zero_le_two) le_rfl
    have hR_le : R z s ≤ C_K :=
      (constRobinHeatKernel_upper hε hs1 (-M_b) hz le_rfl).trans
        ((mul_le_mul hfac_le hexp_le (Real.exp_pos _).le hCK.le).trans_eq (mul_one _))
    have hw_nn := robinHeatSolution_nonneg (k := k) (j := j) hu₀ hub hε hz hs.1
    rw [zero_mul, Real.exp_zero, mul_one]; dsimp only [D]; rw [one_mul]
    linarith [mul_le_mul_of_nonneg_left hR_le hc₀.le]
  have hD_init : ∀ z ≥ 0, 0 ≤ D z 0 := fun z hz ↦ by
    have hR0_le : R z 0 ≤ C_K * Real.exp (-z ^ 2 / (4 * ε)) := by
      dsimp only [R]; rw [zero_add]
      refine (constRobinHeatKernel_upper hε one_pos (-M_b) hz le_rfl).trans_eq ?_
      rw [constCombinedAction_zero_one_of_nonpos (neg_nonpos.mpr hMb), abs_neg, abs_of_nonneg hMb,
        mul_one]
      dsimp only [C_K]; ring_nf
    have hsq : -z ^ 2 / (4 * ε) ≤ -L * z + ε * L ^ 2 := by
      have h0 : 0 ≤ (z - 2 * ε * L) ^ 2 / (4 * ε) := div_nonneg (sq_nonneg _) (by positivity)
      have h_id : (z - 2 * ε * L) ^ 2 / (4 * ε) = z ^ 2 / (4 * ε) - L * z + ε * L ^ 2 := by
        field_simp [hε.ne']; ring
      rw [neg_div]; linarith
    have hcR_le : c₀ * R z 0 ≤ Real.exp (-L * z) := by
      calc c₀ * R z 0 ≤ c₀ * (C_K * Real.exp (-L * z + ε * L ^ 2)) :=
            mul_le_mul_of_nonneg_left (hR0_le.trans (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr hsq) hCK.le)) hc₀.le
        _ = (c₀ * (C_K * Real.exp (ε * L ^ 2))) * Real.exp (-L * z) := by rw [Real.exp_add]; ring
        _ = Real.exp (-L * z) := by dsimp only [c₀]; rw [inv_mul_cancel₀ (by positivity), one_mul]
    have hpot_le : initialPotential k j u₀ z ≤ (M₀ + |k|) * z := by
      have h1 := abs_initialPotential_sub_le (k := k) (j := j) hu₀ le_rfl hz
      simp only [initialPotential_def, intervalIntegral.integral_same, mul_zero, add_zero, sub_zero,
        abs_of_nonneg hz] at h1
      exact (le_abs_self _).trans h1
    have hphi_ge : Real.exp (-L * z) ≤ initialHeatExtension k j u₀ ε z := by
      rw [initialHeatExtension_def, abs_of_nonneg hz]
      refine Real.exp_le_exp.mpr ?_
      calc -L * z = -((M₀ + |k|) * z) / (2 * ε) := by dsimp only [L]; field_simp [hε.ne']
        _ ≤ -initialPotential k j u₀ z / (2 * ε) :=
            div_le_div_of_nonneg_right (neg_le_neg hpot_le) (by positivity)
    dsimp only [D]; rw [one_mul, robinHeatSolution_initial k j u₀ u_b ε z hz]; linarith
  have hD_bc : ∀ s ∈ Ioc 0 T, ∃ d₀ : ℝ,
      HasDerivWithinAt (fun z ↦ D z s) d₀ (Ici 0) 0 ∧
        2 * ε * d₀ + shiftedBurgersVel k j (u_b s) * D 0 s ≤ 0 := by
    intro s hs
    have hs1 : 0 < s + 1 := by linarith [hs.1]
    obtain ⟨hw_hd, _⟩ := robinHeatSolution_hasDerivWithinAt_zero (k := k) (j := j) hu₀ hub hε
      s hs.1
    have hR_hd := (hR_smooth.2.1 0 (s + 1) hs1).2.1.hasDerivWithinAt (s := Ici 0)
    have hR_bc := hR_smooth.2.2 (s + 1) hs1
    let d₀ := -(shiftedBurgersVel k j (u_b s) / (2 * ε)) *
      robinHeatSolution k j u₀ u_b ε 0 s -
      c₀ * deriv (fun z ↦ constRobinHeatKernel ε (-M_b) z 0 (s + 1)) 0
    refine ⟨d₀, ?_, ?_⟩
    · simpa only [D, one_mul] using (hw_hd.const_mul 1).fun_sub (hR_hd.const_mul c₀)
    · have h2R : 2 * ε * deriv (fun z ↦ constRobinHeatKernel ε (-M_b) z 0 (s + 1)) 0 =
          M_b * R 0 s := by dsimp only [R]; linarith
      have h_eq : 2 * ε * d₀ + shiftedBurgersVel k j (u_b s) * D 0 s =
          -c₀ * (M_b + shiftedBurgersVel k j (u_b s)) * R 0 s := by
        dsimp only [d₀, D]; rw [one_mul]
        calc 2 * ε * (-(shiftedBurgersVel k j (u_b s) / (2 * ε)) *
              robinHeatSolution k j u₀ u_b ε 0 s -
              c₀ * deriv (fun z ↦ constRobinHeatKernel ε (-M_b) z 0 (s + 1)) 0) +
              shiftedBurgersVel k j (u_b s) * (robinHeatSolution k j u₀ u_b ε 0 s - c₀ * R 0 s)
            = -c₀ * (2 * ε * deriv (fun z ↦ constRobinHeatKernel ε (-M_b) z 0 (s + 1)) 0) -
              c₀ * shiftedBurgersVel k j (u_b s) * R 0 s := by field_simp [hε.ne']; ring
          _ = -c₀ * (M_b * R 0 s) - c₀ * shiftedBurgersVel k j (u_b s) * R 0 s := by rw [h2R]
          _ = -c₀ * (M_b + shiftedBurgersVel k j (u_b s)) * R 0 s := by ring
      rw [h_eq]
      have hsum_nn : 0 ≤ M_b + shiftedBurgersVel k j (u_b s) := by
        linarith [(abs_le.mp (hβ_bd s ⟨hs.1.le, hs.2⟩)).1]
      have hR0_pos : 0 < R 0 s := constRobinHeatKernel_pos hε hs1 (-M_b) le_rfl le_rfl
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le) hsum_nn) hR0_pos.le
  have hD_nn := robin_comparison_nonneg hε hT hMb (fun s hs ↦ hβ_bd s ⟨hs.1.le, hs.2⟩)
    hD_cont hD_pde hD_growth hD_init hD_bc x hx t ⟨ht, le_max_right 1 t⟩
  have hR_pos : 0 < R x t := constRobinHeatKernel_pos hε (by linarith) (-M_b) hx le_rfl
  dsimp only [D] at hD_nn; rw [one_mul] at hD_nn
  linarith [mul_pos hc₀ hR_pos]

/-! ### 2. Hopf–Cole velocity bound and uniform viscous strip bounds -/

private lemma isOpen_quarterPlane_vb : IsOpen quarterPlane := by
  rw [show quarterPlane = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} from Set.ext fun ⟨_, _⟩ ↦
    mem_quarterPlane_iff]
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)

private lemma robinHeatSolution_q_continuous_and_pde {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε T : ℝ}
    (hε : 0 < ε) (_hT : 0 < T) :
    let w := robinHeatSolution k j u₀ u_b ε
    let q : ℝ → ℝ → ℝ := fun x t ↦
      if x = 0 then shiftedBurgersVel k j (u_b t) * w 0 t
      else -2 * ε * deriv (fun z ↦ w z t) x
    ContinuousOn (Function.uncurry q) (Ici 0 ×ˢ Ioc 0 T) ∧
    ∀ x > 0, ∀ t ∈ Ioc 0 T,
      HasDerivAt (fun s ↦ q x s) (deriv (fun s ↦ q x s) t) t ∧
      HasDerivAt (fun z ↦ q z t) (deriv (fun z ↦ q z t) x) x ∧
      HasDerivAt (fun z ↦ deriv (fun r ↦ q r t) z)
        (deriv (fun z ↦ deriv (fun r ↦ q r t) z) x) x ∧
      deriv (fun s ↦ q x s) t = ε * deriv (fun z ↦ deriv (fun r ↦ q r t) z) x := by
  intro w q
  let W : ℝ × ℝ → ℝ := Function.uncurry w
  let Wx : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ W p (1, 0)
  have hw_smooth := robinHeatSolution_smooth_heat (k := k) (j := j) hu₀ hub hε
  have hW_c4 : ∀ p ∈ quarterPlane, ContDiffAt ℝ 4 W p :=
    fun p hp ↦ hw_smooth.1.contDiffAt (isOpen_quarterPlane_vb.mem_nhds hp)
  have hWx_c3 : ∀ p ∈ quarterPlane, ContDiffAt ℝ 3 Wx p := fun p hp ↦
    ((hW_c4 p hp).fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hWx_eq : ∀ z s, (z, s) ∈ quarterPlane → Wx (z, s) = deriv (fun r ↦ w r s) z := by
    intro z s hzs
    have hd := (hW_c4 (z, s) hzs).differentiableAt (by norm_num)
    have hc := hd.hasFDerivAt.comp_hasDerivAt (f := fun r ↦ (r, s)) z
      ((hasDerivAt_id' z).prodMk (hasDerivAt_const z s))
    exact (by simpa [Function.comp_def, W, Wx] using hc : HasDerivAt (fun r ↦ w r s) _ z).deriv.symm
  have hq_eq : ∀ z s, (z, s) ∈ quarterPlane → q z s = -2 * ε * Wx (z, s) := fun z s hzs ↦ by
    dsimp only [q]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzs.1.ne', hWx_eq z s hzs]
  refine ⟨?_, ?_⟩
  · intro ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩
    rcases eq_or_lt_of_le hx₀ with rfl | hx₀_pos
    · rw [show Ici (0 : ℝ) ×ˢ Ioc (0 : ℝ) T = ({0} ×ˢ Ioc 0 T) ∪ (Ioi 0 ×ˢ Ioc 0 T) by
        rw [← union_prod]; congr 1; ext z
        simp only [mem_Ici, mem_union, mem_singleton_iff, mem_Ioi]
        exact ⟨fun h ↦ (eq_or_lt_of_le h).imp Eq.symm id, fun h ↦ h.elim Eq.ge le_of_lt⟩]
      have hq0 : q 0 t₀ = shiftedBurgersVel k j (u_b t₀) * w 0 t₀ := by simp [q]
      have hc0 : ContinuousWithinAt (Function.uncurry q) ({0} ×ˢ Ioc 0 T) (0, t₀) := by
        rw [ContinuousWithinAt]; dsimp only [Function.uncurry]; rw [hq0]
        have hβ_cont : Continuous (fun p : ℝ × ℝ ↦ shiftedBurgersVel k j (u_b p.2)) :=
          (hub.comp continuous_snd).sub continuous_const
        have h_w : ContinuousWithinAt (Function.uncurry w) ({0} ×ˢ Ioc 0 T) (0, t₀) :=
          (continuousOn_robinHeatSolution hu₀ hub hε (0, t₀) ⟨le_rfl, ht₀.1.le⟩).mono
            fun p hp ↦ ⟨hp.1.ge, hp.2.1.le⟩
        have h_lim := hβ_cont.continuousAt.continuousWithinAt.tendsto.mul h_w.tendsto
        refine h_lim.congr' ?_
        filter_upwards [eventually_mem_nhdsWithin] with ⟨x, s⟩ ⟨hx, _⟩
        obtain rfl : x = 0 := hx
        dsimp only [Function.uncurry, q]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine hc0.union ?_
      rw [ContinuousWithinAt]; dsimp only [Function.uncurry]; rw [hq0]
      have h1 := (tendsto_robinHeatSolution_deriv_x_joint (k := k) (j := j)
        hu₀ hub hε ht₀.1).neg.add_const (shiftedBurgersVel k j (u_b t₀) * w 0 t₀)
      rw [neg_zero, zero_add] at h1
      have h_lim : Tendsto (fun p : ℝ × ℝ ↦ -2 * ε * deriv (fun z ↦ w z p.2) p.1)
          (𝓝[quarterPlane] (0, t₀)) (𝓝 (shiftedBurgersVel k j (u_b t₀) * w 0 t₀)) :=
        h1.congr (fun p ↦ by dsimp only [w]; ring)
      have h_sub : Ioi (0 : ℝ) ×ˢ Ioc (0 : ℝ) T ⊆ quarterPlane :=
        fun p hp ↦ mem_quarterPlane_iff.mpr ⟨hp.1, hp.2.1⟩
      refine (h_lim.mono_left (nhdsWithin_mono (0, t₀) h_sub)).congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with ⟨x, s⟩ ⟨hx, _⟩
      dsimp only [Function.uncurry, q]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne').symm
    · have hq_ev : Function.uncurry q =ᶠ[𝓝 (x₀, t₀)] fun p ↦ -2 * ε * Wx p :=
        Eventually.mono (isOpen_quarterPlane_vb.mem_nhds ⟨hx₀_pos, ht₀.1⟩)
          fun ⟨z, s⟩ hzs ↦ hq_eq z s hzs
      have hc : ContinuousAt (fun p ↦ -2 * ε * Wx p) (x₀, t₀) :=
        continuousAt_const.mul ((hWx_c3 (x₀, t₀) ⟨hx₀_pos, ht₀.1⟩).continuousAt)
      exact (hc.congr hq_ev.symm).continuousWithinAt
  · intro x hx t ht
    have hxt : (x, t) ∈ quarterPlane := ⟨hx, ht.1⟩
    have hWx_at := hWx_c3 (x, t) hxt
    have hWxd := hWx_at.differentiableAt (by norm_num)
    have hWx_x : ∀ z, (z, t) ∈ quarterPlane →
        HasDerivAt (fun r ↦ Wx (r, t)) (deriv (fun r ↦ Wx (r, t)) z) z := fun z hzt ↦
      (((hWx_c3 (z, t) hzt).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
        (f := fun r ↦ (r, t)) z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z t))
        ).differentiableAt.hasDerivAt
    have hWx_t : HasDerivAt (fun s ↦ Wx (x, s)) (deriv (fun s ↦ Wx (x, s)) t) t :=
      (hWxd.hasFDerivAt.comp_hasDerivAt (f := fun s ↦ (x, s)) t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))).differentiableAt.hasDerivAt
    have hWx_xx : HasDerivAt (fun z ↦ deriv (fun r ↦ Wx (r, t)) z)
        (deriv (fun z ↦ deriv (fun r ↦ Wx (r, t)) z) x) x := by
      have hWxx_c1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ Wx p (1, 0)) (x, t) :=
        ((hWx_at.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).fderiv_right
          (m := 1) (by norm_num)).clm_apply contDiffAt_const
      have h_eq : (fun z ↦ deriv (fun r ↦ Wx (r, t)) z) =ᶠ[𝓝 x]
          fun z ↦ fderiv ℝ Wx (z, t) (1, 0) :=
        Eventually.mono (Ioi_mem_nhds hx) fun z hz ↦
          ((((hWx_c3 (z, t) ⟨hz, ht.1⟩).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
            (f := fun r ↦ (r, t)) z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z t))) :
              HasDerivAt (fun r ↦ Wx (r, t)) _ z).deriv
      have h_d := (hWxx_c1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
        (f := fun z ↦ (z, t)) x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))
      exact (h_d.congr_of_eventuallyEq h_eq).differentiableAt.hasDerivAt
    have hWx_pde : deriv (fun s ↦ Wx (x, s)) t =
        ε * deriv (fun z ↦ deriv (fun r ↦ Wx (r, t)) z) x := by
      have hmix := mixed_partials_symm_of_contDiffAt ((hW_c4 (x, t) hxt).of_le (by norm_num))
      have hs_ev : (fun s ↦ deriv (fun z ↦ W (z, s)) x) =ᶠ[𝓝 t] fun s ↦ Wx (x, s) :=
        Eventually.mono (Ioi_mem_nhds ht.1) fun s hs ↦ (hWx_eq x s ⟨hx, hs⟩).symm
      have hz_ev : (fun z ↦ deriv (fun s ↦ W (z, s)) t) =ᶠ[𝓝 x]
          fun z ↦ ε * deriv (fun r ↦ Wx (r, t)) z :=
        Eventually.mono (Ioi_mem_nhds hx) fun z hz ↦ by
          have h1 : deriv (fun s ↦ w z s) t = ε * deriv (fun r ↦ deriv (fun y ↦ w y t) r) z :=
            (hw_smooth.2 z hz t ht.1).2.2.2
          have h2 : (fun r ↦ deriv (fun y ↦ w y t) r) =ᶠ[𝓝 z] fun r ↦ Wx (r, t) :=
            Eventually.mono (Ioi_mem_nhds hz) fun r hr ↦ (hWx_eq r t ⟨hr, ht.1⟩).symm
          exact h1.trans (congrArg (ε * ·) h2.deriv_eq)
      rw [← hs_ev.deriv_eq, ← hmix.2.2, hz_ev.deriv_eq]; exact (hWx_xx.const_mul ε).deriv
    have hqt_ev : (fun s ↦ q x s) =ᶠ[𝓝 t] fun s ↦ -2 * ε * Wx (x, s) :=
      Eventually.mono (Ioi_mem_nhds ht.1) fun s hs ↦ hq_eq x s ⟨hx, hs⟩
    have hqx_ev : (fun z ↦ q z t) =ᶠ[𝓝 x] fun z ↦ -2 * ε * Wx (z, t) :=
      Eventually.mono (Ioi_mem_nhds hx) fun z hz ↦ hq_eq z t ⟨hz, ht.1⟩
    have hqxx_ev : (fun z ↦ deriv (fun r ↦ q r t) z) =ᶠ[𝓝 x]
        fun z ↦ -2 * ε * deriv (fun r ↦ Wx (r, t)) z :=
      Eventually.mono (Ioi_mem_nhds hx) fun z hz ↦ by
        have hzx : (fun r ↦ q r t) =ᶠ[𝓝 z] fun r ↦ -2 * ε * Wx (r, t) :=
          Eventually.mono (Ioi_mem_nhds hz) fun r hr ↦ hq_eq r t ⟨hr, ht.1⟩
        exact hzx.deriv_eq.trans ((hWx_x z ⟨hz, ht.1⟩).const_mul (-2 * ε)).deriv
    have hqt := (hWx_t.const_mul (-2 * ε)).congr_of_eventuallyEq hqt_ev
    have hqx := ((hWx_x x hxt).const_mul (-2 * ε)).congr_of_eventuallyEq hqx_ev
    have hqxx := (hWx_xx.const_mul (-2 * ε)).congr_of_eventuallyEq hqxx_ev
    refine ⟨hqt.differentiableAt.hasDerivAt, hqx.differentiableAt.hasDerivAt,
      hqxx.differentiableAt.hasDerivAt, ?_⟩
    rw [hqt.deriv, hqxx.deriv, hWx_pde]; ring

theorem robinHeatSolution_deriv_x_split {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε x t : ℝ}
    (hε : 0 < ε) (hx : 0 < x) (ht : 0 < t) :
    deriv (fun z ↦ robinHeatSolution k j u₀ u_b ε z t) x =
      deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z t) x +
        deriv (fun z ↦ boundaryLayerPotential ε (robinBoundaryDensity k j u₀ u_b ε) z t) x := by
  have hdx0 := (initialNeumannHeatSol_smooth_heat_and_neumann (k := k) (j := j) hu₀ hε).2.1 x t ht
  have hdx1 := (boundaryLayerPotential_smooth_and_heat hε
    (continuousOn_robinBoundaryDensity (k := k) (j := j) hu₀ hub hε)).2 x hx t ht
  rw [show (fun z ↦ robinHeatSolution k j u₀ u_b ε z t) = fun z ↦
    initialNeumannHeatSol k j u₀ ε z t +
      boundaryLayerPotential ε (robinBoundaryDensity k j u₀ u_b ε) z t from
    funext fun z ↦ robinHeatSolution_def k j u₀ u_b ε z t]
  exact deriv_add hdx0.2.1.differentiableAt hdx1.2.1.differentiableAt

private lemma exists_robinBoundaryDensity_bound {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b) {ε T : ℝ}
    (hε : 0 < ε) (hT : 0 ≤ T) :
    ∃ M_h ≥ 0, ∀ t ∈ Icc 0 T, |robinBoundaryDensity k j u₀ u_b ε t| ≤ M_h := by
  have hcont := continuousOn_robinBoundaryDensity (k := k) (j := j) hu₀ hub hε
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
    (hcont.norm.mono Icc_subset_Ici_self)
  exact ⟨‖robinBoundaryDensity k j u₀ u_b ε s₀‖, norm_nonneg _, fun t ht ↦ hs₀ ht⟩

/-- Uniform Hopf–Cole velocity bound on `(0, ∞) × (0, T]` via `heat_dirichlet_corner_nonneg`. -/
theorem robinHeatSolution_hopfColeVelocity_bound {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {ε T M_b : ℝ} (hε : 0 < ε) (hT : 0 < T) (hMb : 0 ≤ M_b)
    (hβ : ∀ t ∈ Icc 0 T, |shiftedBurgersVel k j (u_b t)| ≤ M_b) :
    ∀ x > 0, ∀ t ∈ Ioc 0 T,
      |hopfColeVelocity ε (robinHeatSolution k j u₀ u_b ε) x t| ≤ max (M₀ + |k|) M_b := by
  have hM₀ := hu₀.1
  let M : ℝ := max (M₀ + |k|) M_b
  have hM : 0 ≤ M := le_trans hMb (le_max_right _ _)
  let w := robinHeatSolution k j u₀ u_b ε
  let q : ℝ → ℝ → ℝ := fun x t ↦
    if x = 0 then shiftedBurgersVel k j (u_b t) * w 0 t
    else -2 * ε * deriv (fun z ↦ w z t) x
  obtain ⟨hq_cont, hq_pde⟩ := robinHeatSolution_q_continuous_and_pde hu₀ hub hε hT
  obtain ⟨Cw, Aw, hCw, hAw, hbw⟩ := robinHeatSolution_exp_growth (k := k) (j := j) hu₀ hub hε hT
  obtain ⟨C₀, A₀, hC₀, hA₀, hb0⟩ :=
    initialNeumannHeatSol_exp_growth (k := k) (j := j) hu₀ hε hT
  obtain ⟨Mh, hMh, hbh⟩ := exists_robinBoundaryDensity_bound (k := k) (j := j) hu₀ hub hε hT.le
  have hh_cont := continuousOn_robinBoundaryDensity (k := k) (j := j) hu₀ hub hε
  have hD_sign : ∀ sgn : ℝ, |sgn| = 1 → ∀ x ≥ 0, ∀ t ∈ Ioc 0 T,
      0 ≤ M * w x t - sgn * q x t := by
    intro sgn hsgn
    let D : ℝ → ℝ → ℝ := fun x t ↦ M * w x t - sgn * q x t
    refine heat_dirichlet_corner_nonneg hε hT ?_ ?_ ?_ ?_ ?_
    · exact ((continuousOn_const.mul ((continuousOn_robinHeatSolution hu₀ hub hε).mono
        (prod_mono_right fun _ (h : _ ∈ Ioc 0 T) ↦ h.1.le)))).sub
          (continuousOn_const.mul hq_cont)
    · intro x hx t ht
      exact heat_linear_comb_pde
        (Eventually.mono (Ioi_mem_nhds hx) fun z hz ↦
          ((robinHeatSolution_smooth_heat hu₀ hub hε).2 z hz t ht.1).2.1)
        (Eventually.mono (Ioi_mem_nhds hx) fun z hz ↦ (hq_pde z hz t ht).2.1)
        ((robinHeatSolution_smooth_heat hu₀ hub hε).2 x hx t ht.1) (hq_pde x hx t ht)
    · let C := M * Cw + ((M₀ + |k|) * C₀ + Mh)
      let A := max Aw A₀
      refine ⟨C, A, by positivity, le_max_of_le_left hAw.le, fun x hx t ht ↦ ?_⟩
      have hq_abs : |q x t| ≤ ((M₀ + |k|) * C₀ + Mh) * Real.exp (A₀ * x) := by
        dsimp only [q]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne']
        have h1 : 2 * ε * |deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z t) x| ≤
            (M₀ + |k|) * (C₀ * Real.exp (A₀ * x)) :=
          (initialNeumannHeatSol_deriv_x_bound hu₀ hε x ht.1).trans
            (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb0 x hx.le t ⟨ht.1.le, ht.2⟩))
              (add_nonneg hM₀ (abs_nonneg k)))
        have h2 : 2 * ε * |deriv (fun z ↦
              boundaryLayerPotential ε (robinBoundaryDensity k j u₀ u_b ε) z t) x| ≤
            Mh * Real.exp (A₀ * x) :=
          (boundaryLayerPotential_deriv_x_bound hε hT.le hh_cont hbh x hx t ht).trans
            (le_mul_of_one_le_right hMh (Real.one_le_exp (mul_nonneg hA₀.le hx.le)))
        rw [abs_mul, show |-2 * ε| = 2 * ε by
            rw [abs_mul, abs_neg, abs_two, abs_of_pos hε],
          robinHeatSolution_deriv_x_split hu₀ hub hε hx ht.1]
        have h3 := mul_le_mul_of_nonneg_left (abs_add_le
          (deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z t) x)
          (deriv (fun z ↦ boundaryLayerPotential ε (robinBoundaryDensity k j u₀ u_b ε) z t) x))
          (by positivity : 0 ≤ 2 * ε)
        linarith
      have hew : Real.exp (Aw * x) ≤ Real.exp (A * x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le)
      have he0 : Real.exp (A₀ * x) ≤ Real.exp (A * x) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le)
      calc |D x t| ≤ |M * w x t| + |sgn * q x t| := abs_sub _ _
        _ = M * |w x t| + |q x t| := by rw [abs_mul, abs_of_nonneg hM, abs_mul, hsgn, one_mul]
        _ ≤ M * (Cw * Real.exp (Aw * x)) + ((M₀ + |k|) * C₀ + Mh) * Real.exp (A₀ * x) :=
            add_le_add (mul_le_mul_of_nonneg_left (hbw x hx.le t ⟨ht.1.le, ht.2⟩) hM) hq_abs
        _ ≤ M * (Cw * Real.exp (A * x)) + ((M₀ + |k|) * C₀ + Mh) * Real.exp (A * x) :=
            add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hew hCw.le) hM)
              (mul_le_mul_of_nonneg_left he0 (by positivity))
        _ = C * Real.exp (A * x) := by dsimp only [C]; ring
    · intro t ht
      have hw0 := robinHeatSolution_nonneg (k := k) (j := j) hu₀ hub hε le_rfl ht.1.le
      have hfac : 0 ≤ M - sgn * shiftedBurgersVel k j (u_b t) := by
        have h1 : |sgn * shiftedBurgersVel k j (u_b t)| ≤ M := by
          rw [abs_mul, hsgn, one_mul]; exact (hβ t ⟨ht.1.le, ht.2⟩).trans (le_max_right _ _)
        linarith [(abs_le.mp h1).2]
      dsimp only [D, q]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact (mul_nonneg hfac hw0).trans_eq (by ring)
    · intro x hx η hη
      have hlim := tendsto_boundaryLayerPotential_deriv_x_t_zero hε hx hh_cont
      have h_bdy : Tendsto (fun t ↦ M * boundaryLayerPotential ε
            (robinBoundaryDensity k j u₀ u_b ε) x t + sgn * 2 * ε *
            deriv (fun z ↦ boundaryLayerPotential ε (robinBoundaryDensity k j u₀ u_b ε) z t) x)
          (𝓝[>] 0) (𝓝 0) := by
        simpa using (hlim.1.const_mul M).add (hlim.2.const_mul (sgn * 2 * ε))
      rw [Metric.tendsto_nhds] at h_bdy
      filter_upwards [h_bdy η hη, self_mem_nhdsWithin] with t ht_dist ht_pos
      rw [Real.dist_eq, sub_zero] at ht_dist
      have h_bdy_ge : -η ≤ M * boundaryLayerPotential ε
            (robinBoundaryDensity k j u₀ u_b ε) x t + sgn * 2 * ε *
            deriv (fun z ↦ boundaryLayerPotential ε (robinBoundaryDensity k j u₀ u_b ε) z t) x :=
        by linarith [(abs_lt.mp ht_dist).1]
      have hw0_pos := initialNeumannHeatSol_pos (k := k) (j := j) hu₀ hε x ht_pos.le
      have h_w0_bnd : 2 * ε * |deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z t) x| ≤
          M * initialNeumannHeatSol k j u₀ ε x t :=
        (initialNeumannHeatSol_deriv_x_bound hu₀ hε x ht_pos).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0_pos.le)
      have h_w0_ge : 0 ≤ M * initialNeumannHeatSol k j u₀ ε x t + sgn * 2 * ε *
          deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z t) x := by
        have h1 : |sgn * 2 * ε * deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z t) x| =
            2 * ε * |deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z t) x| := by
          rw [abs_mul, abs_mul, abs_mul, hsgn, one_mul, abs_two, abs_of_pos hε]
        linarith [(abs_le.mp (h1.symm ▸ h_w0_bnd)).1]
      have hD_eq : D x t = (M * initialNeumannHeatSol k j u₀ ε x t + sgn * 2 * ε *
            deriv (fun z ↦ initialNeumannHeatSol k j u₀ ε z t) x) +
          (M * boundaryLayerPotential ε (robinBoundaryDensity k j u₀ u_b ε) x t + sgn * 2 * ε *
            deriv (fun z ↦ boundaryLayerPotential ε (robinBoundaryDensity k j u₀ u_b ε) z t) x)
              := by
        dsimp only [D, q, w]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne',
          robinHeatSolution_deriv_x_split hu₀ hub hε hx ht_pos, robinHeatSolution_def]
        ring
      linarith
  intro x hx t ht
  have hw_pos := robinHeatSolution_pos (k := k) (j := j) hu₀ hub hε hx.le ht.1.le
  have h1 := hD_sign 1 (by simp) x hx.le t ht
  have h2 := hD_sign (-1) (by simp) x hx.le t ht
  dsimp only [q] at h1 h2; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne'] at h1 h2
  rw [hopfColeVelocity_def, abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform `ε`-independent strip bounds for `viscousLevelSetVelocity` and
`viscousLevelSetStress` on `(0, ∞) × (0, T]`. -/
theorem robinHeatSolution_viscousVelocity_strip_bound {k c M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {T : ℝ} (hT : 0 < T) :
    ∃ M_u ≥ 0, ∀ ε > 0, ∀ x > 0, ∀ t ∈ Ioc 0 T,
      |viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε) x t| ≤ M_u ∧
      |viscousLevelSetStress ε k c j (robinHeatSolution k j u₀ u_b ε) x t| ≤ |k| * M_u + |c| := by
  obtain ⟨M_b, hMb, hβ_bd⟩ := exists_shiftedBurgersVel_bound (k := k) (j := j) hub hT.le
  let M_u : ℝ := max (M₀ + |k|) M_b + |k|
  refine ⟨M_u, by linarith [le_max_right (M₀ + |k|) M_b, abs_nonneg k], fun ε hε x hx t ht ↦ ?_⟩
  have hv := robinHeatSolution_hopfColeVelocity_bound hu₀ hub hε hT hMb hβ_bd x hx t ht
  have hu_le : |viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε) x t| ≤ M_u := by
    rw [viscousLevelSetVelocity_def]
    calc |hopfColeVelocity ε (robinHeatSolution k j u₀ u_b ε) x t + (-1 : ℝ) ^ (j + 1) * k|
        ≤ |hopfColeVelocity ε (robinHeatSolution k j u₀ u_b ε) x t| +
            |(-1 : ℝ) ^ (j + 1) * k| := abs_add_le _ _
      _ ≤ max (M₀ + |k|) M_b + |k| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact add_le_add hv le_rfl
  refine ⟨hu_le, ?_⟩
  rw [viscousLevelSetStress_def, levelSetStress_def]
  calc |(-1 : ℝ) ^ (j + 1) * k *
          viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε) x t + c|
      ≤ |(-1 : ℝ) ^ (j + 1) * k *
          viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε) x t| + |c| :=
          abs_add_le _ _
    _ = |k| * |viscousLevelSetVelocity ε k j (robinHeatSolution k j u₀ u_b ε) x t| + |c| := by
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    _ ≤ |k| * M_u + |c| := by gcongr

/-- Packaged parabolic elastodynamics PDE, strict positivity, initial condition, Robin boundary
condition, level-set invariance, and joint boundary limits for `robinHeatSolution`. -/
theorem robinHeatSolution_parabolic_and_robinBC {k M₀ : ℝ} {j : ℕ} {u₀ u_b : ℝ → ℝ}
    (hu₀ : IsBoundedIntegrableInitial M₀ u₀) (hub : Continuous u_b)
    {ε c : ℝ} (hε : 0 < ε) :
    let wε := robinHeatSolution k j u₀ u_b ε
    let uε := viscousLevelSetVelocity ε k j wε
    let σε := viscousLevelSetStress ε k c j wε
    (∀ x ≥ 0, ∀ t ≥ 0, 0 < wε x t) ∧
    (∀ x ≥ 0, wε x 0 = initialHeatExtension k j u₀ ε x) ∧
    (∀ t > 0,
      HasDerivWithinAt (fun z ↦ wε z t)
        (-(shiftedBurgersVel k j (u_b t) / (2 * ε)) * wε 0 t) (Ici 0) 0 ∧
      2 * ε * derivWithin (fun z ↦ wε z t) (Ici 0) 0 +
        (u_b t - (-1 : ℝ) ^ (j + 1) * k) * wε 0 t = 0) ∧
    IsParabolicElastodynamicsSolution ε k quarterPlane uε σε ∧
    (∀ x t, riemannInvariantJ k j (uε x t) (σε x t) = c) ∧
    (∀ t₀ > 0,
      Tendsto (fun p : ℝ × ℝ ↦ uε p.1 p.2) (𝓝[quarterPlane] (0, t₀)) (𝓝 (u_b t₀)) ∧
      Tendsto (fun p : ℝ × ℝ ↦ σε p.1 p.2) (𝓝[quarterPlane] (0, t₀))
        (𝓝 (levelSetStress k c j (u_b t₀)))) := by
  intro wε uε σε
  have hw_smooth := robinHeatSolution_smooth_heat (k := k) (j := j) hu₀ hub hε
  refine ⟨fun x hx t ht ↦ robinHeatSolution_pos hu₀ hub hε hx ht,
    robinHeatSolution_initial k j u₀ u_b ε,
    robinHeatSolution_hasDerivWithinAt_zero hu₀ hub hε,
    (hopfCole_heat_to_viscousBurgers_and_parabolic isOpen_quarterPlane_vb
      (hw_smooth.1.of_le (by norm_num))
      (fun x t hxt ↦ robinHeatSolution_pos hu₀ hub hε hxt.1.le hxt.2.le)
      (fun x t hxt ↦ (hw_smooth.2 x hxt.1 t hxt.2).2.2.2)).2,
    fun x t ↦ (riemannInvariantJ_eq_iff_levelSetStress k c j _ _).mpr rfl,
    fun t₀ ht₀ ↦ ?_⟩
  have hw0_pos := robinHeatSolution_pos (k := k) (j := j) hu₀ hub hε le_rfl ht₀.le
  have hw_lim : Tendsto (fun p : ℝ × ℝ ↦ wε p.1 p.2) (𝓝[quarterPlane] (0, t₀)) (𝓝 (wε 0 t₀)) :=
    (continuousOn_robinHeatSolution hu₀ hub hε (0, t₀) ⟨le_rfl, ht₀.le⟩).tendsto.mono_left
      (nhdsWithin_mono (0, t₀) fun p hp ↦
        let ⟨hx, ht⟩ := mem_quarterPlane_iff.mp hp; ⟨hx.le, ht.le⟩)
  have hnum_lim : Tendsto (fun p : ℝ × ℝ ↦ -2 * ε * deriv (fun z ↦ wε z p.2) p.1)
      (𝓝[quarterPlane] (0, t₀)) (𝓝 (shiftedBurgersVel k j (u_b t₀) * wε 0 t₀)) := by
    have h1 := (tendsto_robinHeatSolution_deriv_x_joint (k := k) (j := j)
      hu₀ hub hε ht₀).neg.add_const (shiftedBurgersVel k j (u_b t₀) * wε 0 t₀)
    rw [neg_zero, zero_add] at h1
    exact h1.congr (fun p ↦ by ring)
  have hu_lim : Tendsto (fun p : ℝ × ℝ ↦ uε p.1 p.2) (𝓝[quarterPlane] (0, t₀)) (𝓝 (u_b t₀)) := by
    have hq := (hnum_lim.div hw_lim hw0_pos.ne').add_const ((-1 : ℝ) ^ (j + 1) * k)
    rw [mul_div_cancel_right₀ _ hw0_pos.ne', shiftedBurgersVel_def, sub_add_cancel] at hq
    exact hq.congr (fun p ↦ by
      simp only [Pi.div_apply, uε, viscousLevelSetVelocity_def, hopfColeVelocity_def])
  exact ⟨hu_lim, (continuous_levelSetStress k c j).continuousAt.tendsto.comp hu_lim⟩

end Papers.arxiv_2408_08748
