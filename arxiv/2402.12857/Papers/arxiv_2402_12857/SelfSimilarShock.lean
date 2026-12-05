module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Kunik, Adrian Kolb, Siegfried
   Müller, Ferdinand Thein, "Radially symmetric solutions of the ultra-relativistic Euler
   equations in several space dimensions", arXiv:2402.12857 (v1),
   https://arxiv.org/abs/2402.12857. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12857.Defs
public import Papers.arxiv_2402_12857.RadialReduction
public import Papers.arxiv_2402_12857.SelfSimilarODE
import Mathlib.Topology.Order.IntermediateValue

/-!
# Self-Similar Three-Shock Solutions and Benchmark Initial Data

This module formalizes the self-similar three-shock curve `V_0(ϑ)`, uniqueness and explicit
initial-data bounds for the shock ray `ϑ̃`, algebraic Rankine-Hugoniot and entropy admissibility
conditions for 3-shocks, piecewise self-similar shock solutions of the radial and
multi-dimensional ultra-relativistic Euler equations, and multi-dimensional radial benchmark
initial-data identities from Section 4.2 and Appendix A of Kunik, Kolb, Müller, and Thein
(`arXiv:2402.12857v1`), under standard Lean axioms.

## Main declarations

* `shockCurveV0`, `shockCurveV0Inv`, `shockCurveV0Equiv`, `strictAntiOn_shockCurveV0`: the
  shock locus `V_0(ϑ) = 3 / (2ϑ) - ϑ / 2`, its explicit inverse `V_0⁻¹(v) = √(v² + 3) - v`, and
  the order-reversing bijection `[√3, 3] ≃ [-1, 0]`.
* `shockCurveV0_lt_denomRootNeg`: algebraic comparison `V_0(ϑ) < V̄₂(ϑ)` for `ϑ > √3`.
* `existsUnique_shockTheta`, `shockTheta`, `shockTheta_bounds`: existence and uniqueness of the
  shock ray `ϑ̃ ∈ (√3, min(3, ϑ_max))` solving `V(ϑ̃) = V_0(ϑ̃)` and explicit initial-data
  bounds `√3 < ϑ̃ < √(v₀² + 3) - v₀ < 3` for `d ∈ {2, 3}` and `v₀ ∈ (-1, 0)`.
* `threeShockSpeed`, `threeShockVelPlus`, `threeShockPresPlus`, `threeShockPresMinus`,
  `isEntropyAdmissibleShock_threeShock_iff`, `threeShock_isEntropyAdmissibleShock`: shock speed
  `s̃ = 1 / ϑ̃`, ahead and behind shock states `(p_+, v_+)` and `(p_-, 0)`, algebraic equivalence
  with Rankine-Hugoniot and velocity entropy conditions, and admissibility of the 3-shock.
* `example1Pressure`, `example1Velocity`, `example1_inner_isClassicalRadialEulerOn`,
  `example1_inner_isClassicalEulerSolutionOn`, `example1_outer_isClassicalRadialEulerOn`,
  `example1_outer_isClassicalEulerSolutionOn`, `example1_shock_admissible`: piecewise
  self-similar shock solution on the inner stationary cone and outer self-similar cone.
* `benchmark1VelocityInit`, `benchmark2VelocityInit`: concrete initial-data instantiations and
  multi-dimensional radial field identities for Benchmarks 1–5.

## Source correspondence

* `appendix.tex` `\eqref{ineqv2}` (lines 65–73): `shockCurveV0_lt_denomRootNeg`.
* `appendix.tex` `\eqref{uniqueshock}`, `\eqref{varthetabound}` (lines 74–108) and `num_res.tex`
  `\eqref{vvalue}` (lines 193–200): `shockCurveV0`, `shockCurveV0Inv`, `shockCurveV0Equiv`,
  `strictAntiOn_shockCurveV0`, `existsUnique_shockTheta`, `shockTheta`, `shockTheta_bounds`.
* `num_res.tex` `\eqref{pplus}`, `\eqref{ungl}`, `\eqref{shockvalues}` (lines 166–209):
  `threeShockSpeed`, `threeShockVelPlus`, `threeShockPresPlus`, `threeShockPresMinus`,
  `threeShockSpeed_mem_Ioo`, `threeShockPres_bounds`, `threeShockVelPlus_mem_Ioo`,
  `isEntropyAdmissibleShock_threeShock_iff`, `threeShock_isEntropyAdmissibleShock`.
* `num_res.tex` Example 1–5 (lines 154–220, 307–582): `example1Pressure`, `example1Velocity`,
  `example1_inner_isClassicalRadialEulerOn`, `example1_inner_isClassicalEulerSolutionOn`,
  `example1_outer_isClassicalRadialEulerOn`, `example1_outer_isClassicalEulerSolutionOn`,
  `example1_shock_admissible`, `benchmark1VelocityInit`, `benchmark2VelocityInit`, and radial
  benchmark field identities for `benchmark1Initial`–`benchmark5Initial`.
-/

public section

namespace Papers.arxiv_2402_12857

open Set Filter
open scoped Topology

/-! ### 1. Shock curve `V_0` and its bijection on `[√3, 3] ≃ [-1, 0]` -/

private lemma sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private lemma one_lt_sqrt_three : (1 : ℝ) < Real.sqrt 3 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
private lemma sqrt_three_lt_three : Real.sqrt 3 < 3 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Self-similar 3-shock velocity curve `V_0(ϑ) = 3 / (2ϑ) - ϑ / 2`. -/
noncomputable def shockCurveV0 (ϑ : ℝ) : ℝ := 3 / (2 * ϑ) - ϑ / 2
lemma shockCurveV0_def : shockCurveV0 = fun ϑ ↦ 3 / (2 * ϑ) - ϑ / 2 := by rfl
@[simp] lemma shockCurveV0_apply (ϑ : ℝ) : shockCurveV0 ϑ = 3 / (2 * ϑ) - ϑ / 2 := by rfl

/-- Explicit inverse `V_0⁻¹(v) = √(v² + 3) - v` of the 3-shock velocity curve on `[-1, 0]`. -/
noncomputable def shockCurveV0Inv (v : ℝ) : ℝ := Real.sqrt (v ^ 2 + 3) - v
lemma shockCurveV0Inv_def : shockCurveV0Inv = fun v ↦ Real.sqrt (v ^ 2 + 3) - v := by rfl
@[simp] lemma shockCurveV0Inv_apply (v : ℝ) :
    shockCurveV0Inv v = Real.sqrt (v ^ 2 + 3) - v := by rfl

/-- Endpoint values `V_0(√3) = 0`, `V_0(3) = -1`, `V_0⁻¹(0) = √3`, and `V_0⁻¹(-1) = 3`. -/
theorem shockCurveV0_sqrt_three : shockCurveV0 (Real.sqrt 3) = 0 := by
  rw [shockCurveV0_apply]; field_simp [sqrt_three_pos.ne']
  linear_combination -Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
theorem shockCurveV0_three : shockCurveV0 3 = -1 := by rw [shockCurveV0_apply]; norm_num
theorem shockCurveV0Inv_zero : shockCurveV0Inv 0 = Real.sqrt 3 := by simp [shockCurveV0Inv_apply]
theorem shockCurveV0Inv_neg_one : shockCurveV0Inv (-1) = 3 := by
  rw [shockCurveV0Inv_apply, show (-1 : ℝ) ^ 2 + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- `shockCurveV0Inv v` is strictly positive for every `v : ℝ`. -/
theorem shockCurveV0Inv_pos (v : ℝ) : 0 < shockCurveV0Inv v := by
  have hlt : v < Real.sqrt (v ^ 2 + 3) :=
    calc v ≤ |v| := le_abs_self v
      _ = Real.sqrt (v ^ 2) := (Real.sqrt_sq_eq_abs v).symm
      _ < Real.sqrt (v ^ 2 + 3) := Real.sqrt_lt_sqrt (sq_nonneg v) (by linarith)
  rw [shockCurveV0Inv_apply]; linarith

/-- `shockCurveV0` is strictly decreasing and continuous on `(0, ∞)`. -/
theorem strictAntiOn_shockCurveV0 : StrictAntiOn shockCurveV0 (Ioi 0) := by
  intro ϑ₁ hϑ₁ ϑ₂ hϑ₂ hlt
  have h1 : 0 < ϑ₁ := mem_Ioi.mp hϑ₁; have h2 : 0 < ϑ₂ := mem_Ioi.mp hϑ₂
  rw [shockCurveV0_apply, shockCurveV0_apply]
  linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3) (by positivity)
    (by linarith : 2 * ϑ₁ < 2 * ϑ₂)]

theorem continuousOn_shockCurveV0 : ContinuousOn shockCurveV0 (Ioi 0) := by
  rw [shockCurveV0_def]
  exact (continuousOn_const.div (continuousOn_id.const_mul 2)
    fun ϑ hϑ ↦ by dsimp; linarith [mem_Ioi.mp hϑ]).sub (continuousOn_id.div_const 2)

/-- Left- and right-inverse identities `V_0(V_0⁻¹(v)) = v` and `V_0⁻¹(V_0(ϑ)) = ϑ` (`ϑ > 0`). -/
theorem shockCurveV0_shockCurveV0Inv (v : ℝ) : shockCurveV0 (shockCurveV0Inv v) = v := by
  have hsq : Real.sqrt (v ^ 2 + 3) ^ 2 = v ^ 2 + 3 := Real.sq_sqrt (by positivity)
  have hne : Real.sqrt (v ^ 2 + 3) - v ≠ 0 := by
    simpa [shockCurveV0Inv_apply] using (shockCurveV0Inv_pos v).ne'
  rw [shockCurveV0_apply, shockCurveV0Inv_apply]; field_simp [hne]; linear_combination -hsq

theorem shockCurveV0Inv_shockCurveV0 {ϑ : ℝ} (hϑ : 0 < ϑ) :
    shockCurveV0Inv (shockCurveV0 ϑ) = ϑ := by
  have hid : (3 / (2 * ϑ) - ϑ / 2) ^ 2 + 3 = (3 / (2 * ϑ) + ϑ / 2) ^ 2 := by
    field_simp [hϑ.ne']; ring
  rw [shockCurveV0Inv_apply, shockCurveV0_apply, hid, Real.sqrt_sq (by positivity)]; ring

/-- `shockCurveV0` maps `[√3, 3]` into `[-1, 0]` and `(√3, 3)` into `(-1, 0)`. -/
theorem shockCurveV0_mem_Icc {ϑ : ℝ} (hϑ : ϑ ∈ Icc (Real.sqrt 3) 3) :
    shockCurveV0 ϑ ∈ Icc (-1) 0 := by
  have hanti := strictAntiOn_shockCurveV0.antitoneOn
  have hϑ_pos : 0 < ϑ := sqrt_three_pos.trans_le hϑ.1
  exact ⟨shockCurveV0_three ▸ hanti (mem_Ioi.mpr hϑ_pos) (mem_Ioi.mpr (by norm_num)) hϑ.2,
    shockCurveV0_sqrt_three ▸ hanti (mem_Ioi.mpr sqrt_three_pos) (mem_Ioi.mpr hϑ_pos) hϑ.1⟩

theorem shockCurveV0_mem_Ioo {ϑ : ℝ} (hϑ : ϑ ∈ Ioo (Real.sqrt 3) 3) :
    shockCurveV0 ϑ ∈ Ioo (-1) 0 := by
  have hϑ_pos : 0 < ϑ := sqrt_three_pos.trans hϑ.1
  exact ⟨shockCurveV0_three ▸
      strictAntiOn_shockCurveV0 (mem_Ioi.mpr hϑ_pos) (mem_Ioi.mpr (by norm_num)) hϑ.2,
    shockCurveV0_sqrt_three ▸
      strictAntiOn_shockCurveV0 (mem_Ioi.mpr sqrt_three_pos) (mem_Ioi.mpr hϑ_pos) hϑ.1⟩

/-- `shockCurveV0Inv` maps `[-1, 0]` into `[√3, 3]` and `(-1, 0)` into `(√3, 3)`. -/
theorem shockCurveV0Inv_mem_Icc {v : ℝ} (hv : v ∈ Icc (-1) 0) :
    shockCurveV0Inv v ∈ Icc (Real.sqrt 3) 3 := by
  have hpos := shockCurveV0Inv_pos v; have hv_eq := shockCurveV0_shockCurveV0Inv v
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    have := strictAntiOn_shockCurveV0 (mem_Ioi.mpr hpos) (mem_Ioi.mpr sqrt_three_pos) hlt
    rw [hv_eq, shockCurveV0_sqrt_three] at this; linarith [hv.2]
  · by_contra hgt; push Not at hgt
    have := strictAntiOn_shockCurveV0 (mem_Ioi.mpr (by norm_num)) (mem_Ioi.mpr hpos) hgt
    rw [hv_eq, shockCurveV0_three] at this; linarith [hv.1]

theorem shockCurveV0Inv_mem_Ioo {v : ℝ} (hv : v ∈ Ioo (-1) 0) :
    shockCurveV0Inv v ∈ Ioo (Real.sqrt 3) 3 := by
  have hpos := shockCurveV0Inv_pos v; have hv_eq := shockCurveV0_shockCurveV0Inv v
  have hanti := strictAntiOn_shockCurveV0.antitoneOn
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have := hanti (mem_Ioi.mpr hpos) (mem_Ioi.mpr sqrt_three_pos) hle
    rw [hv_eq, shockCurveV0_sqrt_three] at this; linarith [hv.2]
  · by_contra hge; push Not at hge
    have := hanti (mem_Ioi.mpr (by norm_num)) (mem_Ioi.mpr hpos) hge
    rw [hv_eq, shockCurveV0_three] at this; linarith [hv.1]

/-- Bundled bijection `V_0 : [√3, 3] ≃ [-1, 0]` with inverse `V_0⁻¹(v) = √(v² + 3) - v`. -/
noncomputable def shockCurveV0Equiv : Icc (Real.sqrt 3) 3 ≃ Icc (-1 : ℝ) 0 where
  toFun ϑ := ⟨shockCurveV0 ϑ.1, shockCurveV0_mem_Icc ϑ.2⟩
  invFun v := ⟨shockCurveV0Inv v.1, shockCurveV0Inv_mem_Icc v.2⟩
  left_inv ϑ := Subtype.ext (shockCurveV0Inv_shockCurveV0 (sqrt_three_pos.trans_le ϑ.2.1))
  right_inv v := Subtype.ext (shockCurveV0_shockCurveV0Inv v.1)

@[simp] lemma shockCurveV0Equiv_apply_coe (ϑ : Icc (Real.sqrt 3) 3) :
    (shockCurveV0Equiv ϑ : ℝ) = shockCurveV0 ϑ.1 := by rfl
@[simp] lemma shockCurveV0Equiv_symm_apply_coe (v : Icc (-1 : ℝ) 0) :
    (shockCurveV0Equiv.symm v : ℝ) = shockCurveV0Inv v.1 := by rfl

/-! ### 2. Comparison of `V_0` with the negative denominator root branch `\eqref{ineqv2}` -/

/-- For all `ϑ > √3`, the 3-shock curve lies strictly below the negative root branch `V̄₂(ϑ)`:
`V_0(ϑ) < -(ϑ - √3) / (√3 ϑ - 1)`. -/
theorem shockCurveV0_lt_denomRootNeg {ϑ : ℝ} (hϑ : Real.sqrt 3 < ϑ) :
    shockCurveV0 ϑ < denomRootNeg ϑ := by
  have hϑ_pos : 0 < ϑ := sqrt_three_pos.trans hϑ
  have hden : 0 < Real.sqrt 3 * ϑ - 1 := by nlinarith [one_lt_sqrt_three]
  have hv0_eq : shockCurveV0 ϑ = (3 - ϑ ^ 2) / (2 * ϑ) := by
    rw [shockCurveV0_apply]; field_simp [hϑ_pos.ne']
  have hid : denomRootNeg ϑ - shockCurveV0 ϑ =
      Real.sqrt 3 * (ϑ - Real.sqrt 3) * (ϑ ^ 2 - 1) / ((Real.sqrt 3 * ϑ - 1) * (2 * ϑ)) := by
    rw [denomRootNeg_apply, hv0_eq, div_sub_div _ _ hden.ne' (by positivity)]
    congr 1; linear_combination (ϑ ^ 2 - 1) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hϑ_gt1 : 1 < ϑ := one_lt_sqrt_three.trans hϑ
  have hnum_pos : 0 < Real.sqrt 3 * (ϑ - Real.sqrt 3) * (ϑ ^ 2 - 1) :=
    mul_pos (mul_pos sqrt_three_pos (sub_pos.mpr hϑ)) (by nlinarith)
  linarith [show 0 < denomRootNeg ϑ - shockCurveV0 ϑ from hid ▸ div_pos hnum_pos (by positivity)]

/-! ### 3. Unique shock ray `ϑ̃` and explicit initial-data bounds -/

/-- Any two solutions of `V(ϑ) = V_0(ϑ)` in `(0, ϑ_max)` coincide by strict monotonicity of `V`
and strict antitonicity of `V_0`. -/
theorem shockTheta_unique_on_Ioo {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ ϑ₁ ϑ₂ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0)
    (hϑ₁ : ϑ₁ ∈ Ioo 0 (laiThetaMax d v₀)) (hϑ₂ : ϑ₂ ∈ Ioo 0 (laiThetaMax d v₀))
    (heq₁ : laiMaxVelSol d v₀ ϑ₁ = shockCurveV0 ϑ₁)
    (heq₂ : laiMaxVelSol d v₀ ϑ₂ = shockCurveV0 ϑ₂) : ϑ₁ = ϑ₂ := by
  rcases lt_trichotomy ϑ₁ ϑ₂ with hlt | rfl | hgt
  · have hV := strictMonoOn_laiMaxVelSol hd hv₀ ⟨hϑ₁.1.le, hϑ₁.2⟩ ⟨hϑ₂.1.le, hϑ₂.2⟩ hlt
    have hV0 := strictAntiOn_shockCurveV0 (mem_Ioi.mpr hϑ₁.1) (mem_Ioi.mpr hϑ₂.1) hlt
    linarith
  · rfl
  · have hV := strictMonoOn_laiMaxVelSol hd hv₀ ⟨hϑ₂.1.le, hϑ₂.2⟩ ⟨hϑ₁.1.le, hϑ₁.2⟩ hgt
    have hV0 := strictAntiOn_shockCurveV0 (mem_Ioi.mpr hϑ₂.1) (mem_Ioi.mpr hϑ₁.1) hgt
    linarith

/-- Existence and uniqueness of the self-similar shock ray `ϑ̃ ∈ (√3, min(3, ϑ_max))` solving
`V(ϑ̃) = V_0(ϑ̃)` for `d ∈ {2, 3}` and `v₀ ∈ (-1, 0)`. -/
theorem existsUnique_shockTheta {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    ∃! ϑ ∈ Ioo (Real.sqrt 3) (min 3 (laiThetaMax d v₀)),
      laiMaxVelSol d v₀ ϑ = shockCurveV0 ϑ := by
  set ϑMax := laiThetaMax d v₀; set V := laiMaxVelSol d v₀
  have hs3_lt : Real.sqrt 3 < ϑMax := laiThetaMax_gt_sqrt_three hd hv₀
  let g : ℝ → ℝ := fun ϑ ↦ V ϑ - shockCurveV0 ϑ
  have hg_s3 : g (Real.sqrt 3) < 0 := by
    dsimp [g]; rw [shockCurveV0_sqrt_three, sub_zero]
    exact (laiMaxVelSol_mem_Ioo hd hv₀ ⟨sqrt_three_pos.le, hs3_lt⟩).2
  have hex : ∃ ϑ ∈ Ioo (Real.sqrt 3) (min 3 ϑMax), g ϑ = 0 := by
    rcases lt_or_ge 3 ϑMax with h3 | h3
    · have hg_3 : 0 < g 3 := by
        dsimp [g]; rw [shockCurveV0_three]
        linarith [(laiMaxVelSol_mem_Ioo hd hv₀ ⟨by norm_num, h3⟩).1]
      have hg_cont : ContinuousOn g (Icc (Real.sqrt 3) 3) :=
        ((continuousOn_laiMaxVelSol hd hv₀).mono fun _ (h : _ ∈ Icc _ _) ↦
          ⟨sqrt_three_pos.le.trans h.1, h.2.trans_lt h3⟩).sub
          (continuousOn_shockCurveV0.mono fun _ (h : _ ∈ Icc _ _) ↦
            mem_Ioi.mpr (sqrt_three_pos.trans_le h.1))
      obtain ⟨ϑ, hϑ_mem, hϑ_eq⟩ :=
        intermediate_value_Ioo sqrt_three_lt_three.le hg_cont ⟨hg_s3, hg_3⟩
      have hmin : min 3 ϑMax = 3 := min_eq_left h3.le
      exact ⟨ϑ, ⟨hϑ_mem.1, hmin.symm ▸ hϑ_mem.2⟩, hϑ_eq⟩
    · have hlim_V0 : Tendsto shockCurveV0 (𝓝[<] ϑMax) (𝓝 (shockCurveV0 ϑMax)) :=
        (continuousOn_shockCurveV0.continuousAt
          (Ioi_mem_nhds (sqrt_three_pos.trans hs3_lt))).tendsto.mono_left nhdsWithin_le_nhds
      have hlim_g : Tendsto g (𝓝[<] ϑMax) (𝓝 (denomRootNeg ϑMax - shockCurveV0 ϑMax)) :=
        (laiMaxVelSol_tendsto_thetaMax hd hv₀).sub hlim_V0
      have hev : ∀ᶠ b in 𝓝[<] ϑMax, b ∈ Ioo (Real.sqrt 3) ϑMax ∧ 0 < g b :=
        Filter.inter_mem (Ioo_mem_nhdsLT hs3_lt)
          (hlim_g.eventually (Ioi_mem_nhds (sub_pos.mpr (shockCurveV0_lt_denomRootNeg hs3_lt))))
      obtain ⟨b, hb_ioo, hb_pos⟩ := hev.exists
      have hg_cont : ContinuousOn g (Icc (Real.sqrt 3) b) :=
        ((continuousOn_laiMaxVelSol hd hv₀).mono fun _ (h : _ ∈ Icc _ _) ↦
          ⟨sqrt_three_pos.le.trans h.1, h.2.trans_lt hb_ioo.2⟩).sub
          (continuousOn_shockCurveV0.mono fun _ (h : _ ∈ Icc _ _) ↦
            mem_Ioi.mpr (sqrt_three_pos.trans_le h.1))
      obtain ⟨ϑ, hϑ_mem, hϑ_eq⟩ :=
        intermediate_value_Ioo hb_ioo.1.le hg_cont ⟨hg_s3, hb_pos⟩
      have hmin : min 3 ϑMax = ϑMax := min_eq_right h3
      exact ⟨ϑ, ⟨hϑ_mem.1, hmin.symm ▸ hϑ_mem.2.trans hb_ioo.2⟩, hϑ_eq⟩
  obtain ⟨ϑ, hϑ_mem, hϑ_eq⟩ := hex
  refine ⟨ϑ, ⟨hϑ_mem, sub_eq_zero.mp hϑ_eq⟩, fun ϑ' ⟨hϑ'_mem, hϑ'_eq⟩ ↦ ?_⟩
  exact shockTheta_unique_on_Ioo hd hv₀
    ⟨sqrt_three_pos.trans hϑ'_mem.1, lt_of_lt_of_le hϑ'_mem.2 (min_le_right _ _)⟩
    ⟨sqrt_three_pos.trans hϑ_mem.1, lt_of_lt_of_le hϑ_mem.2 (min_le_right _ _)⟩
    hϑ'_eq (sub_eq_zero.mp hϑ_eq)

/-- Unique self-similar shock ray `ϑ̃ ∈ (√3, min(3, ϑ_max))` solving `V(ϑ̃) = V_0(ϑ̃)`. -/
noncomputable def shockTheta (d : ℕ) (v₀ : ℝ) : ℝ :=
  Classical.epsilon fun ϑ ↦
    ϑ ∈ Ioo (Real.sqrt 3) (min 3 (laiThetaMax d v₀)) ∧
      laiMaxVelSol d v₀ ϑ = shockCurveV0 ϑ

lemma shockTheta_def :
    shockTheta = fun d v₀ ↦ Classical.epsilon fun ϑ ↦
      ϑ ∈ Ioo (Real.sqrt 3) (min 3 (laiThetaMax d v₀)) ∧
        laiMaxVelSol d v₀ ϑ = shockCurveV0 ϑ := by rfl

lemma shockTheta_apply (d : ℕ) (v₀ : ℝ) :
    shockTheta d v₀ = Classical.epsilon fun ϑ ↦
      ϑ ∈ Ioo (Real.sqrt 3) (min 3 (laiThetaMax d v₀)) ∧
        laiMaxVelSol d v₀ ϑ = shockCurveV0 ϑ := by rfl

private lemma shockTheta_spec {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    shockTheta d v₀ ∈ Ioo (Real.sqrt 3) (min 3 (laiThetaMax d v₀)) ∧
      laiMaxVelSol d v₀ (shockTheta d v₀) = shockCurveV0 (shockTheta d v₀) := by
  obtain ⟨ϑ, hϑ, _⟩ := existsUnique_shockTheta hd hv₀
  have hex : ∃ ϑ, ϑ ∈ Ioo (Real.sqrt 3) (min 3 (laiThetaMax d v₀)) ∧
      laiMaxVelSol d v₀ ϑ = shockCurveV0 ϑ := ⟨ϑ, hϑ⟩
  exact Classical.epsilon_spec hex

/-- Membership, defining equation, interval bounds, and uniqueness characterization of
`shockTheta`. -/
theorem shockTheta_mem_Ioo {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    shockTheta d v₀ ∈ Ioo (Real.sqrt 3) (min 3 (laiThetaMax d v₀)) :=
  (shockTheta_spec hd hv₀).1

theorem laiMaxVelSol_shockTheta {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    laiMaxVelSol d v₀ (shockTheta d v₀) = shockCurveV0 (shockTheta d v₀) :=
  (shockTheta_spec hd hv₀).2

theorem sqrt_three_lt_shockTheta {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) : Real.sqrt 3 < shockTheta d v₀ :=
  (shockTheta_mem_Ioo hd hv₀).1

theorem shockTheta_lt_three {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) : shockTheta d v₀ < 3 :=
  lt_of_lt_of_le (shockTheta_mem_Ioo hd hv₀).2 (min_le_left _ _)

theorem shockTheta_lt_laiThetaMax {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) : shockTheta d v₀ < laiThetaMax d v₀ :=
  lt_of_lt_of_le (shockTheta_mem_Ioo hd hv₀).2 (min_le_right _ _)

theorem shockTheta_eq_of_eq {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ ϑ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) (hϑ : ϑ ∈ Ioo 0 (laiThetaMax d v₀))
    (heq : laiMaxVelSol d v₀ ϑ = shockCurveV0 ϑ) : shockTheta d v₀ = ϑ :=
  shockTheta_unique_on_Ioo hd hv₀
    ⟨sqrt_three_pos.trans (sqrt_three_lt_shockTheta hd hv₀), shockTheta_lt_laiThetaMax hd hv₀⟩
    hϑ (laiMaxVelSol_shockTheta hd hv₀) heq

/-- Explicit initial-data bounds `\eqref{varthetabound}` on the shock ray `ϑ̃`:
`√3 < ϑ̃ < √(v₀² + 3) - v₀ < 3`. -/
theorem shockTheta_bounds {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    Real.sqrt 3 < shockTheta d v₀ ∧ shockTheta d v₀ < shockCurveV0Inv v₀ ∧
      shockCurveV0Inv v₀ < 3 := by
  have hs3 : Real.sqrt 3 < shockTheta d v₀ := sqrt_three_lt_shockTheta hd hv₀
  have hϑ_pos : 0 < shockTheta d v₀ := sqrt_three_pos.trans hs3
  have hϑ_max : shockTheta d v₀ < laiThetaMax d v₀ := shockTheta_lt_laiThetaMax hd hv₀
  have hV_gt : shockCurveV0 (shockCurveV0Inv v₀) < shockCurveV0 (shockTheta d v₀) := by
    rw [shockCurveV0_shockCurveV0Inv v₀, ← laiMaxVelSol_shockTheta hd hv₀]
    simpa only [laiMaxVelSol_zero] using
      strictMonoOn_laiMaxVelSol hd hv₀ ⟨le_rfl, laiThetaMax_pos hd hv₀⟩ ⟨hϑ_pos.le, hϑ_max⟩ hϑ_pos
  have hlt_inv : shockTheta d v₀ < shockCurveV0Inv v₀ := by
    by_contra hge; push Not at hge
    have := strictAntiOn_shockCurveV0.antitoneOn
      (mem_Ioi.mpr (shockCurveV0Inv_pos v₀)) (mem_Ioi.mpr hϑ_pos) hge
    linarith
  exact ⟨hs3, hlt_inv, (shockCurveV0Inv_mem_Ioo hv₀).2⟩

/-! ### 4. Shock speed, states `\eqref{shockvalues}`, and Rankine-Hugoniot + entropy equivalence -/

/-- Constant 3-shock propagation speed `s̃ = 1 / ϑ̃`. -/
noncomputable def threeShockSpeed (d : ℕ) (v₀ : ℝ) : ℝ := 1 / shockTheta d v₀
lemma threeShockSpeed_def : threeShockSpeed = fun d v₀ ↦ 1 / shockTheta d v₀ := by rfl
@[simp] lemma threeShockSpeed_apply (d : ℕ) (v₀ : ℝ) :
    threeShockSpeed d v₀ = 1 / shockTheta d v₀ := by rfl

/-- Bounded radial three-velocity `v_+ = V(ϑ̃)` ahead of the 3-shock. -/
noncomputable def threeShockVelPlus (d : ℕ) (v₀ : ℝ) : ℝ := laiMaxVelSol d v₀ (shockTheta d v₀)
lemma threeShockVelPlus_def :
    threeShockVelPlus = fun d v₀ ↦ laiMaxVelSol d v₀ (shockTheta d v₀) := by rfl
@[simp] lemma threeShockVelPlus_apply (d : ℕ) (v₀ : ℝ) :
    threeShockVelPlus d v₀ = laiMaxVelSol d v₀ (shockTheta d v₀) := by rfl

/-- Pressure `p_+ = P(ϑ̃)` ahead of the 3-shock. -/
noncomputable def threeShockPresPlus (d : ℕ) (v₀ : ℝ) : ℝ := laiMaxPresSol d v₀ (shockTheta d v₀)
lemma threeShockPresPlus_def :
    threeShockPresPlus = fun d v₀ ↦ laiMaxPresSol d v₀ (shockTheta d v₀) := by rfl
@[simp] lemma threeShockPresPlus_apply (d : ℕ) (v₀ : ℝ) :
    threeShockPresPlus d v₀ = laiMaxPresSol d v₀ (shockTheta d v₀) := by rfl

/-- Inner stationary plateau pressure `p_- = p_+ · 3(1 - s̃²) / (9s̃² - 1)` behind the 3-shock. -/
noncomputable def threeShockPresMinus (d : ℕ) (v₀ : ℝ) : ℝ :=
  threeShockPresPlus d v₀ * (3 * (1 - threeShockSpeed d v₀ ^ 2)) /
    (9 * threeShockSpeed d v₀ ^ 2 - 1)
lemma threeShockPresMinus_def :
    threeShockPresMinus = fun d v₀ ↦ threeShockPresPlus d v₀ *
      (3 * (1 - threeShockSpeed d v₀ ^ 2)) / (9 * threeShockSpeed d v₀ ^ 2 - 1) := by rfl
@[simp] lemma threeShockPresMinus_apply (d : ℕ) (v₀ : ℝ) :
    threeShockPresMinus d v₀ = threeShockPresPlus d v₀ *
      (3 * (1 - threeShockSpeed d v₀ ^ 2)) / (9 * threeShockSpeed d v₀ ^ 2 - 1) := by rfl

/-- Subluminal shock speed bounds `1 / 3 < s̃ < 1 / √3` (`\eqref{ungl}`). -/
theorem threeShockSpeed_mem_Ioo {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    1 / 3 < threeShockSpeed d v₀ ∧ threeShockSpeed d v₀ < 1 / Real.sqrt 3 := by
  rw [threeShockSpeed_apply]
  exact ⟨one_div_lt_one_div_of_lt (sqrt_three_pos.trans (sqrt_three_lt_shockTheta hd hv₀))
      (shockTheta_lt_three hd hv₀),
    one_div_lt_one_div_of_lt sqrt_three_pos (sqrt_three_lt_shockTheta hd hv₀)⟩

theorem threeShockSpeed_pos {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) : 0 < threeShockSpeed d v₀ :=
  lt_trans (by norm_num) (threeShockSpeed_mem_Ioo hd hv₀).1

private lemma speed_interval_algebra {s : ℝ} (hs1 : 1 / 3 < s) (hs2 : s < 1 / Real.sqrt 3) :
    0 < 9 * s ^ 2 - 1 ∧ 0 < 1 - s ^ 2 ∧ 9 * s ^ 2 - 1 < 3 * (1 - s ^ 2) := by
  have hs_pos : 0 < s := lt_trans (by norm_num) hs1
  have hs_lt1 : s < 1 := hs2.trans ((div_lt_one sqrt_three_pos).mpr one_lt_sqrt_three)
  have h13 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hsq_lt : s ^ 2 < 1 / 3 := h13 ▸ pow_lt_pow_left₀ hs2 hs_pos.le two_ne_zero
  refine ⟨by nlinarith, by nlinarith, by linarith⟩

/-- Pressure jump inequalities `0 < p_+ < p_-` across the 3-shock (`\eqref{ungl}`). -/
theorem threeShockPres_bounds {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    0 < threeShockPresPlus d v₀ ∧ threeShockPresPlus d v₀ < threeShockPresMinus d v₀ := by
  have hp_pos : 0 < threeShockPresPlus d v₀ := laiMaxPresSol_pos d v₀ (shockTheta d v₀)
  obtain ⟨hs1, hs2⟩ := threeShockSpeed_mem_Ioo hd hv₀
  obtain ⟨hden_pos, _, hlt⟩ := speed_interval_algebra hs1 hs2
  refine ⟨hp_pos, ?_⟩
  rw [threeShockPresMinus_apply, lt_div_iff₀ hden_pos]; nlinarith

/-- Post-shock bounded velocity `v_+` lies in `(-1, 0)`. -/
theorem threeShockVelPlus_mem_Ioo {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) : threeShockVelPlus d v₀ ∈ Ioo (-1 : ℝ) 0 := by
  rw [threeShockVelPlus_apply]
  exact laiMaxVelSol_mem_Ioo hd hv₀
    ⟨(sqrt_three_pos.trans (sqrt_three_lt_shockTheta hd hv₀)).le, shockTheta_lt_laiThetaMax hd hv₀⟩

private lemma speed_interval_iff {s : ℝ} (hs : 0 < s) :
    1 / 3 < s ∧ s < 1 / Real.sqrt 3 ↔
      -1 < 3 / 2 * s - 1 / (2 * s) ∧ 3 / 2 * s - 1 / (2 * s) < 0 := by
  have h2s : 0 < 2 * s := by positivity
  have hrew : 3 / 2 * s - 1 / (2 * s) = (3 * s ^ 2 - 1) / (2 * s) := by field_simp [hs.ne']
  rw [hrew, lt_div_iff₀ h2s, div_lt_iff₀ h2s, zero_mul]
  have h13 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · rintro ⟨hs1, hs2⟩
    have hpow := pow_lt_pow_left₀ hs2 hs.le two_ne_zero
    exact ⟨by nlinarith, by linarith⟩
  · rintro ⟨hlow, hhigh⟩
    have hfac : 0 < (3 * s - 1) * (s + 1) := by linarith
    have hs1 : 1 / 3 < s := by linarith [pos_of_mul_pos_left hfac (by linarith)]
    have hs2 : s < 1 / Real.sqrt 3 := by
      have hsq : s ^ 2 < (1 / Real.sqrt 3) ^ 2 := by linarith
      rw [← Real.sqrt_sq hs.le, ← Real.sqrt_sq (by positivity : 0 ≤ 1 / Real.sqrt 3)]
      exact Real.sqrt_lt_sqrt (sq_nonneg s) hsq
    exact ⟨hs1, hs2⟩

/-- **Algebraic 3-shock characterization (`\eqref{pplus}`, `\eqref{ungl}`)**: a shock of speed
`s > 0` connecting a stationary inner state `(p_-, 0)` (`p_- > 0`) to `(p_+, u(v_+))`
(`p_+ > 0`, `v_+ ∈ (-1, 1)`) satisfies the Rankine-Hugoniot jump relations and velocity entropy
condition `u_+ < 0` if and only if `1/3 < s < 1/√3`, `0 < p_+ < p_-`,
`v_+ = 3s/2 - 1/(2s)`, and `p_+ / p_- = (9s² - 1) / (3(1 - s²))`. -/
theorem isEntropyAdmissibleShock_threeShock_iff {pMinus pPlus vPlus s : ℝ}
    (hpMinus : 0 < pMinus) (hpPlus : 0 < pPlus) (hvPlus : vPlus ∈ Ioo (-1 : ℝ) 1) (hs : 0 < s) :
    IsEntropyAdmissibleShock pMinus 0 pPlus (unboundedVelocity vPlus) s ↔
      1 / 3 < s ∧ s < 1 / Real.sqrt 3 ∧ 0 < pPlus ∧ pPlus < pMinus ∧
        vPlus = 3 / 2 * s - 1 / (2 * s) ∧ pPlus / pMinus = (9 * s ^ 2 - 1) / (3 * (1 - s ^ 2)) := by
  have hq_pos : 0 < 1 - vPlus ^ 2 := by nlinarith [hvPlus.1, hvPlus.2]
  have hq_ne : 1 - vPlus ^ 2 ≠ 0 := hq_pos.ne'
  have hsq_pos : 0 < Real.sqrt (1 - vPlus ^ 2) := Real.sqrt_pos.mpr hq_pos
  have hent_iff : unboundedVelocity vPlus < 0 ↔ vPlus < 0 := by
    rw [unboundedVelocity_apply, div_lt_iff₀ hsq_pos, zero_mul]
  rw [isEntropyAdmissibleShock_iff, isRankineHugoniotShock_iff, hent_iff,
    stateTransform_zero_right, auxFlux_three_mul_zero hpMinus.le,
    auxFlux_stateTransform_unboundedVelocity hpPlus hvPlus,
    stateTransform_unboundedVelocity pPlus hvPlus]
  dsimp only
  constructor
  · rintro ⟨⟨_, _, hrh1, hrh2⟩, hv_neg⟩
    have he1 : s * (pPlus * (3 + vPlus ^ 2) - 3 * pMinus * (1 - vPlus ^ 2)) =
        4 * pPlus * vPlus := by
      have h := congrArg (· * (1 - vPlus ^ 2)) hrh1; field_simp [hq_ne] at h; linarith
    have he2 : 4 * s * pPlus * vPlus =
        pPlus * (1 + 3 * vPlus ^ 2) - pMinus * (1 - vPlus ^ 2) := by
      have h := congrArg (· * (1 - vPlus ^ 2)) hrh2; field_simp [hq_ne] at h; linarith
    have hpoly : pPlus * (4 * vPlus * (2 * s * vPlus - 3 * s ^ 2 + 1)) = 0 := by
      linear_combination -he1 - 3 * s * he2
    have hfac : 2 * s * vPlus - 3 * s ^ 2 + 1 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hpoly).resolve_left hpPlus.ne')).resolve_left (by linarith)
    have hv_eq : vPlus = 3 / 2 * s - 1 / (2 * s) := by field_simp [hs.ne']; linarith
    obtain ⟨hs1, hs2⟩ := (speed_interval_iff hs).mpr ⟨hvPlus.1.trans_eq hv_eq, hv_eq ▸ hv_neg⟩
    obtain ⟨hden_pos, h1s_pos, hlt⟩ := speed_interval_algebra hs1 hs2
    have h4s2 : 4 * s ^ 2 * (pMinus * (1 - vPlus ^ 2)) =
        4 * s ^ 2 * (pPlus * (1 + 3 * vPlus ^ 2 - 4 * s * vPlus)) := by
      linear_combination (4 * s ^ 2) * he2
    have hid1 : 4 * s ^ 2 * (1 - vPlus ^ 2) = (9 * s ^ 2 - 1) * (1 - s ^ 2) := by
      linear_combination -(2 * s * vPlus + 3 * s ^ 2 - 1) * hfac
    have hid2 : 4 * s ^ 2 * (1 + 3 * vPlus ^ 2 - 4 * s * vPlus) = 3 * (1 - s ^ 2) ^ 2 := by
      linear_combination (3 * (2 * s * vPlus) + s ^ 2 - 3) * hfac
    have hpm_eq : pMinus * (9 * s ^ 2 - 1) = pPlus * (3 * (1 - s ^ 2)) := by
      have h1 : (pMinus * (9 * s ^ 2 - 1) - pPlus * (3 * (1 - s ^ 2))) * (1 - s ^ 2) = 0 := by
        linear_combination h4s2 - pMinus * hid1 + pPlus * hid2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h1s_pos.ne')
    have hp_ratio : pPlus / pMinus = (9 * s ^ 2 - 1) / (3 * (1 - s ^ 2)) := by
      rw [div_eq_div_iff hpMinus.ne' (by positivity)]; linarith
    exact ⟨hs1, hs2, hpPlus, by nlinarith, hv_eq, hp_ratio⟩
  · rintro ⟨hs1, hs2, _, _, hv_eq, hp_ratio⟩
    obtain ⟨_, hv_neg⟩ := (speed_interval_iff hs).mp ⟨hs1, hs2⟩
    obtain ⟨hden_pos, h1s_pos, _⟩ := speed_interval_algebra hs1 hs2
    have hfac : 2 * s * vPlus - 3 * s ^ 2 + 1 = 0 := by rw [hv_eq]; field_simp [hs.ne']; ring
    have hpm_eq : pMinus * (9 * s ^ 2 - 1) = pPlus * (3 * (1 - s ^ 2)) := by
      linarith [(div_eq_div_iff hpMinus.ne' (by positivity)).mp hp_ratio]
    have hid1 : 4 * s ^ 2 * (1 - vPlus ^ 2) = (9 * s ^ 2 - 1) * (1 - s ^ 2) := by
      linear_combination -(2 * s * vPlus + 3 * s ^ 2 - 1) * hfac
    have hid2 : 4 * s ^ 2 * (1 + 3 * vPlus ^ 2 - 4 * s * vPlus) = 3 * (1 - s ^ 2) ^ 2 := by
      linear_combination (3 * (2 * s * vPlus) + s ^ 2 - 3) * hfac
    have he2 : 4 * s * pPlus * vPlus =
        pPlus * (1 + 3 * vPlus ^ 2) - pMinus * (1 - vPlus ^ 2) := by
      apply mul_left_cancel₀ (by positivity : 4 * s ^ 2 ≠ 0)
      linear_combination pMinus * hid1 - pPlus * hid2 + (1 - s ^ 2) * hpm_eq
    have he1 : s * (pPlus * (3 + vPlus ^ 2) - 3 * pMinus * (1 - vPlus ^ 2)) =
        4 * pPlus * vPlus := by
      linear_combination -3 * s * he2 - 4 * pPlus * vPlus * hfac
    refine ⟨⟨hpMinus, hpPlus, ?_, ?_⟩, hv_eq ▸ hv_neg⟩
    · field_simp [hq_ne]; linarith
    · field_simp [hq_ne]; linarith

/-- **Admissibility of the self-similar 3-shock**: for `d ∈ {2, 3}` and `v₀ ∈ (-1, 0)`, the
inner state `(p_-, 0)` and outer state `(p_+, u(v_+))` across `s̃ = 1 / ϑ̃` form an
entropy-admissible Rankine-Hugoniot shock. -/
theorem threeShock_isEntropyAdmissibleShock {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    IsEntropyAdmissibleShock (threeShockPresMinus d v₀) 0 (threeShockPresPlus d v₀)
      (unboundedVelocity (threeShockVelPlus d v₀)) (threeShockSpeed d v₀) := by
  obtain ⟨hpPlus, hp_lt⟩ := threeShockPres_bounds hd hv₀
  obtain ⟨hs1, hs2⟩ := threeShockSpeed_mem_Ioo hd hv₀
  have hv_ioo := threeShockVelPlus_mem_Ioo hd hv₀
  rw [isEntropyAdmissibleShock_threeShock_iff (hpPlus.trans hp_lt) hpPlus
    ⟨hv_ioo.1, hv_ioo.2.trans zero_lt_one⟩ (threeShockSpeed_pos hd hv₀)]
  have hv_eq : threeShockVelPlus d v₀ =
      3 / 2 * threeShockSpeed d v₀ - 1 / (2 * threeShockSpeed d v₀) := by
    rw [threeShockVelPlus_apply, laiMaxVelSol_shockTheta hd hv₀,
      shockCurveV0_apply, threeShockSpeed_apply]
    field_simp [(sqrt_three_pos.trans (sqrt_three_lt_shockTheta hd hv₀)).ne']
  have hp_ratio : threeShockPresPlus d v₀ / threeShockPresMinus d v₀ =
      (9 * threeShockSpeed d v₀ ^ 2 - 1) / (3 * (1 - threeShockSpeed d v₀ ^ 2)) := by
    obtain ⟨hden_pos, _, _⟩ := speed_interval_algebra hs1 hs2
    rw [div_eq_div_iff (hpPlus.trans hp_lt).ne' (by positivity), threeShockPresMinus_apply,
      mul_div_cancel₀ _ hden_pos.ne']
  exact ⟨hs1, hs2, hpPlus, hp_lt, hv_eq, hp_ratio⟩

/-! ### 5. Example 1 piecewise self-similar shock solution and Benchmarks 1–5 -/

/-- Piecewise self-similar pressure profile `p(t, x)` for Example 1 (`num_res.tex:164, 188`). -/
noncomputable def example1Pressure (d : ℕ) (v₀ t x : ℝ) : ℝ :=
  if x < threeShockSpeed d v₀ * t then threeShockPresMinus d v₀ else laiMaxPresSol d v₀ (t / x)
lemma example1Pressure_def (d : ℕ) (v₀ : ℝ) :
    example1Pressure d v₀ = fun t x ↦
      if x < threeShockSpeed d v₀ * t then threeShockPresMinus d v₀
      else laiMaxPresSol d v₀ (t / x) := by rfl
@[simp] lemma example1Pressure_apply (d : ℕ) (v₀ t x : ℝ) :
    example1Pressure d v₀ t x =
      if x < threeShockSpeed d v₀ * t then threeShockPresMinus d v₀
      else laiMaxPresSol d v₀ (t / x) := by rfl

/-- Piecewise self-similar spatial four-velocity profile `u(t, x)` for Example 1. -/
noncomputable def example1Velocity (d : ℕ) (v₀ t x : ℝ) : ℝ :=
  if x < threeShockSpeed d v₀ * t then 0
  else unboundedVelocity (laiMaxVelSol d v₀ (t / x))
lemma example1Velocity_def (d : ℕ) (v₀ : ℝ) :
    example1Velocity d v₀ = fun t x ↦
      if x < threeShockSpeed d v₀ * t then 0
      else unboundedVelocity (laiMaxVelSol d v₀ (t / x)) := by rfl
@[simp] lemma example1Velocity_apply (d : ℕ) (v₀ t x : ℝ) :
    example1Velocity d v₀ t x =
      if x < threeShockSpeed d v₀ * t then 0
      else unboundedVelocity (laiMaxVelSol d v₀ (t / x)) := by rfl

lemma example1Pressure_of_lt {d : ℕ} {v₀ t x : ℝ} (h : x < threeShockSpeed d v₀ * t) :
    example1Pressure d v₀ t x = threeShockPresMinus d v₀ := by
  rw [example1Pressure_apply, ite_eq_left_iff]; exact fun hc ↦ absurd h hc
lemma example1Pressure_of_ge {d : ℕ} {v₀ t x : ℝ} (h : threeShockSpeed d v₀ * t ≤ x) :
    example1Pressure d v₀ t x = laiMaxPresSol d v₀ (t / x) := by
  rw [example1Pressure_apply, ite_eq_right_iff]; exact fun hc ↦ absurd hc (not_lt.mpr h)
lemma example1Velocity_of_lt {d : ℕ} {v₀ t x : ℝ} (h : x < threeShockSpeed d v₀ * t) :
    example1Velocity d v₀ t x = 0 := by
  rw [example1Velocity_apply, ite_eq_left_iff]; exact fun hc ↦ absurd h hc
lemma example1Velocity_of_ge {d : ℕ} {v₀ t x : ℝ} (h : threeShockSpeed d v₀ * t ≤ x) :
    example1Velocity d v₀ t x = unboundedVelocity (laiMaxVelSol d v₀ (t / x)) := by
  rw [example1Velocity_apply, ite_eq_right_iff]; exact fun hc ↦ absurd hc (not_lt.mpr h)

/-- `example1Pressure d v₀ t x` is strictly positive everywhere for `d ∈ {2, 3}` and
`v₀ ∈ (-1, 0)`. -/
theorem example1Pressure_pos {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) (t x : ℝ) : 0 < example1Pressure d v₀ t x := by
  rw [example1Pressure_apply]; split_ifs
  · obtain ⟨hp1, hp2⟩ := threeShockPres_bounds hd hv₀; exact hp1.trans hp2
  · exact laiMaxPresSol_pos d v₀ (t / x)

private lemma isClassicalRadialEulerOn_congr_open {d : ℕ} {Q : Set (ℝ × ℝ)} (hQ : IsOpen Q)
    {p₁ u₁ p₂ u₂ : ℝ → ℝ → ℝ} (h : IsClassicalRadialEulerOn d Q p₁ u₁)
    (heq : ∀ t x, (t, x) ∈ Q → p₁ t x = p₂ t x ∧ u₁ t x = u₂ t x) :
    IsClassicalRadialEulerOn d Q p₂ u₂ := by
  rw [isClassicalRadialEulerOn_iff] at h ⊢; intro t x htx
  obtain ⟨hx, hp1, hpt, hpx, hut, hux, he, hm⟩ := h t x htx
  have hnt : (fun τ ↦ (τ, x)) ⁻¹' Q ∈ 𝓝 t :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hQ.mem_nhds htx)
  have hnx : (fun ξ ↦ (t, ξ)) ⁻¹' Q ∈ 𝓝 x :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hQ.mem_nhds htx)
  have he1 : (fun τ ↦ x ^ ((d : ℤ) - 1) * (p₁ τ x * (3 + 4 * (u₁ τ x) ^ 2))) =ᶠ[𝓝 t]
      fun τ ↦ x ^ ((d : ℤ) - 1) * (p₂ τ x * (3 + 4 * (u₂ τ x) ^ 2)) :=
    eventually_of_mem hnt fun τ hτ ↦ by dsimp only; rw [(heq τ x hτ).1, (heq τ x hτ).2]
  have he2 : (fun ξ ↦ ξ ^ ((d : ℤ) - 1) *
      (4 * p₁ t ξ * u₁ t ξ * Real.sqrt (1 + (u₁ t ξ) ^ 2))) =ᶠ[𝓝 x]
      fun ξ ↦ ξ ^ ((d : ℤ) - 1) * (4 * p₂ t ξ * u₂ t ξ * Real.sqrt (1 + (u₂ t ξ) ^ 2)) :=
    eventually_of_mem hnx fun ξ hξ ↦ by dsimp only; rw [(heq t ξ hξ).1, (heq t ξ hξ).2]
  have hm1 : (fun τ ↦ x ^ ((d : ℤ) - 1) *
      (4 * p₁ τ x * u₁ τ x * Real.sqrt (1 + (u₁ τ x) ^ 2))) =ᶠ[𝓝 t]
      fun τ ↦ x ^ ((d : ℤ) - 1) * (4 * p₂ τ x * u₂ τ x * Real.sqrt (1 + (u₂ τ x) ^ 2)) :=
    eventually_of_mem hnt fun τ hτ ↦ by dsimp only; rw [(heq τ x hτ).1, (heq τ x hτ).2]
  have hm2 : (fun ξ ↦ ξ ^ ((d : ℤ) - 1) * (p₁ t ξ * (1 + 4 * (u₁ t ξ) ^ 2))) =ᶠ[𝓝 x]
      fun ξ ↦ ξ ^ ((d : ℤ) - 1) * (p₂ t ξ * (1 + 4 * (u₂ t ξ) ^ 2)) :=
    eventually_of_mem hnx fun ξ hξ ↦ by dsimp only; rw [(heq t ξ hξ).1, (heq t ξ hξ).2]
  refine ⟨hx, (heq t x htx).1 ▸ hp1,
    hpt.congr_of_eventuallyEq (EventuallyEq.symm (eventually_of_mem hnt fun τ hτ ↦ (heq τ x hτ).1)),
    hpx.congr_of_eventuallyEq (EventuallyEq.symm (eventually_of_mem hnx fun ξ hξ ↦ (heq t ξ hξ).1)),
    hut.congr_of_eventuallyEq (EventuallyEq.symm (eventually_of_mem hnt fun τ hτ ↦ (heq τ x hτ).2)),
    hux.congr_of_eventuallyEq (EventuallyEq.symm (eventually_of_mem hnx fun ξ hξ ↦ (heq t ξ hξ).2)),
    ?_, ?_⟩
  · rw [← he1.deriv_eq, ← he2.deriv_eq]; exact he
  · rw [← hm1.deriv_eq, ← hm2.deriv_eq, ← (heq t x htx).1]; exact hm

private lemma isClassicalEulerSolutionOn_congr_open {d : ℕ}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {p₁ p₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsClassicalEulerSolutionOn U p₁ u₁)
    (heq : ∀ t x, (t, x) ∈ U → p₁ t x = p₂ t x ∧ u₁ t x = u₂ t x) :
    IsClassicalEulerSolutionOn U p₂ u₂ := by
  rw [isClassicalEulerSolutionOn_iff] at h ⊢; intro t x htx
  obtain ⟨⟨hde, hfe, he⟩, hm⟩ := h t x htx
  have hnt : (fun τ ↦ (τ, x)) ⁻¹' U ∈ 𝓝 t :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds htx)
  have hnx : ∀ k : Fin d, (fun s ↦ (t, coordLine x k s)) ⁻¹' U ∈ 𝓝 (x k) := fun k ↦
    (continuous_const.prodMk (continuous_iff_continuousAt.mpr
      fun s ↦ (hasFDerivAt_coordLine x k s).continuousAt)).continuousAt.preimage_mem_nhds
      (by simpa [coordLine_self] using hU.mem_nhds htx)
  have hed : (fun τ ↦ energyDensity (p₁ τ x) (u₁ τ x)) =ᶠ[𝓝 t]
      fun τ ↦ energyDensity (p₂ τ x) (u₂ τ x) :=
    eventually_of_mem hnt fun τ hτ ↦ by dsimp only; rw [(heq τ x hτ).1, (heq τ x hτ).2]
  have hef : ∀ k : Fin d, (fun s ↦ energyFlux (p₁ t (coordLine x k s))
      (u₁ t (coordLine x k s)) k) =ᶠ[𝓝 (x k)]
      fun s ↦ energyFlux (p₂ t (coordLine x k s)) (u₂ t (coordLine x k s)) k := fun k ↦
    eventually_of_mem (hnx k) fun s hs ↦ by dsimp only; rw [(heq _ _ hs).1, (heq _ _ hs).2]
  refine ⟨⟨hde.congr_of_eventuallyEq hed.symm,
    fun k ↦ (hfe k).congr_of_eventuallyEq (hef k).symm, ?_⟩, fun j ↦ ?_⟩
  · rw [← hed.deriv_eq, Finset.sum_congr rfl fun k _ ↦ (hef k).deriv_eq.symm]; exact he
  · obtain ⟨hdm, hfm, hm_eq⟩ := hm j
    have hmd : (fun τ ↦ momentumDensity (p₁ τ x) (u₁ τ x) j) =ᶠ[𝓝 t]
        fun τ ↦ momentumDensity (p₂ τ x) (u₂ τ x) j :=
      eventually_of_mem hnt fun τ hτ ↦ by dsimp only; rw [(heq τ x hτ).1, (heq τ x hτ).2]
    have hmf : ∀ k : Fin d, (fun s ↦ momentumFlux (p₁ t (coordLine x k s))
        (u₁ t (coordLine x k s)) j k) =ᶠ[𝓝 (x k)]
        fun s ↦ momentumFlux (p₂ t (coordLine x k s)) (u₂ t (coordLine x k s)) j k := fun k ↦
      eventually_of_mem (hnx k) fun s hs ↦ by dsimp only; rw [(heq _ _ hs).1, (heq _ _ hs).2]
    refine ⟨hdm.congr_of_eventuallyEq hmd.symm,
      fun k ↦ (hfm k).congr_of_eventuallyEq (hmf k).symm, ?_⟩
    rw [← hmd.deriv_eq, Finset.sum_congr rfl fun k _ ↦ (hmf k).deriv_eq.symm]; exact hm_eq

private lemma isOpen_innerCone (s : ℝ) :
    IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.2 < s * q.1} :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_const.mul continuous_fst)))

private lemma isOpen_outerCone (s : ℝ) :
    IsOpen {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ s * q.1 < q.2} :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_const.mul continuous_fst) continuous_snd))

/-- On the inner stationary cone `0 < x < s̃ t`, `(example1Pressure, example1Velocity)` solves
the quasi-1D radial ultra-relativistic Euler system. -/
theorem example1_inner_isClassicalRadialEulerOn {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    IsClassicalRadialEulerOn d
      {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.2 < threeShockSpeed d v₀ * q.1}
      (example1Pressure d v₀) (example1Velocity d v₀) := by
  obtain ⟨hp1, hp2⟩ := threeShockPres_bounds hd hv₀
  have hstat0 := stationary_isClassicalRadialEulerOn d (hp1.trans hp2)
  have hstat : IsClassicalRadialEulerOn d
      {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.2 < threeShockSpeed d v₀ * q.1}
      (fun _ _ ↦ threeShockPresMinus d v₀) (fun _ _ ↦ 0) := by
    rw [isClassicalRadialEulerOn_iff] at hstat0 ⊢
    exact fun t x htx ↦ hstat0 t x ⟨trivial, htx.2.1⟩
  exact isClassicalRadialEulerOn_congr_open (isOpen_innerCone _) hstat
    fun t x htx ↦ ⟨(example1Pressure_of_lt htx.2.2).symm, (example1Velocity_of_lt htx.2.2).symm⟩

/-- On the inner multi-dimensional cone `0 < ‖x‖ < s̃ t`, `example1` solves the multi-dimensional
ultra-relativistic Euler system. -/
theorem example1_inner_isClassicalEulerSolutionOn {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    IsClassicalEulerSolutionOn
      {q : ℝ × EuclideanSpace ℝ (Fin d) |
        q.2 ≠ 0 ∧ 0 < q.1 ∧ ‖q.2‖ < threeShockSpeed d v₀ * q.1}
      (radialPressure (example1Pressure d v₀)) (radialVelocityField (example1Velocity d v₀)) := by
  have hd1 : 1 ≤ d := by rcases hd with rfl | rfl <;> omega
  obtain ⟨hp1, hp2⟩ := threeShockPres_bounds hd hv₀
  let Q := {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.2 < threeShockSpeed d v₀ * q.1}
  have hstat0 := stationary_isClassicalRadialEulerOn d (hp1.trans hp2)
  have hstat : IsClassicalRadialEulerOn d Q
      (fun _ _ ↦ threeShockPresMinus d v₀) (fun _ _ ↦ 0) := by
    rw [isClassicalRadialEulerOn_iff] at hstat0 ⊢; exact fun t x htx ↦ hstat0 t x ⟨trivial, htx.2.1⟩
  have hstat_multi := (isClassicalEulerSolutionOn_radial_iff hd1 (isOpen_innerCone _)
    (fun _ hq ↦ hq.2.1) contDiffOn_const contDiffOn_const (fun _ _ ↦ hp1.trans hp2)).mpr hstat
  have hdom : {q : ℝ × EuclideanSpace ℝ (Fin d) |
      q.2 ≠ 0 ∧ 0 < q.1 ∧ ‖q.2‖ < threeShockSpeed d v₀ * q.1} =
      {q : ℝ × EuclideanSpace ℝ (Fin d) | q.2 ≠ 0 ∧ (q.1, ‖q.2‖) ∈ Q} := by
    ext ⟨t, x⟩; simp only [mem_ofPred_eq, Q]
    exact ⟨fun ⟨hx, ht, h⟩ ↦ ⟨hx, ht, norm_pos_iff.mpr hx, h⟩, fun ⟨hx, ht, _, h⟩ ↦ ⟨hx, ht, h⟩⟩
  have hU_open : IsOpen {q : ℝ × EuclideanSpace ℝ (Fin d) |
      q.2 ≠ 0 ∧ 0 < q.1 ∧ ‖q.2‖ < threeShockSpeed d v₀ * q.1} :=
    (isOpen_ne.preimage continuous_snd).inter ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) (continuous_const.mul continuous_fst)))
  rw [hdom] at hU_open ⊢
  refine isClassicalEulerSolutionOn_congr_open hU_open hstat_multi fun t x htx ↦ ?_
  simp only [radialPressure_apply, radialVelocityField_apply,
    example1Pressure_of_lt htx.2.2.2, example1Velocity_of_lt htx.2.2.2]
  exact ⟨trivial, trivial⟩

/-- On the outer self-similar cone `x > s̃ t > 0`, `(example1Pressure, example1Velocity)` solves
the quasi-1D radial ultra-relativistic Euler system. -/
theorem example1_outer_isClassicalRadialEulerOn {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    IsClassicalRadialEulerOn d
      {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ threeShockSpeed d v₀ * q.1 < q.2}
      (example1Pressure d v₀) (example1Velocity d v₀) := by
  have hϑ_pos : 0 < shockTheta d v₀ := sqrt_three_pos.trans (sqrt_three_lt_shockTheta hd hv₀)
  have hϑ_max : shockTheta d v₀ < laiThetaMax d v₀ := shockTheta_lt_laiThetaMax hd hv₀
  have hsub : ∀ q ∈ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ threeShockSpeed d v₀ * q.1 < q.2},
      q ∈ {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 / q.2 ∈ Ioo 0 (laiThetaMax d v₀)} := by
    rintro ⟨t, r⟩ ⟨ht, hr, hlt⟩
    rw [threeShockSpeed_apply, one_div_mul_eq_div, div_lt_iff₀ hϑ_pos, mul_comm] at hlt
    exact ⟨ht, hr, div_pos ht hr, ((div_lt_iff₀ hr).mpr hlt).trans hϑ_max⟩
  have hsol0 := laiMaxSol_isClassicalRadialEulerOn hd hv₀
  have hsol : IsClassicalRadialEulerOn d
      {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ threeShockSpeed d v₀ * q.1 < q.2}
      (fun t r ↦ laiMaxPresSol d v₀ (t / r))
      (fun t r ↦ unboundedVelocity (laiMaxVelSol d v₀ (t / r))) := by
    rw [isClassicalRadialEulerOn_iff] at hsol0 ⊢; exact fun t r htr ↦ hsol0 t r (hsub (t, r) htr)
  exact isClassicalRadialEulerOn_congr_open (isOpen_outerCone _) hsol
    fun t r htr ↦ ⟨(example1Pressure_of_ge htr.2.2.le).symm,
      (example1Velocity_of_ge htr.2.2.le).symm⟩

/-- On the outer multi-dimensional cone `‖x‖ > s̃ t > 0`, `example1` solves the multi-dimensional
ultra-relativistic Euler system. -/
theorem example1_outer_isClassicalEulerSolutionOn {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) :
    IsClassicalEulerSolutionOn
      {q : ℝ × EuclideanSpace ℝ (Fin d) |
        q.2 ≠ 0 ∧ 0 < q.1 ∧ threeShockSpeed d v₀ * q.1 < ‖q.2‖}
      (radialPressure (example1Pressure d v₀)) (radialVelocityField (example1Velocity d v₀)) := by
  have hϑ_pos : 0 < shockTheta d v₀ := sqrt_three_pos.trans (sqrt_three_lt_shockTheta hd hv₀)
  have hϑ_max : shockTheta d v₀ < laiThetaMax d v₀ := shockTheta_lt_laiThetaMax hd hv₀
  have hU_open : IsOpen {q : ℝ × EuclideanSpace ℝ (Fin d) |
      q.2 ≠ 0 ∧ 0 < q.1 ∧ threeShockSpeed d v₀ * q.1 < ‖q.2‖} :=
    (isOpen_ne.preimage continuous_snd).inter ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt (continuous_const.mul continuous_fst) (continuous_norm.comp continuous_snd)))
  have hsub : ∀ q ∈ {q : ℝ × EuclideanSpace ℝ (Fin d) |
      q.2 ≠ 0 ∧ 0 < q.1 ∧ threeShockSpeed d v₀ * q.1 < ‖q.2‖},
      q ∈ {q : ℝ × EuclideanSpace ℝ (Fin d) |
        q.2 ≠ 0 ∧ 0 < q.1 ∧ q.1 / ‖q.2‖ ∈ Ioo 0 (laiThetaMax d v₀)} := by
    rintro ⟨t, x⟩ ⟨hx, ht, hlt⟩; have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [threeShockSpeed_apply, one_div_mul_eq_div, div_lt_iff₀ hϑ_pos, mul_comm] at hlt
    exact ⟨hx, ht, div_pos ht hr, ((div_lt_iff₀ hr).mpr hlt).trans hϑ_max⟩
  have hsol0 := laiMaxSol_isClassicalEulerSolutionOn hd hv₀
  have hsol : IsClassicalEulerSolutionOn
      {q : ℝ × EuclideanSpace ℝ (Fin d) |
        q.2 ≠ 0 ∧ 0 < q.1 ∧ threeShockSpeed d v₀ * q.1 < ‖q.2‖}
      (radialPressure (fun t r ↦ laiMaxPresSol d v₀ (t / r)))
      (radialVelocityField (fun t r ↦ unboundedVelocity (laiMaxVelSol d v₀ (t / r)))) := by
    rw [isClassicalEulerSolutionOn_iff] at hsol0 ⊢; exact fun t x htx ↦ hsol0 t x (hsub (t, x) htx)
  refine isClassicalEulerSolutionOn_congr_open hU_open hsol fun t x htx ↦ ?_
  simp only [radialPressure_apply, radialVelocityField_apply,
    example1Pressure_of_ge htx.2.2.le, example1Velocity_of_ge htx.2.2.le]
  exact ⟨trivial, trivial⟩

/-- Evaluation of `example1Pressure` and `example1Velocity` on the shock ray `x = s̃ t`
(`t > 0`). -/
theorem example1Pressure_at_shock {d : ℕ} {v₀ t : ℝ} (ht : 0 < t) :
    example1Pressure d v₀ t (threeShockSpeed d v₀ * t) = threeShockPresPlus d v₀ := by
  rw [example1Pressure_of_ge le_rfl, div_mul_cancel_right₀ ht.ne',
    threeShockSpeed_apply, one_div, inv_inv, threeShockPresPlus_apply]

theorem example1Velocity_at_shock {d : ℕ} {v₀ t : ℝ} (ht : 0 < t) :
    example1Velocity d v₀ t (threeShockSpeed d v₀ * t) =
      unboundedVelocity (threeShockVelPlus d v₀) := by
  rw [example1Velocity_of_ge le_rfl, div_mul_cancel_right₀ ht.ne',
    threeShockSpeed_apply, one_div, inv_inv, threeShockVelPlus_apply]

/-- For `t > 0` and any inner radius `x_- < s̃ t`, the Example 1 inner state at `(t, x_-)` and
outer shock-ray state at `(t, s̃ t)` satisfy `IsEntropyAdmissibleShock` with speed `s̃`. -/
theorem example1_shock_admissible {d : ℕ} (hd : d ∈ ({2, 3} : Set ℕ)) {v₀ t xMinus : ℝ}
    (hv₀ : v₀ ∈ Ioo (-1 : ℝ) 0) (ht : 0 < t) (hxMinus : xMinus < threeShockSpeed d v₀ * t) :
    IsEntropyAdmissibleShock
      (example1Pressure d v₀ t xMinus) (example1Velocity d v₀ t xMinus)
      (example1Pressure d v₀ t (threeShockSpeed d v₀ * t))
      (example1Velocity d v₀ t (threeShockSpeed d v₀ * t))
      (threeShockSpeed d v₀) := by
  rw [example1Pressure_of_lt hxMinus, example1Velocity_of_lt hxMinus,
    example1Pressure_at_shock ht, example1Velocity_at_shock ht]
  exact threeShock_isEntropyAdmissibleShock hd hv₀

/-! ### 6. Benchmark 1–5 initial-data and radial field instantiations -/

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
private lemma sqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

/-- Bounded initial velocity `v_0 = -1 / √2` for Benchmark 1 (`num_res.tex:212`). -/
noncomputable def benchmark1VelocityInit : ℝ := -1 / Real.sqrt 2
lemma benchmark1VelocityInit_def : benchmark1VelocityInit = -1 / Real.sqrt 2 := by rfl
@[simp] lemma benchmark1VelocityInit_apply : benchmark1VelocityInit = -1 / Real.sqrt 2 := by rfl

/-- Bounded initial velocity `v_0 = 1 / √2` for Benchmark 2 (`num_res.tex:313`). -/
noncomputable def benchmark2VelocityInit : ℝ := 1 / Real.sqrt 2
lemma benchmark2VelocityInit_def : benchmark2VelocityInit = 1 / Real.sqrt 2 := by rfl
@[simp] lemma benchmark2VelocityInit_apply : benchmark2VelocityInit = 1 / Real.sqrt 2 := by rfl

/-- Interval membership and unbounded four-velocity values for Benchmarks 1 and 2. -/
theorem benchmark1VelocityInit_mem_Ioo : benchmark1VelocityInit ∈ Ioo (-1 : ℝ) 0 := by
  rw [benchmark1VelocityInit_apply]
  have h1 : 1 / Real.sqrt 2 < 1 := (div_lt_one sqrt_two_pos).mpr one_lt_sqrt_two
  have h2 : 0 < 1 / Real.sqrt 2 := by positivity
  exact ⟨by linarith [show -1 / Real.sqrt 2 = -(1 / Real.sqrt 2) by ring],
    by linarith [show -1 / Real.sqrt 2 = -(1 / Real.sqrt 2) by ring]⟩

theorem benchmark2VelocityInit_mem_Ioo : benchmark2VelocityInit ∈ Ioo (0 : ℝ) 1 := by
  rw [benchmark2VelocityInit_apply]
  exact ⟨by positivity, (div_lt_one sqrt_two_pos).mpr one_lt_sqrt_two⟩

theorem unboundedVelocity_benchmark1VelocityInit :
    unboundedVelocity benchmark1VelocityInit = -1 := by
  have hs2 : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
  have hsub : 1 - (-1 / Real.sqrt 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    field_simp [hs2]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [benchmark1VelocityInit_apply, unboundedVelocity_apply, hsub, Real.sqrt_sq (by positivity)]
  field_simp [hs2]

theorem unboundedVelocity_benchmark2VelocityInit :
    unboundedVelocity benchmark2VelocityInit = 1 := by
  have hs2 : Real.sqrt 2 ≠ 0 := sqrt_two_pos.ne'
  have hsub : 1 - (1 / Real.sqrt 2) ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
    field_simp [hs2]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [benchmark2VelocityInit_apply, unboundedVelocity_apply, hsub, Real.sqrt_sq (by positivity)]
  field_simp [hs2]

/-- Benchmark 1 initial state and multi-dimensional radial fields (`num_res.tex:215-217`). -/
theorem benchmark1_initial_eq (r : ℝ) :
    (1, unboundedVelocity benchmark1VelocityInit) = benchmark1Initial r := by
  rw [unboundedVelocity_benchmark1VelocityInit, benchmark1Initial_apply]
theorem benchmark1_radialPressure {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialPressure (fun _ r ↦ (benchmark1Initial r).1) 0 x = 1 := by simp [radialPressure_apply]
theorem benchmark1_radialVelocityField {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialVelocityField (fun _ _ ↦ -1) 0 x = -(‖x‖⁻¹ • x) := by
  rw [radialVelocityField_apply, neg_div, one_div, neg_smul]
theorem benchmark1_radialVelocityField_initial {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialVelocityField (fun _ r ↦ (benchmark1Initial r).2) 0 x = -(‖x‖⁻¹ • x) := by
  simpa [benchmark1Initial_apply] using benchmark1_radialVelocityField x

/-- Non-vacuous `d = 2` and `d = 3` 3-shock admissibility and PDE solution witnesses for
Benchmark 1 (`v_0 = -1 / √2`). -/
theorem benchmark1_threeShock_admissible_two :
    IsEntropyAdmissibleShock (threeShockPresMinus 2 benchmark1VelocityInit) 0
      (threeShockPresPlus 2 benchmark1VelocityInit)
      (unboundedVelocity (threeShockVelPlus 2 benchmark1VelocityInit))
      (threeShockSpeed 2 benchmark1VelocityInit) :=
  threeShock_isEntropyAdmissibleShock (by simp) benchmark1VelocityInit_mem_Ioo

theorem benchmark1_threeShock_admissible_three :
    IsEntropyAdmissibleShock (threeShockPresMinus 3 benchmark1VelocityInit) 0
      (threeShockPresPlus 3 benchmark1VelocityInit)
      (unboundedVelocity (threeShockVelPlus 3 benchmark1VelocityInit))
      (threeShockSpeed 3 benchmark1VelocityInit) :=
  threeShock_isEntropyAdmissibleShock (by simp) benchmark1VelocityInit_mem_Ioo

theorem benchmark1_inner_euler_two :
    IsClassicalEulerSolutionOn
      {q : ℝ × EuclideanSpace ℝ (Fin 2) |
        q.2 ≠ 0 ∧ 0 < q.1 ∧ ‖q.2‖ < threeShockSpeed 2 benchmark1VelocityInit * q.1}
      (radialPressure (example1Pressure 2 benchmark1VelocityInit))
      (radialVelocityField (example1Velocity 2 benchmark1VelocityInit)) :=
  example1_inner_isClassicalEulerSolutionOn (by simp) benchmark1VelocityInit_mem_Ioo

theorem benchmark1_outer_euler_two :
    IsClassicalEulerSolutionOn
      {q : ℝ × EuclideanSpace ℝ (Fin 2) |
        q.2 ≠ 0 ∧ 0 < q.1 ∧ threeShockSpeed 2 benchmark1VelocityInit * q.1 < ‖q.2‖}
      (radialPressure (example1Pressure 2 benchmark1VelocityInit))
      (radialVelocityField (example1Velocity 2 benchmark1VelocityInit)) :=
  example1_outer_isClassicalEulerSolutionOn (by simp) benchmark1VelocityInit_mem_Ioo

theorem benchmark1_inner_euler_three :
    IsClassicalEulerSolutionOn
      {q : ℝ × EuclideanSpace ℝ (Fin 3) |
        q.2 ≠ 0 ∧ 0 < q.1 ∧ ‖q.2‖ < threeShockSpeed 3 benchmark1VelocityInit * q.1}
      (radialPressure (example1Pressure 3 benchmark1VelocityInit))
      (radialVelocityField (example1Velocity 3 benchmark1VelocityInit)) :=
  example1_inner_isClassicalEulerSolutionOn (by simp) benchmark1VelocityInit_mem_Ioo

theorem benchmark1_outer_euler_three :
    IsClassicalEulerSolutionOn
      {q : ℝ × EuclideanSpace ℝ (Fin 3) |
        q.2 ≠ 0 ∧ 0 < q.1 ∧ threeShockSpeed 3 benchmark1VelocityInit * q.1 < ‖q.2‖}
      (radialPressure (example1Pressure 3 benchmark1VelocityInit))
      (radialVelocityField (example1Velocity 3 benchmark1VelocityInit)) :=
  example1_outer_isClassicalEulerSolutionOn (by simp) benchmark1VelocityInit_mem_Ioo

/-- Benchmark 2 initial state and multi-dimensional radial fields (`num_res.tex:316-318`). -/
theorem benchmark2_initial_eq (r : ℝ) :
    (1, unboundedVelocity benchmark2VelocityInit) = benchmark2Initial r := by
  rw [unboundedVelocity_benchmark2VelocityInit, benchmark2Initial_apply]
theorem benchmark2_radialPressure {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialPressure (fun _ r ↦ (benchmark2Initial r).1) 0 x = 1 := by simp [radialPressure_apply]
theorem benchmark2_radialVelocityField {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialVelocityField (fun _ _ ↦ 1) 0 x = ‖x‖⁻¹ • x := by
  rw [radialVelocityField_apply, one_div]
theorem benchmark2_radialVelocityField_initial {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialVelocityField (fun _ r ↦ (benchmark2Initial r).2) 0 x = ‖x‖⁻¹ • x := by
  simp [benchmark2Initial_apply]

/-- Benchmark 3 multi-dimensional radial initial fields (`num_res.tex:394`). -/
theorem benchmark3_radialPressure {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialPressure (fun _ r ↦ (benchmark3Initial r).1) 0 x =
      if ‖x‖ ≤ 1 then 1 else (1 / 10 : ℝ) := by simp [radialPressure_apply, benchmark3Initial_apply]
theorem benchmark3_radialVelocityField {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialVelocityField (fun _ r ↦ (benchmark3Initial r).2) 0 x = 0 := by
  simp [radialVelocityField_apply, benchmark3Initial_apply]

/-- Benchmark 4 multi-dimensional radial initial fields (`num_res.tex:493`). -/
theorem benchmark4_radialPressure {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialPressure (fun _ r ↦ (benchmark4Initial r).1) 0 x =
      if ‖x‖ ≤ 1 then (1 / 10 : ℝ) else 1 := by simp [radialPressure_apply, benchmark4Initial_apply]
theorem benchmark4_radialVelocityField {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialVelocityField (fun _ r ↦ (benchmark4Initial r).2) 0 x = 0 := by
  simp [radialVelocityField_apply, benchmark4Initial_apply]

/-- Benchmark 5 multi-dimensional radial initial fields (`num_res.tex:575`). -/
theorem benchmark5_radialPressure {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialPressure (fun _ r ↦ (benchmark5Initial r).1) 0 x = 1 := by
  simp [radialPressure_apply, benchmark5Initial_apply]
theorem benchmark5_radialVelocityField {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    radialVelocityField (fun _ r ↦ (benchmark5Initial r).2) 0 x =
      if ‖x‖ < 1 then Real.sin (2 * Real.pi * ‖x‖) • (‖x‖⁻¹ • x) else 0 := by
  rw [radialVelocityField_apply, benchmark5Initial_apply]; dsimp only
  split_ifs
  · rw [div_eq_mul_inv, mul_smul]
  · simp

end Papers.arxiv_2402_12857
