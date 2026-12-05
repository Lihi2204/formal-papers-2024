module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.Defs

/-!
# One-Dimensional Transport-Shear Integral Asymptotics

Formalization of the one-dimensional transport-shear integral asymptotic (Lemma 2.7) for Haojie
Hou and Xicheng Zhang,
*"Heat kernel estimates for nonlocal kinetic operators"* (`arXiv:2410.18614`), proved in Lean with
standard Lean axioms.

## Main declarations

* **Transport-shear integral equivalence**: `integral_rpow_norm_transportShear_asymp`
  (Lemma 2.7 / `\label{lemma3}` / `\label{Goal-4}`).

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 2: Lemma 2.7.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

/-! ### One-dimensional power integrals and Lemma 2.7 -/

private lemma integral_linear_add_rpow_neg {β c A p q : ℝ} (hβ : 1 < β) (hc : 0 < c)
    (hpq : p ≤ q) (hpos : 0 < A + c * p + 1) :
    ∫ s in p..q, (A + c * s + 1) ^ (-β) =
      ((A + c * p + 1) ^ (1 - β) - (A + c * q + 1) ^ (1 - β)) / (c * (β - 1)) := by
  have h1β : 1 - β ≠ 0 := by linarith
  have hcβ : c * (β - 1) ≠ 0 := mul_ne_zero hc.ne' (by linarith)
  have hu_pos : ∀ s ∈ uIcc p q, 0 < A + c * s + 1 := by
    intro s hs
    rw [uIcc_of_le hpq] at hs
    nlinarith [hs.1]
  have hderiv : ∀ s ∈ uIcc p q,
      HasDerivAt (fun t : ℝ ↦ -((A + c * t + 1) ^ (1 - β) / (c * (β - 1))))
        ((A + c * s + 1) ^ (-β)) s := by
    intro s hs
    have hinner : HasDerivAt (fun t : ℝ ↦ A + c * t + 1) c s := by
      simpa using ((hasDerivAt_id s).const_mul c |>.const_add A).add_const 1
    have hpow := ((hinner.rpow_const (p := 1 - β) (Or.inl (hu_pos s hs).ne')).div_const
      (c * (β - 1))).neg
    refine hpow.congr_deriv ?_
    have hexp : 1 - β - 1 = -β := by ring
    rw [hexp]
    have hβ1 : β - 1 ≠ 0 := by linarith
    field_simp [hc.ne', hβ1]
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ (A + c * s + 1) ^ (-β)) volume p q := by
    refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
    exact ((continuous_const.add (continuous_const.mul continuous_id)).add
      continuous_const).continuousAt.continuousWithinAt.rpow_const
      (Or.inl (hu_pos s hs).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_linear_sub_rpow_neg {β c A s₀ p q : ℝ} (hβ : 1 < β) (hc : 0 < c)
    (hpq : p ≤ q) (hpos : 0 < A + c * (s₀ - q) + 1) :
    ∫ s in p..q, (A + c * (s₀ - s) + 1) ^ (-β) =
      ((A + c * (s₀ - q) + 1) ^ (1 - β) - (A + c * (s₀ - p) + 1) ^ (1 - β)) / (c * (β - 1)) := by
  have hcβ : c * (β - 1) ≠ 0 := mul_ne_zero hc.ne' (by linarith)
  have hu_pos : ∀ s ∈ uIcc p q, 0 < A + c * (s₀ - s) + 1 := by
    intro s hs
    rw [uIcc_of_le hpq] at hs
    nlinarith [hs.2]
  have hderiv : ∀ s ∈ uIcc p q,
      HasDerivAt (fun t : ℝ ↦ (A + c * (s₀ - t) + 1) ^ (1 - β) / (c * (β - 1)))
        ((A + c * (s₀ - s) + 1) ^ (-β)) s := by
    intro s hs
    have hinner : HasDerivAt (fun t : ℝ ↦ A + c * (s₀ - t) + 1) (-c) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ s₀ - t) (-1) s := by
        simpa [sub_eq_add_neg] using ((hasDerivAt_id s).neg).const_add s₀
      have h2 := ((h1.const_mul c).const_add A).add_const 1
      refine h2.congr_deriv ?_
      ring
    have hpow := (hinner.rpow_const (p := 1 - β) (Or.inl (hu_pos s hs).ne')).div_const
      (c * (β - 1))
    refine hpow.congr_deriv ?_
    have hexp : 1 - β - 1 = -β := by ring
    rw [hexp]
    have hβ1 : β - 1 ≠ 0 := by linarith
    field_simp [hc.ne', hβ1]
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ (A + c * (s₀ - s) + 1) ^ (-β)) volume p q := by
    refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
    exact ((continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))).add
      continuous_const).continuousAt.continuousWithinAt.rpow_const
      (Or.inl (hu_pos s hs).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma rpow_neg_le_mul_of_div_le {a b c p : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 0 ≤ p) (h : a / c ≤ b) : b ^ (-p) ≤ c ^ p * a ^ (-p) := by
  have hpow : (a / c) ^ p ≤ b ^ p := Real.rpow_le_rpow (by positivity) h hp
  rw [Real.div_rpow ha.le hc.le] at hpow
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hbp : 0 < b ^ p := Real.rpow_pos_of_pos hb p
  have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  rw [div_le_iff₀ hcp] at hpow
  rw [Real.rpow_neg hb.le, Real.rpow_neg ha.le, inv_le_iff_one_le_mul₀ hbp]
  calc (1 : ℝ) = a ^ p * (a ^ p)⁻¹ := (mul_inv_cancel₀ hap.ne').symm
    _ ≤ (b ^ p * c ^ p) * (a ^ p)⁻¹ := mul_le_mul_of_nonneg_right hpow (inv_nonneg.2 hap.le)
    _ = c ^ p * (a ^ p)⁻¹ * b ^ p := by ring

private lemma intervalIntegrable_rpow_norm_transportShear {d : ℕ} (β : ℝ) (z : PhaseSpace d)
    (p q : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ (‖transportShear s z‖ + 1) ^ (-β)) volume p q := by
  refine Continuous.intervalIntegrable ?_ p q
  refine Continuous.rpow_const ?_ fun s ↦ Or.inl (by linarith [norm_nonneg (transportShear s z)])
  exact ((continuous_const.sub (continuous_id.smul continuous_const)).norm).add continuous_const

private def ShearIntegralAsymp {d : ℕ} (β C : ℝ) (z : PhaseSpace d) : Prop :=
  C⁻¹ * (shearFactor β z / (‖z‖ + 1)) ≤
    ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) ∧
  ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) ≤
    C * (shearFactor β z / (‖z‖ + 1))

private lemma integral_rpow_norm_transportShear_small {d : ℕ} {β : ℝ} (hβ : 1 < β)
    {z : PhaseSpace d} (hz : ‖z‖ < 3) :
    ShearIntegralAsymp β (4 * (7 : ℝ) ^ β) z := by
  let C : ℝ := 4 * (7 : ℝ) ^ β
  change C⁻¹ * (shearFactor β z / (‖z‖ + 1)) ≤ _ ∧ _ ≤ C * (shearFactor β z / (‖z‖ + 1))
  have hβ0 : 0 < β := by linarith
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      (7 : ℝ) ^ (-β) ≤ (‖transportShear s z‖ + 1) ^ (-β) ∧
      (‖transportShear s z‖ + 1) ^ (-β) ≤ 1 := by
    intro s hs
    have hle7 : ‖transportShear s z‖ + 1 ≤ 7 := by
      linarith [norm_transportShear_le hs z]
    have hge1 : 1 ≤ ‖transportShear s z‖ + 1 := by linarith [norm_nonneg (transportShear s z)]
    refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)⟩
    rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow (by linarith) hle7 hβ0.le)
  have hint_low : (7 : ℝ) ^ (-β) ≤ ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (intervalIntegrable_rpow_norm_transportShear β z 0 1) fun s hs ↦ (hpt s hs).1
    simpa using h1
  have hint_high : ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) ≤ 1 := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_rpow_norm_transportShear β z 0 1) intervalIntegrable_const
      fun s hs ↦ (hpt s hs).2
    simpa using h1
  have hM_ge : 1 ≤ minShearNorm z + 1 := by linarith [minShearNorm_nonneg z]
  have hM_le : minShearNorm z + 1 ≤ 7 := by linarith [minShearNorm_le_two_mul_norm z]
  have hsh_low : (7 : ℝ) ^ (1 - β) ≤ shearFactor β z := by
    rw [shearFactor_def, show 1 - β = -(β - 1) by ring, Real.rpow_neg (by norm_num),
      Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow (by linarith) hM_le (by linarith))
  have hsh_high : shearFactor β z ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hM_ge (by linarith)
  have hz_ge : 1 ≤ ‖z‖ + 1 := by linarith [norm_nonneg z]
  have hz_le : ‖z‖ + 1 ≤ 4 := by linarith
  refine ⟨?_, ?_⟩
  · have hq_le : shearFactor β z / (‖z‖ + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hsh_high.trans hz_ge
    have hC_inv : C⁻¹ ≤ (7 : ℝ) ^ (-β) := by
      dsimp [C]
      rw [Real.rpow_neg (by norm_num)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (by linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 7) β])
    calc C⁻¹ * (shearFactor β z / (‖z‖ + 1))
        ≤ C⁻¹ * 1 := mul_le_mul_of_nonneg_left hq_le (inv_nonneg.2 hC_pos.le)
      _ = C⁻¹ := mul_one _
      _ ≤ (7 : ℝ) ^ (-β) := hC_inv
      _ ≤ ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) := hint_low
  · have hq_ge : (7 : ℝ) ^ (1 - β) / 4 ≤ shearFactor β z / (‖z‖ + 1) := by
      calc (7 : ℝ) ^ (1 - β) / 4 ≤ shearFactor β z / 4 := by gcongr
        _ ≤ shearFactor β z / (‖z‖ + 1) :=
            div_le_div_of_nonneg_left (shearFactor_pos β z).le (by linarith) hz_le
    have hC_mul : 1 ≤ C * ((7 : ℝ) ^ (1 - β) / 4) := by
      dsimp [C]
      have hpow : (7 : ℝ) ^ β * (7 : ℝ) ^ (1 - β) = 7 := by
        rw [← Real.rpow_add (by norm_num), show β + (1 - β) = 1 by ring, Real.rpow_one]
      calc (1 : ℝ) ≤ 7 := by norm_num
        _ = 4 * (7 : ℝ) ^ β * ((7 : ℝ) ^ (1 - β) / 4) := by
            calc (7 : ℝ) = (7 : ℝ) ^ β * (7 : ℝ) ^ (1 - β) := hpow.symm
              _ = 4 * (7 : ℝ) ^ β * ((7 : ℝ) ^ (1 - β) / 4) := by ring
    calc ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β)
        ≤ 1 := hint_high
      _ ≤ C * ((7 : ℝ) ^ (1 - β) / 4) := hC_mul
      _ ≤ C * (shearFactor β z / (‖z‖ + 1)) :=
          mul_le_mul_of_nonneg_left hq_ge hC_pos.le

private lemma integral_rpow_norm_transportShear_small_vel {d : ℕ} {β : ℝ} (hβ : 1 < β)
    {z : PhaseSpace d} (hz : 3 ≤ ‖z‖) (hv : ‖phaseVel z‖ ≤ ‖z‖ / 3) :
    ShearIntegralAsymp β ((6 : ℝ) ^ β) z := by
  let C : ℝ := (6 : ℝ) ^ β
  change C⁻¹ * (shearFactor β z / (‖z‖ + 1)) ≤ _ ∧ _ ≤ C * (shearFactor β z / (‖z‖ + 1))
  have hβ0 : 0 < β := by linarith
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hx_ge : 2 / 3 * ‖z‖ ≤ ‖phasePos z‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    have hsq := norm_phaseSpace_sq z
    have hv_sq : ‖phaseVel z‖ ^ 2 ≤ (‖z‖ / 3) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv 2
    nlinarith [norm_nonneg z]
  have hband : ∀ s ∈ Icc (0 : ℝ) 1,
      (‖z‖ + 1) / 3 ≤ ‖transportShear s z‖ + 1 ∧
      ‖transportShear s z‖ + 1 ≤ 2 * (‖z‖ + 1) := by
    intro s hs
    have hlow_norm : ‖z‖ / 3 ≤ ‖transportShear s z‖ := by
      have htri : ‖phasePos z‖ ≤ ‖transportShear s z‖ + ‖s • phaseVel z‖ := by
        calc ‖phasePos z‖
            = ‖transportShear s z + s • phaseVel z‖ := by simp [transportShear_def]
          _ ≤ ‖transportShear s z‖ + ‖s • phaseVel z‖ := norm_add_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at htri
      nlinarith [norm_nonneg (phaseVel z), hs.2]
    have hhigh_norm : ‖transportShear s z‖ ≤ 2 * ‖z‖ := norm_transportShear_le hs z
    exact ⟨by linarith, by linarith⟩
  have hM_low : (‖z‖ + 1) / 3 ≤ minShearNorm z + 1 := by
    obtain ⟨s₀, hs₀, hs₀_eq⟩ := exists_mem_Icc_eq_minShearNorm z
    rw [← hs₀_eq]
    exact (hband s₀ hs₀).1
  have hM_high : minShearNorm z + 1 ≤ 2 * (‖z‖ + 1) := by
    linarith [minShearNorm_le_two_mul_norm z]
  have hz1_pos : 0 < ‖z‖ + 1 := by linarith
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      (2 : ℝ) ^ (-β) * (‖z‖ + 1) ^ (-β) ≤ (‖transportShear s z‖ + 1) ^ (-β) ∧
      (‖transportShear s z‖ + 1) ^ (-β) ≤ (3 : ℝ) ^ β * (‖z‖ + 1) ^ (-β) := by
    intro s hs
    obtain ⟨hb1, hb2⟩ := hband s hs
    have hs_pos : 0 < ‖transportShear s z‖ + 1 := by linarith
    refine ⟨?_, rpow_neg_le_mul_of_div_le hz1_pos hs_pos (by norm_num) hβ0.le hb1⟩
    have hpow : (‖transportShear s z‖ + 1) ^ β ≤ (2 * (‖z‖ + 1)) ^ β :=
      Real.rpow_le_rpow hs_pos.le hb2 hβ0.le
    rw [Real.mul_rpow (by norm_num) hz1_pos.le] at hpow
    rw [Real.rpow_neg (by norm_num), Real.rpow_neg hz1_pos.le, Real.rpow_neg hs_pos.le, ← mul_inv]
    exact inv_anti₀ (Real.rpow_pos_of_pos hs_pos _) hpow
  have hint_low : (2 : ℝ) ^ (-β) * (‖z‖ + 1) ^ (-β) ≤
      ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (intervalIntegrable_rpow_norm_transportShear β z 0 1) fun s hs ↦ (hpt s hs).1
    simpa using h1
  have hint_high : ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) ≤
      (3 : ℝ) ^ β * (‖z‖ + 1) ^ (-β) := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_rpow_norm_transportShear β z 0 1) intervalIntegrable_const
      fun s hs ↦ (hpt s hs).2
    simpa using h1
  have hM_pos : 0 < minShearNorm z + 1 := by linarith [minShearNorm_nonneg z]
  have hsh_low : (2 : ℝ) ^ (1 - β) * (‖z‖ + 1) ^ (1 - β) ≤ shearFactor β z := by
    have hpow : (minShearNorm z + 1) ^ (β - 1) ≤ (2 * (‖z‖ + 1)) ^ (β - 1) :=
      Real.rpow_le_rpow hM_pos.le hM_high (by linarith)
    rw [Real.mul_rpow (by norm_num) hz1_pos.le] at hpow
    rw [shearFactor_def, show 1 - β = -(β - 1) by ring, Real.rpow_neg (by norm_num),
      Real.rpow_neg hz1_pos.le, Real.rpow_neg hM_pos.le, ← mul_inv]
    exact inv_anti₀ (Real.rpow_pos_of_pos hM_pos _) hpow
  have hsh_high : shearFactor β z ≤ (3 : ℝ) ^ (β - 1) * (‖z‖ + 1) ^ (1 - β) := by
    rw [shearFactor_def, show 1 - β = -(β - 1) by ring]
    exact rpow_neg_le_mul_of_div_le hz1_pos hM_pos (by norm_num) (by linarith) hM_low
  have hz_split : (‖z‖ + 1) ^ (1 - β) / (‖z‖ + 1) = (‖z‖ + 1) ^ (-β) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hz1_pos,
      show 1 - β + -1 = -β by ring]
  have h6 : (6 : ℝ) ^ β = (2 : ℝ) ^ β * (3 : ℝ) ^ β := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  refine ⟨?_, ?_⟩
  · have hq_le : shearFactor β z / (‖z‖ + 1) ≤ (3 : ℝ) ^ (β - 1) * (‖z‖ + 1) ^ (-β) := by
      calc shearFactor β z / (‖z‖ + 1)
          ≤ ((3 : ℝ) ^ (β - 1) * (‖z‖ + 1) ^ (1 - β)) / (‖z‖ + 1) := by gcongr
        _ = (3 : ℝ) ^ (β - 1) * ((‖z‖ + 1) ^ (1 - β) / (‖z‖ + 1)) := by ring
        _ = (3 : ℝ) ^ (β - 1) * (‖z‖ + 1) ^ (-β) := by rw [hz_split]
    have hC_step : C⁻¹ * (3 : ℝ) ^ (β - 1) ≤ (2 : ℝ) ^ (-β) := by
      dsimp [C]
      rw [h6, mul_inv, Real.rpow_neg (by norm_num)]
      have h3_le : ((3 : ℝ) ^ β)⁻¹ * (3 : ℝ) ^ (β - 1) ≤ 1 := by
        rw [← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num),
          show -β + (β - 1) = -1 by ring]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
      calc ((2 : ℝ) ^ β)⁻¹ * ((3 : ℝ) ^ β)⁻¹ * (3 : ℝ) ^ (β - 1)
          = ((2 : ℝ) ^ β)⁻¹ * (((3 : ℝ) ^ β)⁻¹ * (3 : ℝ) ^ (β - 1)) := by ring
        _ ≤ ((2 : ℝ) ^ β)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left h3_le (by positivity)
        _ = ((2 : ℝ) ^ β)⁻¹ := mul_one _
    calc C⁻¹ * (shearFactor β z / (‖z‖ + 1))
        ≤ C⁻¹ * ((3 : ℝ) ^ (β - 1) * (‖z‖ + 1) ^ (-β)) :=
          mul_le_mul_of_nonneg_left hq_le (inv_nonneg.2 hC_pos.le)
      _ = (C⁻¹ * (3 : ℝ) ^ (β - 1)) * (‖z‖ + 1) ^ (-β) := by ring
      _ ≤ (2 : ℝ) ^ (-β) * (‖z‖ + 1) ^ (-β) :=
          mul_le_mul_of_nonneg_right hC_step (by positivity)
      _ ≤ ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) := hint_low
  · have hq_ge : (2 : ℝ) ^ (1 - β) * (‖z‖ + 1) ^ (-β) ≤ shearFactor β z / (‖z‖ + 1) := by
      calc (2 : ℝ) ^ (1 - β) * (‖z‖ + 1) ^ (-β)
          = (2 : ℝ) ^ (1 - β) * ((‖z‖ + 1) ^ (1 - β) / (‖z‖ + 1)) := by rw [hz_split]
        _ = ((2 : ℝ) ^ (1 - β) * (‖z‖ + 1) ^ (1 - β)) / (‖z‖ + 1) := by ring
        _ ≤ shearFactor β z / (‖z‖ + 1) := by gcongr
    have hC_step : (3 : ℝ) ^ β ≤ C * (2 : ℝ) ^ (1 - β) := by
      dsimp [C]
      rw [h6]
      have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ β * (2 : ℝ) ^ (1 - β) := by
        rw [← Real.rpow_add (by norm_num), show β + (1 - β) = 1 by ring, Real.rpow_one]
        norm_num
      calc (3 : ℝ) ^ β = (3 : ℝ) ^ β * 1 := (mul_one _).symm
        _ ≤ (3 : ℝ) ^ β * ((2 : ℝ) ^ β * (2 : ℝ) ^ (1 - β)) :=
            mul_le_mul_of_nonneg_left h2_ge (by positivity)
        _ = (2 : ℝ) ^ β * (3 : ℝ) ^ β * (2 : ℝ) ^ (1 - β) := by ring
    calc ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β)
        ≤ (3 : ℝ) ^ β * (‖z‖ + 1) ^ (-β) := hint_high
      _ ≤ (C * (2 : ℝ) ^ (1 - β)) * (‖z‖ + 1) ^ (-β) :=
          mul_le_mul_of_nonneg_right hC_step (by positivity)
      _ = C * ((2 : ℝ) ^ (1 - β) * (‖z‖ + 1) ^ (-β)) := by ring
      _ ≤ C * (shearFactor β z / (‖z‖ + 1)) :=
          mul_le_mul_of_nonneg_left hq_ge hC_pos.le

private lemma integral_rpow_norm_transportShear_of_L_bounds {d : ℕ} {β : ℝ} (hβ : 1 < β)
    {z : PhaseSpace d} {y : EuclideanSpace ℝ (Fin d)} {s₀ : ℝ}
    (hshear_sq : ∀ s : ℝ, ‖transportShear s z‖ ^ 2 = ‖y‖ ^ 2 + ((s - s₀) * ‖phaseVel z‖) ^ 2)
    {B : ℝ} (hB_pos : 0 < B)
    (hB_low : ∀ s ∈ Icc (0 : ℝ) 1, B ≤ ‖y‖ + |s - s₀| * ‖phaseVel z‖ + 1)
    (hB_high : ∃ s ∈ Icc (0 : ℝ) 1, ‖y‖ + |s - s₀| * ‖phaseVel z‖ + 1 ≤ B)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (hI_low : (c₀ / (β - 1)) * (B ^ (1 - β) / (‖z‖ + 1)) ≤
      ∫ s in (0 : ℝ)..1, (‖y‖ + |s - s₀| * ‖phaseVel z‖ + 1) ^ (-β))
    (hI_high : ∫ s in (0 : ℝ)..1, (‖y‖ + |s - s₀| * ‖phaseVel z‖ + 1) ^ (-β) ≤
      (8 / (β - 1)) * (B ^ (1 - β) / (‖z‖ + 1))) :
    ShearIntegralAsymp β
      (max ((2 : ℝ) ^ β * (β - 1) / c₀) ((2 : ℝ) ^ (2 * β - 1) * (8 / (β - 1)))) z := by
  let C : ℝ := max ((2 : ℝ) ^ β * (β - 1) / c₀) ((2 : ℝ) ^ (2 * β - 1) * (8 / (β - 1)))
  change C⁻¹ * (shearFactor β z / (‖z‖ + 1)) ≤ _ ∧ _ ≤ C * (shearFactor β z / (‖z‖ + 1))
  have hβ0 : 0 < β := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  have hC_pos : 0 < C := by
    dsimp [C]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set v := phaseVel z
  let L : ℝ → ℝ := fun s ↦ ‖y‖ + |s - s₀| * ‖v‖ + 1
  have hL_pos : ∀ s : ℝ, 0 < L s := fun s ↦ by dsimp [L]; positivity
  have hL_comp : ∀ s : ℝ,
      L s / 2 ≤ ‖transportShear s z‖ + 1 ∧ ‖transportShear s z‖ + 1 ≤ L s := by
    intro s
    have hsq := hshear_sq s
    have habs_sq : (|s - s₀| * ‖v‖) ^ 2 = ((s - s₀) * ‖v‖) ^ 2 := by
      rw [mul_pow, sq_abs, mul_pow]
    have hle1 : ‖transportShear s z‖ ≤ ‖y‖ + |s - s₀| * ‖v‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [hsq, ← habs_sq, add_sq]
      linarith [mul_nonneg (norm_nonneg y) (mul_nonneg (abs_nonneg (s - s₀)) (norm_nonneg v))]
    have hle2 : ‖y‖ + |s - s₀| * ‖v‖ ≤ 2 * ‖transportShear s z‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have h1 : (‖y‖ + |s - s₀| * ‖v‖) ^ 2 ≤ 2 * (‖y‖ ^ 2 + (|s - s₀| * ‖v‖) ^ 2) := by
        nlinarith [sq_nonneg (‖y‖ - |s - s₀| * ‖v‖)]
      rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hsq, ← habs_sq]
      linarith [sq_nonneg ‖y‖, sq_nonneg (|s - s₀| * ‖v‖)]
    dsimp [L]
    exact ⟨by linarith, by linarith⟩
  have hL_int : IntervalIntegrable (fun s : ℝ ↦ (L s) ^ (-β)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    refine Continuous.rpow_const ?_ fun s ↦ Or.inl (hL_pos s).ne'
    dsimp [L]
    exact (continuous_const.add ((continuous_id.sub continuous_const).abs.mul
      continuous_const)).add continuous_const
  have hint_L_comp :
      ∫ s in (0 : ℝ)..1, (L s) ^ (-β) ≤
        ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) ∧
      ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) ≤
        (2 : ℝ) ^ β * ∫ s in (0 : ℝ)..1, (L s) ^ (-β) := by
    refine ⟨?_, ?_⟩
    · refine intervalIntegral.integral_mono_on zero_le_one hL_int
        (intervalIntegrable_rpow_norm_transportShear β z 0 1) fun s _ ↦ ?_
      rw [Real.rpow_neg (hL_pos s).le,
        Real.rpow_neg (by linarith [norm_nonneg (transportShear s z)])]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [norm_nonneg (transportShear s z)]) _)
        (Real.rpow_le_rpow (by linarith [norm_nonneg (transportShear s z)]) (hL_comp s).2 hβ0.le)
    · have hmul : (2 : ℝ) ^ β * ∫ s in (0 : ℝ)..1, (L s) ^ (-β) =
          ∫ s in (0 : ℝ)..1, (2 : ℝ) ^ β * (L s) ^ (-β) :=
        (intervalIntegral.integral_const_mul _ _).symm
      rw [hmul]
      refine intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_rpow_norm_transportShear β z 0 1) (hL_int.const_mul _) fun s _ ↦ ?_
      exact rpow_neg_le_mul_of_div_le (hL_pos s)
        (by linarith [norm_nonneg (transportShear s z)]) (by norm_num) hβ0.le (hL_comp s).1
  obtain ⟨s₁, hs₁_mem, hs₁_le⟩ := hB_high
  have hM_low : B / 2 ≤ minShearNorm z + 1 := by
    obtain ⟨s₂, hs₂, hs₂_eq⟩ := exists_mem_Icc_eq_minShearNorm z
    rw [← hs₂_eq]
    linarith [hB_low s₂ hs₂, (hL_comp s₂).1]
  have hM_high : minShearNorm z + 1 ≤ B := by
    calc minShearNorm z + 1 ≤ ‖transportShear s₁ z‖ + 1 := by
          linarith [minShearNorm_le_of_mem_Icc z hs₁_mem]
      _ ≤ L s₁ := (hL_comp s₁).2
      _ ≤ B := hs₁_le
  have hM_pos : 0 < minShearNorm z + 1 := by linarith [minShearNorm_nonneg z]
  have hsh_low : (2 : ℝ) ^ (1 - β) * B ^ (1 - β) ≤ shearFactor β z := by
    have hpow : (minShearNorm z + 1) ^ (β - 1) ≤ B ^ (β - 1) :=
      Real.rpow_le_rpow hM_pos.le hM_high hβ1.le
    rw [shearFactor_def, show 1 - β = -(β - 1) by ring, Real.rpow_neg hB_pos.le,
      Real.rpow_neg hM_pos.le]
    have h2le : (2 : ℝ) ^ (-(β - 1)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    calc (2 : ℝ) ^ (-(β - 1)) * (B ^ (β - 1))⁻¹ ≤ 1 * (B ^ (β - 1))⁻¹ :=
          mul_le_mul_of_nonneg_right h2le (by positivity)
      _ = (B ^ (β - 1))⁻¹ := one_mul _
      _ ≤ ((minShearNorm z + 1) ^ (β - 1))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hM_pos _) hpow
  have hsh_high : shearFactor β z ≤ (2 : ℝ) ^ (β - 1) * B ^ (1 - β) := by
    rw [shearFactor_def, show 1 - β = -(β - 1) by ring]
    exact rpow_neg_le_mul_of_div_le hB_pos hM_pos (by norm_num) hβ1.le hM_low
  have hz1_pos : 0 < ‖z‖ + 1 := by linarith [norm_nonneg z]
  refine ⟨?_, ?_⟩
  · have hC1 : (2 : ℝ) ^ β * (β - 1) / c₀ ≤ C := le_max_left _ _
    have hC1_inv : C⁻¹ ≤ c₀ / ((2 : ℝ) ^ β * (β - 1)) := by
      have hpos1 : 0 < (2 : ℝ) ^ β * (β - 1) / c₀ := by positivity
      have h1 := inv_anti₀ hpos1 hC1
      rwa [inv_div] at h1
    have h2_ratio : (2 : ℝ) ^ (β - 1) / (2 : ℝ) ^ β ≤ 1 := by
      rw [div_le_one (Real.rpow_pos_of_pos (by norm_num) _)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hB1_nonneg : 0 ≤ B ^ (1 - β) := (Real.rpow_pos_of_pos hB_pos _).le
    have hrearr1 : (c₀ / ((2 : ℝ) ^ β * (β - 1))) *
          (((2 : ℝ) ^ (β - 1) * B ^ (1 - β)) / (‖z‖ + 1)) =
        ((2 : ℝ) ^ (β - 1) / (2 : ℝ) ^ β) *
          ((c₀ / (β - 1)) * (B ^ (1 - β) / (‖z‖ + 1))) := by
      have h2p : (2 : ℝ) ^ β ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hb1 : β - 1 ≠ 0 := hβ1.ne'
      field_simp [h2p, hb1]
    have hq_le : shearFactor β z / (‖z‖ + 1) ≤
        ((2 : ℝ) ^ (β - 1) * B ^ (1 - β)) / (‖z‖ + 1) :=
      div_le_div_of_nonneg_right hsh_high hz1_pos.le
    calc C⁻¹ * (shearFactor β z / (‖z‖ + 1))
        ≤ (c₀ / ((2 : ℝ) ^ β * (β - 1))) *
            (((2 : ℝ) ^ (β - 1) * B ^ (1 - β)) / (‖z‖ + 1)) :=
          mul_le_mul hC1_inv hq_le (div_nonneg (shearFactor_pos β z).le hz1_pos.le) (by positivity)
      _ = ((2 : ℝ) ^ (β - 1) / (2 : ℝ) ^ β) *
            ((c₀ / (β - 1)) * (B ^ (1 - β) / (‖z‖ + 1))) := hrearr1
      _ ≤ 1 * ((c₀ / (β - 1)) * (B ^ (1 - β) / (‖z‖ + 1))) :=
          mul_le_mul_of_nonneg_right h2_ratio (by positivity)
      _ = (c₀ / (β - 1)) * (B ^ (1 - β) / (‖z‖ + 1)) := one_mul _
      _ ≤ ∫ s in (0 : ℝ)..1, (L s) ^ (-β) := hI_low
      _ ≤ ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) := hint_L_comp.1
  · have hC2 : (2 : ℝ) ^ (2 * β - 1) * (8 / (β - 1)) ≤ C := le_max_right _ _
    have h2_id : (2 : ℝ) ^ (2 * β - 1) * (2 : ℝ) ^ (1 - β) = (2 : ℝ) ^ β := by
      rw [← Real.rpow_add (by norm_num), show (2 * β - 1) + (1 - β) = β by ring]
    have hrearr2 : (2 : ℝ) ^ β * ((8 / (β - 1)) * (B ^ (1 - β) / (‖z‖ + 1))) =
        ((2 : ℝ) ^ (2 * β - 1) * (8 / (β - 1))) *
          (((2 : ℝ) ^ (1 - β) * B ^ (1 - β)) / (‖z‖ + 1)) := by
      rw [← h2_id]
      ring
    have hq_ge : ((2 : ℝ) ^ (1 - β) * B ^ (1 - β)) / (‖z‖ + 1) ≤
        shearFactor β z / (‖z‖ + 1) :=
      div_le_div_of_nonneg_right hsh_low hz1_pos.le
    calc ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β)
        ≤ (2 : ℝ) ^ β * ∫ s in (0 : ℝ)..1, (L s) ^ (-β) := hint_L_comp.2
      _ ≤ (2 : ℝ) ^ β * ((8 / (β - 1)) * (B ^ (1 - β) / (‖z‖ + 1))) :=
          mul_le_mul_of_nonneg_left hI_high (by positivity)
      _ = ((2 : ℝ) ^ (2 * β - 1) * (8 / (β - 1))) *
            (((2 : ℝ) ^ (1 - β) * B ^ (1 - β)) / (‖z‖ + 1)) := hrearr2
      _ ≤ C * (shearFactor β z / (‖z‖ + 1)) :=
          mul_le_mul hC2 hq_ge (by positivity) hC_pos.le

private def largeVelC₀ (β : ℝ) : ℝ :=
  min (1 - (10 / 9 : ℝ) ^ (1 - β)) (1 - (9 / 8 : ℝ) ^ (1 - β))

private lemma largeVelC₀_pos {β : ℝ} (hβ : 1 < β) : 0 < largeVelC₀ β := by
  dsimp [largeVelC₀]
  refine lt_min (sub_pos.2 ?_) (sub_pos.2 ?_)
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

private def largeVelC (β : ℝ) : ℝ :=
  max ((2 : ℝ) ^ β * (β - 1) / largeVelC₀ β) ((2 : ℝ) ^ (2 * β - 1) * (8 / (β - 1)))

private lemma integral_rpow_norm_transportShear_large_vel_in {d : ℕ} {β : ℝ} (hβ : 1 < β)
    {z : PhaseSpace d} (hz : 3 ≤ ‖z‖) (hv : ‖z‖ / 3 < ‖phaseVel z‖)
    {y : EuclideanSpace ℝ (Fin d)} {s₀ : ℝ} (hs₀0 : 0 ≤ s₀) (hs₀1 : s₀ ≤ 1)
    (hshear_sq : ∀ s : ℝ, ‖transportShear s z‖ ^ 2 = ‖y‖ ^ 2 + ((s - s₀) * ‖phaseVel z‖) ^ 2)
    (hy_le_z : ‖y‖ ≤ ‖z‖) :
    (largeVelC β)⁻¹ * (shearFactor β z / (‖z‖ + 1)) ≤
      ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) ∧
    ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) ≤
      largeVelC β * (shearFactor β z / (‖z‖ + 1)) := by
  let c₀ : ℝ := largeVelC₀ β
  let C : ℝ := largeVelC β
  change C⁻¹ * (shearFactor β z / (‖z‖ + 1)) ≤ _ ∧ _ ≤ C * (shearFactor β z / (‖z‖ + 1))
  have hβ1 : 0 < β - 1 := by linarith
  have hc₀_pos : 0 < c₀ := largeVelC₀_pos hβ
  set v := phaseVel z
  have hv_pos : 0 < ‖v‖ := by linarith
  let B : ℝ := ‖y‖ + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hL_int : IntervalIntegrable (fun s : ℝ ↦ (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β)) volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    refine Continuous.rpow_const ?_ fun s ↦ Or.inl (by positivity)
    exact (continuous_const.add ((continuous_id.sub continuous_const).abs.mul
      continuous_const)).add continuous_const
  have hs₀_uIcc : s₀ ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact ⟨hs₀0, hs₀1⟩
  have hsplit : ∫ s in (0 : ℝ)..1, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β) =
      (∫ s in (0 : ℝ)..s₀, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β)) +
      (∫ s in s₀..1, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hL_int.mono_set (uIcc_subset_uIcc_left hs₀_uIcc))
      (hL_int.mono_set (uIcc_subset_uIcc_right hs₀_uIcc))).symm
  have hint_left : ∫ s in (0 : ℝ)..s₀, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β) =
      (B ^ (1 - β) - (‖y‖ + s₀ * ‖v‖ + 1) ^ (1 - β)) / (‖v‖ * (β - 1)) := by
    have hcongr : ∫ s in (0 : ℝ)..s₀, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β) =
        ∫ s in (0 : ℝ)..s₀, (‖y‖ + ‖v‖ * (s₀ - s) + 1) ^ (-β) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hs₀0] at hs
      rw [abs_of_nonpos (sub_nonpos.2 hs.2)]
      ring_nf
    have hpos_l : 0 < ‖y‖ + ‖v‖ * (s₀ - s₀) + 1 := by
      have : ‖y‖ + ‖v‖ * (s₀ - s₀) + 1 = ‖y‖ + 1 := by ring
      rw [this]; positivity
    rw [hcongr, integral_linear_sub_rpow_neg hβ hv_pos hs₀0 hpos_l]
    have hsub0 : ‖y‖ + ‖v‖ * (s₀ - s₀) + 1 = B := by dsimp [B]; ring
    have hsub1 : ‖y‖ + ‖v‖ * (s₀ - 0) + 1 = ‖y‖ + s₀ * ‖v‖ + 1 := by ring
    rw [hsub0, hsub1]
  have hint_right : ∫ s in s₀..1, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β) =
      (B ^ (1 - β) - (‖y‖ + (1 - s₀) * ‖v‖ + 1) ^ (1 - β)) / (‖v‖ * (β - 1)) := by
    have hcongr : ∫ s in s₀..1, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β) =
        ∫ s in s₀..1, ((‖y‖ - ‖v‖ * s₀) + ‖v‖ * s + 1) ^ (-β) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hs₀1] at hs
      rw [abs_of_nonneg (sub_nonneg.2 hs.1)]
      ring_nf
    have hpos_r : 0 < (‖y‖ - ‖v‖ * s₀) + ‖v‖ * s₀ + 1 := by
      have : (‖y‖ - ‖v‖ * s₀) + ‖v‖ * s₀ + 1 = ‖y‖ + 1 := by ring
      rw [this]; positivity
    rw [hcongr, integral_linear_add_rpow_neg hβ hv_pos hs₀1 hpos_r]
    have hadd0 : (‖y‖ - ‖v‖ * s₀) + ‖v‖ * s₀ + 1 = B := by dsimp [B]; ring
    have hadd1 : (‖y‖ - ‖v‖ * s₀) + ‖v‖ * 1 + 1 = ‖y‖ + (1 - s₀) * ‖v‖ + 1 := by ring
    rw [hadd0, hadd1]
  have hleft_nonneg : 0 ≤ ∫ s in (0 : ℝ)..s₀, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β) :=
    intervalIntegral.integral_nonneg hs₀0 fun s _ ↦ (Real.rpow_pos_of_pos (by positivity) _).le
  have hright_nonneg : 0 ≤ ∫ s in s₀..1, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β) :=
    intervalIntegral.integral_nonneg hs₀1 fun s _ ↦ (Real.rpow_pos_of_pos (by positivity) _).le
  have hB_le_v : B ≤ 4 * ‖v‖ := by dsimp [B]; linarith
  have hsub_half : c₀ * B ^ (1 - β) ≤ B ^ (1 - β) - (‖y‖ + (1 / 2 : ℝ) * ‖v‖ + 1) ^ (1 - β) := by
    have hratio : (9 / 8 : ℝ) * B ≤ ‖y‖ + (1 / 2 : ℝ) * ‖v‖ + 1 := by dsimp [B]; linarith
    have hpow : (‖y‖ + (1 / 2 : ℝ) * ‖v‖ + 1) ^ (1 - β) ≤ ((9 / 8 : ℝ) * B) ^ (1 - β) := by
      rw [show 1 - β = -(β - 1) by ring, Real.rpow_neg (by linarith),
        Real.rpow_neg (mul_pos (by norm_num) hB_pos).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos (by norm_num) hB_pos) _)
        (Real.rpow_le_rpow (mul_pos (by norm_num) hB_pos).le hratio hβ1.le)
    rw [Real.mul_rpow (by norm_num) hB_pos.le] at hpow
    have hc₀2 : c₀ ≤ 1 - (9 / 8 : ℝ) ^ (1 - β) := min_le_right _ _
    nlinarith [Real.rpow_pos_of_pos hB_pos (1 - β)]
  refine integral_rpow_norm_transportShear_of_L_bounds hβ hshear_sq hB_pos
    (fun s _ ↦ by dsimp [B]; nlinarith [abs_nonneg (s - s₀)])
    ⟨s₀, ⟨hs₀0, hs₀1⟩, by dsimp [B]; simp⟩
    hc₀_pos ?_ ?_
  · rw [hsplit]
    have hb1 : β - 1 ≠ 0 := hβ1.ne'
    have hz1 : ‖z‖ + 1 ≠ 0 := by linarith [norm_nonneg z]
    have heq1 : (c₀ / (β - 1)) * (B ^ (1 - β) / (‖z‖ + 1)) =
        (c₀ * B ^ (1 - β)) / ((‖z‖ + 1) * (β - 1)) := by field_simp [hb1, hz1]
    rw [heq1]
    have hstep : (c₀ * B ^ (1 - β)) / (‖v‖ * (β - 1)) ≤
        (∫ s in (0 : ℝ)..s₀, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β)) +
        (∫ s in s₀..1, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β)) := by
      rcases le_or_gt (1 / 2 : ℝ) s₀ with hs_half | hs_half
      · have hmono : (‖y‖ + s₀ * ‖v‖ + 1) ^ (1 - β) ≤
            (‖y‖ + (1 / 2 : ℝ) * ‖v‖ + 1) ^ (1 - β) := by
          rw [show 1 - β = -(β - 1) by ring,
            Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) (by nlinarith) hβ1.le)
        have h1 : (c₀ * B ^ (1 - β)) / (‖v‖ * (β - 1)) ≤
            ∫ s in (0 : ℝ)..s₀, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β) := by
          rw [hint_left]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      · have hmono : (‖y‖ + (1 - s₀) * ‖v‖ + 1) ^ (1 - β) ≤
            (‖y‖ + (1 / 2 : ℝ) * ‖v‖ + 1) ^ (1 - β) := by
          rw [show 1 - β = -(β - 1) by ring,
            Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) (by nlinarith) hβ1.le)
        have h2 : (c₀ * B ^ (1 - β)) / (‖v‖ * (β - 1)) ≤
            ∫ s in s₀..1, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β) := by
          rw [hint_right]
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
    have hv_le_z : ‖v‖ ≤ ‖z‖ := norm_phaseVel_le z
    calc (c₀ * B ^ (1 - β)) / ((‖z‖ + 1) * (β - 1))
        ≤ (c₀ * B ^ (1 - β)) / (‖v‖ * (β - 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      _ ≤ (∫ s in (0 : ℝ)..s₀, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β)) +
          (∫ s in s₀..1, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β)) := hstep
  · rw [hsplit, hint_left, hint_right]
    have h1 : B ^ (1 - β) - (‖y‖ + s₀ * ‖v‖ + 1) ^ (1 - β) ≤ B ^ (1 - β) := by
      linarith [Real.rpow_pos_of_pos (by positivity : 0 < ‖y‖ + s₀ * ‖v‖ + 1) (1 - β)]
    have h2 : B ^ (1 - β) - (‖y‖ + (1 - s₀) * ‖v‖ + 1) ^ (1 - β) ≤ B ^ (1 - β) := by
      linarith [Real.rpow_pos_of_pos (by positivity : 0 < ‖y‖ + (1 - s₀) * ‖v‖ + 1) (1 - β)]
    have hv_ge : (‖z‖ + 1) / 4 ≤ ‖v‖ := by linarith
    have hb1 : β - 1 ≠ 0 := hβ1.ne'
    have hz1 : ‖z‖ + 1 ≠ 0 := by linarith [norm_nonneg z]
    have heq2 : (2 * B ^ (1 - β)) / (((‖z‖ + 1) / 4) * (β - 1)) =
        (8 / (β - 1)) * (B ^ (1 - β) / (‖z‖ + 1)) := by field_simp [hb1, hz1]; ring
    calc (B ^ (1 - β) - (‖y‖ + s₀ * ‖v‖ + 1) ^ (1 - β)) / (‖v‖ * (β - 1)) +
          (B ^ (1 - β) - (‖y‖ + (1 - s₀) * ‖v‖ + 1) ^ (1 - β)) / (‖v‖ * (β - 1))
        ≤ B ^ (1 - β) / (‖v‖ * (β - 1)) + B ^ (1 - β) / (‖v‖ * (β - 1)) := by
          gcongr
      _ = (2 * B ^ (1 - β)) / (‖v‖ * (β - 1)) := by ring
      _ ≤ (2 * B ^ (1 - β)) / (((‖z‖ + 1) / 4) * (β - 1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      _ = (8 / (β - 1)) * (B ^ (1 - β) / (‖z‖ + 1)) := heq2

private lemma integral_rpow_norm_transportShear_large_vel_out {d : ℕ} {β : ℝ} (hβ : 1 < β)
    {z : PhaseSpace d} (hz : 3 ≤ ‖z‖) (hv : ‖z‖ / 3 < ‖phaseVel z‖)
    {y : EuclideanSpace ℝ (Fin d)} {s₀ A : ℝ}
    (hshear_sq : ∀ s : ℝ, ‖transportShear s z‖ ^ 2 = ‖y‖ ^ 2 + ((s - s₀) * ‖phaseVel z‖) ^ 2)
    (hA_nonneg : 0 ≤ A) (hA_le : A + 1 ≤ 3 * ‖z‖)
    (hL_low : ∀ s ∈ Icc (0 : ℝ) 1, A + 1 ≤ ‖y‖ + |s - s₀| * ‖phaseVel z‖ + 1)
    (hL_hit : ∃ s ∈ Icc (0 : ℝ) 1, ‖y‖ + |s - s₀| * ‖phaseVel z‖ + 1 ≤ A + 1)
    (hint_eq : ∫ s in (0 : ℝ)..1, (‖y‖ + |s - s₀| * ‖phaseVel z‖ + 1) ^ (-β) =
      ((A + 1) ^ (1 - β) - (A + ‖phaseVel z‖ + 1) ^ (1 - β)) / (‖phaseVel z‖ * (β - 1))) :
    (largeVelC β)⁻¹ * (shearFactor β z / (‖z‖ + 1)) ≤
      ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) ∧
    ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) ≤
      largeVelC β * (shearFactor β z / (‖z‖ + 1)) := by
  let c₀ : ℝ := largeVelC₀ β
  let C : ℝ := largeVelC β
  change C⁻¹ * (shearFactor β z / (‖z‖ + 1)) ≤ _ ∧ _ ≤ C * (shearFactor β z / (‖z‖ + 1))
  have hβ1 : 0 < β - 1 := by linarith
  have hc₀_pos : 0 < c₀ := largeVelC₀_pos hβ
  set v := phaseVel z
  have hv_pos : 0 < ‖v‖ := by linarith
  have hv_le_z : ‖v‖ ≤ ‖z‖ := norm_phaseVel_le z
  have hz1_pos : 0 < ‖z‖ + 1 := by linarith
  have hB_pos : 0 < A + 1 := by linarith
  have hA1_le : A + 1 ≤ 9 * ‖v‖ := by linarith
  have hsub_ge : c₀ * (A + 1) ^ (1 - β) ≤ (A + 1) ^ (1 - β) - (A + ‖v‖ + 1) ^ (1 - β) := by
    have hratio : (10 / 9 : ℝ) * (A + 1) ≤ A + ‖v‖ + 1 := by linarith
    have hpow : (A + ‖v‖ + 1) ^ (1 - β) ≤ ((10 / 9 : ℝ) * (A + 1)) ^ (1 - β) := by
      rw [show 1 - β = -(β - 1) by ring, Real.rpow_neg (by linarith),
        Real.rpow_neg (by linarith)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow (by linarith) hratio hβ1.le)
    rw [Real.mul_rpow (by norm_num) hB_pos.le] at hpow
    have hc₀1 : c₀ ≤ 1 - (10 / 9 : ℝ) ^ (1 - β) := min_le_left _ _
    nlinarith [Real.rpow_pos_of_pos hB_pos (1 - β)]
  refine integral_rpow_norm_transportShear_of_L_bounds hβ hshear_sq hB_pos hL_low hL_hit
    hc₀_pos ?_ ?_
  · rw [hint_eq]
    have hb1 : β - 1 ≠ 0 := hβ1.ne'
    have heq1 : (c₀ / (β - 1)) * ((A + 1) ^ (1 - β) / (‖z‖ + 1)) =
        (c₀ * (A + 1) ^ (1 - β)) / ((‖z‖ + 1) * (β - 1)) := by
      field_simp [hb1, hz1_pos.ne']
    rw [heq1]
    calc (c₀ * (A + 1) ^ (1 - β)) / ((‖z‖ + 1) * (β - 1))
        ≤ ((A + 1) ^ (1 - β) - (A + ‖v‖ + 1) ^ (1 - β)) / ((‖z‖ + 1) * (β - 1)) :=
          div_le_div_of_nonneg_right hsub_ge (by positivity)
      _ ≤ ((A + 1) ^ (1 - β) - (A + ‖v‖ + 1) ^ (1 - β)) / (‖v‖ * (β - 1)) :=
          div_le_div_of_nonneg_left
            (le_trans (by positivity) hsub_ge) (by positivity) (by nlinarith)
  · rw [hint_eq]
    have hnum : (A + 1) ^ (1 - β) - (A + ‖v‖ + 1) ^ (1 - β) ≤ (A + 1) ^ (1 - β) := by
      linarith [Real.rpow_pos_of_pos (by linarith : 0 < A + ‖v‖ + 1) (1 - β)]
    have hv_ge : (‖z‖ + 1) / 4 ≤ ‖v‖ := by linarith
    have hb1 : β - 1 ≠ 0 := hβ1.ne'
    have heq2 : (A + 1) ^ (1 - β) / (((‖z‖ + 1) / 4) * (β - 1)) =
        (4 / (β - 1)) * ((A + 1) ^ (1 - β) / (‖z‖ + 1)) := by
      field_simp [hb1, hz1_pos.ne']
    calc ((A + 1) ^ (1 - β) - (A + ‖v‖ + 1) ^ (1 - β)) / (‖v‖ * (β - 1))
        ≤ (A + 1) ^ (1 - β) / (‖v‖ * (β - 1)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (A + 1) ^ (1 - β) / (((‖z‖ + 1) / 4) * (β - 1)) :=
          div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hB_pos (1 - β)).le
            (by positivity) (by nlinarith)
      _ = (4 / (β - 1)) * ((A + 1) ^ (1 - β) / (‖z‖ + 1)) := heq2
      _ ≤ (8 / (β - 1)) * ((A + 1) ^ (1 - β) / (‖z‖ + 1)) := by gcongr; norm_num

private lemma integral_rpow_norm_transportShear_large_vel {d : ℕ} {β : ℝ} (hβ : 1 < β)
    {z : PhaseSpace d} (hz : 3 ≤ ‖z‖) (hv : ‖z‖ / 3 < ‖phaseVel z‖) :
    (largeVelC β)⁻¹ * (shearFactor β z / (‖z‖ + 1)) ≤
      ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) ∧
    ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) ≤
      largeVelC β * (shearFactor β z / (‖z‖ + 1)) := by
  set x := phasePos z
  set v := phaseVel z
  have hv_pos : 0 < ‖v‖ := by linarith
  let s₀ : ℝ := ⟪x, v⟫ / ‖v‖ ^ 2
  let y : EuclideanSpace ℝ (Fin d) := x - s₀ • v
  have hy_orth : ⟪y, v⟫ = 0 := by
    dsimp [y, s₀]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [pow_ne_zero 2 hv_pos.ne']
    ring
  have hshear_sq : ∀ s : ℝ, ‖transportShear s z‖ ^ 2 = ‖y‖ ^ 2 + ((s - s₀) * ‖v‖) ^ 2 := by
    intro s
    have hvec : transportShear s z = y + (s₀ - s) • v := by
      rw [transportShear_def]; dsimp [y, x, v]; module
    have horth_s : ⟪y, (s₀ - s) • v⟫ = 0 := by
      rw [real_inner_smul_right, hy_orth, mul_zero]
    rw [hvec, norm_add_sq_real, horth_s, norm_smul, Real.norm_eq_abs]
    have habs_sq : (|s₀ - s| * ‖v‖) ^ 2 = ((s - s₀) * ‖v‖) ^ 2 := by
      rw [mul_pow, sq_abs, mul_pow]; ring
    linarith
  have hz_pyth : ‖z‖ ^ 2 = ‖y‖ ^ 2 + (s₀ * ‖v‖) ^ 2 + ‖v‖ ^ 2 := by
    have h0 := hshear_sq 0
    simp only [transportShear_zero_left, zero_sub, neg_mul, neg_sq] at h0
    rw [norm_phaseSpace_sq]
    change ‖x‖ ^ 2 + ‖v‖ ^ 2 = _
    linarith
  have hy_le_z : ‖y‖ ≤ ‖z‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    nlinarith [hz_pyth, sq_nonneg (s₀ * ‖v‖), sq_nonneg ‖v‖]
  have hs₀v_abs_le_z : |s₀| * ‖v‖ ≤ ‖z‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have habs_sq : (|s₀| * ‖v‖) ^ 2 = (s₀ * ‖v‖) ^ 2 := by rw [mul_pow, sq_abs, mul_pow]
    nlinarith [hz_pyth, sq_nonneg ‖y‖, sq_nonneg ‖v‖]
  rcases lt_or_ge s₀ 0 with hs₀_neg | hs₀_nonneg
  · let A : ℝ := ‖y‖ + |s₀| * ‖v‖
    have hL_eq : ∀ s ∈ Icc (0 : ℝ) 1, ‖y‖ + |s - s₀| * ‖v‖ + 1 = A + ‖v‖ * s + 1 := by
      intro s hs
      have habs1 : |s - s₀| = |s₀| + s := by
        rw [abs_of_pos (by linarith [hs.1]), abs_of_neg hs₀_neg]; ring
      dsimp [A]; rw [habs1]; ring
    have hint_eq : ∫ s in (0 : ℝ)..1, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β) =
        ((A + 1) ^ (1 - β) - (A + ‖v‖ + 1) ^ (1 - β)) / (‖v‖ * (β - 1)) := by
      have hcongr : ∫ s in (0 : ℝ)..1, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β) =
          ∫ s in (0 : ℝ)..1, (A + ‖v‖ * s + 1) ^ (-β) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le zero_le_one] at hs
        rw [hL_eq s hs]
      rw [hcongr, integral_linear_add_rpow_neg hβ hv_pos zero_le_one (by dsimp [A]; positivity)]
      ring_nf
    refine integral_rpow_norm_transportShear_large_vel_out hβ hz hv hshear_sq
      (by dsimp [A]; positivity) (by dsimp [A]; linarith [hy_le_z, hs₀v_abs_le_z])
      (fun s hs ↦ by rw [hL_eq s hs]; nlinarith [hs.1])
      ⟨0, left_mem_Icc.2 zero_le_one, by rw [hL_eq 0 (left_mem_Icc.2 zero_le_one)]; linarith⟩
      hint_eq
  · rcases lt_or_ge 1 s₀ with hs₀_gt1 | hs₀_le1
    · let A : ℝ := ‖y‖ + (s₀ - 1) * ‖v‖
      have hL_eq : ∀ s ∈ Icc (0 : ℝ) 1, ‖y‖ + |s - s₀| * ‖v‖ + 1 = A + ‖v‖ * (1 - s) + 1 := by
        intro s hs
        have habs1 : |s - s₀| = (s₀ - 1) + (1 - s) := by
          rw [abs_of_neg (by linarith [hs.2])]; ring
        dsimp [A]; rw [habs1]; ring
      have hint_eq : ∫ s in (0 : ℝ)..1, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β) =
          ((A + 1) ^ (1 - β) - (A + ‖v‖ + 1) ^ (1 - β)) / (‖v‖ * (β - 1)) := by
        have hcongr : ∫ s in (0 : ℝ)..1, (‖y‖ + |s - s₀| * ‖v‖ + 1) ^ (-β) =
            ∫ s in (0 : ℝ)..1, (A + ‖v‖ * (1 - s) + 1) ^ (-β) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le zero_le_one] at hs
          rw [hL_eq s hs]
        rw [hcongr, integral_linear_sub_rpow_neg hβ hv_pos zero_le_one (by dsimp [A]; positivity)]
        simp
      have hs₀v_le : s₀ * ‖v‖ ≤ ‖z‖ := by
        simpa [abs_of_nonneg hs₀_nonneg] using hs₀v_abs_le_z
      refine integral_rpow_norm_transportShear_large_vel_out hβ hz hv hshear_sq
        (by dsimp [A]; nlinarith [norm_nonneg y]) (by dsimp [A]; nlinarith [hy_le_z])
        (fun s hs ↦ by rw [hL_eq s hs]; nlinarith [hs.2])
        ⟨1, right_mem_Icc.2 zero_le_one, by rw [hL_eq 1 (right_mem_Icc.2 zero_le_one)]; linarith⟩
        hint_eq
    · exact integral_rpow_norm_transportShear_large_vel_in hβ hz hv hs₀_nonneg hs₀_le1
        hshear_sq hy_le_z

/-- **Lemma 2.7**: For every $\beta > 1$ and $d \ge 0$,
$\int_0^1 (\|\Gamma_s z\| + 1)^{-\beta}\,ds \asymp_{C} \frac{\mathcal{M}_\beta(z)}{\|z\| + 1}$
uniformly for all $z = (x, v) \in \mathbb{R}^{2d}$. -/
theorem integral_rpow_norm_transportShear_asymp {d : ℕ} {β : ℝ} (hβ : 1 < β) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : PhaseSpace d,
      C⁻¹ * (shearFactor β z / (‖z‖ + 1)) ≤
        ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) ∧
      ∫ s in (0 : ℝ)..1, (‖transportShear s z‖ + 1) ^ (-β) ≤
        C * (shearFactor β z / (‖z‖ + 1)) := by
  let c₀ : ℝ := largeVelC₀ β
  let C₁ : ℝ := 4 * (7 : ℝ) ^ β
  let C₂ : ℝ := (6 : ℝ) ^ β
  let C₃ : ℝ := largeVelC β
  let C : ℝ := max 1 (max C₁ (max C₂ C₃))
  have hc₀_pos : 0 < c₀ := largeVelC₀_pos hβ
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
  have hC₃_pos : 0 < C₃ := by
    dsimp [C₃, largeVelC]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC_ge1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_ge1, fun z ↦ ?_⟩
  have hq_nonneg : 0 ≤ shearFactor β z / (‖z‖ + 1) :=
    div_nonneg (shearFactor_pos β z).le (by linarith [norm_nonneg z])
  by_cases hz : ‖z‖ < 3
  · obtain ⟨h1, h2⟩ := integral_rpow_norm_transportShear_small hβ hz
    have hC_le : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    refine ⟨?_, ?_⟩
    · exact le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hC₁_pos hC_le) hq_nonneg) h1
    · exact h2.trans (mul_le_mul_of_nonneg_right hC_le hq_nonneg)
  · push Not at hz
    by_cases hv : ‖phaseVel z‖ ≤ ‖z‖ / 3
    · obtain ⟨h1, h2⟩ := integral_rpow_norm_transportShear_small_vel hβ hz hv
      have hC_le : C₂ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      refine ⟨?_, ?_⟩
      · exact le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hC₂_pos hC_le) hq_nonneg) h1
      · exact h2.trans (mul_le_mul_of_nonneg_right hC_le hq_nonneg)
    · push Not at hv
      obtain ⟨h1, h2⟩ := integral_rpow_norm_transportShear_large_vel hβ hz hv
      have hC_le : C₃ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      refine ⟨?_, ?_⟩
      · exact le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hC₃_pos hC_le) hq_nonneg) h1
      · exact h2.trans (mul_le_mul_of_nonneg_right hC_le hq_nonneg)

end Papers.arxiv_2410_18614
