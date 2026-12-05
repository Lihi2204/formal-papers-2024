module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Fortunati, Massimiliano
   d'Aquino, Claudio Serpico, "Analytical solutions for ultra-fast precessional switching in
   inertial magnetization dynamics", arXiv:2410.16933, https://arxiv.org/abs/2410.16933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16933.Switching

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 6 Source-Errata Witnesses for Precessional Switching

This module formalizes Lean counterexample witnesses for the Section 6 source discrepancies in
Fortunati–d'Aquino–Serpico,
*Analytical solutions for ultra-fast precessional switching in inertial magnetization dynamics*
(`main.tex`, lines 776–940).

## Main declarations

* `erratum_hyp_third_nonzero_h1_witness`: disproves switching under the literal printed
   (`h₁ h₃ = 0`) when `h₁ ≠ 0, h₃ = 0`, even with `Ξ ≥ 1`.
* `erratum_kf_printed_witness`: disproves switching sufficiency on the printed
   window using the inverted printed  (`kfPrinted`).
* `erratum_thm_main_e_printed_witness`: witnesses `(0, 0, 1)` and `(0, 1, 1)` satisfying
   and  while violating , ,
  and `e_{1,2} = 0`.
* `erratum_apporiginalone_omega_witness`: disproves the printed
  (missing `ωHat`) at `O(μ)` against `mApproxOne`, `repairedSixDApprox`, and the exact 6D iLLG
  solution.

## Source correspondence

* `main.tex`, Section 6:  (`main.tex:777–783`),
   (`main.tex:817`), –
  (`main.tex:836–849`), and  (`main.tex:888, 894`).

## Formalization Notes

*  (`main.tex:777–783`): `h₁ h₃ = 0` allows `h₁ ≠ 0` when `h₃ = 0`, trapping
  trajectories starting at `eqPlus 0` in `attractivityPlus` for all `tStar ∈ [0, T_sw + δ_sw]`
  (`erratum_hyp_third_nonzero_h1_witness`).
*  (`main.tex:817`): `K_f = D_{3,1} / (4 D_{2,1})` is inverted, giving a
  switching window containing `tStar = T_sw / 2` where `freeEnergy > D_{2,1} / 2` and
  `z tStar ∉ attractivityMinus D η` (`erratum_kf_printed_witness`).
* – (`main.tex:836–849`): `hHat = (0, 0, 1)` and
  `hHat = (0, 1, 1)` satisfy Hypotheses 3.1 and 6.1 yet fail ,
  , and `e_{1,2} = 0` (`erratum_thm_main_e_printed_witness`).
*  (`main.tex:888, 894`): omits `ωHat`, incurring an `O(μ)` error
  when `ωHat ≠ 1` (`erratum_apporiginalone_omega_witness`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Dynamics.InertialLLG

section ErrataWitnesses

private lemma isBoundedBilinearMap_cross' :
    IsBoundedBilinearMap ℝ
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.1.cross p.2) where
  add_left := EuclideanSpace.cross_add_left; smul_left := EuclideanSpace.cross_smul_left
  add_right := EuclideanSpace.cross_add_right; smul_right := EuclideanSpace.cross_smul_right
  bound := ⟨1, zero_lt_one, fun u v ↦ by
    rw [one_mul]; refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_cross, mul_pow]; linarith [sq_nonneg ⟪u, v⟫_ℝ]⟩

private lemma hasDerivAt_cross {f g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' g' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (f s).cross (g s)) (f'.cross (g t) + (f t).cross g') t := by
  simpa only [Function.comp_def, IsBoundedBilinearMap.deriv_apply, add_comm] using
    (isBoundedBilinearMap_cross'.hasFDerivAt (f t, g t)).comp_hasDerivAt t (hf.prodMk hg)

private lemma illgSixDRHS_cross_add_vel {ha : EuclideanSpace ℝ (Fin 3)} {D : Fin 3 → ℝ}
    {α η : ℝ} (hη : η ≠ 0) {m v : EuclideanSpace ℝ (Fin 3)} (hm1 : ‖m‖ = 1) (hmv : ⟪m, v⟫_ℝ = 0) :
    η • (illgSixDRHS ha D α η (m, v)).2.cross m + v =
      ha.cross m + m.cross (diagMulVec D m) + α • m.cross v := by
  have hmm : ⟪m, m⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hm1, one_pow]
  have hmc_v : (m.cross v).cross m = v := by
    rw [EuclideanSpace.cross_anticomm, EuclideanSpace.cross_cross_right, hmv, hmm, zero_smul,
      one_smul, zero_sub, neg_neg]
  have hmc_eff : (m.cross (m.cross (effectiveField ha D m))).cross m =
      m.cross (effectiveField ha D m) := by
    rw [EuclideanSpace.cross_anticomm, EuclideanSpace.cross_cross_right,
      EuclideanSpace.inner_self_cross, hmm, zero_smul, one_smul, zero_sub, neg_neg]
  have hneg (u w : EuclideanSpace ℝ (Fin 3)) : (-u).cross w = -(u.cross w) := by
    simpa only [neg_one_smul] using EuclideanSpace.cross_smul_left (-1 : ℝ) u w
  have hsub (u₁ u₂ w : EuclideanSpace ℝ (Fin 3)) : (u₁ - u₂).cross w = u₁.cross w - u₂.cross w := by
    rw [sub_eq_add_neg, EuclideanSpace.cross_add_left, hneg, sub_eq_add_neg]
  rw [illgSixDRHS_snd]; dsimp only
  rw [neg_smul, hsub, hneg, EuclideanSpace.cross_smul_left, EuclideanSpace.cross_self, smul_zero,
    neg_zero, zero_sub, EuclideanSpace.cross_smul_left, EuclideanSpace.cross_add_left,
    EuclideanSpace.cross_add_left, EuclideanSpace.cross_smul_left, hmc_v, hmc_eff,
    effectiveField_def, sub_eq_add_neg, EuclideanSpace.cross_add_right,
    show m.cross (-diagMulVec D m) = -(m.cross (diagMulVec D m)) by
      simpa only [neg_one_smul] using EuclideanSpace.cross_smul_right (-1 : ℝ) m _,
    EuclideanSpace.cross_anticomm m ha, EuclideanSpace.cross_anticomm v m]
  simp only [smul_neg, smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hη, one_mul]; module

private lemma erratum_h1_state_bounds {ε α η : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hα_eq : α = ε ^ 2) (hη_eq : η = ε ^ 2) {m v : EuclideanSpace ℝ (Fin 3)}
    (hm1 : ‖m‖ = 1)
    (hfe : freeEnergy (ε⁻¹ • WithLp.toLp 2 ![100, 1, 0]) ![0, 100000, 200000] η (m, v) ≤
      -100 / ε) :
    freeEnergy 0 ![0, 100000, 200000] η (m, v) ≤ ε⁻¹ * (100 * (m 0 - 1) + m 1) ∧
      0 ≤ m 1 ∧ m 1 ≤ 1 / 50 ∧ |m 2| ≤ 1 / 50 ∧ 4999 / 5000 ≤ m 0 ∧ α * ‖v‖ ≤ 1 / 5 := by
  let D : Fin 3 → ℝ := ![0, 100000, 200000]
  let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![100, 1, 0]
  have hD : IsEasyAxis D := by rw [isEasyAxis_iff]; norm_num [D]
  have hinner : ⟪ε⁻¹ • hHat, m⟫_ℝ = ε⁻¹ * (100 * m 0 + m 1) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [hHat]; ring
  have hfe_split : freeEnergy 0 D η (m, v) =
      freeEnergy (ε⁻¹ • hHat) D η (m, v) + ⟪ε⁻¹ • hHat, m⟫_ℝ := by
    rw [freeEnergy_def, freeEnergy_def, potentialEnergy_def, potentialEnergy_def, inner_zero_left]
    ring
  have hfe0_le : freeEnergy 0 D η (m, v) ≤ ε⁻¹ * (100 * (m 0 - 1) + m 1) := by
    rw [hfe_split, hinner]
    linarith only [hfe, show -100 / ε + ε⁻¹ * (100 * m 0 + m 1) =
      ε⁻¹ * (100 * (m 0 - 1) + m 1) by ring]
  have hpot_nn : 0 ≤ potentialEnergy 0 D m := by
    simpa using potentialEnergy_ge_neg_norm_of_isEasyAxis (ha := 0) hD
      (mem_sphere_zero_iff_norm.mpr hm1)
  have hfe0_nn : 0 ≤ freeEnergy 0 D η (m, v) := by rw [freeEnergy_def, hη_eq]; positivity
  have hineq : 0 ≤ 100 * (m 0 - 1) + m 1 := by
    have h := mul_nonneg hε_pos.le (hfe0_nn.trans hfe0_le)
    rwa [← mul_assoc, mul_inv_cancel₀ hε_pos.ne', one_mul] at h
  have hnorm_sq : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq m; rw [hm1, one_pow, Fin.sum_univ_three] at h
    linarith only [h]
  have hm0_le : m 0 ≤ 1 := by nlinarith [sq_nonneg (m 1), sq_nonneg (m 2)]
  have hm1_nn : 0 ≤ m 1 := by linarith only [hineq, hm0_le]
  have hm1_le : m 1 ≤ 1 / 50 := by nlinarith [sq_nonneg (m 2)]
  have hm0_ge : 4999 / 5000 ≤ m 0 := by linarith only [hineq, hm1_le]
  have hm2_abs : |m 2| ≤ 1 / 50 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; nlinarith [sq_nonneg (m 1)]
  have hkin_le : (ε ^ 2 / 2) * ‖v‖ ^ 2 ≤ 1 / (50 * ε) := by
    have h1 : (ε ^ 2 / 2) * ‖v‖ ^ 2 ≤ freeEnergy 0 D η (m, v) := by
      rw [freeEnergy_def, hη_eq]; linarith only [hpot_nn]
    have h100 : 100 * (m 0 - 1) + m 1 ≤ 1 / 50 := by linarith only [hm0_le, hm1_le]
    have h2 : ε⁻¹ * (100 * (m 0 - 1) + m 1) ≤ 1 / (50 * ε) :=
      (mul_le_mul_of_nonneg_left h100 (inv_pos.mpr hε_pos).le).trans_eq (by ring)
    linarith only [h1, hfe0_le, h2]
  have hαv_sq : (α * ‖v‖) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
    have hmul : ε ^ 3 * ‖v‖ ^ 2 ≤ 1 / 25 := by
      have h := mul_le_mul_of_nonneg_left hkin_le (by positivity : 0 ≤ 2 * ε)
      have hL : 2 * ε * ((ε ^ 2 / 2) * ‖v‖ ^ 2) = ε ^ 3 * ‖v‖ ^ 2 := by ring
      have hR : 2 * ε * (1 / (50 * ε)) = 1 / 25 := by field_simp [hε_pos.ne']; norm_num
      linarith only [h, hL, hR]
    rw [show (α * ‖v‖) ^ 2 = ε * (ε ^ 3 * ‖v‖ ^ 2) by rw [hα_eq]; ring]
    exact (mul_le_mul hε_le hmul (by positivity) zero_le_one).trans_eq (by norm_num)
  have hαnn : 0 ≤ α := by rw [hα_eq]; positivity
  exact ⟨hfe0_le, hm1_nn, hm1_le, hm2_abs, hm0_ge, by nlinarith [mul_nonneg hαnn (norm_nonneg v)]⟩

/-- **Erratum witness for  (`main.tex:777–783`)**:
with `D = ![0, 100000, 200000]`, `hHat = ![100, 1, 0]`, `αHat = 1`, `ηHat = 1`, `IsEasyAxis D`,
`IsHypOneNonDegenerate hHat`, `IsHypThird hHat` (`100 * 0 = 0`), and `1 ≤ xiParam ...` all hold,
yet for EVERY `ε ∈ Ioc 0 1` and EVERY `tStar ∈ Icc 0 (T_sw + δ_sw)`, the unique switched
solution `z` starting at `eqPlus 0` stays in `attractivityPlus D η`, converges to `eqPlus 0`,
and fails to be a switching process. -/
theorem erratum_hyp_third_nonzero_h1_witness :
    let D : Fin 3 → ℝ := ![0, 100000, 200000]
    let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![100, 1, 0]
    let αHat : ℝ := 1; let ηHat : ℝ := 1
    IsEasyAxis D ∧ IsHypOneNonDegenerate hHat ∧ IsHypThird hHat ∧
      1 ≤ xiParam D αHat ηHat (omegaHat αHat ηHat hHat) ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1,
        let μ := muParam αHat ε; let ωHat := omegaHat αHat ηHat hHat
        ∀ tStar ∈ Icc 0 (tSwitching μ αHat ηHat ωHat + deltaSwitching D μ αHat ηHat ωHat),
          let ha := ε⁻¹ • hHat; let α := ε ^ 2 * αHat; let η := ε ^ 2 * ηHat
          ∃ z, IsILLGSixDSol (switchOffField ha tStar) D α η z ∧ z 0 = eqPlus 0 ∧
            z tStar ∈ attractivityPlus D η ∧ Tendsto z atTop (𝓝 (eqPlus 0)) ∧
            ¬ IsSwitchingProcess (switchOffField ha tStar) D α η z ∧
            ∀ δ, IsILLGSixDSol (switchOffField ha tStar) D α η δ → δ 0 = eqPlus 0 →
              EqOn δ z (Ici 0) := by
  let D : Fin 3 → ℝ := ![0, 100000, 200000]
  let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![100, 1, 0]
  let αHat : ℝ := 1; let ηHat : ℝ := 1
  have hD : IsEasyAxis D := by rw [isEasyAxis_iff]; norm_num [D]
  have hnd : IsHypOneNonDegenerate hHat := Or.inl (by norm_num [hHat])
  have h3 : IsHypThird hHat := by rw [isHypThird_iff]; norm_num [hHat]
  have hω2 : omegaHat αHat ηHat hHat ^ 2 = 10001 := by
    rw [omegaHat_def, Real.sqrt_one, inv_one, one_mul, one_mul, rotOmega_sq]; norm_num [hHat]
  have hω_gt : 100 < omegaHat αHat ηHat hHat := by
    have hω_nn : 0 ≤ omegaHat αHat ηHat hHat := by
      rw [omegaHat_def, Real.sqrt_one, inv_one, one_mul, one_mul]; exact rotOmega_nonneg hHat
    nlinarith
  have hxi : 1 ≤ xiParam D αHat ηHat (omegaHat αHat ηHat hHat) := by
    rw [xiParam_def, hω2]; norm_num [dDiff_def, D, αHat, ηHat]
  refine ⟨hD, hnd, h3, hxi, fun ε ⟨hε_pos, hε_le⟩ ↦ ?_⟩; dsimp only; intro tStar htStar
  let μ := muParam αHat ε; let ωHat := omegaHat αHat ηHat hHat
  let ha := ε⁻¹ • hHat; let α := ε ^ 2 * αHat; let η := ε ^ 2 * ηHat
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  obtain ⟨z, hz_sol, hz0, hz_ts, hz_uniq⟩ :=
    existsUnique_switchOff_solution ha D hα_pos.le hη_pos htStar.1 (eqPlus_mem_tangentSphere 0)
  obtain ⟨zBefore, hzB0, hzB_prop, -⟩ :=
    existsUnique_globalForward_illgSixD ha D hα_pos.le hη_pos (eqPlus_mem_tangentSphere 0)
  have hfe0 : freeEnergy ha D η (eqPlus 0) = -100 / ε := by
    rw [eqPlus_def, eqPoint_def, freeEnergy_mk_zero, one_smul, potentialEnergy_basisFun]
    simp [D, ha, hHat]; ring
  have hbt : ∀ t ∈ Icc 0 tStar,
      freeEnergy 0 D η (zBefore t) ≤ ε⁻¹ * (100 * ((zBefore t).1 0 - 1) + (zBefore t).1 1) ∧
      0 ≤ (zBefore t).1 1 ∧ (zBefore t).1 1 ≤ 1 / 50 ∧ |(zBefore t).1 2| ≤ 1 / 50 ∧
      4999 / 5000 ≤ (zBefore t).1 0 ∧ α * ‖(zBefore t).2‖ ≤ 1 / 5 := fun t ht ↦
    erratum_h1_state_bounds hε_pos hε_le (by dsimp only [α, αHat]; ring)
      (by dsimp only [η, ηHat]; ring)
      (mem_tangentSphere_iff.mp (hzB_prop t (mem_Ici.mpr ht.1)).1).1
      (hfe0 ▸ (hzB_prop t (mem_Ici.mpr ht.1)).2.1)
  have hzB_sol : IsILLGSixDSol (fun _ ↦ ha) D α η zBefore :=
    ⟨fun r hr ↦ (hzB_prop r hr).2.2.continuousAt.continuousWithinAt,
     fun r hr ↦ (hzB_prop r hr).2.2.hasDerivWithinAt⟩
  have hz_eq_B : z tStar = zBefore tStar :=
    switchOff_solution_eq_const_before hz_sol hzB_sol (hz0.trans hzB0.symm) tStar ⟨htStar.1, le_rfl⟩
  let g : ℝ → ℝ := fun t ↦ ⟪hHat, η • ((zBefore t).2.cross (zBefore t).1) + (zBefore t).1⟫_ℝ
  have hg0 : g 0 = 100 := by
    simp only [g, hzB0, eqPlus_def, eqPoint_def]; rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [hHat, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hg_deriv : ∀ s ∈ Icc 0 tStar, HasDerivWithinAt g
      (⟪hHat, (zBefore s).1.cross (diagMulVec D (zBefore s).1)⟫_ℝ +
        α * ⟪hHat, (zBefore s).1.cross (zBefore s).2⟫_ℝ) (Icc 0 tStar) s := fun s hs ↦ by
    have hzd := (hzB_prop s (mem_Ici.mpr hs.1)).2.2
    have hm_d := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt s hzd
    have hv_d := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt s hzd
    have hg_d := (innerSL ℝ hHat).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_cross hv_d hm_d).const_smul η).add hm_d)
    have hts := (hzB_prop s (mem_Ici.mpr hs.1)).1
    have hcross_eq := illgSixDRHS_cross_add_vel (ha := ha) (D := D) (α := α) hη_pos.ne'
      (mem_tangentSphere_iff.mp hts).1 (mem_tangentSphere_iff.mp hts).2
    have hha_cross : ⟪hHat, ha.cross (zBefore s).1⟫_ℝ = 0 := by
      rw [show ha = ε⁻¹ • hHat from rfl, EuclideanSpace.cross_smul_left, inner_smul_right,
        EuclideanSpace.inner_self_cross, mul_zero]
    exact (hg_d.congr_deriv (by
      simp only [Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        illgSixDRHS_fst, EuclideanSpace.cross_self, add_zero, innerSL_apply_apply, hcross_eq,
        inner_add_right, inner_smul_right, hha_cross, zero_add])).hasDerivWithinAt
  have hg_bnd : ∀ s ∈ Ico 0 tStar, ‖⟪hHat, (zBefore s).1.cross (diagMulVec D (zBefore s).1)⟫_ℝ +
      α * ⟪hHat, (zBefore s).1.cross (zBefore s).2⟫_ℝ‖ ≤ 8021 := fun s hs ↦ by
    obtain ⟨-, hm1_nn, hm1_le, hm2_abs, -, hαv⟩ := hbt s (Ico_subset_Icc_self hs)
    have hm1 := (mem_tangentSphere_iff.mp (hzB_prop s (mem_Ici.mpr hs.1)).1).1
    have hm0_abs : |(zBefore s).1 0| ≤ 1 := by
      simpa only [Real.norm_eq_abs, hm1] using PiLp.norm_apply_le (zBefore s).1 0
    have ht1 : |⟪hHat, (zBefore s).1.cross (diagMulVec D (zBefore s).1)⟫_ℝ| ≤ 8000 := by
      have hexpr : ⟪hHat, (zBefore s).1.cross (diagMulVec D (zBefore s).1)⟫_ℝ =
          (10000000 : ℝ) * (zBefore s).1 1 * (zBefore s).1 2 -
            (200000 : ℝ) * (zBefore s).1 0 * (zBefore s).1 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp [hHat, D, EuclideanSpace.ofLp_cross, cross_apply, diagMulVec_apply]; ring
      have ha1 : |(10000000 : ℝ) * (zBefore s).1 1 * (zBefore s).1 2| ≤ 4000 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg hm1_nn]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hm1_le (by norm_num)) hm2_abs
          (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      have ha2 : |(200000 : ℝ) * (zBefore s).1 0 * (zBefore s).1 2| ≤ 4000 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num)]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hm0_abs (by norm_num)) hm2_abs
          (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      rw [hexpr]; exact (abs_sub _ _).trans (by linarith only [ha1, ha2])
    have ht2 : |α * ⟪hHat, (zBefore s).1.cross (zBefore s).2⟫_ℝ| ≤ 21 := by
      have hh_norm : ‖hHat‖ ≤ 101 := le_of_sq_le_sq
        (by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num [hHat]) (by norm_num)
      have hcross_le : ‖(zBefore s).1.cross (zBefore s).2‖ ≤ ‖(zBefore s).2‖ := le_of_sq_le_sq
        (by rw [EuclideanSpace.norm_sq_cross, hm1, one_pow, one_mul]
            linarith only [sq_nonneg ⟪(zBefore s).1, (zBefore s).2⟫_ℝ]) (norm_nonneg _)
      have h1 : |⟪hHat, (zBefore s).1.cross (zBefore s).2⟫_ℝ| ≤ 101 * ‖(zBefore s).2‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hh_norm hcross_le (norm_nonneg _) (by norm_num))
      rw [abs_mul, abs_of_pos hα_pos]
      linarith only [(mul_le_mul_of_nonneg_left h1 hα_pos.le).trans_eq
        (by ring : α * (101 * ‖(zBefore s).2‖) = 101 * (α * ‖(zBefore s).2‖)), hαv]
    rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (by linarith only [ht1, ht2])
  have hg_mvt : |g tStar - 100| ≤ 8021 * tStar := by
    rw [← hg0]; simpa only [Real.norm_eq_abs, sub_zero] using
      norm_image_sub_le_of_norm_deriv_le_segment' hg_deriv hg_bnd tStar ⟨htStar.1, le_rfl⟩
  have htStar_le : tStar ≤ ε / 20 := by
    have hμ_eq : μ = ε := by dsimp only [μ, αHat]; rw [muParam_def, Real.sqrt_one, one_mul]
    have hdl := deltaSwitching_lt_tSwitching_div_six hD hε_pos one_pos one_pos
      (by linarith only [hω_gt] : 0 < ωHat)
    have hts_le : tSwitching ε 1 1 ωHat ≤ 4 * ε / 100 := by
      rw [tSwitching_def]
      have h1 : Real.pi / ωHat ≤ 4 / 100 :=
        (div_le_div_of_nonneg_right Real.pi_lt_four.le (by linarith only [hω_gt])).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hω_gt.le)
      rw [show ε * (1 / (ωHat * 1)) * Real.pi = ε * (Real.pi / ωHat) by ring]
      exact (mul_le_mul_of_nonneg_left h1 hε_pos.le).trans_eq (by ring)
    have hht := htStar.2
    change tStar ≤ tSwitching μ 1 1 ωHat + deltaSwitching D μ 1 1 ωHat at hht
    rw [hμ_eq] at hht; linarith only [hht, hdl, hts_le, hε_pos]
  have hg_err : ε⁻¹ * (g tStar - 100) ≤ 402 := by
    have h1 : g tStar - 100 ≤ 8021 * (ε / 20) := (le_abs_self _).trans (hg_mvt.trans (by gcongr))
    linarith only [(mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hε_pos).le).trans_eq
      (show ε⁻¹ * (8021 * (ε / 20)) = 8021 / 20 by field_simp [hε_pos.ne'])]
  obtain ⟨hfe0_le, -, -, -, hm0_ge, -⟩ := hbt tStar ⟨htStar.1, le_rfl⟩
  have hm1 := (mem_tangentSphere_iff.mp (hzB_prop tStar (mem_Ici.mpr htStar.1)).1).1
  have hfe_zStar : freeEnergy 0 D η (z tStar) ≤ dDiff D 1 0 / 3 := by
    let m := (zBefore tStar).1; let v := (zBefore tStar).2
    have hg_split : 100 * m 0 + m 1 - 100 = (g tStar - 100) - η * ⟪hHat, v.cross m⟫_ℝ := by
      have h1 : g tStar = η * ⟪hHat, v.cross m⟫_ℝ + (100 * m 0 + m 1) := by
        simp only [g, inner_add_right, inner_smul_right]; congr 1
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [hHat]; ring
      linarith only [h1]
    have hcross_bnd : |-ε * ⟪hHat, v.cross m⟫_ℝ| ≤
        (1 / 2) * freeEnergy 0 D η (zBefore tStar) + 10001 := by
      have hh2 : ‖hHat‖ ^ 2 = 10001 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num [hHat]
      have hcross_le : ‖v.cross m‖ ≤ ‖v‖ := le_of_sq_le_sq
        (by rw [EuclideanSpace.norm_sq_cross, hm1, one_pow, mul_one]
            linarith only [sq_nonneg ⟪v, m⟫_ℝ]) (norm_nonneg _)
      have h1 : |-ε * ⟪hHat, v.cross m⟫_ℝ| ≤ (ε * ‖v‖) * ‖hHat‖ := by
        rw [neg_mul, abs_neg, abs_mul, abs_of_pos hε_pos]
        exact (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hcross_le (norm_nonneg _))) hε_pos.le).trans_eq (by ring)
      have ham : (ε * ‖v‖) * ‖hHat‖ ≤ (ε * ‖v‖) ^ 2 / 4 + ‖hHat‖ ^ 2 := by
        nlinarith [sq_nonneg ((ε * ‖v‖) / 2 - ‖hHat‖)]
      have hpot_nn : 0 ≤ potentialEnergy 0 D m := by
        simpa using potentialEnergy_ge_neg_norm_of_isEasyAxis (ha := 0) hD
          (mem_sphere_zero_iff_norm.mpr hm1)
      have hfe_kin : (ε * ‖v‖) ^ 2 / 4 ≤ (1 / 2) * freeEnergy 0 D η (zBefore tStar) := by
        rw [freeEnergy_def, show (ε * ‖v‖) ^ 2 / 4 = (1 / 2) * ((η / 2) * ‖v‖ ^ 2) by
          dsimp only [η, ηHat]; ring]; linarith only [hpot_nn]
      linarith only [h1, ham, hh2, hfe_kin]
    have hfe_B : freeEnergy 0 D η (zBefore tStar) ≤
        ε⁻¹ * (g tStar - 100) + |-ε * ⟪hHat, v.cross m⟫_ℝ| := by
      have hid : ε⁻¹ * (100 * (m 0 - 1) + m 1) =
          ε⁻¹ * (g tStar - 100) + (-ε * ⟪hHat, v.cross m⟫_ℝ) := by
        rw [show 100 * (m 0 - 1) + m 1 = 100 * m 0 + m 1 - 100 by ring, hg_split,
          show η = ε ^ 2 by dsimp only [η, ηHat]; ring]; field_simp [hε_pos.ne']; ring
      linarith only [hfe0_le, hid, le_abs_self (-ε * ⟪hHat, v.cross m⟫_ℝ)]
    have hfe_num : freeEnergy 0 D η (zBefore tStar) ≤ 20806 := by
      linarith only [hfe_B, hcross_bnd, hg_err]
    have hd1 : dDiff D 1 0 = 100000 := by norm_num [dDiff_def, D]
    rw [hz_eq_B, hd1]; linarith only [hfe_num]
  have hz_att : z tStar ∈ attractivityPlus D η := by
    rw [attractivityPlus_eq_basinPlus hD hη_pos.le, mem_basinPlus_iff]
    exact ⟨hz_ts tStar (mem_Ici.mpr htStar.1), hfe_zStar, by rw [hz_eq_B]; linarith only [hm0_ge]⟩
  obtain ⟨zAfter, hzA0, hzA_prop, -⟩ :=
    existsUnique_globalForward_illgSixD 0 D hα_pos.le hη_pos (hz_ts tStar (mem_Ici.mpr htStar.1))
  have hzA_sol : IsILLGSixDSol (fun _ ↦ 0) D α η zAfter :=
    ⟨fun r hr ↦ (hzA_prop r hr).2.2.continuousAt.continuousWithinAt,
     fun r hr ↦ (hzA_prop r hr).2.2.hasDerivWithinAt⟩
  have hlimA := lem_attractivity_plus hD hα_pos hη_pos hzA_sol (hzA0.symm ▸ hz_att)
  have hlimP : Tendsto z atTop (𝓝 (eqPlus 0)) := by
    have hev : (fun t ↦ zAfter (t - tStar)) =ᶠ[atTop] z := eventually_atTop.mpr ⟨tStar, fun t ht ↦
      (switchOff_solution_eq_zeroField_after htStar.1 hz_sol hzA_sol hzA0 t ht).symm⟩
    exact (hlimA.comp (tendsto_atTop_add_const_right atTop (-tStar) tendsto_id)).congr' hev
  have hnot_sw : ¬ IsSwitchingProcess (switchOffField ha tStar) D α η z := fun hsw ↦ by
    have h0 := congrArg (fun p ↦ p.1 0) (tendsto_nhds_unique hlimP hsw.2.2)
    norm_num [eqPlus_fst, eqMinus_fst, EuclideanSpace.basisFun_apply, EuclideanSpace.single] at h0
  exact ⟨z, hz_sol, hz0, hz_att, hlimP, hnot_sw, hz_uniq⟩

private lemma mul_lt_div_mul_add_one' (x : ℝ) {k y μ : ℝ} (hx : 0 ≤ x) (hk : 0 < k)
    (hy : 0 < y) (hμ : μ ≤ y / (k * (x + 1))) : x * μ < y / k := by
  calc x * μ ≤ x * (y / (k * (x + 1))) := mul_le_mul_of_nonneg_left hμ hx
    _ < (x + 1) * (y / (k * (x + 1))) := by gcongr; linarith
    _ = y / k := by field_simp [hk.ne', show x + 1 ≠ 0 by linarith]

/-- **Erratum witness for  (`main.tex:817`)**:
with `D = ![0, 100, 1000]`, `hHat = ![0, 1, 0]`, `αHat = 1`, `ηHat = 1`, the printed ratio
`kfPrinted D = 5 / 2` makes `tStar := tSwitching μ 1 1 1 / 2` lie in the printed safe window
`[T_sw - δ_sw_printed, T_sw + δ_sw_printed]` for all sufficiently small `μ > 0`, yet
`freeEnergy 0 D η (z tStar) > dDiff D 1 0 / 2` and `z tStar ∉ attractivityMinus D η`. -/
theorem erratum_kf_printed_witness :
    let D : Fin 3 → ℝ := ![0, 100, 1000]
    let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    let αHat : ℝ := 1; let ηHat : ℝ := 1
    let ωHat := omegaHat αHat ηHat hHat; let EHat := eHatMatrix αHat ηHat hHat D
    kfPrinted D = 5 / 2 ∧
      ∃ μStar ∈ Ioc 0 (min (repairedMuZero ωHat EHat) (tildeMuZero ωHat EHat)),
        ∀ ε ∈ Ioc (0 : ℝ) μStar,
          let μ := muParam αHat ε; let ha := ε⁻¹ • hHat
          let α := ε ^ 2 * αHat; let η := ε ^ 2 * ηHat
          let tStar := tSwitching μ αHat ηHat ωHat / 2
          let δPr := μ * (ηHat / (ωHat * αHat)) *
            Real.arcsin (min 1 (Real.sqrt (μ ^ 2 * ωHat ^ 2 + kfPrinted D) - μ * ωHat))
          tStar ∈ Icc (tSwitching μ αHat ηHat ωHat - δPr)
              (tSwitching μ αHat ηHat ωHat + δPr) ∧
            ∃ z, IsILLGSixDSol (switchOffField ha tStar) D α η z ∧ z 0 = eqPlus 0 ∧
              dDiff D 1 0 / 2 < freeEnergy 0 D η (z tStar) ∧ z tStar ∉ attractivityMinus D η := by
  intro D hHat αHat ηHat ωHat EHat
  have hD : IsEasyAxis D := by rw [isEasyAxis_iff]; norm_num [D]
  have hnd : IsHypOneNonDegenerate hHat := Or.inl (by norm_num [hHat])
  have hkf : kfPrinted D = 5 / 2 := by rw [kfPrinted_def, dDiff_def, dDiff_def]; norm_num [D]
  have hω_eq : ωHat = 1 := by
    dsimp only [ωHat]; rw [omegaHat_def, Real.sqrt_one, inv_one, one_mul, one_mul,
      ← rotSigma_eq_rotOmega_of_fst_eq_zero (by simp [hHat]), rotSigma_def]; norm_num [hHat]
  have hω_pos : 0 < ωHat := by rw [hω_eq]; exact zero_lt_one
  let T : ℝ := 2 * Real.pi / ωHat
  obtain ⟨μStar₀, ⟨hμStar₀_pos, hμStar₀_le⟩, C₀, hC₀, hlong⟩ :=
    approximation_equat_illgSixD_long hnd (D := D) (T := T) one_pos one_pos
      (div_pos (by linarith [Real.pi_pos]) hω_pos).le 0
  let B := repairedQApproxBound ωHat EHat; have hB := repairedQApproxBound_nonneg hω_pos.le EHat
  let μStar : ℝ := min (min μStar₀ (tildeMuZero ωHat EHat))
    (min (1 / 2) (min (1 / (4 * (B + 1))) (100 / (C₀ + 1))))
  have hμStar_pos : 0 < μStar := lt_min (lt_min hμStar₀_pos (tildeMuZero_pos hω_pos EHat))
    (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  refine ⟨hkf, μStar, ⟨hμStar_pos, le_min ((min_le_left _ _).trans ((min_le_left _ _).trans
    hμStar₀_le)) ((min_le_left _ _).trans (min_le_right _ _))⟩, fun ε ⟨hε_pos, hε_le⟩ ↦ ?_⟩
  intro μ ha α η tStar δPr
  have hμ_eq : μ = ε := by dsimp only [μ, αHat]; rw [muParam_def, Real.sqrt_one, one_mul]
  have hμ_pos : 0 < μ := hμ_eq ▸ hε_pos
  have hμ_le_half : μ ≤ 1 / 2 := hμ_eq ▸ hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδPr_eq : δPr = tSwitching μ αHat ηHat ωHat / 2 := by
    have hsq : (1 + μ * ωHat) ^ 2 < μ ^ 2 * ωHat ^ 2 + kfPrinted D := by
      rw [hω_eq, hkf]; nlinarith [hε_pos, hμ_eq]
    have hmin : min 1 (Real.sqrt (μ ^ 2 * ωHat ^ 2 + kfPrinted D) - μ * ωHat) = 1 :=
      min_eq_left (by linarith [Real.lt_sqrt_of_sq_lt hsq])
    dsimp only [δPr]; rw [hmin, Real.arcsin_one, tSwitching_def]; ring
  have hts_pos := tSwitching_pos hμ_pos one_pos one_pos hω_pos
  have htStar_mem_pr : tStar ∈
      Icc (tSwitching μ αHat ηHat ωHat - δPr) (tSwitching μ αHat ηHat ωHat + δPr) := by
    rw [hδPr_eq]; exact ⟨by dsimp only [tStar]; linarith, by dsimp only [tStar]; linarith⟩
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have htStar_nn : 0 ≤ tStar := by dsimp only [tStar]; linarith
  obtain ⟨z, hz_sol, hz0, -, -⟩ :=
    existsUnique_switchOff_solution ha D hα_pos.le hη_pos htStar_nn (eqPlus_mem_tangentSphere 0)
  obtain ⟨zBefore, hzB0, hzB_prop, -⟩ :=
    existsUnique_globalForward_illgSixD ha D hα_pos.le hη_pos (eqPlus_mem_tangentSphere 0)
  have hzB_sol : IsILLGSixDSol (fun _ ↦ ha) D α η zBefore :=
    ⟨fun r hr ↦ (hzB_prop r hr).2.2.continuousAt.continuousWithinAt,
     fun r hr ↦ (hzB_prop r hr).2.2.hasDerivWithinAt⟩
  have hzB0_sph : zBefore 0 =
      (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 (Real.pi / 2) 0)), 0) := by
    rw [hzB0, rotC_mulVec_sphericalMap_eqPlus_of_fst_eq_zero (by simp [hHat])
      (rotSigma_ne_zero hnd), eqPlus_def, eqPoint_def]
  have hz_eq_B : z tStar = zBefore tStar := switchOff_solution_eq_const_before
    hz_sol hzB_sol (hz0.trans hzB0.symm) tStar ⟨htStar_nn, le_rfl⟩
  let scale : ℝ := ηHat * ε ^ 2
  have htStar_mem_long : tStar ∈ Icc 0 (scale * (T / μ)) := by
    refine ⟨htStar_nn, ?_⟩
    have h2T : tSwitching μ αHat ηHat ωHat ≤ scale * (T / μ) := by
      rw [tSwitching_def]; dsimp only [scale, T]; rw [hμ_eq]
      change ε * (1 / (ωHat * 1)) * Real.pi ≤ 1 * ε ^ 2 * (2 * Real.pi / ωHat / ε)
      rw [hω_eq]; field_simp [hε_pos.ne']; linarith [Real.pi_pos]
    dsimp only [tStar]; linarith
  have hμ_s0 : muParam 1 ε ∈ Ioc 0 μStar₀ :=
    ⟨by rw [show muParam 1 ε = μ from rfl]; exact hμ_pos,
     by rw [show muParam 1 ε = μ from rfl, hμ_eq]
        exact hε_le.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨-, -, -, hfe_err⟩ := hlong ha α η ε ⟨hε_pos, rfl, hnd⟩ ⟨rfl, rfl⟩ hμ_s0
    zBefore hzB_sol hzB0_sph tStar htStar_mem_long
  let z_ap := repairedSixDApprox hHat D αHat ηHat ε 0 tStar; let τStar := scale⁻¹ * tStar
  have hτ_val : μ * ωHat * τStar = Real.pi / 2 := by
    dsimp only [τStar, tStar, scale]; rw [tSwitching_def, hμ_eq]
    change ε * ωHat * ((1 * ε ^ 2)⁻¹ * (ε * (1 / (ωHat * 1)) * Real.pi / 2)) = _
    rw [hω_eq]; field_simp [hε_pos.ne']
  have hq_norm := norm_repairedQApprox_le hω_pos EHat 0 (by rw [abs_of_pos hμ_pos]; linarith) τStar
  have hξ_bnd : |repairedXi ωHat EHat 0 μ τStar| ≤ B := by
    have h := (norm_le_pi_norm (repairedQApprox ωHat EHat 0 μ τStar) 0).trans hq_norm
    rw [repairedQApprox_def, Real.norm_eq_abs] at h; exact h
  have hχ_bnd : |repairedChi ωHat EHat 0 μ τStar| ≤ B := by
    have h := (norm_le_pi_norm (repairedQApprox ωHat EHat 0 μ τStar) 2).trans hq_norm
    rw [repairedQApprox_def, Real.norm_eq_abs] at h; exact h
  have hμB : μ * B ≤ 1 / 4 := by
    have h := (mul_lt_div_mul_add_one' B hB (by norm_num) one_pos (hμ_eq ▸ hε_le.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))).le
    rwa [mul_comm] at h
  have hzap_eq : z_ap.1 = WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp
      (sphericalMap 1 (Real.pi / 2 + μ * repairedChi ωHat EHat 0 μ τStar)
        (Real.pi / 2 + μ * repairedXi ωHat EHat 0 μ τStar))) := by
    dsimp only [z_ap]; rw [repairedSixDApprox_def]; dsimp only
    rw [repairedThetaApprox_def, repairedPhiApprox_def]
    have hid : 0 + muParam αHat ε * omegaHat αHat ηHat hHat * ((ηHat * ε ^ 2)⁻¹ * tStar) =
        μ * ωHat * τStar := by ring
    rw [hid, hτ_val]
  have hzap_unit : ‖z_ap.1‖ = 1 := by rw [hzap_eq, norm_rotC_mulVec hnd, norm_sphericalMap_unit]
  have hzap_rot : z_ap.1 0 = (sphericalMap 1 (Real.pi / 2 + μ * repairedChi ωHat EHat 0 μ τStar)
      (Real.pi / 2 + μ * repairedXi ωHat EHat 0 μ τStar)) 0 ∧
      z_ap.1 1 = (sphericalMap 1 (Real.pi / 2 + μ * repairedChi ωHat EHat 0 μ τStar)
      (Real.pi / 2 + μ * repairedXi ωHat EHat 0 μ τStar)) 2 := by
    rw [hzap_eq, rotC_eq_of_e2 (by norm_num : (0 : ℝ) < 1)]
    constructor <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hz0_abs : |z_ap.1 0| ≤ 1 / 4 := by
    rw [hzap_rot.1, sphericalMap_zero_apply, one_mul, Real.sin_add, Real.sin_pi_div_two,
      Real.cos_pi_div_two, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [zero_mul, add_zero, one_mul, zero_sub, mul_neg, abs_neg]
    calc _ ≤ 1 * |Real.sin (μ * repairedXi ωHat EHat 0 μ τStar)| := by
          rw [abs_mul]; exact mul_le_mul (Real.abs_cos_le_one _) le_rfl (abs_nonneg _) zero_le_one
      _ ≤ |μ * repairedXi ωHat EHat 0 μ τStar| := (one_mul _).le.trans Real.abs_sin_le_abs
      _ = μ * |repairedXi ωHat EHat 0 μ τStar| := by rw [abs_mul, abs_of_pos hμ_pos]
      _ ≤ μ * B := mul_le_mul_of_nonneg_left hξ_bnd hμ_pos.le
      _ ≤ 1 / 4 := hμB
  have hz1_abs : |z_ap.1 1| ≤ 1 / 4 := by
    rw [hzap_rot.2, sphericalMap_two_apply, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [one_mul, zero_mul, zero_sub, abs_neg]
    calc |Real.sin (μ * repairedChi ωHat EHat 0 μ τStar)|
        ≤ |μ * repairedChi ωHat EHat 0 μ τStar| := Real.abs_sin_le_abs
      _ = μ * |repairedChi ωHat EHat 0 μ τStar| := by rw [abs_mul, abs_of_pos hμ_pos]
      _ ≤ μ * B := mul_le_mul_of_nonneg_left hχ_bnd hμ_pos.le
      _ ≤ 1 / 4 := hμB
  have hz2_sq : 7 / 8 ≤ z_ap.1 2 ^ 2 := by
    have hsum := EuclideanSpace.real_norm_sq_eq z_ap.1
    rw [hzap_unit, one_pow, Fin.sum_univ_three] at hsum
    nlinarith [hsum, abs_le.mp hz0_abs, abs_le.mp hz1_abs]
  have hfe_ap : 437 ≤ freeEnergy 0 D η z_ap := by
    have hpot : 437 ≤ potentialEnergy 0 D z_ap.1 := by
      rw [zeroField_potentialEnergy_eq hzap_unit]; norm_num [D]; nlinarith [sq_nonneg (z_ap.1 1)]
    rw [freeEnergy_def]; nlinarith [hη_pos, sq_nonneg ‖z_ap.2‖]
  have hC₀μ : C₀ * μ < 100 := by
    have hbd : μ ≤ 100 / (1 * (C₀ + 1)) := by
      rw [one_mul]
      exact hμ_eq ▸ hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))
    simpa only [div_one] using mul_lt_div_mul_add_one' C₀ hC₀ one_pos (by norm_num) hbd
  have hfe_gt : dDiff D 1 0 / 2 < freeEnergy 0 D η (z tStar) := by
    have hd1 : dDiff D 1 0 / 2 = 50 := by norm_num [dDiff_def, D]
    have hfe_B : freeEnergy 0 D η z_ap - C₀ * μ ≤ freeEnergy 0 D η (zBefore tStar) := by
      linarith only [(abs_sub_le_iff.mp hfe_err).2]
    rw [hz_eq_B, hd1]; linarith only [hfe_ap, hC₀μ, hfe_B]
  have hnot_att : z tStar ∉ attractivityMinus D η := fun hz_mem ↦ by
    rw [attractivityMinus_eq_basinMinus hD hη_pos.le] at hz_mem
    have hle : freeEnergy 0 D η (z tStar) ≤ dDiff D 1 0 / 3 := (mem_basinMinus_iff.mp hz_mem).2.1
    linarith only [hle, hfe_gt, dDiff_pos_of_lt hD (by decide : (0 : Fin 3) < 1)]
  exact ⟨htStar_mem_pr, z, hz_sol, hz0, hfe_gt, hnot_att⟩

/-- **Erratum witness for – (`main.tex:836–849`)**:
(a) `hHat = ![0, 0, 1]` satisfies `IsHypOneNonDegenerate` and `IsHypThird`, yet `rotC hHat` is not
the matrix  and `eMatrix hHat D ≠ diag(D 0, D 2, D 1)`;
(b) `hHat = ![0, 1, 1]` satisfies `IsHypOneNonDegenerate` and `IsHypThird`, yet
`eMatrix hHat D 1 2 ≠ 0`. -/
theorem erratum_thm_main_e_printed_witness :
    (∀ D : Fin 3 → ℝ, IsEasyAxis D →
      let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
      IsHypOneNonDegenerate hHat ∧ IsHypThird hHat ∧
        rotC hHat ≠ Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]] ∧
        eMatrix hHat D ≠ Matrix.diagonal ![D 0, D 2, D 1]) ∧
    (∀ D : Fin 3 → ℝ, IsEasyAxis D →
      let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
      IsHypOneNonDegenerate hHat ∧ IsHypThird hHat ∧ eMatrix hHat D 1 2 ≠ 0) := by
  refine ⟨fun D hD ↦ ?_, fun D hD ↦ ?_⟩
  · dsimp only; let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    have hnd : IsHypOneNonDegenerate hHat := Or.inr (by norm_num [hHat])
    have h3 : IsHypThird hHat := by rw [isHypThird_iff]; norm_num [hHat]
    have hσ : rotSigma hHat = 1 := by rw [rotSigma_def]; norm_num [hHat]
    have hω : rotOmega hHat = 1 := by
      rw [← rotSigma_eq_rotOmega_of_fst_eq_zero (by simp [hHat]), hσ]
    have hc_ne : rotC hHat ≠ Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]] := fun heq ↦ by
      have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) heq
      simp [rotC_def, hσ, hω, hHat] at h11
    have he_ne : eMatrix hHat D ≠ Matrix.diagonal ![D 0, D 2, D 1] := fun heq ↦ by
      have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) heq
      rw [eMatrix_eq_explicit (by rw [hσ]; norm_num)] at h11; simp [hσ, hω, hHat] at h11
      linarith [hD.2]
    exact ⟨hnd, h3, hc_ne, he_ne⟩
  · dsimp only; let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
    have hnd : IsHypOneNonDegenerate hHat := Or.inl (by norm_num [hHat])
    have h3 : IsHypThird hHat := by rw [isHypThird_iff]; norm_num [hHat]
    have hσ := rotSigma_ne_zero hnd
    have hσ2 : rotSigma hHat ^ 2 = 2 := by rw [rotSigma_sq]; norm_num [hHat]
    have hω : rotOmega hHat = rotSigma hHat :=
      (rotSigma_eq_rotOmega_of_fst_eq_zero (by simp [hHat])).symm
    have he12 : eMatrix hHat D 1 2 ≠ 0 := by
      rw [eMatrix_eq_explicit hσ]
      change -(hHat 1 * hHat 2 * (D 2 - D 1)) / (rotSigma hHat * rotOmega hHat) ≠ 0
      rw [hω, ← sq, hσ2]; have h1 : hHat 1 = 1 := rfl; have h2 : hHat 2 = 1 := rfl; rw [h1, h2]
      exact div_ne_zero (neg_ne_zero.mpr (by ring_nf; exact sub_ne_zero.mpr hD.2.ne')) (by norm_num)
    exact ⟨hnd, h3, he12⟩

/-- **Erratum witness for  (`main.tex:888, 894`)**:
at `D = ![0, 1, 2]`, `hHat = ![0, 2, 0]`, `αHat = 1`, `ηHat = 1` (`ωHat = 2 ≠ 1`), the printed
formula  omitting `ωHat` disagrees at `O(μ)` with `mApproxOne`,
`repairedSixDApprox`, and the exact 6D iLLG solution `z` at `t = ε ^ 2 * (π / 2)`. -/
theorem erratum_apporiginalone_omega_witness :
    let D : Fin 3 → ℝ := ![0, 1, 2]; let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 2, 0]
    let αHat : ℝ := 1; let ηHat : ℝ := 1
    ∃ μStar > 0, ∀ ε ∈ Ioc (0 : ℝ) μStar,
      let μ := muParam αHat ε; let ωHat := omegaHat αHat ηHat hHat
      let EHat := eHatMatrix αHat ηHat hHat D; let t := ε ^ 2 * (Real.pi / 2)
      let τ := (ηHat * ε ^ 2)⁻¹ * t; let ψ := μ * ωHat * τ
      let printed : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
        ![Real.cos ψ + μ * Real.sin ψ * Real.sin τ,
          -(μ * ((2 * ωHat)⁻¹ * (EHat 1 1 - EHat 0 0) * Real.sin ψ ^ 2 - ωHat * (1 - Real.cos τ))),
          -Real.sin ψ + μ * Real.cos ψ * Real.sin τ]
      let ha := ε⁻¹ • hHat; let α := ε ^ 2 * αHat; let η := ε ^ 2 * ηHat
      ∃ z, IsILLGSixDSol (fun _ ↦ ha) D α η z ∧ z 0 = eqPlus 0 ∧
        μ / 2 ≤ ‖mApproxOne hHat D αHat ηHat ε t - printed‖ ∧
        μ / 4 ≤ ‖(repairedSixDApprox hHat D αHat ηHat ε 0 t).1 - printed‖ ∧
        μ / 4 ≤ ‖(z t).1 - printed‖ := by
  intro D hHat αHat ηHat
  have hnd : IsHypOneNonDegenerate hHat := Or.inl (by norm_num [hHat])
  have hω_eq : omegaHat αHat ηHat hHat = 2 := by
    rw [omegaHat_def, Real.sqrt_one, inv_one, one_mul, one_mul,
      ← rotSigma_eq_rotOmega_of_fst_eq_zero (by simp [hHat]), rotSigma_def]
    simp only [hHat, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sqrt_sq (by norm_num)
  obtain ⟨hC_m1_nn, hC₁⟩ :=
    repairedSixDApprox_sub_mApproxOne_le (by simp [hHat]) (rotSigma_ne_zero hnd) D one_pos one_pos
  obtain ⟨μStar₀, ⟨hμStar₀_pos, -⟩, C₂, hC₂, hshort⟩ :=
    approximation_equat_illgSixD_short hnd (D := D) (T := Real.pi / 2) one_pos one_pos
      (by linarith [Real.pi_pos]) 0
  let C_m1 := max (2 * (repairedQApproxBound (omegaHat αHat ηHat hHat)
      (eHatMatrix αHat ηHat hHat D) ^ 2 +
    repairedQApproxBound (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D) ^ 3 / 2))
    (2 * (5 * eBound (eHatMatrix αHat ηHat hHat D) +
      (3 * omegaHat αHat ηHat hHat + 5 * eBound (eHatMatrix αHat ηHat hHat D)) *
        (2 * repairedQApproxBound (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D))))
  let μStar : ℝ := min μStar₀ (min (1 / 3) (1 / (4 * (C_m1 + C₂ + 1))))
  refine ⟨μStar, lt_min hμStar₀_pos (lt_min (by norm_num) (by positivity)),
    fun ε ⟨hε_pos, hε_le⟩ ↦ ?_⟩
  intro μ ωHat EHat t τ ψ printed ha α η
  have hμ_eq : μ = ε := by dsimp only [μ, αHat]; rw [muParam_def, Real.sqrt_one, one_mul]
  have hμ_pos : 0 < μ := hμ_eq ▸ hε_pos
  have hμ_le_third : μ ≤ 1 / 3 := hμ_eq ▸ hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_eq : τ = Real.pi / 2 := by dsimp only [τ, t, ηHat]; field_simp [hε_pos.ne']
  have hψ_eq : ψ = μ * Real.pi := by
    dsimp only [ψ]; rw [hτ_eq]; change μ * omegaHat αHat ηHat hHat * (Real.pi / 2) = _
    rw [hω_eq]; ring
  have hcomp2 : (mApproxOne hHat D αHat ηHat ε t - printed) 2 = μ * Real.cos (μ * Real.pi) := by
    rw [PiLp.sub_apply, mApproxOne_eq_of_e2 (by norm_num : (0 : ℝ) < 2) D αHat ηHat ε t]
    dsimp only [printed]; simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    change -Real.sin (μ * omegaHat αHat ηHat hHat * τ) +
        μ * omegaHat αHat ηHat hHat * Real.cos (μ * omegaHat αHat ηHat hHat * τ) * Real.sin τ -
        (-Real.sin ψ + μ * Real.cos ψ * Real.sin τ) = μ * Real.cos (μ * Real.pi)
    rw [hω_eq, hτ_eq, show μ * 2 * (Real.pi / 2) = μ * Real.pi by ring, hψ_eq, Real.sin_pi_div_two]
    ring
  have hcos_ge : 1 / 2 ≤ Real.cos (μ * Real.pi) := by
    rw [← Real.cos_pi_div_three]; exact Real.cos_le_cos_of_nonneg_of_le_pi
      (mul_nonneg hμ_pos.le Real.pi_pos.le) (by linarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hm1_norm : μ / 2 ≤ ‖mApproxOne hHat D αHat ηHat ε t - printed‖ := by
    have h1 := PiLp.norm_apply_le (mApproxOne hHat D αHat ηHat ε t - printed) 2
    rw [hcomp2, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hμ_pos.le (by linarith))] at h1
    nlinarith [hμ_pos]
  have hz_ap_err := (hC₁ ε hε_pos.ne'
    (by rw [show muParam 1 ε = μ from rfl, abs_of_pos hμ_pos]; linarith) t).1
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  obtain ⟨z, hz0, hz_prop, -⟩ :=
    existsUnique_globalForward_illgSixD ha D hα_pos.le hη_pos (eqPlus_mem_tangentSphere 0)
  have hz_sol : IsILLGSixDSol (fun _ ↦ ha) D α η z :=
    ⟨fun r hr ↦ (hz_prop r hr).2.2.continuousAt.continuousWithinAt,
     fun r hr ↦ (hz_prop r hr).2.2.hasDerivWithinAt⟩
  have hz0_sph : z 0 =
      (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 (Real.pi / 2) 0)), 0) := by
    rw [hz0, rotC_mulVec_sphericalMap_eqPlus_of_fst_eq_zero (by simp [hHat])
      (rotSigma_ne_zero hnd), eqPlus_def, eqPoint_def]
  have hμ_s0 : muParam 1 ε ∈ Ioc 0 μStar₀ :=
    ⟨by rw [show muParam 1 ε = μ from rfl]; exact hμ_pos,
     by rw [show muParam 1 ε = μ from rfl, hμ_eq]; exact hε_le.trans (min_le_left _ _)⟩
  have hz_err := (hshort ha α η ε ⟨hε_pos, rfl, hnd⟩ ⟨rfl, rfl⟩ hμ_s0 z hz_sol hz0_sph t
    ⟨by dsimp only [t]; positivity, by dsimp only [t, ηHat]; rw [one_mul]⟩).1
  have hC_μ : (C_m1 + C₂) * μ ^ 2 ≤ μ / 4 := by
    have hprod := (mul_lt_div_mul_add_one' (C_m1 + C₂) (add_nonneg hC_m1_nn hC₂) (by norm_num)
      one_pos (hμ_eq ▸ hε_le.trans ((min_le_right _ _).trans (min_le_right _ _)))).le
    calc _ = ((C_m1 + C₂) * μ) * μ := by ring
      _ ≤ (1 / 4) * μ := mul_le_mul_of_nonneg_right hprod hμ_pos.le
      _ = μ / 4 := by ring
  have hap_norm : μ / 4 ≤ ‖(repairedSixDApprox hHat D αHat ηHat ε 0 t).1 - printed‖ := by
    have h := norm_sub_le ((repairedSixDApprox hHat D αHat ηHat ε 0 t).1 - printed)
      ((repairedSixDApprox hHat D αHat ηHat ε 0 t).1 - mApproxOne hHat D αHat ηHat ε t)
    rw [show (repairedSixDApprox hHat D αHat ηHat ε 0 t).1 - printed -
        ((repairedSixDApprox hHat D αHat ηHat ε 0 t).1 - mApproxOne hHat D αHat ηHat ε t) =
        mApproxOne hHat D αHat ηHat ε t - printed by abel] at h
    have hC₁_le : C_m1 * μ ^ 2 ≤ μ / 4 := by nlinarith [mul_nonneg hC₂ (sq_nonneg μ)]
    linarith only [hm1_norm, hz_ap_err, h, hC₁_le]
  have hz_norm : μ / 4 ≤ ‖(z t).1 - printed‖ := by
    have h := norm_sub_le ((z t).1 - printed) ((z t).1 - mApproxOne hHat D αHat ηHat ε t)
    have h' := norm_add_le ((z t).1 - (repairedSixDApprox hHat D αHat ηHat ε 0 t).1)
      ((repairedSixDApprox hHat D αHat ηHat ε 0 t).1 - mApproxOne hHat D αHat ηHat ε t)
    rw [show (z t).1 - printed - ((z t).1 - mApproxOne hHat D αHat ηHat ε t) =
        mApproxOne hHat D αHat ηHat ε t - printed by abel] at h
    rw [show (z t).1 - (repairedSixDApprox hHat D αHat ηHat ε 0 t).1 +
        ((repairedSixDApprox hHat D αHat ηHat ε 0 t).1 - mApproxOne hHat D αHat ηHat ε t) =
        (z t).1 - mApproxOne hHat D αHat ηHat ε t by abel] at h'
    have hC₂_le : C₂ * μ ^ 3 ≤ C₂ * μ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [hμ_pos]) hC₂
    linarith only [hm1_norm, hz_ap_err, hz_err, h, h', hC_μ, hC₂_le]
  exact ⟨z, hz_sol, hz0, hm1_norm, hap_norm, hz_norm⟩

end ErrataWitnesses

end Dynamics.InertialLLG

