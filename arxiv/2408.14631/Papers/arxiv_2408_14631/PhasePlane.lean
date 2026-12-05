module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnord Maypaokha, Nabil Bedjaoui, Joaquim M.
   C. Correia, Michael Grinfeld, "Travelling waves in a dispersion-saturating diffusion
   equation", arXiv:2408.14631, https://arxiv.org/abs/2408.14631. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14631.Prelims
public import PaperLib.Analysis.ODE.LocalDependence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Phase-Plane Vector Field and Travelling-Wave Profile

Regularity of `rosenauFlux` and `twSysField`, equivalence between second-order travelling-wave
solutions and global integral curves, strict antitonicity and a priori speed bounds (`F ≤ √(2K/δ)`),
vanishing of `v'` at `±∞`, and `C^1` ODE for the phase profile `W(v) = v'`.

## Main declarations

- Flux & vector field: `hasDerivAt_rosenauFlux`, `strictMono_rosenauFlux`,
  `lipschitzWith_rosenauFlux`, `contDiff_rosenauFlux`, `contDiff_twSysField`,
  `hasFDerivAt_twSysField_uMinus`.
- Wave profile & bounds: `wave_mem_Ioo`, `deriv_wave_neg`, `wave_strictAnti`,
  `wavePhaseProfile_eq_deriv`, `hasDerivAt_wavePhaseProfile`, `hasDerivAt_negPhaseSlope`,
  `tendsto_deriv_wave_atBot`, `negPhaseSlope_le_sqrt`, `tendsto_deriv_wave_atTop`.

## Source correspondence

- `MBCG.tex`, `\label{less}`:
  - `(\ref{tw2})`, `(\ref{twsys})`, `(\ref{feq})`, `(\ref{ineq})`, `(\ref{Fbound})`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2408_14631

/-! ### 1. Flux Regularity, Monotonicity, and Vector-Field Differentiability -/

section FieldRegularity

theorem rosenauFlux_neg_arg (α s : ℝ) : rosenauFlux α (-s) = -rosenauFlux α s := by
  simp [rosenauFlux_apply, neg_div]

theorem abs_rosenauFlux_le_abs {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    |rosenauFlux α s| ≤ |s| := by
  rw [rosenauFlux_apply, abs_div]
  have h1 : (1 : ℝ) ≤ 1 + s ^ 2 := by linarith [sq_nonneg s]
  have hpow : (1 : ℝ) ≤ (1 + s ^ 2) ^ α := Real.one_le_rpow h1 hα
  rw [abs_of_pos (zero_lt_one.trans_le hpow)]
  exact div_le_self (abs_nonneg s) hpow

theorem hasDerivAt_rosenauFlux (α s : ℝ) :
    HasDerivAt (rosenauFlux α) ((1 + (1 - 2 * α) * s ^ 2) / (1 + s ^ 2) ^ (α + 1)) s := by
  rw [rosenauFlux_def]
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hne : 1 + s ^ 2 ≠ 0 := hpos.ne'
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_add ((hasDerivAt_id s).pow 2)
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ α)
      (2 * s * α * (1 + s ^ 2) ^ (α - 1)) s := hbase.rpow_const (Or.inl hne)
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / (1 + x ^ 2) ^ α)
      ((1 * (1 + s ^ 2) ^ α - s * (2 * s * α * (1 + s ^ 2) ^ (α - 1))) /
        ((1 + s ^ 2) ^ α) ^ 2) s :=
    (hasDerivAt_id s).div hden (Real.rpow_pos_of_pos hpos α).ne'
  refine hdiv.congr_deriv ?_
  have hsub : (1 + s ^ 2) ^ α = (1 + s ^ 2) ^ (α - 1) * (1 + s ^ 2) := by
    rw [← Real.rpow_add_one hne]; congr 1; ring
  have hpow2 : ((1 + s ^ 2) ^ α) ^ 2 = (1 + s ^ 2) ^ (α - 1) * (1 + s ^ 2) ^ (α + 1) := by
    calc ((1 + s ^ 2) ^ α) ^ 2 = (1 + s ^ 2) ^ α * (1 + s ^ 2) ^ α := sq _
      _ = (1 + s ^ 2) ^ (α + α) := (Real.rpow_add hpos α α).symm
      _ = (1 + s ^ 2) ^ ((α - 1) + (α + 1)) := by congr 1; ring
      _ = (1 + s ^ 2) ^ (α - 1) * (1 + s ^ 2) ^ (α + 1) := Real.rpow_add hpos _ _
  have hfac_ne : (1 + s ^ 2) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  rw [hpow2]
  conv_lhs => rw [hsub]
  calc (1 * ((1 + s ^ 2) ^ (α - 1) * (1 + s ^ 2)) -
        s * (2 * s * α * (1 + s ^ 2) ^ (α - 1))) /
        ((1 + s ^ 2) ^ (α - 1) * (1 + s ^ 2) ^ (α + 1))
      = ((1 + s ^ 2) ^ (α - 1) * (1 + (1 - 2 * α) * s ^ 2)) /
        ((1 + s ^ 2) ^ (α - 1) * (1 + s ^ 2) ^ (α + 1)) := by congr 1; ring
    _ = (1 + (1 - 2 * α) * s ^ 2) / (1 + s ^ 2) ^ (α + 1) :=
        mul_div_mul_left _ _ hfac_ne

theorem differentiable_rosenauFlux (α : ℝ) : Differentiable ℝ (rosenauFlux α) :=
  fun s ↦ (hasDerivAt_rosenauFlux α s).differentiableAt

theorem deriv_rosenauFlux (α s : ℝ) :
    deriv (rosenauFlux α) s = (1 + (1 - 2 * α) * s ^ 2) / (1 + s ^ 2) ^ (α + 1) :=
  (hasDerivAt_rosenauFlux α s).deriv

theorem rosenauFlux_pos {α s : ℝ} (hs : 0 < s) : 0 < rosenauFlux α s := by
  rw [rosenauFlux_apply]
  exact div_pos hs (Real.rpow_pos_of_pos (by positivity) α)

theorem rosenauFlux_neg {α s : ℝ} (hs : s < 0) : rosenauFlux α s < 0 := by
  rw [rosenauFlux_apply]
  exact div_neg_of_neg_of_pos hs (Real.rpow_pos_of_pos (by positivity) α)

theorem strictMono_rosenauFlux {α : ℝ} (hα : α ≤ 1 / 2) : StrictMono (rosenauFlux α) := by
  refine strictMono_of_deriv_pos fun s ↦ ?_
  rw [deriv_rosenauFlux]
  have h1 : 0 ≤ 1 - 2 * α := by linarith
  have hnum : 0 < 1 + (1 - 2 * α) * s ^ 2 := by positivity
  exact div_pos hnum (Real.rpow_pos_of_pos (by positivity) (α + 1))

theorem abs_deriv_rosenauFlux_le {α : ℝ} (hα : 0 ≤ α) (s : ℝ) :
    |deriv (rosenauFlux α) s| ≤ 1 + 2 * α := by
  rw [deriv_rosenauFlux]
  have hpos : 0 < 1 + s ^ 2 := by positivity
  have hden_pos : 0 < (1 + s ^ 2) ^ (α + 1) := Real.rpow_pos_of_pos hpos (α + 1)
  rw [abs_div, abs_of_pos hden_pos]
  have hnum_le : |1 + (1 - 2 * α) * s ^ 2| ≤ (1 + 2 * α) * (1 + s ^ 2) := by
    have hcoeff : |1 - 2 * α| ≤ 1 + 2 * α := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |1 + (1 - 2 * α) * s ^ 2|
        ≤ |1| + |(1 - 2 * α) * s ^ 2| := abs_add_le _ _
      _ = 1 + |1 - 2 * α| * s ^ 2 := by rw [abs_one, abs_mul, abs_of_nonneg (sq_nonneg s)]
      _ ≤ 1 + (1 + 2 * α) * s ^ 2 := by gcongr
      _ ≤ (1 + 2 * α) * (1 + s ^ 2) := by linarith
  have hpow_ge : 1 + s ^ 2 ≤ (1 + s ^ 2) ^ (α + 1) := by
    have h1 : (1 : ℝ) ≤ 1 + s ^ 2 := by linarith [sq_nonneg s]
    have hpow : (1 : ℝ) ≤ (1 + s ^ 2) ^ α := Real.one_le_rpow h1 hα
    calc 1 + s ^ 2 = (1 + s ^ 2) * 1 := (mul_one _).symm
      _ ≤ (1 + s ^ 2) * (1 + s ^ 2) ^ α := by gcongr
      _ = (1 + s ^ 2) ^ (1 + α) := (Real.rpow_one_add' hpos.le (by positivity)).symm
      _ = (1 + s ^ 2) ^ (α + 1) := by congr 1; ring
  calc |1 + (1 - 2 * α) * s ^ 2| / (1 + s ^ 2) ^ (α + 1)
      ≤ ((1 + 2 * α) * (1 + s ^ 2)) / (1 + s ^ 2) := by
        rw [div_le_div_iff₀ hden_pos hpos]
        exact le_trans (mul_le_mul_of_nonneg_right hnum_le hpos.le)
          (mul_le_mul_of_nonneg_left hpow_ge (by positivity))
    _ = 1 + 2 * α := mul_div_cancel_right₀ _ hpos.ne'

theorem lipschitzWith_rosenauFlux {α : ℝ} (hα : 0 ≤ α) :
    LipschitzWith (⟨1 + 2 * α, by linarith⟩ : ℝ≥0) (rosenauFlux α) := by
  refine lipschitzWith_of_nnNorm_deriv_le (differentiable_rosenauFlux α) fun s ↦ ?_
  change (‖deriv (rosenauFlux α) s‖₊ : ℝ) ≤ 1 + 2 * α
  rw [coe_nnNorm, Real.norm_eq_abs]
  exact abs_deriv_rosenauFlux_le hα s

theorem contDiff_rosenauFlux (α : ℝ) : ContDiff ℝ 2 (rosenauFlux α) := by
  rw [rosenauFlux_def]
  have hbase : ContDiff ℝ 2 (fun s : ℝ ↦ 1 + s ^ 2) := contDiff_const.add (contDiff_id.pow 2)
  refine contDiff_id.div (hbase.rpow_const_of_ne fun s ↦ by positivity) fun s ↦ ?_
  exact (Real.rpow_pos_of_pos (by positivity) α).ne'

theorem contDiff_twSysField {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (uPlus uMinus α δ ε : ℝ) :
    ContDiff ℝ 2 (twSysField f uPlus uMinus α δ ε) := by
  rw [twSysField_def]
  have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
  have hg : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ reactionG f uPlus uMinus p.1) :=
    (contDiff_reactionG hf uPlus uMinus).comp contDiff_fst
  have hr : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ -ε * rosenauFlux α p.2) :=
    contDiff_const.mul ((contDiff_rosenauFlux α).comp contDiff_snd)
  exact h1.prodMk ((hr.add hg).div_const δ)

theorem locallyLipschitzOn_twSysField {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (uPlus uMinus α δ ε : ℝ) :
    LocallyLipschitzOn univ (twSysField f uPlus uMinus α δ ε) :=
  ((contDiff_twSysField hf uPlus uMinus α δ ε).of_le
    (by norm_num)).locallyLipschitz.locallyLipschitzOn

theorem twSysField_uPlus {f : ℝ → ℝ} (uPlus uMinus α δ ε : ℝ) (hu : uPlus ≠ uMinus) :
    twSysField f uPlus uMinus α δ ε (uPlus, 0) = (0, 0) := by
  rw [twSysField_apply, rosenauFlux_apply, reactionG_uPlus hu]
  simp

theorem twSysField_uMinus (f : ℝ → ℝ) (uPlus uMinus α δ ε : ℝ) :
    twSysField f uPlus uMinus α δ ε (uMinus, 0) = (0, 0) := by
  simp [twSysField_apply, rosenauFlux_apply]

theorem hasFDerivAt_twSysField_uMinus {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (uPlus uMinus α δ ε : ℝ) :
    HasFDerivAt (twSysField f uPlus uMinus α δ ε)
      (((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
       ((deriv (reactionG f uPlus uMinus) uMinus / δ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-ε / δ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (uMinus, 0) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg_d : HasDerivAt (reactionG f uPlus uMinus)
      (deriv (reactionG f uPlus uMinus) uMinus) uMinus := by
    rw [deriv_reactionG hf1]
    exact hasDerivAt_reactionG hf1 uPlus uMinus uMinus
  have h_fst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (uMinus, 0) := by
    simpa using (hasFDerivAt_snd :
      HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (uMinus, 0))
  have hr_0 : HasDerivAt (rosenauFlux α) 1 0 := by
    simpa using hasDerivAt_rosenauFlux α 0
  have hr_f : HasFDerivAt (fun p : ℝ × ℝ ↦ -ε * rosenauFlux α p.2)
      ((-ε) • ContinuousLinearMap.snd ℝ ℝ ℝ) (uMinus, 0) := by
    have hcomp := (hr_0.const_mul (-ε)).comp_hasFDerivAt (uMinus, 0)
      (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) (uMinus, 0))
    refine hcomp.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [smul_eq_mul]
  have hg_f : HasFDerivAt (fun p : ℝ × ℝ ↦ reactionG f uPlus uMinus p.1)
      (deriv (reactionG f uPlus uMinus) uMinus • ContinuousLinearMap.fst ℝ ℝ ℝ) (uMinus, 0) :=
    hg_d.comp_hasFDerivAt (uMinus, 0)
      (hasFDerivAt_fst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (uMinus, 0))
  have h_snd : HasFDerivAt
      (fun p : ℝ × ℝ ↦ (-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) / δ)
      ((deriv (reactionG f uPlus uMinus) uMinus / δ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-ε / δ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (uMinus, 0) := by
    have hfn :
        (fun p : ℝ × ℝ ↦ (-ε * rosenauFlux α p.2 + reactionG f uPlus uMinus p.1) / δ) =
          fun p ↦ δ⁻¹ *
            ((fun q : ℝ × ℝ ↦ -ε * rosenauFlux α q.2) +
              (fun q : ℝ × ℝ ↦ reactionG f uPlus uMinus q.1)) p :=
      funext fun p ↦ by simp [div_eq_inv_mul]
    rw [hfn]
    refine ((hr_f.add hg_f).const_mul δ⁻¹).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p ↦ ?_
    simp [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [twSysField_def]
  exact h_fst.prodMk h_snd

end FieldRegularity

/-! ### 2. Wave Properties, Phase Profile ODE, and Speed Bounds -/

section WaveProfile

theorem isGlobalODESol_of_waveSol {f : ℝ → ℝ} {uPlus uMinus α δ ε : ℝ} {v : ℝ → ℝ}
    (hδ : δ ≠ 0) (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    ODE.IsGlobalODESol (twSysField f uPlus uMinus α δ ε) univ (v 0, deriv v 0)
      (fun ζ ↦ (v ζ, deriv v ζ)) := by
  obtain ⟨hv_c2, -, -, -, hode⟩ := isMonotoneTravellingWaveSol_iff.mp hv
  have hv1 : Differentiable ℝ v := hv_c2.differentiable (by norm_num)
  have hv2 : Differentiable ℝ (deriv v) := hv_c2.differentiable_deriv_two
  refine ⟨rfl, fun _ ↦ mem_univ _, fun ζ ↦ ?_⟩
  have hd1 : HasDerivAt v (deriv v ζ) ζ := (hv1 ζ).hasDerivAt
  have hd2 : HasDerivAt (deriv v)
      ((-ε * rosenauFlux α (deriv v ζ) + reactionG f uPlus uMinus (v ζ)) / δ) ζ := by
    have h_raw := (hv2 ζ).hasDerivAt
    have h_eq : deriv (deriv v) ζ =
        (-ε * rosenauFlux α (deriv v ζ) + reactionG f uPlus uMinus (v ζ)) / δ := by
      have hspec := hode ζ
      rw [rosenauFlux_apply]
      field_simp [hδ] at hspec ⊢
      linarith
    rwa [← h_eq]
  simpa [twSysField_apply] using hd1.prodMk hd2

theorem wave_mem_Ioo {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (_hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) (ζ : ℝ) :
    v ζ ∈ Ioo uPlus uMinus := by
  have hv_sol := isMonotoneTravellingWaveSol_iff.mp hv
  have hv_ge : uPlus ≤ v ζ := le_of_tendsto hv_sol.2.2.2.1
    (eventually_atTop.mpr ⟨ζ, fun y hy ↦ hv_sol.2.1 hy⟩)
  have hv_le : v ζ ≤ uMinus := ge_of_tendsto hv_sol.2.2.1
    (eventually_atBot.mpr ⟨ζ, fun y hy ↦ hv_sol.2.1 hy⟩)
  have hlip := locallyLipschitzOn_twSysField hf uPlus uMinus α δ ε
  have hγ := isGlobalODESol_of_waveSol hδ.ne' hv
  refine ⟨lt_of_le_of_ne hv_ge fun heq ↦ ?_, lt_of_le_of_ne hv_le fun heq ↦ ?_⟩
  · have hconst : ∀ y ≥ ζ, v y = uPlus := fun y hy ↦
      le_antisymm (heq ▸ hv_sol.2.1 hy) (le_of_tendsto hv_sol.2.2.2.1
        (eventually_atTop.mpr ⟨y, fun z hz ↦ hv_sol.2.1 hz⟩))
    have hd0 : deriv v ζ = 0 := by
      have hmin : IsMinOn v univ ζ := fun y _ ↦ by
        rcases le_or_gt y ζ with hy | hy
        · exact heq ▸ hv_sol.2.1 hy
        · exact heq ▸ (hconst y hy.le).ge
      exact (hmin.isLocalMin Filter.univ_mem).deriv_eq_zero
    have hshift := hγ.shift ζ
    have heq_eq : (v ζ, deriv v ζ) = (uPlus, 0) := Prod.ext heq.symm hd0
    have hconst_sol : ODE.IsGlobalODESol (twSysField f uPlus uMinus α δ ε) univ (uPlus, 0)
        (fun _ ↦ (uPlus, 0)) :=
      ⟨rfl, fun _ ↦ mem_univ _, fun t ↦ by
        rw [twSysField_uPlus uPlus uMinus α δ ε hu.ne]
        exact hasDerivAt_const t (uPlus, 0)⟩
    have heq_univ := ODE.eqOn_univ_of_locallyLipschitzOn hlip
      (heq_eq ▸ hshift) hconst_sol
    have hv_const : ∀ t : ℝ, v t = uPlus := fun t ↦ by
      have := congrArg Prod.fst (heq_univ (mem_univ (t - ζ)))
      simpa using this
    have hfun : v = fun _ ↦ uPlus := funext hv_const
    have hlim : Tendsto v atBot (𝓝 uPlus) := by rw [hfun]; exact tendsto_const_nhds
    exact hu.ne (tendsto_nhds_unique hlim hv_sol.2.2.1)
  · have hconst : ∀ y ≤ ζ, v y = uMinus := fun y hy ↦
      le_antisymm (ge_of_tendsto hv_sol.2.2.1
        (eventually_atBot.mpr ⟨y, fun z hz ↦ hv_sol.2.1 hz⟩)) (heq ▸ hv_sol.2.1 hy)
    have hd0 : deriv v ζ = 0 := by
      have hmax : IsMaxOn v univ ζ := fun y _ ↦ by
        rcases le_or_gt y ζ with hy | hy
        · exact (hconst y hy).le.trans heq.symm.le
        · exact heq ▸ hv_sol.2.1 hy.le
      exact (hmax.isLocalMax Filter.univ_mem).deriv_eq_zero
    have hshift := hγ.shift ζ
    have heq_eq : (v ζ, deriv v ζ) = (uMinus, 0) := Prod.ext heq hd0
    have hconst_sol : ODE.IsGlobalODESol (twSysField f uPlus uMinus α δ ε) univ (uMinus, 0)
        (fun _ ↦ (uMinus, 0)) :=
      ⟨rfl, fun _ ↦ mem_univ _, fun t ↦ by
        rw [twSysField_uMinus f uPlus uMinus α δ ε]
        exact hasDerivAt_const t (uMinus, 0)⟩
    have heq_univ := ODE.eqOn_univ_of_locallyLipschitzOn hlip
      (heq_eq ▸ hshift) hconst_sol
    have hv_const : ∀ t : ℝ, v t = uMinus := fun t ↦ by
      have := congrArg Prod.fst (heq_univ (mem_univ (t - ζ)))
      simpa using this
    have hfun : v = fun _ ↦ uMinus := funext hv_const
    have hlim : Tendsto v atTop (𝓝 uMinus) := by rw [hfun]; exact tendsto_const_nhds
    exact hu.ne' (tendsto_nhds_unique hlim hv_sol.2.2.2.1)

theorem deriv_wave_neg {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v)
    (ζ : ℝ) : deriv v ζ < 0 := by
  have hv_sol := isMonotoneTravellingWaveSol_iff.mp hv
  have hv2 : Differentiable ℝ (deriv v) := hv_sol.1.differentiable_deriv_two
  have hle : deriv v ζ ≤ 0 := hv_sol.2.1.deriv_nonpos
  refine lt_of_le_of_ne hle fun hzero ↦ ?_
  have hdd_eq := hv_sol.2.2.2.2 ζ
  rw [hzero, mul_zero, zero_div] at hdd_eq
  have hg_neg : reactionG f uPlus uMinus (v ζ) < 0 :=
    reactionG_neg_on_Ioo hf hf_pos hu (wave_mem_Ioo hf hf_pos hu hδ hv ζ)
  have hdd_neg : deriv (deriv v) ζ < 0 := by
    have : δ * deriv (deriv v) ζ = reactionG f uPlus uMinus (v ζ) := by linarith
    nlinarith
  have hslope : Tendsto (slope (deriv v) ζ) (𝓝[<] ζ) (𝓝 (deriv (deriv v) ζ)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hv2 ζ).hasDerivAt).mono_left
      (nhdsWithin_mono ζ fun t ht ↦ ne_of_lt ht)
  obtain ⟨t, hts, ht_lt⟩ := ((hslope.eventually (Iio_mem_nhds hdd_neg)).and
    self_mem_nhdsWithin).exists
  have hlt : (deriv v t - 0) / (t - ζ) < 0 := by
    simpa [slope_def_field, hzero] using hts
  have hpos : 0 < deriv v t := by
    have hsub : t - ζ < 0 := sub_neg.mpr ht_lt
    exact (div_neg_iff.mp hlt).elim (fun h ↦ by linarith [h.2]) (fun h ↦ by linarith [h.1])
  exact hpos.not_ge hv_sol.2.1.deriv_nonpos

theorem wave_strictAnti {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    StrictAnti v :=
  strictAnti_of_deriv_neg fun ζ ↦ deriv_wave_neg hf hf_pos hu hδ hv ζ

theorem wave_range_eq_Ioo {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    Set.range v = Ioo uPlus uMinus := by
  have hv_sol := isMonotoneTravellingWaveSol_iff.mp hv
  have hv_cont : Continuous v := (hv_sol.1.differentiable (by norm_num)).continuous
  refine Subset.antisymm (range_subset_iff.mpr (wave_mem_Ioo hf hf_pos hu hδ hv)) fun x hx ↦ ?_
  obtain ⟨A, hA⟩ := (hv_sol.2.2.1.eventually (Ioi_mem_nhds hx.2)).exists
  obtain ⟨B, hB⟩ := ((hv_sol.2.2.2.1.eventually (Iio_mem_nhds hx.1)).and
    (eventually_ge_atTop A)).exists
  obtain ⟨ζ, _, rfl⟩ := intermediate_value_Icc' hB.2 hv_cont.continuousOn ⟨hB.1.le, hA.le⟩
  exact ⟨ζ, rfl⟩

theorem wavePhaseProfile_eq_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) (ζ : ℝ) :
    wavePhaseProfile v (v ζ) = deriv v ζ := by
  have hex : ∃ t : ℝ, v t = v ζ := ⟨ζ, rfl⟩
  rw [wavePhaseProfile_def]
  dsimp only
  rw [dite_eq_left hex]
  exact congrArg (deriv v) ((wave_strictAnti hf hf_pos hu hδ hv).injective hex.choose_spec)

theorem wavePhaseProfile_neg_on_Ioo {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v)
    {x : ℝ} (hx : x ∈ Ioo uPlus uMinus) : wavePhaseProfile v x < 0 := by
  have hx' : x ∈ Set.range v := (wave_range_eq_Ioo hf hf_pos hu hδ hv).symm ▸ hx
  obtain ⟨ζ, rfl⟩ := hx'
  rw [wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv]
  exact deriv_wave_neg hf hf_pos hu hδ hv ζ

theorem negPhaseSlope_pos_on_Ioo {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v)
    {x : ℝ} (hx : x ∈ Ioo uPlus uMinus) : 0 < negPhaseSlope v x := by
  rw [negPhaseSlope_apply, neg_pos]
  exact wavePhaseProfile_neg_on_Ioo hf hf_pos hu hδ hv hx

theorem wavePhaseProfile_uPlus {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    wavePhaseProfile v uPlus = 0 := by
  have hnot : ¬ ∃ ζ : ℝ, v ζ = uPlus := fun ⟨ζ, hζ⟩ ↦
    (wave_mem_Ioo hf hf_pos hu hδ hv ζ).1.ne' hζ
  rw [wavePhaseProfile_def]
  dsimp only
  rw [dite_eq_right hnot]

theorem wavePhaseProfile_uMinus {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    wavePhaseProfile v uMinus = 0 := by
  have hnot : ¬ ∃ ζ : ℝ, v ζ = uMinus := fun ⟨ζ, hζ⟩ ↦
    (wave_mem_Ioo hf hf_pos hu hδ hv ζ).2.ne hζ
  rw [wavePhaseProfile_def]
  dsimp only
  rw [dite_eq_right hnot]

theorem hasDerivAt_wavePhaseProfile {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v)
    {x : ℝ} (hx : x ∈ Ioo uPlus uMinus) :
    HasDerivAt (wavePhaseProfile v)
      (((-ε * rosenauFlux α (wavePhaseProfile v x) + reactionG f uPlus uMinus x) / δ) /
        wavePhaseProfile v x) x := by
  have hrng : x ∈ Set.range v := (wave_range_eq_Ioo hf hf_pos hu hδ hv).symm ▸ hx
  obtain ⟨ζ, rfl⟩ := hrng
  have hv_sol := isMonotoneTravellingWaveSol_iff.mp hv
  have hv1 : Differentiable ℝ v := hv_sol.1.differentiable (by norm_num)
  have hanti : StrictAnti v := wave_strictAnti hf hf_pos hu hδ hv
  have hγ := isGlobalODESol_of_waveSol hδ.ne' hv
  let inv_v : ℝ → ℝ := fun y ↦ @dite ℝ (∃ t : ℝ, v t = y) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)
  have hinv_eq : ∀ y ∈ Ioo uPlus uMinus, v (inv_v y) = y := fun y hy ↦ by
    have hy' : ∃ t : ℝ, v t = y := by
      change y ∈ Set.range v
      rw [wave_range_eq_Ioo hf hf_pos hu hδ hv]
      exact hy
    dsimp only [inv_v]; rw [dite_eq_left hy']; exact hy'.choose_spec
  have hinv_zeta : inv_v (v ζ) = ζ := by
    have hz : ∃ t : ℝ, v t = v ζ := ⟨ζ, rfl⟩
    dsimp only [inv_v]; rw [dite_eq_left hz]; exact hanti.injective hz.choose_spec
  have hinv_cont : ContinuousAt inv_v (v ζ) := by
    rw [Metric.continuousAt_iff]
    intro r hr
    have hlt : v (ζ + r / 2) < v ζ ∧ v ζ < v (ζ - r / 2) :=
      ⟨hanti (by linarith), hanti (by linarith)⟩
    refine ⟨min (v ζ - v (ζ + r / 2)) (v (ζ - r / 2) - v ζ),
      lt_min (sub_pos.mpr hlt.1) (sub_pos.mpr hlt.2), fun y hy ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hy
    have hlo : v (ζ + r / 2) < y :=
      by linarith [min_le_left (v ζ - v (ζ + r / 2)) (v (ζ - r / 2) - v ζ)]
    have hhi : y < v (ζ - r / 2) :=
      by linarith [min_le_right (v ζ - v (ζ + r / 2)) (v (ζ - r / 2) - v ζ)]
    have hy_mem : y ∈ Ioo uPlus uMinus :=
      ⟨(wave_mem_Ioo hf hf_pos hu hδ hv (ζ + r / 2)).1.trans hlo,
        hhi.trans (wave_mem_Ioo hf hf_pos hu hδ hv (ζ - r / 2)).2⟩
    have hvy := hinv_eq y hy_mem
    have hlt1 : ζ - r / 2 < inv_v y := hanti.lt_iff_gt.mp (by rwa [hvy])
    have hlt2 : inv_v y < ζ + r / 2 := hanti.lt_iff_gt.mp (by rwa [hvy])
    rw [hinv_zeta, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hdv_ne : deriv v ζ ≠ 0 := (deriv_wave_neg hf hf_pos hu hδ hv ζ).ne
  have hinv_deriv : HasDerivAt inv_v (deriv v ζ)⁻¹ (v ζ) :=
    HasDerivAt.of_local_left_inverse hinv_cont (by rw [hinv_zeta]; exact (hv1 ζ).hasDerivAt) hdv_ne
      (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ hinv_eq y hy)
  have hd_w : HasDerivAt (deriv v)
      ((-ε * rosenauFlux α (deriv v ζ) + reactionG f uPlus uMinus (v ζ)) / δ) (inv_v (v ζ)) := by
    rw [hinv_zeta]
    have hd_snd : HasDerivAt (fun t ↦ (v t, deriv v t).2)
        ((twSysField f uPlus uMinus α δ ε (v ζ, deriv v ζ)).2) ζ :=
      (hγ.hasDerivAt ζ).snd
    simpa [twSysField_apply] using hd_snd
  refine ((hd_w.comp (v ζ) hinv_deriv).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ by
      have hy' : ∃ t : ℝ, v t = y := by
        change y ∈ Set.range v
        rw [wave_range_eq_Ioo hf hf_pos hu hδ hv]
        exact hy
      dsimp only [Function.comp_apply, inv_v]
      rw [dite_eq_left hy', ← wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv hy'.choose,
        hy'.choose_spec])).congr_deriv ?_
  rw [wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv ζ]
  ring

theorem hasDerivAt_negPhaseSlope {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v)
    {x : ℝ} (hx : x ∈ Ioo uPlus uMinus) :
    HasDerivAt (negPhaseSlope v)
      ((ε * rosenauFlux α (negPhaseSlope v x) + reactionG f uPlus uMinus x) /
        (δ * negPhaseSlope v x)) x := by
  rw [negPhaseSlope_def]
  dsimp only
  refine (hasDerivAt_wavePhaseProfile hf hf_pos hu hδ hv hx).neg.congr_deriv ?_
  have hF_ne : negPhaseSlope v x ≠ 0 :=
    (negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv hx).ne'
  rw [negPhaseSlope_apply] at hF_ne
  rw [rosenauFlux_neg_arg α (wavePhaseProfile v x)]
  field_simp [hδ.ne', hF_ne]

theorem hasDerivAt_half_sq_negPhaseSlope {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hδ : 0 < δ) {v : ℝ → ℝ} (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v)
    {x : ℝ} (hx : x ∈ Ioo uPlus uMinus) :
    HasDerivAt (fun t ↦ negPhaseSlope v t ^ 2 / 2)
      ((ε * rosenauFlux α (negPhaseSlope v x) + reactionG f uPlus uMinus x) / δ) x := by
  have hF := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv hx
  refine (((hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv hx).pow 2).div_const 2).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hδ.ne', hF.ne']

theorem tendsto_deriv_atTop_zero_of_eventually_bounded_deriv {v w : ℝ → ℝ} {uPlus M_d A : ℝ}
    (hM : 0 < M_d) (hv_lim : Tendsto v atTop (𝓝 uPlus))
    (hvw : ∀ ζ : ℝ, HasDerivAt v (w ζ) ζ) (hw_neg : ∀ ζ : ℝ, w ζ < 0)
    (hw_diff : ∀ ζ : ℝ, DifferentiableAt ℝ w ζ) (hw_bd : ∀ ζ ≥ A, |deriv w ζ| ≤ M_d) :
    Tendsto w atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  set η' : ℝ := η / 2
  have hη' : 0 < η' := half_pos hη
  have hη_eq : η = 2 * η' := by dsimp only [η']; ring
  set Δ : ℝ := η' / M_d
  have hΔ : 0 < Δ := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv_lim (η' * Δ / 2) (by positivity)
  refine ⟨max N A, fun ζ hζ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_neg (hw_neg ζ)]
  by_contra hnot
  have hbig : η ≤ -w ζ := le_of_not_gt hnot
  have hw_bound : ∀ t ∈ Icc ζ (ζ + Δ), w t ≤ -η' := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · linarith
    · have hcont : ContinuousOn w (Icc ζ t) := fun x _ ↦ (hw_diff x).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope w (deriv w) hlt hcont
        fun x _ ↦ (hw_diff x).hasDerivAt
      have hξA : A ≤ ξ := (le_max_right N A).trans (hζ.trans hξ_mem.1.le)
      have hsl : (w t - w ζ) / (t - ζ) ≤ M_d := hξ ▸ (le_abs_self _).trans (hw_bd ξ hξA)
      have hsub : 0 < t - ζ := sub_pos.mpr hlt
      have hle : t - ζ ≤ Δ := by linarith [ht.2]
      have hdiff : w t - w ζ ≤ M_d * (t - ζ) := (div_le_iff₀ hsub).mp hsl
      have hdt : M_d * (t - ζ) ≤ M_d * Δ := mul_le_mul_of_nonneg_left hle hM.le
      have hMΔ : M_d * Δ = η' := by simp only [Δ]; field_simp [hM.ne']
      linarith
  have hv_cont : ContinuousOn v (Icc ζ (ζ + Δ)) :=
    fun x _ ↦ (hvw x).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope v w (lt_add_of_pos_right ζ hΔ)
    hv_cont fun x _ ↦ hvw x
  have hξ_le : w ξ ≤ -η' := hw_bound ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩
  have hv_diff : η' * Δ ≤ v ζ - v (ζ + Δ) := by
    have hsub : ζ + Δ - ζ = Δ := by ring
    rw [hξ_eq, hsub, div_le_iff₀ hΔ] at hξ_le
    linarith
  have h1 : N ≤ ζ := (le_max_left N A).trans hζ
  have h2 : N ≤ ζ + Δ := by linarith
  have hd1 := hN ζ h1
  have hd2 := hN (ζ + Δ) h2
  rw [Real.dist_eq, abs_lt] at hd1 hd2
  linarith

theorem tendsto_deriv_wave_atBot {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (_hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    Tendsto (deriv v) atBot (𝓝 0) := by
  have hv_sol := isMonotoneTravellingWaveSol_iff.mp hv
  have hv2 : Differentiable ℝ (deriv v) := hv_sol.1.differentiable_deriv_two
  obtain ⟨uBar, ⟨-, -, -, -, hmin, hS⟩, -⟩ := exists_unique_minimizer_reactionG hf hf_pos hu
  set S : ℝ := maxNegG f uPlus uMinus
  have hS_pos : 0 < S := maxNegG_pos hf hf_pos hu
  have hw_lower : ∀ ζ : ℝ, -(S / δ) ≤ deriv (deriv v) ζ := fun ζ ↦ by
    have hmem := wave_mem_Ioo hf hf_pos hu hδ hv ζ
    have hg_ge : -S ≤ reactionG f uPlus uMinus (v ζ) := by
      have hm := hmin (v ζ) ⟨hmem.1.le, hmem.2.le⟩
      linarith [hS]
    have hw_neg : deriv v ζ < 0 := deriv_wave_neg hf hf_pos hu hδ hv ζ
    have hr_nonpos : rosenauFlux α (deriv v ζ) ≤ 0 := (rosenauFlux_neg hw_neg).le
    have hode := hv_sol.2.2.2.2 ζ
    have heq : δ * deriv (deriv v) ζ =
        -ε * rosenauFlux α (deriv v ζ) + reactionG f uPlus uMinus (v ζ) := by
      rw [rosenauFlux_apply]
      have h1 : (-ε * deriv v ζ) / (1 + deriv v ζ ^ 2) ^ α =
          -ε * (deriv v ζ / (1 + deriv v ζ ^ 2) ^ α) := by ring
      linarith
    have hrhs : -S ≤ δ * deriv (deriv v) ζ := by
      have : 0 ≤ -ε * rosenauFlux α (deriv v ζ) := by nlinarith
      linarith
    rw [← neg_div, div_le_iff₀ hδ]
    linarith
  rw [Metric.tendsto_nhds]
  intro η hη
  set η' : ℝ := η / 2
  have hη' : 0 < η' := half_pos hη
  have hη_eq : η = 2 * η' := by dsimp only [η']; ring
  set Δ : ℝ := δ * η' / S
  have hΔ : 0 < Δ := by positivity
  obtain ⟨N, hN⟩ := eventually_atBot.mp
    (hv_sol.2.2.1.eventually (Metric.ball_mem_nhds uMinus (by positivity : 0 < η' * Δ / 2)))
  refine eventually_atBot.mpr ⟨N, fun ζ hζ ↦ ?_⟩
  have hw_neg : deriv v ζ < 0 := deriv_wave_neg hf hf_pos hu hδ hv ζ
  rw [Real.dist_eq, sub_zero, abs_of_neg hw_neg]
  by_contra hnot
  have hbig : η ≤ -deriv v ζ := le_of_not_gt hnot
  have hw_bound : ∀ t ∈ Icc (ζ - Δ) ζ, deriv v t ≤ -η' := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · linarith
    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (deriv v) (deriv (deriv v)) hlt
        hv2.continuous.continuousOn fun x _ ↦ (hv2 x).hasDerivAt
      have hsl : -(S / δ) ≤ (deriv v ζ - deriv v t) / (ζ - t) := hξ ▸ hw_lower ξ
      have hsub : 0 < ζ - t := sub_pos.mpr hlt
      have hle : ζ - t ≤ Δ := by linarith [ht.1]
      have hdiff : -(S / δ) * (ζ - t) ≤ deriv v ζ - deriv v t :=
        (le_div_iff₀ hsub).mp hsl
      have hdt : (S / δ) * (ζ - t) ≤ (S / δ) * Δ :=
        mul_le_mul_of_nonneg_left hle (div_nonneg hS_pos.le hδ.le)
      have hSΔ : (S / δ) * Δ = η' := by simp only [Δ]; field_simp [hδ.ne', hS_pos.ne']
      linarith
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope v (deriv v) (sub_lt_self ζ hΔ)
    (hv_sol.1.differentiable (by norm_num)).continuous.continuousOn
    fun x _ ↦ ((hv_sol.1.differentiable (by norm_num)) x).hasDerivAt
  have hξ_le : deriv v ξ ≤ -η' := hw_bound ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩
  have hv_diff : η' * Δ ≤ v (ζ - Δ) - v ζ := by
    have hsub : ζ - (ζ - Δ) = Δ := by ring
    rw [hξ_eq, hsub, div_le_iff₀ hΔ] at hξ_le
    linarith
  have h1 : ζ ≤ N := hζ
  have h2 : ζ - Δ ≤ N := by linarith
  have hd1 := hN ζ h1
  have hd2 := hN (ζ - Δ) h2
  rw [Real.dist_eq, abs_lt] at hd1 hd2
  linarith

theorem tendsto_wavePhaseProfile_uMinus {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    Tendsto (wavePhaseProfile v) (𝓝[<] uMinus) (𝓝 0) := by
  have hlim := tendsto_deriv_wave_atBot hf hf_pos hu hα hδ hε hv
  have hanti := wave_strictAnti hf hf_pos hu hδ hv
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨M, hM⟩ := eventually_atBot.mp (hlim.eventually (Metric.ball_mem_nhds 0 hη))
  refine ⟨uMinus - v M, sub_pos.mpr (wave_mem_Ioo hf hf_pos hu hδ hv M).2, fun x hx hdist ↦ ?_⟩
  have hx_mem : x ∈ Ioo uPlus uMinus := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx)] at hdist
    exact ⟨(wave_mem_Ioo hf hf_pos hu hδ hv M).1.trans (by linarith), hx⟩
  obtain ⟨ζ, rfl⟩ := (wave_range_eq_Ioo hf hf_pos hu hδ hv).symm ▸ hx_mem
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx)] at hdist
  have hv_gt : v M < v ζ := by linarith
  have hζ_le : ζ ≤ M := (hanti.lt_iff_gt.mp hv_gt).le
  rw [wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv]
  exact hM ζ hζ_le

theorem tendsto_negPhaseSlope_uMinus {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    Tendsto (negPhaseSlope v) (𝓝[<] uMinus) (𝓝 0) := by
  simpa [negPhaseSlope_def] using
    (tendsto_wavePhaseProfile_uMinus hf hf_pos hu hα hδ hε hv).neg

theorem negPhaseSlope_sq_le_integral {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v)
    {x : ℝ} (hx : x ∈ Ioo uPlus uMinus) :
    negPhaseSlope v x ^ 2 ≤ (2 / δ) * ∫ s in x..uMinus, |reactionG f uPlus uMinus s| := by
  set F := negPhaseSlope v
  have hg_cont : Continuous (reactionG f uPlus uMinus) :=
    (contDiff_reactionG hf uPlus uMinus).continuous
  have hlimF := tendsto_negPhaseSlope_uMinus hf hf_pos hu hα hδ hε hv
  have h_le : ∀ b ∈ Ioo x uMinus,
      F x ^ 2 ≤ F b ^ 2 + (2 / δ) * ∫ s in x..b, |reactionG f uPlus uMinus s| := by
    intro b hb
    have hderiv : ∀ s ∈ uIcc x b, HasDerivAt (fun t ↦ F t ^ 2 / 2)
        ((ε * rosenauFlux α (F s) + reactionG f uPlus uMinus s) / δ) s := fun s hs ↦ by
      rw [uIcc_of_le hb.1.le] at hs
      exact hasDerivAt_half_sq_negPhaseSlope hf hf_pos hu hδ hv
        ⟨hx.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
    have hcont : ContinuousOn (fun s ↦ (ε * rosenauFlux α (F s) + reactionG f uPlus uMinus s) / δ)
        (Icc x b) := by
      refine ContinuousOn.div_const (ContinuousOn.add ?_ hg_cont.continuousOn) δ
      refine ContinuousOn.mul continuousOn_const ?_
      refine (differentiable_rosenauFlux α).continuous.continuousOn.comp ?_ (mapsTo_univ _ _)
      exact fun s hs ↦
        (hasDerivAt_negPhaseSlope hf hf_pos hu hδ hv
          ⟨hx.1.trans_le hs.1, hs.2.trans_lt hb.2⟩).continuousAt.continuousWithinAt
    have hint : IntervalIntegrable
        (fun s ↦ (ε * rosenauFlux α (F s) + reactionG f uPlus uMinus s) / δ) volume x b :=
      hcont.intervalIntegrable_of_Icc hb.1.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have h_int_ge : (∫ s in x..b, reactionG f uPlus uMinus s / δ) ≤
        ∫ s in x..b, (ε * rosenauFlux α (F s) + reactionG f uPlus uMinus s) / δ := by
      refine intervalIntegral.integral_mono_on hb.1.le
        ((hg_cont.div_const δ).intervalIntegrable x b) hint fun s hs ↦ ?_
      have hs' : s ∈ Ioo uPlus uMinus := ⟨hx.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
      have hF_pos : 0 < F s := negPhaseSlope_pos_on_Ioo hf hf_pos hu hδ hv hs'
      have hterm : 0 ≤ ε * rosenauFlux α (F s) :=
        mul_nonneg hε (rosenauFlux_pos hF_pos).le
      rw [div_le_div_iff_of_pos_right hδ]
      linarith
    have h_abs : -(∫ s in x..b, reactionG f uPlus uMinus s) =
        ∫ s in x..b, |reactionG f uPlus uMinus s| := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hb.1.le] at hs
      have hs' : s ∈ Ioo uPlus uMinus := ⟨hx.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
      rw [abs_of_neg (reactionG_neg_on_Ioo hf hf_pos hu hs')]
    have hdiv_int : ∫ s in x..b, reactionG f uPlus uMinus s / δ =
        (∫ s in x..b, reactionG f uPlus uMinus s) / δ := by
      simp [div_eq_mul_inv]
    have hneg_div : -((∫ s in x..b, reactionG f uPlus uMinus s) / δ) =
        (∫ s in x..b, |reactionG f uPlus uMinus s|) / δ := by
      rw [← neg_div, h_abs]
    have h2d : (2 / δ) * ∫ s in x..b, |reactionG f uPlus uMinus s| =
        2 * ((∫ s in x..b, |reactionG f uPlus uMinus s|) / δ) := by ring
    linarith [hftc, h_int_ge, hdiv_int, hneg_div, h2d]
  have hrhs_lim : Tendsto
      (fun b ↦ F b ^ 2 + (2 / δ) * ∫ s in x..b, |reactionG f uPlus uMinus s|)
      (𝓝[<] uMinus) (𝓝 (0 ^ 2 + (2 / δ) * ∫ s in x..uMinus, |reactionG f uPlus uMinus s|)) := by
    refine (hlimF.pow 2).add (tendsto_const_nhds.mul ?_)
    exact (intervalIntegral.continuous_primitive
      (fun a b ↦ hg_cont.abs.intervalIntegrable a b) x).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hle_ev : ∀ᶠ b in 𝓝[<] uMinus,
      F x ^ 2 ≤ F b ^ 2 + (2 / δ) * ∫ s in x..b, |reactionG f uPlus uMinus s| :=
    eventually_nhdsWithin_iff.mpr <|
      eventually_of_mem (Ioi_mem_nhds hx.2) fun b hb hlt ↦ h_le b ⟨hb, hlt⟩
  simpa using ge_of_tendsto hrhs_lim hle_ev

theorem negPhaseSlope_le_sqrt {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) (x : ℝ) :
    negPhaseSlope v x ≤
      Real.sqrt (2 * (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|) / δ) := by
  by_cases hx : x ∈ Ioo uPlus uMinus
  · have hsq := negPhaseSlope_sq_le_integral hf hf_pos hu hα hδ hε hv hx
    have hg_cont : Continuous (fun s ↦ |reactionG f uPlus uMinus s|) :=
      (contDiff_reactionG hf uPlus uMinus).continuous.abs
    have hint_le : ∫ s in x..uMinus, |reactionG f uPlus uMinus s| ≤
        ∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s| := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable uPlus x) (hg_cont.intervalIntegrable x uMinus)]
      have hnn : 0 ≤ ∫ s in uPlus..x, |reactionG f uPlus uMinus s| :=
        intervalIntegral.integral_nonneg hx.1.le fun _ _ ↦ abs_nonneg _
      linarith
    have hle : negPhaseSlope v x ^ 2 ≤
        2 * (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|) / δ := by
      have : (2 / δ) * ∫ s in x..uMinus, |reactionG f uPlus uMinus s| ≤
          (2 / δ) * ∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s| :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
      linarith [show (2 / δ) * ∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s| =
        2 * (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|) / δ by ring]
    exact Real.le_sqrt_of_sq_le hle
  · have hnot : ¬ ∃ ζ : ℝ, v ζ = x := fun ⟨ζ, hζ⟩ ↦
      hx (hζ ▸ wave_mem_Ioo hf hf_pos hu hδ hv ζ)
    rw [negPhaseSlope_apply, wavePhaseProfile_def]
    dsimp only
    rw [dite_eq_right hnot, neg_zero]
    exact Real.sqrt_nonneg _

theorem tendsto_deriv_wave_atTop {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    Tendsto (deriv v) atTop (𝓝 0) := by
  have hv_sol := isMonotoneTravellingWaveSol_iff.mp hv
  have hv1 : Differentiable ℝ v := hv_sol.1.differentiable (by norm_num)
  have hv2 : Differentiable ℝ (deriv v) := hv_sol.1.differentiable_deriv_two
  obtain ⟨uBar, ⟨-, -, -, -, hmin, hS⟩, -⟩ := exists_unique_minimizer_reactionG hf hf_pos hu
  set S : ℝ := maxNegG f uPlus uMinus
  have hS_pos : 0 < S := maxNegG_pos hf hf_pos hu
  set M_w : ℝ := Real.sqrt (2 * (∫ s in uPlus..uMinus, |reactionG f uPlus uMinus s|) / δ)
  set M_d : ℝ := (ε * M_w + S) / δ
  have hMd : 0 < M_d := div_pos (by positivity) hδ
  refine tendsto_deriv_atTop_zero_of_eventually_bounded_deriv (A := 0) hMd hv_sol.2.2.2.1
    (fun ζ ↦ (hv1 ζ).hasDerivAt) (deriv_wave_neg hf hf_pos hu hδ hv) hv2 fun ζ _ ↦ ?_
  have hw_neg : deriv v ζ < 0 := deriv_wave_neg hf hf_pos hu hδ hv ζ
  have hw_abs : |deriv v ζ| ≤ M_w := by
    rw [abs_of_neg hw_neg, ← wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv ζ, ← negPhaseSlope_apply]
    exact negPhaseSlope_le_sqrt hf hf_pos hu hα hδ hε hv (v ζ)
  have hmem := wave_mem_Ioo hf hf_pos hu hδ hv ζ
  have hg_abs : |reactionG f uPlus uMinus (v ζ)| ≤ S := by
    have hneg := reactionG_neg_on_Ioo hf hf_pos hu hmem
    rw [abs_of_neg hneg]
    have hm := hmin (v ζ) ⟨hmem.1.le, hmem.2.le⟩
    linarith [hS]
  have hr_abs : |rosenauFlux α (deriv v ζ)| ≤ M_w :=
    (abs_rosenauFlux_le_abs hα _).trans hw_abs
  have hode := hv_sol.2.2.2.2 ζ
  have heq : deriv (deriv v) ζ =
      (-ε * rosenauFlux α (deriv v ζ) + reactionG f uPlus uMinus (v ζ)) / δ := by
    rw [rosenauFlux_apply]
    field_simp [hδ.ne'] at hode ⊢
    linarith
  rw [heq, abs_div, abs_of_pos hδ]
  refine div_le_div_of_nonneg_right ?_ hδ.le
  calc |-ε * rosenauFlux α (deriv v ζ) + reactionG f uPlus uMinus (v ζ)|
      ≤ |-ε * rosenauFlux α (deriv v ζ)| + |reactionG f uPlus uMinus (v ζ)| := abs_add_le _ _
    _ = ε * |rosenauFlux α (deriv v ζ)| + |reactionG f uPlus uMinus (v ζ)| := by
        rw [abs_mul, abs_neg, abs_of_nonneg hε]
    _ ≤ ε * M_w + S := by gcongr

theorem tendsto_wavePhaseProfile_uPlus {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    Tendsto (wavePhaseProfile v) (𝓝[>] uPlus) (𝓝 0) := by
  have hlim := tendsto_deriv_wave_atTop hf hf_pos hu hα hδ hε hv
  have hanti := wave_strictAnti hf hf_pos hu hδ hv
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim η hη
  refine ⟨v M - uPlus, sub_pos.mpr (wave_mem_Ioo hf hf_pos hu hδ hv M).1, fun x hx hdist ↦ ?_⟩
  have hx_mem : x ∈ Ioo uPlus uMinus := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx)] at hdist
    exact ⟨hx, (wave_mem_Ioo hf hf_pos hu hδ hv M).2.trans' (by linarith)⟩
  obtain ⟨ζ, rfl⟩ := (wave_range_eq_Ioo hf hf_pos hu hδ hv).symm ▸ hx_mem
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx)] at hdist
  have hv_lt : v ζ < v M := by linarith
  have hζ_ge : M ≤ ζ := (hanti.lt_iff_gt.mp hv_lt).le
  rw [wavePhaseProfile_eq_deriv hf hf_pos hu hδ hv]
  exact hM ζ hζ_ge

theorem tendsto_negPhaseSlope_uPlus {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_pos : ∀ u : ℝ, 0 < iteratedDeriv 2 f u) {uPlus uMinus α δ ε : ℝ} (hu : uPlus < uMinus)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hε : 0 ≤ ε) {v : ℝ → ℝ}
    (hv : IsMonotoneTravellingWaveSol f uPlus uMinus α δ ε v) :
    Tendsto (negPhaseSlope v) (𝓝[>] uPlus) (𝓝 0) := by
  simpa [negPhaseSlope_def] using
    (tendsto_wavePhaseProfile_uPlus hf hf_pos hu hα hδ hε hv).neg

end WaveProfile

end Papers.arxiv_2408_14631

end
