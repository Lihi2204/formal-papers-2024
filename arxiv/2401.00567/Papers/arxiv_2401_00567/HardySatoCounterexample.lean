module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00567.HardyCircleAux

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Refutation of `Theorem \ref{sato2}` Forward Direction (`arXiv:2401.00567`, §3)

Formalizes the refutation (`refute_hardy_sato2_forward`) of the forward implication in
`Theorem \ref{sato2}` (`main.tex` L818–825): for every
$0 < r < 1$ and irrational rotation $\alpha$, taking $s = \frac{1}{2}(1 + 1/r) > 1$, the boundary
function $g_s(t) = (1 - e^{it})^{-s}$ belongs to $H^r(\mathbb{T})$, so its coboundary
$f = (I - T_\alpha) g_s$ belongs to $(I - T_\alpha)H^r(\mathbb{T})$, yet the $L^r$-norms of the
double Birkhoff averages $\frac{1}{N} \sum_{n=1}^N \sum_{k=0}^{n-1} T_\alpha^k f$ are unbounded
along $N_m = \lfloor q_m / 2 \rfloor$ for the continued-fraction denominators $q_m$ of $\alpha$.

## Main declarations
- `refute_hardy_sato2_forward`: exhibits $f \in (I - T_\alpha)H^r(\mathbb{T})$ whose double
  Birkhoff averages are unbounded in $L^r(\mathbb{T})$ for both `range (N + 1)` (with `(N + 1)⁻¹`)
  and `Icc 1 N` (with `N⁻¹`).

## Source correspondence
- `Theorem \ref{sato2}` (`main.tex` L818–825): forward implication refuted under standard Lean
  axioms by `refute_hardy_sato2_forward` (documented in `README.md` under
  `## Formalization Notes` and `## Refuted Key Results`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology Papers.arxiv_2401_00567

namespace Papers.arxiv_2401_00567

section SatoCounterexample

private noncomputable def Gs (s : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(s : ℂ) * Complex.log (1 - z))

private noncomputable def gs (s : ℝ) (t : ℝ) : ℂ :=
  Gs s (Complex.exp ((t : ℂ) * Complex.I))

private noncomputable def gU (s : ℝ) (u : UnitAddCircle) : ℂ :=
  Gs s (AddCircle.toCircle u : ℂ)

private lemma uCoord_coe_eq_of_mem_Ico {y : ℝ}
    (hy : y ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2)) :
    uCoord (y : UnitAddCircle) = y := by
  have h0 : ((uCoord (y : UnitAddCircle) - y : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, coe_uCoord, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨m, hm⟩ := h0
  rw [zsmul_eq_mul, mul_one] at hm
  have h1 := uCoord_mem (y : UnitAddCircle)
  have hm0 : m = 0 := by
    by_contra hne
    rcases Int.lt_or_lt_of_ne hne with hm1 | hm1
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      linarith [h1.1, hy.2]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith [h1.2, hy.1]
  subst hm0
  simp only [Int.cast_zero] at hm
  linarith

private lemma four_mul_abs_uCoord_le_norm (s : UnitAddCircle) :
    4 * |uCoord s| ≤ ‖1 - (AddCircle.toCircle s : ℂ)‖ := by
  rw [norm_one_sub_toCircle_eq]
  have habs_pi : |Real.pi * uCoord s| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    have h1 := uCoord_mem s
    have h2 : |uCoord s| ≤ 1 / 2 := abs_le.mpr ⟨h1.1, h1.2.le⟩
    nlinarith [Real.pi_pos]
  have hsin := Real.mul_abs_le_abs_sin habs_pi
  rw [abs_mul, abs_of_pos Real.pi_pos,
    show 2 / Real.pi * (Real.pi * |uCoord s|) = 2 * |uCoord s| by
      field_simp [Real.pi_pos.ne']] at hsin
  linarith

private lemma norm_one_sub_toCircle_le_eight (s : UnitAddCircle) :
    ‖1 - (AddCircle.toCircle s : ℂ)‖ ≤ 8 * |uCoord s| := by
  rw [norm_one_sub_toCircle_eq]
  have hsin : |Real.sin (Real.pi * uCoord s)| ≤ Real.pi * |uCoord s| := by
    simpa [abs_mul, abs_of_pos Real.pi_pos] using Real.abs_sin_le_abs (x := Real.pi * uCoord s)
  nlinarith [Real.pi_lt_four, abs_nonneg (uCoord s)]

private lemma volume_uCoord_Ioo {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    volume {u : UnitAddCircle | uCoord u ∈ Set.Ioo 0 η} = ENNReal.ofReal η := by
  let B : Set UnitAddCircle := {u | uCoord u ∈ Set.Ioo 0 η}
  have hB_meas : MeasurableSet B := measurable_uCoord measurableSet_Ioo
  have hmp := UnitAddCircle.measurePreserving_mk (-(1 / 2) : ℝ)
  have hpre : (QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' B ∩
      Set.Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1) = Set.Ioo 0 η := by
    ext x
    simp only [mem_inter_iff, mem_preimage, B, Set.mem_ofPred_eq, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨hxB, hxlo, hxhi⟩
      have hx_lt : x < 1 / 2 := by
        by_contra hge
        have hxeq : x = 1 / 2 := by linarith
        subst hxeq
        have hcoe : ((1 / 2 : ℝ) : UnitAddCircle) = ((-(1 / 2) : ℝ) : UnitAddCircle) := by
          rw [← sub_eq_zero, ← AddCircle.coe_sub]
          norm_num
        have hval : uCoord ((1 / 2 : ℝ) : UnitAddCircle) = -(1 / 2) := by
          rw [hcoe]
          exact uCoord_coe_eq_of_mem_Ico ⟨le_rfl, by norm_num⟩
        change uCoord ((1 / 2 : ℝ) : UnitAddCircle) ∈ Set.Ioo 0 η at hxB
        rw [hval] at hxB
        linarith [hxB.1]
      have hx_ico : x ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2) := ⟨hxlo.le, hx_lt⟩
      change uCoord (x : UnitAddCircle) ∈ Set.Ioo 0 η at hxB
      rwa [uCoord_coe_eq_of_mem_Ico hx_ico] at hxB
    · intro hx
      have hx_ico : x ∈ Set.Ico (-(1 / 2) : ℝ) (1 / 2) :=
        ⟨by linarith [hx.1], by linarith [hx.2, hη1]⟩
      refine ⟨?_, by linarith [hx.1], by linarith [hx.2, hη1]⟩
      change uCoord (x : UnitAddCircle) ∈ Set.Ioo 0 η
      rwa [uCoord_coe_eq_of_mem_Ico hx_ico]
  have hpre_meas : MeasurableSet ((QuotientAddGroup.mk : ℝ → UnitAddCircle) ⁻¹' B) :=
    hB_meas.preimage (AddCircle.continuous_mk' 1).measurable
  rw [← hmp.measure_preimage hB_meas.nullMeasurableSet,
    Measure.restrict_apply hpre_meas, hpre, Real.volume_Ioo, sub_zero]

private lemma Gs_diff (s : ℝ) : DifferentiableOn ℂ (Gs s) (Metric.ball 0 1) := by
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ∈ Complex.slitPlane := by
    intro z hz
    rw [Complex.mem_slitPlane_iff]
    refine Or.inl ?_
    have hzre : z.re < 1 := (Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
    simpa [Complex.sub_re, Complex.one_re] using sub_pos.mpr hzre
  exact (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).clog hslit).const_mul
    (-(s : ℂ)) |>.cexp

private lemma norm_Gs_eq (s : ℝ) {w : ℂ} (hw : w ≠ 1) :
    ‖Gs s w‖ = ‖1 - w‖ ^ (-s) := by
  have h1w_pos : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
  dsimp only [Gs]
  rw [Complex.norm_exp, ← Complex.ofReal_neg, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re, mul_comm,
    ← Real.rpow_def_of_pos h1w_pos]

private lemma gs_inCircleHardy {r s : ℝ} (hr0 : 0 < r) (hs0 : 0 < s) (hrs : r * s < 1) :
    MemCircleHardy r (gs s) := by
  refine ⟨Gs s, Gs_diff s, ?_, ?_⟩
  · have hnorm : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Gs s z‖ = ‖(1 - z)⁻¹‖ ^ s := by
      intro z hz
      have hzne : z ≠ 1 := fun h1 ↦ by
        have hlt := mem_ball_zero_iff.mp hz
        rw [h1, norm_one] at hlt
        linarith
      rw [norm_Gs_eq s hzne, norm_inv, Real.inv_rpow (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
    exact (Complex.inHardySpace_iff_of_norm_eq_rpow hs0 hnorm).mpr
      (one_sub_inv_inHardySpace (mul_pos hr0 hs0) hrs)
  · filter_upwards [ae_exp_circle_ne_one] with t ht
    set w : ℂ := Complex.exp ((t : ℂ) * Complex.I)
    have hw_norm : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hslit : 1 - w ∈ Complex.slitPlane := by
      by_contra hnot
      rw [Complex.mem_slitPlane_iff] at hnot
      push Not at hnot
      have hre_le : 1 - w.re ≤ 0 := by simpa [Complex.sub_re, Complex.one_re] using hnot.1
      have him_eq : -w.im = 0 := by simpa [Complex.sub_im, Complex.one_im] using hnot.2
      have hwre : w.re = 1 := le_antisymm ((Complex.re_le_norm w).trans_eq hw_norm) (by linarith)
      have hwim : w.im = 0 := by linarith
      exact ht (Complex.ext hwre hwim)
    have hcont_at : ContinuousAt
        (fun R : ℝ ↦ Gs s ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) 1 := by
      have hinner : ContinuousAt
          (fun R : ℝ ↦ 1 - (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) 1 :=
        (by fun_prop : Continuous fun R : ℝ ↦
          1 - (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).continuousAt
      have hlog : ContinuousAt
          (fun R : ℝ ↦ Complex.log (1 - (R : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) 1 :=
        (Complex.differentiableAt_log (by simpa [w] using hslit)).continuousAt.comp hinner
      exact (continuousAt_const.mul hlog).cexp
    simpa [gs, Gs] using hcont_at.tendsto.mono_left nhdsWithin_le_nhds

private lemma gs_periodic (s : ℝ) : Function.Periodic (gs s) (2 * Real.pi) := fun t ↦ by
  dsimp [gs]; rw [exp_circle_periodic]

private lemma gU_eq_gs (s α : ℝ) (k : ℕ) (u : UnitAddCircle) :
    gU s ((rotU α)^[k] u) = gs s ((circleRot α)^[k] (fromU u)) := by
  change Gs s (AddCircle.toCircle ((rotU α)^[k] u) : ℂ) =
    Gs s (Complex.exp (((circleRot α)^[k] (fromU u) : ℝ) * Complex.I))
  rw [← toCircle_toU, toU_circleRot_iterate, toU_fromU]

private lemma double_sum_coboundary (α : ℝ) (g : ℝ → ℂ) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    let f : ℝ → ℂ := g - koopman (circleRot α) g
    ((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range n,
        (koopman (circleRot α))^[k] f t =
      g t - koopman (circleRot α) (cesaroAvg (circleRot α) N g) t := by
  intro f
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t =
      g t - (koopman (circleRot α))^[n] g t := fun n ↦ by
    have hstep : ∀ k : ℕ, (koopman (circleRot α))^[k] f t =
        (koopman (circleRot α))^[k] g t - (koopman (circleRot α))^[k + 1] g t := fun k ↦ by
      rw [koopman_iterate_apply, koopman_iterate_apply, koopman_iterate_apply,
        Function.iterate_succ_apply']
      rfl
    simp_rw [hstep]
    rw [Finset.sum_range_sub' (fun k ↦ (koopman (circleRot α))^[k] g t) n,
      Function.iterate_zero_apply]
  have hIcc_eq : Finset.Icc 1 N = (Finset.range N).image (· + 1) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨hm1, hmN⟩ ↦ ⟨m - 1, by omega, by omega⟩,
      fun ⟨k, hk, hkm⟩ ↦ ⟨by omega, by omega⟩⟩
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_inv : ((N : ℝ)⁻¹ : ℂ) * (N : ℂ) = 1 := by
    push_cast; exact inv_mul_cancel₀ hN_ne
  simp_rw [htel]
  rw [hIcc_eq, Finset.sum_image (fun a _ b _ hab ↦ by omega), Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
    show ((N : ℝ)⁻¹ : ℂ) * ((N : ℂ) * g t) = g t by rw [← mul_assoc, hN_inv, one_mul],
    koopman_cesaroAvg, cesaroAvg_apply, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast]
  congr 2

private lemma lrDist_cesaroAvg_gs_eq (α r s : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hgs_mem : MemCircleHardy r (gs s)) (hgs_per : Function.Periodic (gs s) (2 * Real.pi))
    (N : ℕ) :
    lrDist circleMeasure r (cesaroAvg (circleRot α) N (gs s)) 0 =
      ∫ u : UnitAddCircle, ‖cesaroAvg (rotU α) N (gU s) u‖ ^ r ∂volume := by
  have hmem := memLr_cesaroAvg_circleHardy hr0 hr1 α hgs_mem hgs_per N
  have hces_eq : ∀ u : UnitAddCircle,
      cesaroAvg (rotU α) N (gU s) u = cesaroAvg (circleRot α) N (gs s) (fromU u) := by
    intro u
    simp only [cesaroAvg_apply, koopman_iterate_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ gU_eq_gs s α k u
  have hm : AEStronglyMeasurable
      (fun t : ℝ ↦ ‖cesaroAvg (circleRot α) N (gs s) t‖ ^ r) circleMeasure :=
    (Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable hmem.1.norm
  rw [lrDist_apply]
  simp_rw [Pi.zero_apply, sub_zero]
  rw [← measurePreserving_fromU.map_eq,
    integral_map measurePreserving_fromU.aemeasurable (measurePreserving_fromU.map_eq.symm ▸ hm)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [hces_eq u]

private lemma cesaroAvg_gU_integrable (α r s : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hgs_mem : MemCircleHardy r (gs s)) (hgs_per : Function.Periodic (gs s) (2 * Real.pi))
    (N : ℕ) :
    Integrable (fun u : UnitAddCircle ↦ ‖cesaroAvg (rotU α) N (gU s) u‖ ^ r) volume := by
  have hmem := memLr_cesaroAvg_circleHardy hr0 hr1 α hgs_mem hgs_per N
  have hcomp := measurePreserving_fromU.integrable_comp_of_integrable hmem.2
  refine hcomp.congr (ae_of_all _ fun u ↦ ?_)
  dsimp only [Function.comp_def]
  congr 1
  simp only [cesaroAvg_apply, koopman_iterate_apply]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦ (gU_eq_gs s α k u).symm

private lemma uCoord_sub_uCoord_ge {α : ℝ} (m : ℕ) (hq2 : 2 ≤ (α.convergent m).den)
    {k₁ k₂ : ℕ} (hk_ne : k₁ ≠ k₂) (hk₁ : k₁ < (α.convergent m).den / 2)
    (hk₂ : k₂ < (α.convergent m).den / 2) (u : UnitAddCircle) :
    (3 * ((α.convergent m).den : ℝ))⁻¹ ≤
      |uCoord (u + ((k₁ : ℝ) * α : ℝ)) - uCoord (u + ((k₂ : ℝ) * α : ℝ))| := by
  let q : ℕ := (α.convergent m).den
  let v₁ : UnitAddCircle := u + ((k₁ : ℝ) * α : ℝ)
  let v₂ : UnitAddCircle := u + ((k₂ : ℝ) * α : ℝ)
  have h0 : ((uCoord v₁ - uCoord v₂ - ((k₁ : ℝ) - (k₂ : ℝ)) * α : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, coe_uCoord, coe_uCoord, sub_mul, AddCircle.coe_sub]
    dsimp only [v₁, v₂]; abel
  rw [AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨m_int, hm_eq⟩ := h0
  rw [zsmul_eq_mul, mul_one] at hm_eq
  rw [sub_mul] at hm_eq
  have hsep : (1 / (6 * ((q / 2 : ℕ) : ℝ))) ≤ |uCoord v₁ - uCoord v₂| := by
    rcases Nat.lt_or_gt_of_ne hk_ne with hlt | hgt
    · let d : ℕ := k₂ - k₁
      have hd_cast : (d : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := Nat.cast_sub hlt.le
      have hmul : (d : ℝ) * α = (k₂ : ℝ) * α - (k₁ : ℝ) * α := by rw [hd_cast, sub_mul]
      have hrew : uCoord v₁ - uCoord v₂ = -((d : ℝ) * α - (m_int : ℝ)) := by linarith
      rw [hrew, abs_neg]
      exact half_convergent_separation m hq2 (by omega) (by omega) m_int
    · let d : ℕ := k₁ - k₂
      have hd_cast : (d : ℝ) = (k₁ : ℝ) - (k₂ : ℝ) := Nat.cast_sub hgt.le
      have hmul : (d : ℝ) * α = (k₁ : ℝ) * α - (k₂ : ℝ) * α := by rw [hd_cast, sub_mul]
      have hrew : uCoord v₁ - uCoord v₂ = (d : ℝ) * α - ((-m_int : ℤ) : ℝ) := by
        push_cast; linarith
      rw [hrew]
      exact half_convergent_separation m hq2 (by omega) (by omega) (-m_int)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hR_pos : (0 : ℝ) < (q / 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hle3q : 6 * ((q / 2 : ℕ) : ℝ) ≤ 3 * (q : ℝ) := by
    have : 2 * (q / 2) ≤ q := by omega
    have : (2 : ℝ) * ((q / 2 : ℕ) : ℝ) ≤ q := by exact_mod_cast this
    linarith
  have hinv : (3 * (q : ℝ))⁻¹ ≤ 1 / (6 * ((q / 2 : ℕ) : ℝ)) := by
    rw [one_div]; exact inv_anti₀ (by positivity) hle3q
  exact hinv.trans hsep

private noncomputable def satoTailConst (s : ℝ) : ℝ :=
  2 * (3 / 2 : ℝ) ^ s * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)

private noncomputable def satoScaleConst (s : ℝ) : ℝ :=
  max 1 ((satoTailConst s + 1) ^ (1 / s))

private lemma satoTailConst_summable {s : ℝ} (hs1 : 1 < s) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-s) :=
  (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -s < -1))

private lemma satoTailConst_nonneg (s : ℝ) : 0 ≤ satoTailConst s := by
  dsimp [satoTailConst]
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)

private lemma one_le_satoScaleConst (s : ℝ) : 1 ≤ satoScaleConst s :=
  le_max_left _ _

private lemma cesaroAvg_gU_lower_on_Ik (s : ℝ) (hs1 : 1 < s) (α : ℝ) (m : ℕ)
    (hq4 : 4 ≤ (α.convergent m).den) :
    let q : ℕ := (α.convergent m).den
    let N : ℕ := q / 2
    let η : ℝ := (8 * satoScaleConst s * q)⁻¹
    ∀ k₀ ∈ Finset.range N, ∀ u : UnitAddCircle,
      uCoord (u + ((k₀ : ℝ) * α : ℝ)) ∈ Set.Ioo 0 η →
      (q : ℝ) ^ (s - 1) ≤ ‖cesaroAvg (rotU α) N (gU s) u‖ := by
  intro q N η k₀ hk₀ u hu
  let C_s : ℝ := satoTailConst s
  let K : ℝ := satoScaleConst s
  have hs0 : 0 < s := by linarith
  have hsumm := satoTailConst_summable hs1
  have hCs_nn : 0 ≤ C_s := satoTailConst_nonneg s
  have hK1 : 1 ≤ K := one_le_satoScaleConst s
  have hK_pos : 0 < K := by linarith
  have hKs : C_s + 1 ≤ K ^ s := by
    have h1 : C_s + 1 = ((C_s + 1) ^ (1 / s)) ^ s := by
      rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hs0.ne', Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_rpow (by positivity) (le_max_right (1 : ℝ) _) hs0.le
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ (6 * (q : ℝ))⁻¹ := by
    dsimp [η]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [hK1, hq_pos]
  let v : ℕ → UnitAddCircle := fun k ↦ u + ((k : ℝ) * α : ℝ)
  have hrot_v : ∀ k : ℕ, (rotU α)^[k] u = v k := fun k ↦ rotU_iterate_apply α k u
  have hk₀_norm : (C_s + 1) * (q : ℝ) ^ s ≤ ‖gU s (v k₀)‖ := by
    have hpos : 0 < |uCoord (v k₀)| := by
      change uCoord (v k₀) ∈ Set.Ioo 0 η at hu
      rw [abs_of_pos hu.1]; exact hu.1
    have hnorm_pos : 0 < ‖1 - (AddCircle.toCircle (v k₀) : ℂ)‖ :=
      lt_of_lt_of_le (by positivity) (four_mul_abs_uCoord_le_norm (v k₀))
    have hne1 : (AddCircle.toCircle (v k₀) : ℂ) ≠ 1 := fun h1 ↦ by
      rw [h1, sub_self, norm_zero] at hnorm_pos; exact lt_irrefl 0 hnorm_pos
    have hnorm_le : ‖1 - (AddCircle.toCircle (v k₀) : ℂ)‖ ≤ (K * (q : ℝ))⁻¹ := by
      change uCoord (v k₀) ∈ Set.Ioo 0 η at hu
      calc ‖1 - (AddCircle.toCircle (v k₀) : ℂ)‖
          ≤ 8 * |uCoord (v k₀)| := norm_one_sub_toCircle_le_eight (v k₀)
        _ = 8 * uCoord (v k₀) := by rw [abs_of_pos hu.1]
        _ ≤ 8 * η := by linarith [hu.2]
        _ = (K * (q : ℝ))⁻¹ := by
          have hη_eq : η = (8 * K * (q : ℝ))⁻¹ := rfl
          rw [hη_eq]; field_simp [hK_pos.ne', hq_pos.ne']
    have hge_pow : (K * (q : ℝ)) ^ s ≤ ‖1 - (AddCircle.toCircle (v k₀) : ℂ)‖ ^ (-s) := by
      calc (K * (q : ℝ)) ^ s
          = ((K * (q : ℝ))⁻¹) ^ (-s) := by
            rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
        _ ≤ ‖1 - (AddCircle.toCircle (v k₀) : ℂ)‖ ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos hnorm_pos hnorm_le (by linarith)
    calc (C_s + 1) * (q : ℝ) ^ s
        ≤ K ^ s * (q : ℝ) ^ s := mul_le_mul_of_nonneg_right hKs (by positivity)
      _ = (K * (q : ℝ)) ^ s := (Real.mul_rpow hK_pos.le hq_pos.le).symm
      _ ≤ ‖1 - (AddCircle.toCircle (v k₀) : ℂ)‖ ^ (-s) := hge_pow
      _ = ‖gU s (v k₀)‖ := (norm_Gs_eq s hne1).symm
  let S : Finset ℕ := (Finset.range N).erase k₀
  have hsep_S : ∀ k ∈ S, (6 * (q : ℝ))⁻¹ ≤ |uCoord (v k)| := fun k hk ↦ by
    have hk_ne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
    have hk_lt : k < N := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    have hdiff := uCoord_sub_uCoord_ge m (by omega) hk_ne hk_lt (Finset.mem_range.mp hk₀) u
    change uCoord (v k₀) ∈ Set.Ioo 0 η at hu
    have htri : |uCoord (v k) - uCoord (v k₀)| ≤ |uCoord (v k)| + |uCoord (v k₀)| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le (uCoord (v k)) (-uCoord (v k₀))
    have huk₀ : |uCoord (v k₀)| ≤ (6 * (q : ℝ))⁻¹ := by
      rw [abs_of_pos hu.1]; exact hu.2.le.trans hη_le
    have hhalf : (3 * (q : ℝ))⁻¹ = 2 * (6 * (q : ℝ))⁻¹ := by
      field_simp [hq_pos.ne']; norm_num
    change (3 * (q : ℝ))⁻¹ ≤ |uCoord (v k) - uCoord (v k₀)| at hdiff
    linarith [hdiff, htri, huk₀, hhalf]
  let z : ℕ → ℤ := fun k ↦
    if 0 ≤ uCoord (v k) then ⌊6 * (q : ℝ) * uCoord (v k)⌋ else -⌊6 * (q : ℝ) * (-uCoord (v k))⌋
  have hz_prop : ∀ k ∈ S,
      1 ≤ (z k).natAbs ∧ ((z k).natAbs : ℝ) / (6 * (q : ℝ)) ≤ |uCoord (v k)| ∧
        (0 ≤ uCoord (v k) → 1 ≤ z k ∧ ((z k).natAbs : ℤ) = z k) ∧
        (uCoord (v k) < 0 → z k ≤ -1 ∧ ((z k).natAbs : ℤ) = -z k) := by
    intro k hk
    have hk_ge := hsep_S k hk
    by_cases hnonneg : 0 ≤ uCoord (v k)
    · have hu_ge : (6 * (q : ℝ))⁻¹ ≤ uCoord (v k) := by rwa [abs_of_nonneg hnonneg] at hk_ge
      have h1_le : 1 ≤ 6 * (q : ℝ) * uCoord (v k) := by
        calc (1 : ℝ) = (6 * (q : ℝ)) * (6 * (q : ℝ))⁻¹ :=
              (mul_inv_cancel₀ (by positivity)).symm
          _ ≤ 6 * (q : ℝ) * uCoord (v k) := mul_le_mul_of_nonneg_left hu_ge (by positivity)
      have hz_eq : z k = ⌊6 * (q : ℝ) * uCoord (v k)⌋ := by simp [z, hnonneg]
      have hz1 : 1 ≤ z k := by rw [hz_eq]; exact Int.le_floor.mpr (by simpa using h1_le)
      have hz_nat : ((z k).natAbs : ℤ) = z k := Int.natAbs_of_nonneg (by omega)
      have hz_cast : ((z k).natAbs : ℝ) = (z k : ℝ) := by rw [← Int.cast_natCast, hz_nat]
      have hz_le : ((z k).natAbs : ℝ) ≤ 6 * (q : ℝ) * uCoord (v k) := by
        have : (z k : ℝ) ≤ 6 * (q : ℝ) * uCoord (v k) := by
          rw [hz_eq]; exact Int.floor_le _
        linarith
      refine ⟨by omega, ?_, fun _ ↦ ⟨hz1, hz_nat⟩,
        fun hlt ↦ absurd hnonneg (not_le_of_gt hlt)⟩
      rw [abs_of_nonneg hnonneg, div_le_iff₀ (by positivity)]
      linarith
    · have hneg : uCoord (v k) < 0 := lt_of_not_ge hnonneg
      have hu_ge : (6 * (q : ℝ))⁻¹ ≤ -uCoord (v k) := by rwa [abs_of_neg hneg] at hk_ge
      have h1_le : 1 ≤ 6 * (q : ℝ) * (-uCoord (v k)) := by
        calc (1 : ℝ) = (6 * (q : ℝ)) * (6 * (q : ℝ))⁻¹ :=
              (mul_inv_cancel₀ (by positivity)).symm
          _ ≤ 6 * (q : ℝ) * (-uCoord (v k)) := mul_le_mul_of_nonneg_left hu_ge (by positivity)
      have hz_eq : z k = -⌊6 * (q : ℝ) * (-uCoord (v k))⌋ := by simp [z, hnonneg]
      have hfl1 : 1 ≤ ⌊6 * (q : ℝ) * (-uCoord (v k))⌋ := Int.le_floor.mpr (by simpa using h1_le)
      have hz1 : z k ≤ -1 := by rw [hz_eq]; omega
      have hz_nat : ((z k).natAbs : ℤ) = -z k := Int.ofNat_natAbs_of_nonpos (by omega)
      have hz_cast : ((z k).natAbs : ℝ) = -(z k : ℝ) := by
        rw [← Int.cast_natCast, hz_nat, Int.cast_neg]
      have hz_le : ((z k).natAbs : ℝ) ≤ 6 * (q : ℝ) * (-uCoord (v k)) := by
        have : (⌊6 * (q : ℝ) * (-uCoord (v k))⌋ : ℝ) ≤ 6 * (q : ℝ) * (-uCoord (v k)) :=
          Int.floor_le _
        have hz_neg : -(z k : ℝ) = (⌊6 * (q : ℝ) * (-uCoord (v k))⌋ : ℝ) := by
          rw [hz_eq]; push_cast; ring
        linarith
      refine ⟨by omega, ?_, fun hnn ↦ absurd hneg (not_lt_of_ge hnn),
        fun _ ↦ ⟨hz1, hz_nat⟩⟩
      rw [abs_of_neg hneg, div_le_iff₀ (by positivity)]
      linarith
  have hz_inj : Set.InjOn z S := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra hk_ne
    have hdiff := uCoord_sub_uCoord_ge m (by omega) hk_ne
      (Finset.mem_range.mp (Finset.mem_erase.mp hk₁).2)
      (Finset.mem_range.mp (Finset.mem_erase.mp hk₂).2) u
    change (3 * (q : ℝ))⁻¹ ≤ |uCoord (v k₁) - uCoord (v k₂)| at hdiff
    rcases le_or_gt 0 (uCoord (v k₁)) with h₁ | h₁ <;>
        rcases le_or_gt 0 (uCoord (v k₂)) with h₂ | h₂
    · have hfl_eq : ⌊6 * (q : ℝ) * uCoord (v k₁)⌋ = ⌊6 * (q : ℝ) * uCoord (v k₂)⌋ := by
        simpa [z, h₁, h₂] using heq
      have hlo₁ := Int.floor_le (6 * (q : ℝ) * uCoord (v k₁))
      have hhi₁ := Int.lt_floor_add_one (6 * (q : ℝ) * uCoord (v k₁))
      have hlo₂ := Int.floor_le (6 * (q : ℝ) * uCoord (v k₂))
      have hhi₂ := Int.lt_floor_add_one (6 * (q : ℝ) * uCoord (v k₂))
      rw [← hfl_eq] at hlo₂ hhi₂
      have habs : |6 * (q : ℝ) * uCoord (v k₁) - 6 * (q : ℝ) * uCoord (v k₂)| < 1 :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6 * q)] at habs
      have hlt : |uCoord (v k₁) - uCoord (v k₂)| < (6 * (q : ℝ))⁻¹ := by
        calc |uCoord (v k₁) - uCoord (v k₂)|
            = (6 * (q : ℝ))⁻¹ * (6 * (q : ℝ) * |uCoord (v k₁) - uCoord (v k₂)|) := by
              field_simp [hq_pos.ne']
          _ < (6 * (q : ℝ))⁻¹ * 1 := mul_lt_mul_of_pos_left habs (by positivity)
          _ = (6 * (q : ℝ))⁻¹ := mul_one _
      have h36 : (6 * (q : ℝ))⁻¹ < (3 * (q : ℝ))⁻¹ :=
        inv_strictAnti₀ (by positivity) (by linarith)
      linarith
    · have hz1 := ((hz_prop k₁ hk₁).2.2.1 h₁).1
      have hz2 := ((hz_prop k₂ hk₂).2.2.2 h₂).1
      omega
    · have hz1 := ((hz_prop k₁ hk₁).2.2.2 h₁).1
      have hz2 := ((hz_prop k₂ hk₂).2.2.1 h₂).1
      omega
    · have hfl_eq : ⌊6 * (q : ℝ) * (-uCoord (v k₁))⌋ = ⌊6 * (q : ℝ) * (-uCoord (v k₂))⌋ := by
        have : -⌊6 * (q : ℝ) * (-uCoord (v k₁))⌋ = -⌊6 * (q : ℝ) * (-uCoord (v k₂))⌋ := by
          simpa [z, not_le_of_gt h₁, not_le_of_gt h₂] using heq
        omega
      have hlo₁ := Int.floor_le (6 * (q : ℝ) * (-uCoord (v k₁)))
      have hhi₁ := Int.lt_floor_add_one (6 * (q : ℝ) * (-uCoord (v k₁)))
      have hlo₂ := Int.floor_le (6 * (q : ℝ) * (-uCoord (v k₂)))
      have hhi₂ := Int.lt_floor_add_one (6 * (q : ℝ) * (-uCoord (v k₂)))
      rw [← hfl_eq] at hlo₂ hhi₂
      have habs : |6 * (q : ℝ) * (-uCoord (v k₁)) - 6 * (q : ℝ) * (-uCoord (v k₂))| < 1 :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      have heq_mul : 6 * (q : ℝ) * (-uCoord (v k₁)) - 6 * (q : ℝ) * (-uCoord (v k₂)) =
          -(6 * (q : ℝ) * (uCoord (v k₁) - uCoord (v k₂))) := by ring
      rw [heq_mul, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6 * q)] at habs
      have hlt : |uCoord (v k₁) - uCoord (v k₂)| < (6 * (q : ℝ))⁻¹ := by
        calc |uCoord (v k₁) - uCoord (v k₂)|
            = (6 * (q : ℝ))⁻¹ * (6 * (q : ℝ) * |uCoord (v k₁) - uCoord (v k₂)|) := by
              field_simp [hq_pos.ne']
          _ < (6 * (q : ℝ))⁻¹ * 1 := mul_lt_mul_of_pos_left habs (by positivity)
          _ = (6 * (q : ℝ))⁻¹ := mul_one _
      have h36 : (6 * (q : ℝ))⁻¹ < (3 * (q : ℝ))⁻¹ :=
        inv_strictAnti₀ (by positivity) (by linarith)
      linarith
  have hterm_le : ∀ k ∈ S,
      ‖gU s (v k)‖ ≤ (3 / 2 : ℝ) ^ s * (q : ℝ) ^ s * ((z k).natAbs : ℝ) ^ (-s) := by
    intro k hk
    have hsep_pos : 0 < 4 * |uCoord (v k)| :=
      mul_pos zero_lt_four (lt_of_lt_of_le (by positivity) (hsep_S k hk))
    have hnorm_pos : 0 < ‖1 - (AddCircle.toCircle (v k) : ℂ)‖ :=
      lt_of_lt_of_le hsep_pos (four_mul_abs_uCoord_le_norm (v k))
    have hne1 : (AddCircle.toCircle (v k) : ℂ) ≠ 1 := fun h1 ↦ by
      rw [h1, sub_self, norm_zero] at hnorm_pos; exact lt_irrefl 0 hnorm_pos
    have h1z_pos : (0 : ℝ) < (z k).natAbs := Nat.cast_pos.mpr (hz_prop k hk).1
    have hlow_norm : (4 * (((z k).natAbs : ℝ) / (6 * (q : ℝ)))) ≤
        ‖1 - (AddCircle.toCircle (v k) : ℂ)‖ :=
      (mul_le_mul_of_nonneg_left (hz_prop k hk).2.1 (by norm_num)).trans
        (four_mul_abs_uCoord_le_norm (v k))
    have hrpow_le : ‖1 - (AddCircle.toCircle (v k) : ℂ)‖ ^ (-s) ≤
        (4 * (((z k).natAbs : ℝ) / (6 * (q : ℝ)))) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlow_norm (by linarith)
    have hrew : (4 * (((z k).natAbs : ℝ) / (6 * (q : ℝ)))) ^ (-s) =
        (3 / 2 : ℝ) ^ s * (q : ℝ) ^ s * ((z k).natAbs : ℝ) ^ (-s) := by
      have hid : 4 * (((z k).natAbs : ℝ) / (6 * (q : ℝ))) =
          ((3 / 2 : ℝ) * (q : ℝ))⁻¹ * ((z k).natAbs : ℝ) := by
        field_simp [hq_pos.ne']
        norm_num
      rw [hid, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
        Real.mul_rpow (by positivity) hq_pos.le]
    have hgU_norm : ‖gU s (v k)‖ = ‖1 - (AddCircle.toCircle (v k) : ℂ)‖ ^ (-s) :=
      norm_Gs_eq s hne1
    exact hgU_norm.trans_le (hrpow_le.trans_eq hrew)
  let S_pos := S.filter fun k ↦ 0 ≤ uCoord (v k)
  let S_neg := S.filter fun k ↦ ¬ 0 ≤ uCoord (v k)
  have hsum_pos : ∑ k ∈ S_pos, ((z k).natAbs : ℝ) ^ (-s) ≤
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s) := by
    have hinj : Set.InjOn (fun k ↦ (z k).natAbs - 1) S_pos := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have hf₁ := Finset.mem_filter.mp hk₁
      have hf₂ := Finset.mem_filter.mp hk₂
      have h1₁ := (hz_prop k₁ hf₁.1).1
      have h1₂ := (hz_prop k₂ hf₂.1).1
      have hnat : (z k₁).natAbs = (z k₂).natAbs := by omega
      have hz1 := ((hz_prop k₁ hf₁.1).2.2.1 hf₁.2).2
      have hz2 := ((hz_prop k₂ hf₂.1).2.2.1 hf₂.2).2
      have hnat_z : ((z k₁).natAbs : ℤ) = ((z k₂).natAbs : ℤ) := congrArg Int.ofNat hnat
      exact hz_inj hf₁.1 hf₂.1 (by omega)
    have hrew : ∑ k ∈ S_pos, ((z k).natAbs : ℝ) ^ (-s) =
        ∑ m ∈ S_pos.image (fun k ↦ (z k).natAbs - 1), ((m + 1 : ℕ) : ℝ) ^ (-s) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have h1 := (hz_prop k (Finset.mem_filter.mp hk).1).1
      rw [Nat.sub_add_cancel h1]
    rw [hrew]
    exact hsumm.sum_le_tsum _ fun _ _ ↦ by positivity
  have hsum_neg : ∑ k ∈ S_neg, ((z k).natAbs : ℝ) ^ (-s) ≤
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s) := by
    have hinj : Set.InjOn (fun k ↦ (z k).natAbs - 1) S_neg := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      have hf₁ := Finset.mem_filter.mp hk₁
      have hf₂ := Finset.mem_filter.mp hk₂
      have h1₁ := (hz_prop k₁ hf₁.1).1
      have h1₂ := (hz_prop k₂ hf₂.1).1
      have hnat : (z k₁).natAbs = (z k₂).natAbs := by omega
      have hz1 := ((hz_prop k₁ hf₁.1).2.2.2 (lt_of_not_ge hf₁.2)).2
      have hz2 := ((hz_prop k₂ hf₂.1).2.2.2 (lt_of_not_ge hf₂.2)).2
      have hnat_z : ((z k₁).natAbs : ℤ) = ((z k₂).natAbs : ℤ) := congrArg Int.ofNat hnat
      exact hz_inj hf₁.1 hf₂.1 (by omega)
    have hrew : ∑ k ∈ S_neg, ((z k).natAbs : ℝ) ^ (-s) =
        ∑ m ∈ S_neg.image (fun k ↦ (z k).natAbs - 1), ((m + 1 : ℕ) : ℝ) ^ (-s) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have h1 := (hz_prop k (Finset.mem_filter.mp hk).1).1
      rw [Nat.sub_add_cancel h1]
    rw [hrew]
    exact hsumm.sum_le_tsum _ fun _ _ ↦ by positivity
  have hsum_S : ∑ k ∈ S, ‖gU s (v k)‖ ≤ C_s * (q : ℝ) ^ s := by
    calc ∑ k ∈ S, ‖gU s (v k)‖
        ≤ ∑ k ∈ S, (3 / 2 : ℝ) ^ s * (q : ℝ) ^ s * ((z k).natAbs : ℝ) ^ (-s) :=
          Finset.sum_le_sum hterm_le
      _ = (3 / 2 : ℝ) ^ s * (q : ℝ) ^ s * ∑ k ∈ S, ((z k).natAbs : ℝ) ^ (-s) := by
          rw [← Finset.mul_sum]
      _ = (3 / 2 : ℝ) ^ s * (q : ℝ) ^ s *
          (∑ k ∈ S_pos, ((z k).natAbs : ℝ) ^ (-s) +
            ∑ k ∈ S_neg, ((z k).natAbs : ℝ) ^ (-s)) := by
          rw [Finset.sum_filter_add_sum_filter_not]
      _ ≤ (3 / 2 : ℝ) ^ s * (q : ℝ) ^ s *
          ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)) +
            ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)) := by
          gcongr
      _ = C_s * (q : ℝ) ^ s := by dsimp [C_s, satoTailConst]; ring
  have hsum_norm : (q : ℝ) ^ s ≤ ‖∑ k ∈ Finset.range N, gU s (v k)‖ := by
    have hsplit : ∑ k ∈ Finset.range N, gU s (v k) = gU s (v k₀) + ∑ k ∈ S, gU s (v k) :=
      (Finset.add_sum_erase (Finset.range N) (fun k ↦ gU s (v k)) hk₀).symm
    have htri : ‖gU s (v k₀)‖ ≤ ‖∑ k ∈ Finset.range N, gU s (v k)‖ + ∑ k ∈ S, ‖gU s (v k)‖ := by
      have h1 : gU s (v k₀) = (∑ k ∈ Finset.range N, gU s (v k)) - ∑ k ∈ S, gU s (v k) :=
        eq_sub_of_add_eq hsplit.symm
      rw [h1]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    linarith [hk₀_norm, hsum_S]
  have hNq : (q : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ := by
    have hNq_le : (N : ℝ) ≤ q := by
      have : N ≤ q := by dsimp [N]; omega
      exact_mod_cast this
    exact inv_anti₀ hN_pos hNq_le
  have havg_eq : ‖cesaroAvg (rotU α) N (gU s) u‖ =
      (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, gU s (v k)‖ := by
    rw [cesaroAvg_apply, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [koopman_iterate_apply, hrot_v k]
  rw [havg_eq]
  calc (q : ℝ) ^ (s - 1)
      = (q : ℝ)⁻¹ * (q : ℝ) ^ s := by
        rw [Real.rpow_sub hq_pos, Real.rpow_one, div_eq_inv_mul]
    _ ≤ (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, gU s (v k)‖ :=
        mul_le_mul hNq hsum_norm (by positivity) (by positivity)

private lemma integral_cesaroAvg_gU_ge (r s : ℝ) (hr0 : 0 < r) (hs1 : 1 < s) (α : ℝ) (m : ℕ)
    (hq4 : 4 ≤ (α.convergent m).den)
    (hint : Integrable
      (fun u : UnitAddCircle ↦ ‖cesaroAvg (rotU α) ((α.convergent m).den / 2) (gU s) u‖ ^ r)
      volume) :
    (24 * satoScaleConst s)⁻¹ * ((α.convergent m).den : ℝ) ^ (r * (s - 1)) ≤
      ∫ u : UnitAddCircle,
        ‖cesaroAvg (rotU α) ((α.convergent m).den / 2) (gU s) u‖ ^ r ∂volume := by
  let K : ℝ := satoScaleConst s
  let q : ℕ := (α.convergent m).den
  let N : ℕ := q / 2
  let η : ℝ := (8 * K * q)⁻¹
  have hs0 : 0 < s := by linarith
  have hK1 : 1 ≤ K := one_le_satoScaleConst s
  have hK_pos : 0 < K := by linarith
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le_3q : η ≤ (3 * (q : ℝ))⁻¹ := by
    dsimp [η]; exact inv_anti₀ (by positivity) (by nlinarith [hK1, hq_pos])
  have hη_lt_half : η < 1 / 2 := by
    have : (3 * (q : ℝ))⁻¹ < 1 / 2 := by
      have hq_r : (4 : ℝ) ≤ q := by exact_mod_cast hq4
      calc (3 * (q : ℝ))⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
        _ = 1 / 2 := (one_div 2).symm
    exact hη_le_3q.trans_lt this
  let I : ℕ → Set UnitAddCircle := fun k ↦
    {u : UnitAddCircle | uCoord (u + ((k : ℝ) * α : ℝ)) ∈ Set.Ioo 0 η}
  have hI_meas : ∀ k : ℕ, MeasurableSet (I k) := fun k ↦
    measurableSet_Ioo.preimage (measurable_uCoord.comp (measurable_id.add measurable_const))
  have hI_disj : Set.PairwiseDisjoint ↑(Finset.range N) I := by
    intro k₁ hk₁ k₂ hk₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu₁ hu₂
    have hk₁_lt : k₁ < N := Finset.mem_range.mp (Finset.mem_coe.mp hk₁)
    have hk₂_lt : k₂ < N := Finset.mem_range.mp (Finset.mem_coe.mp hk₂)
    have hsep := uCoord_sub_uCoord_ge m (by omega) hne hk₁_lt hk₂_lt u
    change (3 * (q : ℝ))⁻¹ ≤
      |uCoord (u + ((k₁ : ℝ) * α : ℝ)) - uCoord (u + ((k₂ : ℝ) * α : ℝ))| at hsep
    change uCoord (u + ((k₁ : ℝ) * α : ℝ)) ∈ Set.Ioo 0 η at hu₁
    change uCoord (u + ((k₂ : ℝ) * α : ℝ)) ∈ Set.Ioo 0 η at hu₂
    have habs_lt : |uCoord (u + ((k₁ : ℝ) * α : ℝ)) - uCoord (u + ((k₂ : ℝ) * α : ℝ))| < η :=
      abs_lt.mpr ⟨by linarith [hu₁.1, hu₂.2], by linarith [hu₁.2, hu₂.1]⟩
    linarith
  have hI_vol : ∀ k : ℕ, volume (I k) = ENNReal.ofReal η := fun k ↦ by
    have hmp := measurePreserving_add_right (volume : Measure UnitAddCircle)
      (((k : ℝ) * α : ℝ) : UnitAddCircle)
    have hB_meas : MeasurableSet {u : UnitAddCircle | uCoord u ∈ Set.Ioo 0 η} :=
      measurable_uCoord measurableSet_Ioo
    have hpre : I k = (· + (((k : ℝ) * α : ℝ) : UnitAddCircle)) ⁻¹'
        {u : UnitAddCircle | uCoord u ∈ Set.Ioo 0 η} := rfl
    rw [hpre, hmp.measure_preimage hB_meas.nullMeasurableSet]
    exact volume_uCoord_Ioo hη_pos hη_lt_half
  let S_set : Set UnitAddCircle := ⋃ k ∈ Finset.range N, I k
  have hS_meas : MeasurableSet S_set :=
    Finset.measurableSet_biUnion _ fun k _ ↦ hI_meas k
  have hS_vol : volume S_set = ENNReal.ofReal ((N : ℝ) * η) := by
    rw [measure_biUnion_finset hI_disj fun k _ ↦ hI_meas k]
    simp_rw [hI_vol]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  have hS_ne_top : volume S_set ≠ ⊤ := by
    have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
    exact measure_ne_top volume S_set
  have hS_real_ge : (24 * K)⁻¹ ≤ volume.real S_set := by
    rw [Measure.real, hS_vol, ENNReal.toReal_ofReal (by positivity)]
    have hq_le_3N : q ≤ 3 * N := by dsimp [N]; omega
    have hq_le_3N_r : (q : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hq_le_3N
    calc (24 * K)⁻¹ = (q : ℝ) / (24 * K * (q : ℝ)) := by
          field_simp [hq_pos.ne', hK_pos.ne']
      _ ≤ (3 * (N : ℝ)) / (24 * K * (q : ℝ)) :=
          div_le_div_of_nonneg_right hq_le_3N_r (by positivity)
      _ = (N : ℝ) * η := by
          dsimp [η]; field_simp [hK_pos.ne', hq_pos.ne']; ring
  have hlow_S : ∀ u ∈ S_set,
      (q : ℝ) ^ (r * (s - 1)) ≤ ‖cesaroAvg (rotU α) N (gU s) u‖ ^ r := by
    intro u hu
    obtain ⟨k₀, hk₀, huk₀⟩ := Set.mem_iUnion₂.mp hu
    have h1 := cesaroAvg_gU_lower_on_Ik s hs1 α m hq4 k₀ hk₀ u huk₀
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hq_pos.le _) h1 hr0.le
    rwa [← Real.rpow_mul hq_pos.le, mul_comm (s - 1) r] at hpow
  have hint_const : IntegrableOn (fun _ : UnitAddCircle ↦ (q : ℝ) ^ (r * (s - 1))) S_set volume :=
    integrableOn_const hS_ne_top
  calc (24 * K)⁻¹ * (q : ℝ) ^ (r * (s - 1))
      ≤ volume.real S_set * (q : ℝ) ^ (r * (s - 1)) :=
        mul_le_mul_of_nonneg_right hS_real_ge (by positivity)
    _ = ∫ _ in S_set, (q : ℝ) ^ (r * (s - 1)) ∂volume := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ u in S_set, ‖cesaroAvg (rotU α) N (gU s) u‖ ^ r ∂volume :=
        setIntegral_mono_on hint_const hint.integrableOn hS_meas hlow_S
    _ ≤ ∫ u : UnitAddCircle, ‖cesaroAvg (rotU α) N (gU s) u‖ ^ r ∂volume :=
        setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ by positivity)

/-- Formal refutation of the forward direction of `Theorem \ref{sato2}`
(`main.tex` L818–825): for every $0 < r < 1$ and irrational $\alpha$,
there exists $f \in (I - T_\alpha)H^r(\mathbb{T})$ (hence $2\pi$-periodic and in $H^r(\mathbb{T})$)
whose double Birkhoff averages $\frac{1}{N} \sum_{n=1}^N \sum_{k=0}^{n-1} T_\alpha^k f$ have
unbounded $L^r(\mathbb{T})$ integral along both `Finset.range (N + 1)` (with `(N + 1)⁻¹`) and
`Finset.Icc 1 N` (with `N⁻¹`). -/
theorem refute_hardy_sato2_forward {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {α : ℝ}
    (hα : Irrational α) :
    ∃ f : ℝ → ℂ, MemCircleHardy r f ∧ Function.Periodic f (2 * Real.pi) ∧
      f ∈ hardyCoboundarySet (circleRot α) r ∧
      (¬ BddAbove (Set.range fun N : ℕ ↦
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖((N + 1 : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.range (N + 1),
            ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r)) ∧
      (¬ BddAbove {x : ℝ | ∃ N : ℕ, 1 ≤ N ∧
        x = ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N,
            ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r}) := by
  let s : ℝ := (1 + 1 / r) / 2
  have hs1 : 1 < s := by
    have h1r : 1 < 1 / r := one_lt_one_div hr0 hr1
    dsimp [s]; linarith
  have hs0 : 0 < s := by linarith
  have hrs_lt : r * s < 1 := by
    have hprod : r * s = (r + 1) / 2 := by dsimp [s]; field_simp [hr0.ne']
    linarith
  have hrs1_pos : 0 < r * (s - 1) := mul_pos hr0 (sub_pos.mpr hs1)
  have hgs_mem : MemCircleHardy r (gs s) := gs_inCircleHardy hr0 hs0 hrs_lt
  have hgs_per : Function.Periodic (gs s) (2 * Real.pi) := gs_periodic s
  have hgs_memLr : MemLr circleMeasure r (gs s) :=
    hardy_radial_memLr hr0 hgs_mem.choose_spec.1 hgs_mem.choose_spec.2.1 hgs_mem.choose_spec.2.2
  let f : ℝ → ℂ := gs s - koopman (circleRot α) (gs s)
  have hf_mem : MemCircleHardy r f :=
    memCircleHardy_sub hr1.le hgs_mem (memCircleHardy_koopman hgs_mem hgs_per α)
  have hf_per : Function.Periodic f (2 * Real.pi) :=
    hgs_per.sub (periodic_koopman_circleRot hgs_per α)
  have hf_cob : f ∈ hardyCoboundarySet (circleRot α) r :=
    ⟨gs s, hgs_mem, hgs_per, ae_of_all _ fun _ ↦ rfl⟩
  let K : ℝ := satoScaleConst s
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (one_le_satoScaleConst s)
  have hlow_seq : ∀ m : ℕ, 4 ≤ (α.convergent m).den →
      let N : ℕ := (α.convergent m).den / 2
      (2 * Real.pi) * ((24 * K)⁻¹ * ((α.convergent m).den : ℝ) ^ (r * (s - 1)) -
          lrDist circleMeasure r (gs s) 0) ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N,
            ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r := by
    intro m hq4 N
    have hN1 : 1 ≤ N := by dsimp [N]; omega
    let D_N : ℝ → ℂ := fun t ↦
      ((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t
    have hD_eq : ∀ t : ℝ,
        D_N t = gs s t - koopman (circleRot α) (cesaroAvg (circleRot α) N (gs s)) t :=
      fun t ↦ double_sum_coboundary α (gs s) hN1 t
    have hces_mem : MemLr circleMeasure r (cesaroAvg (circleRot α) N (gs s)) :=
      memLr_cesaroAvg_circleHardy hr0 hr1.le α hgs_mem hgs_per N
    have hTM_mem : MemLr circleMeasure r
        (koopman (circleRot α) (cesaroAvg (circleRot α) N (gs s))) := by
      rw [koopman_cesaroAvg]
      exact memLr_cesaroAvg_circleHardy hr0 hr1.le α
        (memCircleHardy_koopman hgs_mem hgs_per α) (periodic_koopman_circleRot hgs_per α) N
    have hces_per : Function.Periodic (cesaroAvg (circleRot α) N (gs s)) (2 * Real.pi) := by
      intro t
      simp only [cesaroAvg_apply]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ periodic_koopman_circleRot_iterate hgs_per α k t
    have htri := lrDist_triangle
      (f := koopman (circleRot α) (cesaroAvg (circleRot α) N (gs s)))
      (g := gs s) (h := 0) hr0 hr1.le (hTM_mem.sub hr0 hr1.le hgs_memLr).2
      (hgs_memLr.sub hr0 hr1.le (memLr_const circleMeasure r 0)).2
    have hkoop_dist : lrDist circleMeasure r
        (koopman (circleRot α) (cesaroAvg (circleRot α) N (gs s))) 0 =
        lrDist circleMeasure r (cesaroAvg (circleRot α) N (gs s)) 0 := by
      have h0 : koopman (circleRot α) (0 : ℝ → ℂ) = 0 := rfl
      conv_lhs => rw [← h0]
      exact lrDist_koopman_circleRot α r hces_per fun _ ↦ rfl
    have hswap : lrDist circleMeasure r
        (koopman (circleRot α) (cesaroAvg (circleRot α) N (gs s))) (gs s) =
        lrDist circleMeasure r D_N 0 := by
      rw [lrDist_comm, ← lrDist_sub_zero]
      congr 1
      ext t
      exact (hD_eq t).symm
    have hdist_diff : lrDist circleMeasure r (cesaroAvg (circleRot α) N (gs s)) 0 -
        lrDist circleMeasure r (gs s) 0 ≤ lrDist circleMeasure r D_N 0 := by
      linarith
    have hint_U := cesaroAvg_gU_integrable α r s hr0 hr1.le hgs_mem hgs_per N
    have hge_U := integral_cesaroAvg_gU_ge r s hr0 hs1 α m hq4 hint_U
    have hdist_eq_U : lrDist circleMeasure r (cesaroAvg (circleRot α) N (gs s)) 0 =
        ∫ u : UnitAddCircle, ‖cesaroAvg (rotU α) N (gU s) u‖ ^ r ∂volume :=
      lrDist_cesaroAvg_gs_eq α r s hr0 hr1.le hgs_mem hgs_per N
    have hD_int_eq : (2 * Real.pi) * lrDist circleMeasure r D_N 0 =
        ∫ t in (0 : ℝ)..(2 * Real.pi), ‖D_N t‖ ^ r := by
      rw [lrDist_apply]
      simp_rw [Pi.zero_apply, sub_zero]
      rw [integral_circleMeasure_real_eq, ← mul_assoc,
        mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
    rw [← hD_int_eq]
    exact mul_le_mul_of_nonneg_left (by linarith [hge_U, hdist_eq_U, hdist_diff])
      Real.two_pi_pos.le
  have hwitness : ∀ B : ℝ, ∃ m : ℕ, 4 ≤ (α.convergent m).den ∧
      let N : ℕ := (α.convergent m).den / 2
      B < ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖((N + 1 : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.range (N + 1),
            ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r ∧
      B < ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N,
            ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r := by
    intro B
    let T : ℝ := lrDist circleMeasure r (gs s) 0 +
      (2 * Real.pi)⁻¹ * (2 ^ r * (max B 0 + 1))
    have hlim : Tendsto (fun m : ℕ ↦ (24 * K)⁻¹ * ((α.convergent m).den : ℝ) ^ (r * (s - 1)))
        atTop atTop := by
      have hden_r : Tendsto (fun m : ℕ ↦ ((α.convergent m).den : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (Real.tendsto_den_convergent hα)
      have hrpow : Tendsto (fun m : ℕ ↦ ((α.convergent m).den : ℝ) ^ (r * (s - 1)))
          atTop atTop := (tendsto_rpow_atTop hrs1_pos).comp hden_r
      exact Tendsto.const_mul_atTop (by positivity) hrpow
    obtain ⟨m, hq4, hm_gt⟩ :=
      (((Real.tendsto_den_convergent hα).eventually_ge_atTop 4).and
        (hlim.eventually_gt_atTop T)).exists
    let N : ℕ := (α.convergent m).den / 2
    have hN1 : 1 ≤ N := by dsimp [N]; omega
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hlow_m : (2 * Real.pi) * (T - lrDist circleMeasure r (gs s) 0) <
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ‖((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N,
            ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left (sub_lt_sub_right hm_gt _) Real.two_pi_pos)
        (hlow_seq m hq4)
    have hT_simp : (2 * Real.pi) * (T - lrDist circleMeasure r (gs s) 0) =
        2 ^ r * (max B 0 + 1) := by
      dsimp [T]; field_simp [Real.two_pi_pos.ne']; ring
    rw [hT_simp] at hlow_m
    have h2r_ge1 : (1 : ℝ) ≤ 2 ^ r := Real.one_le_rpow one_le_two hr0.le
    have hIcc_gt : B < ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N,
          ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r := by
      have hmax_nonneg : 0 ≤ max B 0 + 1 := by linarith [le_max_right B 0]
      have : max B 0 + 1 ≤ 2 ^ r * (max B 0 + 1) :=
        le_mul_of_one_le_left hmax_nonneg h2r_ge1
      linarith [le_max_left B 0]
    have hsum_eq : ∀ t : ℝ,
        ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t =
          ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t := by
      intro t
      have h0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp), Finset.range_zero, Finset.sum_empty, zero_add]
    have hrat_eq : ∀ t : ℝ,
        ‖((N + 1 : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.range (N + 1),
            ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r =
          ((N : ℝ) / ((N : ℝ) + 1)) ^ r *
            ‖((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N,
              ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r := by
      intro t
      rw [hsum_eq t]
      have hid_r : ((N : ℝ) + 1)⁻¹ = ((N : ℝ) / ((N : ℝ) + 1)) * (N : ℝ)⁻¹ := by
        field_simp [hN_pos.ne', hN1_pos.ne']
      have hid_c : ((N + 1 : ℝ)⁻¹ : ℂ) =
          (((N : ℝ) / ((N : ℝ) + 1) : ℝ) : ℂ) * ((N : ℝ)⁻¹ : ℂ) := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hid_r]
      rw [hid_c, mul_assoc, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hN_pos.le hN1_pos.le),
        Real.mul_rpow (div_nonneg hN_pos.le hN1_pos.le) (norm_nonneg _)]
    have hscale_pt : ∀ t : ℝ,
        ((1 / 2 : ℝ) ^ r) * ‖((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N,
            ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r ≤
          ‖((N + 1 : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.range (N + 1),
            ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r := by
      intro t
      have hratio : (1 / 2 : ℝ) ≤ (N : ℝ) / ((N : ℝ) + 1) := by
        rw [div_le_div_iff₀ zero_lt_two hN1_pos]
        have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
        linarith
      have hratio_r : (1 / 2 : ℝ) ^ r ≤ ((N : ℝ) / ((N : ℝ) + 1)) ^ r :=
        Real.rpow_le_rpow (by norm_num) hratio hr0.le
      rw [hrat_eq t]
      exact mul_le_mul_of_nonneg_right hratio_r (by positivity)
    have hD_ivl : IntervalIntegrable (fun t : ℝ ↦
        ‖((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N,
          ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r)
        volume 0 (2 * Real.pi) := by
      have hD_int : Integrable (fun t : ℝ ↦ ‖((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N,
          ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r) circleMeasure := by
        have hTM_mem : MemLr circleMeasure r
            (koopman (circleRot α) (cesaroAvg (circleRot α) N (gs s))) := by
          rw [koopman_cesaroAvg]
          exact memLr_cesaroAvg_circleHardy hr0 hr1.le α
            (memCircleHardy_koopman hgs_mem hgs_per α) (periodic_koopman_circleRot hgs_per α) N
        have hsub := (hgs_memLr.sub hr0 hr1.le hTM_mem).2
        refine hsub.congr (ae_of_all _ fun t ↦ ?_)
        dsimp only [Pi.sub_apply]
        rw [← double_sum_coboundary α (gs s) hN1 t]
      rw [circleMeasure_def] at hD_int
      have hc0 : ENNReal.ofReal (2 * Real.pi)⁻¹ ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.two_pi_pos)).ne'
      have hD_ioc := (integrable_smul_measure hc0 ENNReal.ofReal_ne_top).mp hD_int
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr hD_ioc
    have hcont_left : IntervalIntegrable (fun t : ℝ ↦
        ((1 / 2 : ℝ) ^ r) * ‖((N : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.Icc 1 N,
          ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r)
        volume 0 (2 * Real.pi) :=
      hD_ivl.const_mul ((1 / 2 : ℝ) ^ r)
    have hcont_right : IntervalIntegrable (fun t : ℝ ↦
        ‖((N + 1 : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r)
        volume 0 (2 * Real.pi) :=
      (hD_ivl.const_mul (((N : ℝ) / ((N : ℝ) + 1)) ^ r)).congr_ae
        (ae_of_all _ fun t ↦ (hrat_eq t).symm)
    have hint_mono := intervalIntegral.integral_mono_on Real.two_pi_pos.le hcont_left hcont_right
      fun t _ ↦ hscale_pt t
    rw [intervalIntegral.integral_const_mul] at hint_mono
    have hrange_gt : B < ∫ t in (0 : ℝ)..(2 * Real.pi),
        ‖((N + 1 : ℝ)⁻¹ : ℂ) * ∑ n ∈ Finset.range (N + 1),
          ∑ k ∈ Finset.range n, (koopman (circleRot α))^[k] f t‖ ^ r := by
      have h12_pos : 0 < (1 / 2 : ℝ) ^ r := by positivity
      have h12_2r : (1 / 2 : ℝ) ^ r * (2 ^ r * (max B 0 + 1)) = max B 0 + 1 := by
        rw [← mul_assoc, ← Real.mul_rpow (by norm_num) zero_le_two,
          one_div_mul_cancel two_ne_zero, Real.one_rpow, one_mul]
      have hlt1 := mul_lt_mul_of_pos_left hlow_m h12_pos
      rw [h12_2r] at hlt1
      have : B < max B 0 + 1 := by linarith [le_max_left B 0]
      linarith
    exact ⟨m, hq4, hrange_gt, hIcc_gt⟩
  refine ⟨f, hf_mem, hf_per, hf_cob, ?_, ?_⟩
  · rintro ⟨B, hB⟩
    obtain ⟨m, _, hrange_gt, _⟩ := hwitness B
    exact absurd (hB ⟨(α.convergent m).den / 2, rfl⟩) (not_le_of_gt hrange_gt)
  · rintro ⟨B, hB⟩
    obtain ⟨m, hq4, _, hIcc_gt⟩ := hwitness B
    exact absurd (hB ⟨(α.convergent m).den / 2, by omega, rfl⟩) (not_le_of_gt hIcc_gt)

end SatoCounterexample

end Papers.arxiv_2401_00567
