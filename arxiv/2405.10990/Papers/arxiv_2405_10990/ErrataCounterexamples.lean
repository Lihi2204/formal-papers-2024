module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Qiao Xu, Bing-Zhao Li, "Linear canonical
   space-time transform and convolution theorems", arXiv:2405.10990 (v1),
   https://arxiv.org/abs/2405.10990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2405_10990.TwoSidedGaussBridge
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_10990.LCSTDerivatives
import Papers.arxiv_2405_10990.LCSTPlancherel
import Papers.arxiv_2405_10990.LCSTProperties
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Explicit Counterexamples for Source Discrepancies 1–3 and 8–9 in `arXiv:2405.10990v1`

This module constructs compiling counterexamples on genuine non-degenerate $C\ell_{3,1}$ signals
and $SL(2, \mathbb{R})$ transform parameters refuting five statement discrepancies in
`20240509.tex` (`arXiv:2405.10990v1`):

1. `counterexample_thm4_translation_phase`: Theorem 4(3) (`\label{thm4}`, line 347) writes
   $(1 - a)/b$ instead of $(1 - ad)/b$ in the translation chirp phase.
2. `counterexample_thm8_freq_deriv_coeff`: Theorem 8(4) (`\label{thm8}`, line 421) writes
   coefficient $a$ instead of $d$ in the spatial frequency derivative (refuted on a smooth
   $C^\infty$ Gaussian satisfying all differentiability and $L^1$ hypotheses).
3. `counterexample_lem4_1_norm_scaling`: Lemma 4.1(2) (`\label{lem4.1}`, eq. `\ref{eq4.6}`,
   line 492) places $B = (2\pi |b|)^{-3/2}$ on the wrong side of the norm identity.
8. `counterexample_eq25_frsft_inversion`: eq. (`\ref{eq25}`) (line 276) includes a redundant outer
   $(\csc\alpha)^{3/2}$ factor in addition to the $|\csc\alpha|^{3/2}$ inside
   $\mathcal{K}_{-i_3}^{\alpha}$.
9. `counterexample_eq27_b_eq_zero_plancherel`: Definition `\ref{df3}` (`\label{eq27}`, line 294)
   writes $\sqrt{d}$ instead of $|d|^{3/2}$ for $b = 0$, breaking Plancherel/Parseval scaling
   (Theorems `\ref{thm5}`–`\ref{thm6}`).

Errata 4–5 (one-sided convolution and product theorems) are formalized in
`Papers/arxiv_2405_10990/ErrataConvDisproofs.lean`, and Errata 6–7 (two-sided LCST convolution
and kernel normalization) are formalized in `Papers/arxiv_2405_10990/ErrataTwoSidedDisproofs.lean`.
-/

public section

namespace Papers.arxiv_2405_10990

open MeasureTheory Complex
open scoped RealInnerProductSpace FourierTransform MatrixGroups

/-! ### Algebraic helpers on $C\ell_{3,1}$ -/

private noncomputable instance instContinuousMulSTA : ContinuousMul STA := by
  let _ : NormedSpace ℝ STA := instInnerProductSpaceSTA.toNormedSpace
  have _ : FiniteDimensional ℝ STA := Module.finite_of_finrank_pos (by simp [finrank_sta])
  let m : STA →L[ℝ] STA →L[ℝ] STA := LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ (LinearMap.mul ℝ STA x).toContinuousLinearMap
      map_add' := fun x y ↦ by ext z; simp
      map_smul' := fun r x ↦ by ext z; simp }
  exact ⟨m.continuous₂⟩

private theorem cos_ne_one_of_pos_lt_pi {θ : ℝ} (h0 : 0 < θ) (hpi : θ < Real.pi) :
    Real.cos θ ≠ 1 := by
  have hlt : Real.cos θ < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0
  rw [Real.cos_zero] at hlt
  exact ne_of_lt hlt

private theorem expI3_ne_one_of_cos_ne_one {θ : ℝ} (h : Real.cos θ ≠ 1) : expI3 θ ≠ 1 := by
  intro heq
  apply h
  have := congrArg staTrace heq
  simpa [staTrace_expI3] using this

private theorem mul_expI3_ne_self {z : STA} (hz : z ≠ 0) {θ : ℝ} (hcos : Real.cos θ ≠ 1) :
    z * expI3 θ ≠ z := by
  intro heq
  have h0 : z * (expI3 θ - 1) = 0 := by
    rw [mul_sub, mul_one, heq, sub_self]
  have hinv : (expI3 θ - 1) * (expI3 (-θ) - 1) = (2 - 2 * Real.cos θ) • (1 : STA) := by
    calc (expI3 θ - 1) * (expI3 (-θ) - 1)
        = expI3 θ * expI3 (-θ) - expI3 θ - expI3 (-θ) + 1 := by noncomm_ring
      _ = 1 - expI3 θ - expI3 (-θ) + 1 := by rw [expI3_mul_neg]
      _ = (2 - 2 * Real.cos θ) • (1 : STA) := by
          simp only [expI3_def, Real.cos_neg, Real.sin_neg]
          module
  have hne : 2 - 2 * Real.cos θ ≠ 0 := by
    intro h2
    apply hcos
    linarith
  have hz0 : z = 0 := by
    have h1 := congrArg (fun x ↦ x * (expI3 (-θ) - 1)) h0
    simp only [zero_mul, mul_assoc, hinv, Algebra.mul_smul_comm, mul_one, smul_eq_zero] at h1
    rcases h1 with h2 | rfl
    · exact absurd h2 hne
    · rfl
  exact hz hz0

private theorem staNorm_one : staNorm (1 : STA) = 1 := by
  simp [staNorm_def, staNormSq_def, staInner_def]

private theorem staNorm_mul_i₃ (z : STA) : staNorm (z * i₃) = staNorm z := by
  simp only [staNorm_def]
  congr 1
  simp only [staNormSq_def, staInner_def, principalReverse_mul, principalReverse_i₃]
  calc staTrace (z * i₃ * (-i₃ * principalReverse z))
      = staTrace (z * (-(i₃ * i₃)) * principalReverse z) := by noncomm_ring
    _ = staTrace (z * principalReverse z) := by rw [i₃_mul_i₃]; noncomm_ring

/-! ### Compactly supported box signals on $\mathbb{R}^{3,1}$ -/

private def spatialBox (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | ∀ k : Fin 3, u k ∈ Set.Icc 0 r}

private def spaceTimeBox (r : ℝ) : Set SpaceTime :=
  Set.Icc (0 : ℝ) 1 ×ˢ spatialBox r

private noncomputable def boxSignal (r : ℝ) (h : STA) : SpaceTime → STA :=
  (spaceTimeBox r).indicator (fun _ ↦ h)

private theorem measurableSet_spatialBox (r : ℝ) : MeasurableSet (spatialBox r) := by
  have heq : spatialBox r = ⋂ k : Fin 3, {u : EuclideanSpace ℝ (Fin 3) | u k ∈ Set.Icc 0 r} := by
    ext u
    simp [spatialBox]
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ ?_
  exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).measurable measurableSet_Icc

private theorem measurableSet_spaceTimeBox (r : ℝ) : MeasurableSet (spaceTimeBox r) :=
  measurableSet_Icc.prod (measurableSet_spatialBox r)

private theorem isCompact_spaceTimeBox (r : ℝ) : IsCompact (spaceTimeBox r) := by
  refine IsCompact.prod isCompact_Icc ?_
  have hpre : (@WithLp.toLp 2 (Fin 3 → ℝ)) ''
      (Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc 0 r)) = spatialBox r := by
    ext u
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, spatialBox,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩ k
      exact hv k
    · intro hu
      exact ⟨WithLp.ofLp u, hu, rfl⟩
  rw [← hpre]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private theorem volume_spatialBox {r : ℝ} (hr : 0 ≤ r) :
    volume (spatialBox r) = ENNReal.ofReal (r ^ 3) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hpre : (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹'
      (Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc 0 r)) = spatialBox r := by
    ext u
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left,
      spatialBox, Set.mem_ofPred_eq]
  rw [← hpre, hmp.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  simp only [volume_pi_pi, Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← ENNReal.ofReal_pow hr]

private theorem volume_spaceTimeBox {r : ℝ} (hr : 0 ≤ r) :
    volume (spaceTimeBox r) = ENNReal.ofReal (r ^ 3) := by
  rw [spaceTimeBox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
    volume_spatialBox hr, ENNReal.ofReal_one, one_mul]

private theorem integrable_boxSignal {r : ℝ} (hr : 0 ≤ r) (h : STA) :
    Integrable (boxSignal r h) := by
  refine (integrableOn_const ?_).integrable_indicator (measurableSet_spaceTimeBox r)
  rw [volume_spaceTimeBox hr]
  exact ENNReal.ofReal_ne_top

private theorem memLp_boxSignal {r : ℝ} (hr : 0 ≤ r) (h : STA) :
    MemLp (boxSignal r h) 2 volume := by
  refine memLp_indicator_const 2 (measurableSet_spaceTimeBox r).nullMeasurableSet h (Or.inr ?_)
  rw [volume_spaceTimeBox hr]
  exact ENNReal.ofReal_ne_top

private theorem boxSignal_ne_zero {r : ℝ} (hr : 0 < r) {h : STA} (hh : h ≠ 0) :
    boxSignal r h ≠ 0 := by
  intro heq
  have h0 : boxSignal r h (0, 0) = 0 := congrFun heq (0, 0)
  have hmem : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) ∈ spaceTimeBox r := by
    refine ⟨Set.left_mem_Icc.mpr zero_le_one, fun k ↦ ?_⟩
    simp [le_of_lt hr]
  rw [boxSignal, Set.indicator_of_mem hmem] at h0
  exact hh h0

private theorem integral_boxSignal {r : ℝ} (hr : 0 ≤ r) (h : STA) :
    ∫ x : SpaceTime, boxSignal r h x = (r ^ 3) • h := by
  rw [boxSignal, integral_indicator_const h (measurableSet_spaceTimeBox r),
    Measure.real, volume_spaceTimeBox hr, ENNReal.toReal_ofReal (pow_nonneg hr 3)]

private theorem integrable_lcst_integrand_box {r : ℝ} (A : SL(2, ℝ)) (w : SpaceTime) :
    Integrable (fun x : SpaceTime ↦
      expEt (-w.1 * x.1) * boxSignal r 1 x * lcstKernel A x.2 w.2) := by
  have hcont : Continuous
      (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * (1 : STA) * lcstKernel A x.2 w.2) := by
    have heq : (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * (1 : STA) * lcstKernel A x.2 w.2) =
        fun x ↦ lcstScale (A 0 1) •
          (expEt (-w.1 * x.1) *
            expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2 +
              A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2 - ⟪x.2, w.2⟫ / A 0 1)) := by
      ext x
      simp only [mul_one, lcstKernel_apply, Algebra.mul_smul_comm]
    rw [heq]
    have hpair : Continuous (fun x : SpaceTime ↦
        (-w.1 * x.1, A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2 +
          A 1 1 / (2 * A 0 1) * ‖w.2‖ ^ 2 - ⟪x.2, w.2⟫ / A 0 1)) :=
      Continuous.prodMk (by fun_prop) (by fun_prop)
    exact (continuous_expEt_mul_expI3.comp hpair).const_smul (lcstScale (A 0 1))
  have heq : (fun x : SpaceTime ↦
      expEt (-w.1 * x.1) * boxSignal r 1 x * lcstKernel A x.2 w.2) =
      (spaceTimeBox r).indicator
        (fun x : SpaceTime ↦ expEt (-w.1 * x.1) * (1 : STA) * lcstKernel A x.2 w.2) := by
    ext x
    by_cases hx : x ∈ spaceTimeBox r
    · simp only [boxSignal, Set.indicator_of_mem hx]
    · simp only [boxSignal, Set.indicator_of_notMem hx, mul_zero, zero_mul]
  rw [heq, integrable_indicator_iff (measurableSet_spaceTimeBox r)]
  exact hcont.continuousOn.integrableOn_compact (isCompact_spaceTimeBox r)

private theorem staTrace_lcst_boxSignal_one_pos {r : ℝ} (hr0 : 0 < r)
    {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (u₀ : EuclideanSpace ℝ (Fin 3))
    (hphase : ∀ u ∈ spatialBox r,
      A 0 0 / (2 * A 0 1) * ‖u‖ ^ 2 + A 1 1 / (2 * A 0 1) * ‖u₀‖ ^ 2 - ⟪u, u₀⟫ / A 0 1 ∈
        Set.Icc (0 : ℝ) (43 / 32)) :
    0 < staTrace (lcst A (boxSignal r 1) (0, u₀)) := by
  rw [lcst_apply_of_b_ne_zero hb]
  let trCLM : STA →L[ℝ] ℝ := staTrace.toContinuousLinearMap
  have hcomm := trCLM.integral_comp_comm (integrable_lcst_integrand_box (r := r) A (0, u₀))
  change 0 < trCLM (∫ x : SpaceTime,
    expEt (-((0, u₀) : SpaceTime).1 * x.1) * boxSignal r 1 x *
      lcstKernel A x.2 ((0, u₀) : SpaceTime).2)
  rw [← hcomm]
  have heq : (fun x : SpaceTime ↦
      trCLM (expEt (-((0, u₀) : SpaceTime).1 * x.1) * boxSignal r 1 x *
        lcstKernel A x.2 ((0, u₀) : SpaceTime).2)) =
      (spaceTimeBox r).indicator (fun x : SpaceTime ↦
        lcstScale (A 0 1) *
          Real.cos (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2 +
            A 1 1 / (2 * A 0 1) * ‖u₀‖ ^ 2 - ⟪x.2, u₀⟫ / A 0 1)) := by
    ext x
    by_cases hx : x ∈ spaceTimeBox r
    · simp only [boxSignal, Set.indicator_of_mem hx, trCLM, LinearMap.coe_toContinuousLinearMap',
        neg_zero, zero_mul, expEt_zero, one_mul, lcstKernel_apply,
        expI3_def, map_smul, smul_eq_mul, map_add, staTrace_one, staTrace_i₃, mul_zero, add_zero,
        mul_one]
    · simp only [boxSignal, Set.indicator_of_notMem hx, mul_zero, zero_mul, map_zero]
  rw [heq, integral_indicator (measurableSet_spaceTimeBox r)]
  have hcos_pos : 0 < Real.cos (43 / 32) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have := Real.pi_gt_three; linarith
    · have := Real.pi_gt_three; linarith
  have hconst_int : IntegrableOn (fun _ : SpaceTime ↦ lcstScale (A 0 1) * Real.cos (43 / 32))
      (spaceTimeBox r) :=
    integrableOn_const (by rw [volume_spaceTimeBox (le_of_lt hr0)]; exact ENNReal.ofReal_ne_top)
  have hfn_int : IntegrableOn (fun x : SpaceTime ↦
      lcstScale (A 0 1) *
        Real.cos (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2 +
          A 1 1 / (2 * A 0 1) * ‖u₀‖ ^ 2 - ⟪x.2, u₀⟫ / A 0 1))
      (spaceTimeBox r) := by
    have hcont : Continuous (fun x : SpaceTime ↦
        lcstScale (A 0 1) *
          Real.cos (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2 +
            A 1 1 / (2 * A 0 1) * ‖u₀‖ ^ 2 - ⟪x.2, u₀⟫ / A 0 1)) := by
      fun_prop
    exact hcont.continuousOn.integrableOn_compact (isCompact_spaceTimeBox r)
  have hmono : ∫ x in spaceTimeBox r, lcstScale (A 0 1) * Real.cos (43 / 32) ≤
      ∫ x in spaceTimeBox r, lcstScale (A 0 1) *
        Real.cos (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2 +
          A 1 1 / (2 * A 0 1) * ‖u₀‖ ^ 2 - ⟪x.2, u₀⟫ / A 0 1) := by
    refine setIntegral_mono_on hconst_int hfn_int (measurableSet_spaceTimeBox r) fun x hx ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (lcstScale_pos hb))
    rcases hphase x.2 hx.2 with ⟨hlo, hhi⟩
    refine Real.cos_le_cos_of_nonneg_of_le_pi hlo ?_ hhi
    have := Real.pi_gt_three; linarith
  rw [setIntegral_const, Measure.real, volume_spaceTimeBox (le_of_lt hr0),
    ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr0) 3), smul_eq_mul] at hmono
  have hpos : 0 < r ^ 3 * (lcstScale (A 0 1) * Real.cos (43 / 32)) :=
    mul_pos (pow_pos hr0 3) (mul_pos (lcstScale_pos hb) hcos_pos)
  linarith

/-! ### 1. Theorem 4(3): translation phase error (`\label{thm4}`, line 347) -/

private theorem lcst_translation_box {r : ℝ} {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) (y w : SpaceTime) :
    lcst A (fun x ↦ boxSignal r 1 (x - y)) w =
      expEt (-y.1 * w.1) * lcst A (boxSignal r 1) (w.1, w.2 - A 0 0 • y.2) *
        expI3 (((1 - A 0 0 * A 1 1) / A 0 1) * (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫)) := by
  rw [lcst_apply_of_b_ne_zero hb, lcst_apply_of_b_ne_zero hb]
  let g : SpaceTime → STA :=
    fun x ↦ expEt (-w.1 * x.1) * boxSignal r 1 (x - y) * lcstKernel A x.2 w.2
  have hmp1 : MeasurePreserving (fun t : ℝ ↦ t + y.1) volume volume :=
    (MeasurePreserving.id volume).add_right volume y.1
  have hmp2 : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin 3) ↦ u + y.2) volume volume :=
    (MeasurePreserving.id volume).add_right volume y.2
  have hmp_add : MeasurePreserving (fun x : SpaceTime ↦ x + y) volume volume := by
    rw [Measure.volume_eq_prod]
    exact hmp1.prod hmp2
  have hme_add : MeasurableEmbedding (fun x : SpaceTime ↦ x + y) :=
    (Homeomorph.addRight y).measurableEmbedding
  have htrans : ∫ x : SpaceTime, g x = ∫ x : SpaceTime, g (x + y) :=
    (hmp_add.integral_comp hme_add g).symm
  change ∫ x : SpaceTime, g x = _
  rw [htrans]
  have hshift :
      (fun x : SpaceTime ↦ g (x + y)) =
      (fun x : SpaceTime ↦
        expEt (-y.1 * w.1) *
          (expEt (-w.1 * x.1) * boxSignal r 1 x * lcstKernel A x.2 (w.2 - A 0 0 • y.2)) *
          expI3 (((1 - A 0 0 * A 1 1) / A 0 1) * (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫))) := by
    ext x
    simp only [g, add_sub_cancel_right]
    have htime : expEt (-w.1 * (x + y).1) = expEt (-y.1 * w.1) * expEt (-w.1 * x.1) := by
      rw [← expEt_add]
      congr 1
      simp only [Prod.fst_add]
      ring
    have hspace :
        lcstKernel A (x + y).2 w.2 =
          lcstKernel A x.2 (w.2 - A 0 0 • y.2) *
            expI3 (((1 - A 0 0 * A 1 1) / A 0 1) * (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫)) := by
      simp only [lcstKernel_apply, Prod.snd_add, Algebra.smul_mul_assoc, ← expI3_add]
      congr 2
      rw [norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_sub_right,
        inner_smul_right, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm w.2 y.2]
      field_simp [hb]
      ring
    rw [htime, hspace]
    noncomm_ring
  rw [hshift]
  let L : STA →L[ℝ] STA := (LinearMap.mulLeft ℝ (expEt (-y.1 * w.1))).toContinuousLinearMap
  let R : STA →L[ℝ] STA := (LinearMap.mulRight ℝ
    (expI3 (((1 - A 0 0 * A 1 1) / A 0 1) *
      (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫)))).toContinuousLinearMap
  have hint := integrable_lcst_integrand_box (r := r) A (w.1, w.2 - A 0 0 • y.2)
  change ∫ x : SpaceTime, R (L (expEt (-w.1 * x.1) * boxSignal r 1 x *
    lcstKernel A x.2 (w.2 - A 0 0 • y.2))) = _
  rw [R.integral_comp_comm (L.integrable_comp hint), L.integral_comp_comm hint]
  rfl

/-- **Erratum 1 (`\label{thm4}`, Theorem 4(3), line 347)**:
In `arXiv:2405.10990v1`, Theorem 4(3) states the translation chirp phase as
$\exp(i_3 \frac{1-a}{b}(\frac{a\underline{y}^2}{2} - \underline{y}\cdot\underline{w}))$
instead of $\exp(i_3 \frac{1-ad}{b}(\frac{a\underline{y}^2}{2} - \underline{y}\cdot\underline{w}))$.
For $A = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix} \in SL(2,\mathbb{R})$, $1 - a = 0$ whereas
$1 - ad = -1$, so at $\boldsymbol{y} = (0, e_1)$ and $\boldsymbol{w} = (0, 0)$ equality fails on
$\mathbf{1}_{[0,1] \times [0,1/4]^3}$. -/
theorem counterexample_thm4_translation_phase :
    let A : SL(2, ℝ) := ⟨!![1, 1; 1, 2], by rw [Matrix.det_fin_two]; norm_num⟩
    let y : SpaceTime := (0, EuclideanSpace.single 0 1)
    let w : SpaceTime := (0, 0)
    ∃ f : SpaceTime → STA,
      Integrable f ∧ MemLp f 2 volume ∧ f ≠ 0 ∧
        expI3 (((1 - A 0 0) / A 0 1) * (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫)) = 1 ∧
        expI3 (((1 - A 0 0 * A 1 1) / A 0 1) * (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫)) ≠ 1 ∧
        lcst A (fun x ↦ f (x - y)) w ≠
          expEt (-y.1 * w.1) * lcst A f (w.1, w.2 - A 0 0 • y.2) *
            expI3 (((1 - A 0 0) / A 0 1) * (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫)) := by
  intro A y w
  refine ⟨boxSignal (1 / 4) 1, ?_⟩
  have hr0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hb : A 0 1 ≠ 0 := by simp [A]
  have hy_norm : ‖y.2‖ = 1 := by simp [y]
  have hcos : Real.cos (-1 / 2) ≠ 1 := by
    have heq : (-1 : ℝ) / 2 = -(1 / 2) := by ring
    rw [heq, Real.cos_neg]
    exact cos_ne_one_of_pos_lt_pi (by norm_num) (by have := Real.pi_gt_three; linarith)
  have htrue_exp :
      ((1 - A 0 0 * A 1 1) / A 0 1) * (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫) = -1 / 2 := by
    simp [A, y, w, hy_norm]; norm_num
  have hpaper_exp : ((1 - A 0 0) / A 0 1) * (A 0 0 * ‖y.2‖ ^ 2 / 2 - ⟪y.2, w.2⟫) = 0 := by
    simp [A, y, w]
  have hz_ne : lcst A (boxSignal (1 / 4) 1) (w.1, w.2 - A 0 0 • y.2) ≠ 0 := by
    have htr := staTrace_lcst_boxSignal_one_pos hr0 hb (w.2 - A 0 0 • y.2) fun u hu ↦ by
      have hu0 : 0 ≤ u 0 ∧ u 0 ≤ 1 / 4 := hu 0
      have hu1 : 0 ≤ u 1 ∧ u 1 ≤ 1 / 4 := hu 1
      have hu2 : 0 ≤ u 2 ∧ u 2 ≤ 1 / 4 := hu 2
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have hsq_le : ‖u‖ ^ 2 ≤ 3 / 16 := by
        rw [hsq]; nlinarith
      have hsq_nonneg : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
      have hw' : w.2 - A 0 0 • y.2 = -(EuclideanSpace.single (0 : Fin 3) 1) := by
        simp [A, y, w]
      have hw_norm : ‖w.2 - A 0 0 • y.2‖ = 1 := by simp [hw']
      have hinner : ⟪u, w.2 - A 0 0 • y.2⟫ = -u 0 := by
        rw [hw', inner_neg_right, EuclideanSpace.inner_single_right]
        simp
      have ha0 : A 0 0 = 1 := by simp [A]
      have hb0 : A 0 1 = 1 := by simp [A]
      have hd0 : A 1 1 = 2 := by simp [A]
      rw [hw_norm, hinner, ha0, hb0, hd0]
      constructor <;> linarith
    intro h0
    rw [h0, map_zero] at htr
    exact lt_irrefl 0 htr
  refine ⟨integrable_boxSignal (le_of_lt hr0) 1, memLp_boxSignal (le_of_lt hr0) 1,
    boxSignal_ne_zero hr0 one_ne_zero, ?_, ?_, ?_⟩
  · rw [hpaper_exp, expI3_zero]
  · rw [htrue_exp]
    exact expI3_ne_one_of_cos_ne_one hcos
  · rw [lcst_translation_box (r := 1 / 4) hb y w, htrue_exp, hpaper_exp, expI3_zero]
    simp only [y, w, neg_zero, zero_mul, expEt_zero, one_mul, mul_one]
    exact mul_expI3_ne_self hz_ne hcos

/-! ### 2. Theorem 8(4): spatial frequency derivative coefficient (`\label{thm8}`, line 421) -/

private theorem abs_mul_exp_neg_sq_le (r : ℝ) :
    |r| * Real.exp (-r ^ 2) ≤ Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by
  have h1 : |r| ≤ r ^ 2 / 2 + 1 := by
    nlinarith [sq_nonneg (|r| - 1), sq_abs r]
  have h2 : r ^ 2 / 2 + 1 ≤ Real.exp (r ^ 2 / 2) := Real.add_one_le_exp (r ^ 2 / 2)
  have h3 : |r| * Real.exp (-r ^ 2) ≤ Real.exp (r ^ 2 / 2) * Real.exp (-r ^ 2) :=
    mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
  rw [← Real.exp_add] at h3
  convert h3 using 2
  ring

private theorem splitPlus_splitPlus_local (h : STA) : splitPlus (splitPlus h) = splitPlus h := by
  rw [splitPlus_apply, eₜ_mul_splitPlus_mul_i₃, ← two_smul ℝ, smul_smul]
  norm_num

private theorem splitPlus_splitMinus_local (h : STA) : splitPlus (splitMinus h) = 0 := by
  rw [splitPlus_apply, eₜ_mul_splitMinus_mul_i₃, add_neg_cancel, smul_zero]

private theorem staTrace_splitPlus_one : staTrace (splitPlus (1 : STA)) = 1 / 2 := by
  rw [splitPlus_apply, mul_one, ← iₛₜ_def, map_smul, smul_eq_mul, map_add, staTrace_one,
    staTrace_iₛₜ, add_zero, mul_one]

private theorem sft_gaussReal_mul_expI3 (c : ℝ) (w : SpaceTime) :
    let βp : ℂ := (1 : ℂ) + Complex.I * (c : ℂ)
    let βm : ℂ := (1 : ℂ) - Complex.I * (c : ℂ)
    sft (fun y : SpaceTime ↦ gaussReal 1 1 y • expI3 (c * ‖y.2‖ ^ 2)) w =
      (gaussSftCoeff 1 βp * gaussKern (1 / 4) (1 / (4 * βp)) w) • splitPlus (1 : STA) +
        (gaussSftCoeff 1 βm * gaussKern (1 / 4) (1 / (4 * βm)) w) • splitMinus (1 : STA) := by
  intro βp βm
  have hβ1 : (0 : ℝ) < (1 : ℂ).re := by norm_num
  have hβp : 0 < βp.re := by simp [βp]
  have hβm : 0 < βm.re := by simp [βm]
  have hrew : (fun y : SpaceTime ↦ gaussReal 1 1 y • expI3 (c * ‖y.2‖ ^ 2)) =
      fun y ↦ gaussKern 1 βp y • splitPlus (1 : STA) +
        gaussKern 1 βm y • splitMinus (1 : STA) := by
    funext y
    have h1 : (1 : STA) = splitPlus (1 : STA) + splitMinus (1 : STA) :=
      (splitPlus_add_splitMinus (1 : STA)).symm
    conv_lhs =>
      rw [← one_mul (expI3 (c * ‖y.2‖ ^ 2)), h1, add_mul, smul_add,
        ← smul_mul_assoc, ← smul_mul_assoc, ← complexSMul_ofReal, ← complexSMul_ofReal]
    rw [complexSMul_splitPlus_mul_expI3, complexSMul_splitMinus_mul_expI3]
    congr 2
    · rw [gaussKern_apply, gaussReal_apply, ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [βp, ofReal_sub, ofReal_mul, ofReal_neg, ofReal_one, ofReal_pow]
      ring
    · rw [gaussKern_apply, gaussReal_apply, ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [βm, ofReal_sub, ofReal_mul, ofReal_neg, ofReal_one, ofReal_pow]
      ring
  have hint : ∀ (γ : ℂ) (q : STA), 0 < γ.re →
      Integrable (fun y : SpaceTime ↦
        expEt (-w.1 * y.1) * (gaussKern 1 γ y • q) * expI3 (-⟪y.2, w.2⟫)) := by
    intro γ q hγ
    refine (integrable_gaussKern_smul hβ1 hγ q).norm.mono' ?_ (.of_forall fun y ↦ ?_)
    · have hc1 : Continuous (fun y : SpaceTime ↦ expEt (-w.1 * y.1)) :=
        continuous_expEt.comp (continuous_const.mul continuous_fst)
      have hc2 : Continuous (fun y : SpaceTime ↦ expI3 (-⟪y.2, w.2⟫)) :=
        continuous_expI3.comp (continuous_snd.inner continuous_const).neg
      have hgq : Continuous (fun y : SpaceTime ↦ gaussKern 1 γ y • q) := by
        simp_rw [complexSMul_apply]
        exact ((Complex.continuous_re.comp (continuous_gaussKern 1 γ)).smul continuous_const).add
          ((Complex.continuous_im.comp (continuous_gaussKern 1 γ)).smul continuous_const)
      exact (hc1.aestronglyMeasurable.mul hgq.aestronglyMeasurable).mul hc2.aestronglyMeasurable
    · exact le_of_eq (norm_expEt_mul_mul_expI3 _ _ _)
  rw [hrew, sft_apply]
  have hint_add : (fun y : SpaceTime ↦
        expEt (-w.1 * y.1) * (gaussKern 1 βp y • splitPlus (1 : STA) +
          gaussKern 1 βm y • splitMinus (1 : STA)) * expI3 (-⟪y.2, w.2⟫)) =
      fun y ↦ (expEt (-w.1 * y.1) * (gaussKern 1 βp y • splitPlus (1 : STA)) *
          expI3 (-⟪y.2, w.2⟫)) +
        (expEt (-w.1 * y.1) * (gaussKern 1 βm y • splitMinus (1 : STA)) *
          expI3 (-⟪y.2, w.2⟫)) := by
    funext y; noncomm_ring
  rw [hint_add, integral_add (hint βp (splitPlus 1) hβp) (hint βm (splitMinus 1) hβm),
    ← sft_apply, ← sft_apply, sft_gaussKern hβ1 hβp, sft_gaussKern hβ1 hβm]
  simp only [mul_one]

private theorem sft_gaussReal_mul_expI3_ne_zero (c : ℝ) (w : SpaceTime) :
    sft (fun y : SpaceTime ↦ gaussReal 1 1 y • expI3 (c * ‖y.2‖ ^ 2)) w ≠ 0 := by
  rw [sft_gaussReal_mul_expI3]
  set βp : ℂ := (1 : ℂ) + Complex.I * (c : ℂ)
  set z : ℂ := gaussSftCoeff 1 βp * gaussKern (1 / 4) (1 / (4 * βp)) w
  have hz : z ≠ 0 := by
    refine mul_ne_zero (gaussSftCoeff_ne_zero (by norm_num) (by simp [βp])) ?_
    rw [gaussKern_apply]
    exact Complex.exp_ne_zero _
  intro heq
  have hsp := congrArg splitPlus heq
  rw [map_zero, map_add, splitPlus_complexSMul, splitPlus_complexSMul,
    splitPlus_splitPlus_local, splitPlus_splitMinus_local, smul_zero, add_zero] at hsp
  have hinv := congrArg (fun u : STA ↦ z⁻¹ • u) hsp
  rw [smul_zero, smul_smul, inv_mul_cancel₀ hz, one_smul] at hinv
  have htr := congrArg staTrace hinv
  rw [staTrace_splitPlus_one, map_zero] at htr
  norm_num at htr

private theorem integrable_sft_gaussReal_mul_expI3_scaled (c s : ℝ) (hs : s ≠ 0) :
    Integrable (fun w : SpaceTime ↦
      sft (fun y : SpaceTime ↦ gaussReal 1 1 y • expI3 (c * ‖y.2‖ ^ 2)) (w.1, s • w.2)) := by
  let βp : ℂ := (1 : ℂ) + Complex.I * (c : ℂ)
  let βm : ℂ := (1 : ℂ) - Complex.I * (c : ℂ)
  have hβp : 0 < βp.re := by simp [βp]
  have hβm : 0 < βm.re := by simp [βm]
  have hrew : (fun w : SpaceTime ↦
        sft (fun y : SpaceTime ↦ gaussReal 1 1 y • expI3 (c * ‖y.2‖ ^ 2)) (w.1, s • w.2)) =
      fun w ↦ gaussKern ((1 / 4 : ℂ) / ((1 : ℝ) : ℂ) ^ 2)
            ((1 / (4 * βp)) / ((s⁻¹ : ℝ) : ℂ) ^ 2) w •
          (gaussSftCoeff 1 βp • splitPlus (1 : STA)) +
        gaussKern ((1 / 4 : ℂ) / ((1 : ℝ) : ℂ) ^ 2)
            ((1 / (4 * βm)) / ((s⁻¹ : ℝ) : ℂ) ^ 2) w •
          (gaussSftCoeff 1 βm • splitMinus (1 : STA)) := by
    funext w
    rw [sft_gaussReal_mul_expI3, mul_comm (gaussSftCoeff 1 βp), mul_comm (gaussSftCoeff 1 βm),
      ← smul_smul, ← smul_smul]
    have hpt : (w.1, s • w.2) = (w.1 / 1, (1 / s⁻¹) • w.2) := by simp
    rw [hpt, gaussKern_scale, gaussKern_scale]
  rw [hrew]
  have hre1 : 0 < ((1 / 4 : ℂ) / ((1 : ℝ) : ℂ) ^ 2).re := by norm_num
  have hrep : 0 < ((1 / (4 * βp)) / ((s⁻¹ : ℝ) : ℂ) ^ 2).re :=
    re_div_sq_pos (re_inv_four_mul_pos hβp) (inv_ne_zero hs)
  have hrem : 0 < ((1 / (4 * βm)) / ((s⁻¹ : ℝ) : ℂ) ^ 2).re :=
    re_div_sq_pos (re_inv_four_mul_pos hβm) (inv_ne_zero hs)
  exact (integrable_gaussKern_smul hre1 hrep _).add (integrable_gaussKern_smul hre1 hrem _)

/-- **Erratum 2 (`\label{thm8}`, Theorem 8(4), line 421)**:
In `arXiv:2405.10990v1`, Theorem 8(4) writes coefficient $a$ instead of $d$ in
$\frac{\partial}{\partial w_k}\mathcal{L}_A[f](\boldsymbol{w})$. On
$A = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix} \in SL(2,\mathbb{R})$ ($a = 2 \neq 1 = d$),
at $\boldsymbol{w} = (0, e_1)$ and $k = 1$ on the smooth unit Gaussian
$f(\boldsymbol{x}) = e^{-x_t^2 - \underline{x}^2}$, every differentiability, integrability, and
weighted-moment hypothesis of Theorem `\ref{thm8}` holds while the true derivative has
coefficient $d = 1$ and strictly differs from the paper's formula. -/
theorem counterexample_thm8_freq_deriv_coeff :
    let A : SL(2, ℝ) := ⟨!![2, 1; 1, 1], by rw [Matrix.det_fin_two]; norm_num⟩
    let e₁Spatial : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let w : SpaceTime := (0, e₁Spatial)
    let f : SpaceTime → STA := fun x ↦ gaussReal 1 1 x • (1 : STA)
    let dfₜ : SpaceTime → STA := fun x ↦ ((-2 * x.1) * gaussReal 1 1 x) • (1 : STA)
    let dfₓ : Fin 3 → SpaceTime → STA :=
      fun k x ↦ ((-2 * x.2 k) * gaussReal 1 1 x) • (1 : STA)
    A 0 1 ≠ 0 ∧ Differentiable ℝ f ∧
      (∀ x : SpaceTime, HasDerivAt (fun t : ℝ ↦ f (t, x.2)) (dfₜ x) x.1) ∧
      (∀ k : Fin 3, ∀ x : SpaceTime,
        HasDerivAt (fun r : ℝ ↦ f (x.1, x.2 + (r - x.2 k) • EuclideanSpace.single k 1))
          (dfₓ k x) (x.2 k)) ∧
      Integrable f ∧ MemLp f 2 volume ∧ Integrable dfₜ ∧ (∀ k : Fin 3, Integrable (dfₓ k)) ∧
      Integrable (fun x : SpaceTime ↦ x.1 • f x) ∧
      (∀ k : Fin 3, Integrable (fun x : SpaceTime ↦ x.2 k • f x)) ∧
      f ≠ 0 ∧
      HasDerivAt (fun s : ℝ ↦ lcst A f (0, s • e₁Spatial))
        (((A 1 1 * w.2 0) • lcst A f w - lcst A (fun x ↦ x.2 0 • f x) w) *
          ((A 0 1)⁻¹ • i₃)) 1 ∧
      ((A 0 0 * w.2 0) • lcst A f w - lcst A (fun x ↦ x.2 0 • f x) w) *
          ((A 0 1)⁻¹ • i₃) ≠
        ((A 1 1 * w.2 0) • lcst A f w - lcst A (fun x ↦ x.2 0 • f x) w) *
          ((A 0 1)⁻¹ • i₃) := by
  intro A e₁Spatial w f dfₜ dfₓ
  have hb : A 0 1 ≠ 0 := by simp [A]
  have hf_diff : Differentiable ℝ f := by
    have hsq_diff : Differentiable ℝ (fun x : SpaceTime ↦ ‖x.2‖ ^ 2) := by
      have heq : (fun x : SpaceTime ↦ ‖x.2‖ ^ 2) =
          fun x ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x.2) ^ 2 +
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x.2) ^ 2 +
            ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x.2) ^ 2 := by
        funext x
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      rw [heq]
      have hp : ∀ k : Fin 3, Differentiable ℝ (fun x : SpaceTime ↦
          ((EuclideanSpace.proj (𝕜 := ℝ) k) x.2) ^ 2) := fun k ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) k).differentiable.comp differentiable_snd).pow 2
      exact ((hp 0).add (hp 1)).add (hp 2)
    have harg : Differentiable ℝ (fun x : SpaceTime ↦ -1 * x.1 ^ 2 - 1 * ‖x.2‖ ^ 2) :=
      ((differentiable_fst.pow 2).const_mul (-1 : ℝ)).sub (hsq_diff.const_mul (1 : ℝ))
    have heq_f : f = fun x : SpaceTime ↦ Real.exp (-1 * x.1 ^ 2 - 1 * ‖x.2‖ ^ 2) • (1 : STA) := by
      funext x; dsimp only [f]; rw [gaussReal_apply]
    rw [heq_f]
    exact harg.exp.smul_const (1 : STA)
  have hdt : ∀ x : SpaceTime, HasDerivAt (fun t : ℝ ↦ f (t, x.2)) (dfₜ x) x.1 := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ -1 * t ^ 2 - 1 * ‖x.2‖ ^ 2) (-2 * x.1) x.1 := by
      convert ((hasDerivAt_pow 2 x.1).const_mul (-1 : ℝ)).sub_const (1 * ‖x.2‖ ^ 2) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ ↦ gaussReal 1 1 (t, x.2))
        ((-2 * x.1) * gaussReal 1 1 x) x.1 := by
      have heq : (fun t : ℝ ↦ gaussReal 1 1 (t, x.2)) =
          fun t : ℝ ↦ Real.exp (-1 * t ^ 2 - 1 * ‖x.2‖ ^ 2) := by
        funext t; rw [gaussReal_apply]
      rw [heq, gaussReal_apply]
      convert h1.exp using 1
      ring
    exact h2.smul_const (1 : STA)
  have hdx : ∀ k : Fin 3, ∀ x : SpaceTime,
      HasDerivAt (fun r : ℝ ↦ f (x.1, x.2 + (r - x.2 k) • EuclideanSpace.single k 1))
        (dfₓ k x) (x.2 k) := by
    intro k x
    have hnorm_line : (fun r : ℝ ↦ ‖x.2 + (r - x.2 k) • EuclideanSpace.single k 1‖ ^ 2) =
        fun r : ℝ ↦ ‖x.2‖ ^ 2 + 2 * x.2 k * (r - x.2 k) + (r - x.2 k) ^ 2 := by
      funext r
      rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, PiLp.norm_single]
      simp only [Real.norm_eq_abs, abs_one, starRingEnd_apply, star_trivial]
      ring
    have hnorm_deriv : HasDerivAt
        (fun r : ℝ ↦ ‖x.2 + (r - x.2 k) • EuclideanSpace.single k 1‖ ^ 2) (2 * x.2 k) (x.2 k) := by
      rw [hnorm_line]
      have hsub : HasDerivAt (fun r : ℝ ↦ r - x.2 k) 1 (x.2 k) :=
        (hasDerivAt_id (x.2 k)).sub_const _
      have hlin := (hsub.const_mul (2 * x.2 k)).const_add (‖x.2‖ ^ 2)
      have hsq := hsub.pow 2
      convert hlin.add hsq using 1
      simp only [sub_self]
      ring
    have harg : HasDerivAt (fun r : ℝ ↦
        -1 * x.1 ^ 2 - 1 * ‖x.2 + (r - x.2 k) • EuclideanSpace.single k 1‖ ^ 2)
        (-2 * x.2 k) (x.2 k) := by
      convert (hasDerivAt_const (x.2 k) (-1 * x.1 ^ 2)).sub (hnorm_deriv.const_mul (1 : ℝ)) using 1
      ring
    have hexp : HasDerivAt (fun r : ℝ ↦
        gaussReal 1 1 (x.1, x.2 + (r - x.2 k) • EuclideanSpace.single k 1))
        ((-2 * x.2 k) * gaussReal 1 1 x) (x.2 k) := by
      have heq : (fun r : ℝ ↦
            gaussReal 1 1 (x.1, x.2 + (r - x.2 k) • EuclideanSpace.single k 1)) =
          fun r : ℝ ↦ Real.exp
            (-1 * x.1 ^ 2 - 1 * ‖x.2 + (r - x.2 k) • EuclideanSpace.single k 1‖ ^ 2) := by
        funext r; rw [gaussReal_apply]
      rw [heq, gaussReal_apply]
      have hc := harg.exp
      simp only [sub_self, zero_smul, add_zero] at hc
      convert hc using 1
      ring
    exact hexp.smul_const (1 : STA)
  have hf_int : Integrable f := integrable_gaussReal_smul one_pos one_pos (1 : STA)
  have hf_mem : MemLp f 2 volume := memLp_gaussReal_two one_pos one_pos (1 : STA)
  have htf_int : Integrable (fun x : SpaceTime ↦ x.1 • f x) := by
    refine (integrable_gaussReal (by norm_num : (0 : ℝ) < 1 / 2) one_pos).mono' ?_
      (.of_forall fun x ↦ ?_)
    · exact (continuous_fst.smul ((continuous_gaussReal 1 1).smul
        (continuous_const : Continuous fun _ : SpaceTime ↦ (1 : STA)))).aestronglyMeasurable
    · have hg_pos : 0 ≤ gaussReal 1 1 x := by rw [gaussReal_apply]; exact (Real.exp_pos _).le
      rw [show x.1 • f x = (x.1 * gaussReal 1 1 x) • (1 : STA) by simp [f, smul_smul],
        norm_smul, norm_one_sta, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hg_pos]
      have hexp : gaussReal 1 1 x = Real.exp (-x.1 ^ 2) * Real.exp (-‖x.2‖ ^ 2) := by
        rw [gaussReal_apply, ← Real.exp_add]
        congr 1; ring
      rw [hexp, ← mul_assoc, gaussReal_apply]
      have hsub := mul_le_mul_of_nonneg_right (abs_mul_exp_neg_sq_le x.1)
        (Real.exp_pos (-‖x.2‖ ^ 2)).le
      rw [← Real.exp_add] at hsub
      convert hsub using 2
      ring
  have hdf_t_int : Integrable dfₜ := by
    have heq : dfₜ = fun x : SpaceTime ↦ (-2 : ℝ) • (x.1 • f x) := by
      funext x; simp [dfₜ, f, smul_smul, mul_assoc]
    rw [heq]
    exact htf_int.smul (-2 : ℝ)
  have hxf_int : ∀ k : Fin 3, Integrable (fun x : SpaceTime ↦ x.2 k • f x) := by
    intro k
    refine (integrable_gaussReal one_pos (by norm_num : (0 : ℝ) < 1 / 2)).mono' ?_
      (.of_forall fun x ↦ ?_)
    · have hc0 : Continuous (fun x : SpaceTime ↦ x.2 k) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).comp continuous_snd
      exact (hc0.smul ((continuous_gaussReal 1 1).smul
        (continuous_const : Continuous fun _ : SpaceTime ↦ (1 : STA)))).aestronglyMeasurable
    · have hg_pos : 0 ≤ gaussReal 1 1 x := by rw [gaussReal_apply]; exact (Real.exp_pos _).le
      rw [show x.2 k • f x = (x.2 k * gaussReal 1 1 x) • (1 : STA) by simp [f, smul_smul],
        norm_smul, norm_one_sta, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hg_pos]
      have hcoord : |x.2 k| ≤ ‖x.2‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x.2 k
      have h1 : |x.2 k| * gaussReal 1 1 x ≤ ‖x.2‖ * gaussReal 1 1 x :=
        mul_le_mul_of_nonneg_right hcoord hg_pos
      have hexp : gaussReal 1 1 x = Real.exp (-x.1 ^ 2) * Real.exp (-‖x.2‖ ^ 2) := by
        rw [gaussReal_apply, ← Real.exp_add]
        congr 1; ring
      have h2 := mul_le_mul_of_nonneg_left
        (by simpa [abs_of_nonneg (norm_nonneg x.2)] using abs_mul_exp_neg_sq_le ‖x.2‖)
        (Real.exp_pos (-x.1 ^ 2)).le
      have h3 : ‖x.2‖ * gaussReal 1 1 x ≤ gaussReal 1 (1 / 2) x := by
        rw [hexp, gaussReal_apply, mul_left_comm]
        rw [← Real.exp_add] at h2
        convert h2 using 2
        ring
      exact h1.trans h3
  have hdf_x_int : ∀ k : Fin 3, Integrable (dfₓ k) := by
    intro k
    have heq : dfₓ k = fun x : SpaceTime ↦ (-2 : ℝ) • (x.2 k • f x) := by
      funext x; simp [dfₓ, f, smul_smul, mul_assoc]
    rw [heq]
    exact (hxf_int k).smul (-2 : ℝ)
  have hf_ne : f ≠ 0 := by
    intro h0
    have hval := congrFun h0 0
    have htr := congrArg staTrace hval
    simp [f, gaussReal_apply] at htr
  have hderiv : HasDerivAt (fun s : ℝ ↦ lcst A f (0, s • e₁Spatial))
      (((A 1 1 * w.2 0) • lcst A f w - lcst A (fun x ↦ x.2 0 • f x) w) * ((A 0 1)⁻¹ • i₃)) 1 := by
    have hd := lcst_freq_deriv_x hb 0 hf_int (hxf_int 0) w
    have hw0 : w.2 0 = 1 := by simp [w, e₁Spatial]
    have hline : (fun r : ℝ ↦ lcst A f (w.1, w.2 + (r - w.2 0) • EuclideanSpace.single 0 1)) =
        fun r : ℝ ↦ lcst A f (0, r • e₁Spatial) := by
      funext r
      congr 1
      apply Prod.ext
      · rfl
      · dsimp only [w]
        rw [hw0]
        change e₁Spatial + (r - 1) • e₁Spatial = r • e₁Spatial
        module
    rw [hline, hw0, one_div] at hd
    exact hd
  have hz_ne : lcst A f w ≠ 0 := by
    have ha0 : A 0 0 = 2 := by simp [A]
    have ha1 : A 0 1 = 1 := by simp [A]
    have hd0 : A 1 1 = 1 := by simp [A]
    have he₁_norm : ‖e₁Spatial‖ = 1 := by simp [e₁Spatial]
    have hlcst_eq : lcst A f w =
        lcstScale 1 • (sft (fun y : SpaceTime ↦ gaussReal 1 1 y • expI3 (1 * ‖y.2‖ ^ 2)) w *
          expI3 (1 / 2)) := by
      rw [lcst_apply_of_b_ne_zero hb, sft_apply]
      let R : STA →L[ℝ] STA := (LinearMap.mulRight ℝ (expI3 (1 / 2))).toContinuousLinearMap
      have hint : Integrable (fun y : SpaceTime ↦
          expEt (-w.1 * y.1) * (gaussReal 1 1 y • expI3 (1 * ‖y.2‖ ^ 2)) *
            expI3 (-⟪y.2, w.2⟫)) := by
        refine (integrable_gaussReal one_pos one_pos).mono' ?_ (.of_forall fun y ↦ ?_)
        · have hc1 : Continuous (fun y : SpaceTime ↦ expEt (-w.1 * y.1)) :=
            continuous_expEt.comp (continuous_const.mul continuous_fst)
          have hc2 : Continuous (fun y : SpaceTime ↦
              gaussReal 1 1 y • expI3 (1 * ‖y.2‖ ^ 2)) :=
            (continuous_gaussReal 1 1).smul (continuous_expI3.comp (by fun_prop))
          have hc3 : Continuous (fun y : SpaceTime ↦ expI3 (-⟪y.2, w.2⟫)) :=
            continuous_expI3.comp (continuous_snd.inner continuous_const).neg
          exact (hc1.aestronglyMeasurable.mul hc2.aestronglyMeasurable).mul
            hc3.aestronglyMeasurable
        · rw [norm_expEt_mul_mul_expI3, norm_smul,
            Real.norm_of_nonneg (by rw [gaussReal_apply]; exact (Real.exp_pos _).le)]
          have hn1 : ‖expI3 (1 * ‖y.2‖ ^ 2)‖ = 1 := by
            have h := norm_mul_expI3 (1 * ‖y.2‖ ^ 2) (1 : STA)
            rw [show (1 : STA) * expI3 (1 * ‖y.2‖ ^ 2) = expI3 (1 * ‖y.2‖ ^ 2) from one_mul _] at h
            exact h.trans norm_one_sta
          rw [hn1, mul_one]
      have hcomm := R.integral_comp_comm hint
      change _ = lcstScale 1 • R _
      rw [← hcomm, ← integral_smul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [R, LinearMap.coe_toContinuousLinearMap', LinearMap.mulRight_apply,
        f, lcstKernel_apply, ha0, ha1, hd0, w, he₁_norm, one_pow, mul_one, div_one,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      congr 1
      simp only [mul_assoc, ← expI3_add]
      congr 2
      ring
    intro h0
    rw [hlcst_eq] at h0
    have h1 := congrArg (fun u : STA ↦ (lcstScale 1)⁻¹ • u) h0
    rw [smul_zero, smul_smul, inv_mul_cancel₀ (lcstScale_pos one_ne_zero).ne', one_smul] at h1
    have h2 := congrArg (fun u : STA ↦ u * expI3 (-(1 / 2))) h1
    rw [zero_mul, mul_assoc, ← expI3_add, add_neg_cancel, expI3_zero, mul_one] at h2
    exact sft_gaussReal_mul_expI3_ne_zero 1 w h2
  have hneq : ((A 0 0 * w.2 0) • lcst A f w - lcst A (fun x ↦ x.2 0 • f x) w) *
        ((A 0 1)⁻¹ • i₃) ≠
      ((A 1 1 * w.2 0) • lcst A f w - lcst A (fun x ↦ x.2 0 • f x) w) *
        ((A 0 1)⁻¹ • i₃) := by
    intro heq
    have hdiff : (((A 0 0 - A 1 1) * w.2 0) • lcst A f w) * ((A 0 1)⁻¹ • i₃) = 0 := by
      have h1 : ((A 0 0 * w.2 0) • lcst A f w - lcst A (fun x ↦ x.2 0 • f x) w) *
            ((A 0 1)⁻¹ • i₃) -
          ((A 1 1 * w.2 0) • lcst A f w - lcst A (fun x ↦ x.2 0 • f x) w) *
            ((A 0 1)⁻¹ • i₃) = 0 :=
        sub_eq_zero.mpr heq
      convert h1 using 1
      simp only [sub_mul, sub_smul]
      abel
    have hw2 : w.2 0 = 1 := by simp [w, e₁Spatial]
    have had : A 0 0 - A 1 1 = 1 := by simp [A]; norm_num
    have hb1 : (A 0 1)⁻¹ = 1 := by simp [A]
    rw [hw2, had, hb1, one_mul, one_smul, one_smul] at hdiff
    have h2 := congrArg (fun x ↦ x * (-i₃)) hdiff
    simp only [zero_mul, mul_assoc, mul_neg, i₃_mul_i₃, neg_neg, mul_one, neg_zero] at h2
    exact hz_ne h2
  exact ⟨hb, hf_diff, hdt, hdx, hf_int, hf_mem, hdf_t_int, hdf_x_int, htf_int, hxf_int, hf_ne,
    hderiv, hneq⟩

/-! ### 3. Lemma 4.1(2): wrong side for scaling factor $B$ (`\label{lem4.1}`, eq. `\ref{eq4.6}`) -/

/-- **Erratum 3 (`\label{lem4.1}`, Lemma 4.1(2), eq. `\ref{eq4.6}`, line 492)**:
In `arXiv:2405.10990v1`, eq. (`\ref{eq4.6}`) puts $B = (2\pi |b|)^{-3/2}$ on the left-hand side
instead of the right-hand side. For $A = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ and
$f = \mathbf{1}_{[0,1]^4}$ at $\boldsymbol{w} = 0$, the two norms are $(2\pi)^{-3} \neq 1$. -/
theorem counterexample_lem4_1_norm_scaling :
    let A : SL(2, ℝ) := ⟨!![0, 1; -1, 0], by rw [Matrix.det_fin_two]; norm_num⟩
    ∃ f : SpaceTime → STA,
      Integrable f ∧ MemLp f 2 volume ∧ f ≠ 0 ∧
        staNorm (lcstScale (A 0 1) • lcst A f 0) ≠
          staNorm (sft (fun x ↦ f x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) 0) := by
  intro A
  refine ⟨boxSignal 1 1, ?_⟩
  have hb : A 0 1 ≠ 0 := by simp [A]
  have hb_pos : 0 < A 0 1 := by simp [A]
  have hlcst0 : lcst A (boxSignal 1 1) 0 = lcstScale (A 0 1) • (1 : STA) := by
    rw [lcst_apply_of_b_ne_zero hb]
    have heq : (fun x : SpaceTime ↦
        expEt (-((0 : SpaceTime).1) * x.1) * boxSignal 1 1 x *
          lcstKernel A x.2 (0 : SpaceTime).2) =
        fun x : SpaceTime ↦ lcstScale (A 0 1) • boxSignal 1 1 x := by
      ext x
      rw [lcstKernel_apply]
      have ha0 : A 0 0 = 0 := by simp [A]
      have hd0 : A 1 1 = 0 := by simp [A]
      have ha1 : A 0 1 = 1 := by simp [A]
      rw [ha0, hd0, ha1]
      simp
    rw [heq, integral_smul, integral_boxSignal zero_le_one 1, one_pow, one_smul]
  have hsft0 : sft (fun x ↦ boxSignal 1 1 x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) 0 = 1 := by
    have hfn : (fun x : SpaceTime ↦
        boxSignal 1 1 x * expI3 (A 0 0 / (2 * A 0 1) * ‖x.2‖ ^ 2)) = boxSignal 1 1 := by
      ext x
      simp [A]
    rw [hfn, sft_apply]
    have heq : (fun x : SpaceTime ↦
        expEt (-((0 : SpaceTime).1) * x.1) * boxSignal 1 1 x *
          expI3 (-⟪x.2, (0 : SpaceTime).2⟫)) = boxSignal 1 1 := by
      ext x
      simp
    rw [heq, integral_boxSignal zero_le_one 1, one_pow, one_smul]
  refine ⟨integrable_boxSignal zero_le_one 1, memLp_boxSignal zero_le_one 1,
    boxSignal_ne_zero zero_lt_one one_ne_zero, ?_⟩
  rw [hlcst0, hsft0, ← norm_eq_staNorm, ← norm_eq_staNorm, norm_smul, norm_smul,
    Real.norm_eq_abs, norm_eq_staNorm, staNorm_one, mul_one,
    abs_of_pos (lcstScale_pos hb)]
  intro heq
  have hscale_eq : lcstScale (A 0 1) = 1 := by nlinarith [lcstScale_pos hb]
  have hpi : 2 * Real.pi * A 0 1 > 1 := by
    have ha1 : A 0 1 = 1 := by simp [A]
    rw [ha1, mul_one]
    have := Real.pi_gt_three
    linarith
  have hlt : lcstScale (A 0 1) < 1 := by
    rw [lcstScale_of_pos hb_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg hpi (by norm_num)
  linarith

/-! ### 8. Equation (25): redundant $(\csc\alpha)^{3/2}$ in FrSFT inversion -/

/-- Literal inverse FrSFT formula from eq. (`\ref{eq25}`) (line 276 of `20240509.tex`), which
keeps an extra outer $(\csc\alpha)^{3/2}$ factor alongside the $|\csc\alpha|^{3/2}$ already inside
`frKernelNeg`. -/
noncomputable def paperInvFrsft (α : ℝ) (F : SpaceTime → STA) (x : SpaceTime) : STA :=
  ((|(Real.sin α)⁻¹| ^ (3 / 2 : ℝ)) / (2 * Real.pi) ^ (4 : ℕ)) •
    ∫ w : SpaceTime, expEt (w.1 * x.1) * F w * frKernelNeg α x.2 w.2

theorem paperInvFrsft_apply (α : ℝ) (F : SpaceTime → STA) (x : SpaceTime) :
    paperInvFrsft α F x = ((|(Real.sin α)⁻¹| ^ (3 / 2 : ℝ)) / (2 * Real.pi) ^ (4 : ℕ)) •
      ∫ w : SpaceTime, expEt (w.1 * x.1) * F w * frKernelNeg α x.2 w.2 := by rfl

/-- **Erratum 8 (`\label{eq25}`, line 276)**:
in `arXiv:2405.10990v1`, eq. (`\ref{eq25}`) retains an outer $(\csc\alpha)^{3/2}$ factor in
addition to the $|\csc\alpha|^{3/2}$ normalization inside $\mathcal{K}_{-i_3}^{\alpha}$. At
$\alpha = \pi/6$ ($\sin\alpha = 1/2 > 0$) on the smooth Gaussian $f(\boldsymbol{x}) =
e^{-x_t^2 - \underline{x}^2}$, all hypotheses of FrSFT inversion hold while
`paperInvFrsft α (frsft α f) 0 = 2 ^ (3 / 2) • f 0 ≠ f 0`. -/
theorem counterexample_eq25_frsft_inversion :
    let α : ℝ := Real.pi / 6
    let f : SpaceTime → STA := fun x ↦ gaussReal 1 1 x • (1 : STA)
    0 < Real.sin α ∧ Continuous f ∧ Integrable f ∧ MemLp f 2 volume ∧
      Integrable (frsft α f) ∧
      paperInvFrsft α (frsft α f) 0 = (2 : ℝ) ^ (3 / 2 : ℝ) • f 0 ∧
      paperInvFrsft α (frsft α f) 0 ≠ f 0 := by
  intro α f
  have hsin_val : Real.sin α = 1 / 2 := Real.sin_pi_div_six
  have hsin_pos : 0 < Real.sin α := by rw [hsin_val]; norm_num
  have hsin_ne : Real.sin α ≠ 0 := hsin_pos.ne'
  have hf_cont : Continuous f :=
    (continuous_gaussReal 1 1).smul (continuous_const : Continuous fun _ : SpaceTime ↦ (1 : STA))
  have hf_int : Integrable f := integrable_gaussReal_smul one_pos one_pos (1 : STA)
  have hf_mem : MemLp f 2 volume := memLp_gaussReal_two one_pos one_pos (1 : STA)
  have hfrsft_int : Integrable (frsft α f) := by
    let c : ℝ := (Real.cos α / Real.sin α) / 2
    let S : SpaceTime → STA := fun w ↦
      sft (fun y : SpaceTime ↦ gaussReal 1 1 y • expI3 (c * ‖y.2‖ ^ 2))
        (w.1, (Real.sin α)⁻¹ • w.2)
    have hS_int : Integrable S :=
      integrable_sft_gaussReal_mul_expI3_scaled c (Real.sin α)⁻¹ (inv_ne_zero hsin_ne)
    let θ : SpaceTime → ℝ := fun w ↦ ‖w.2‖ ^ 2 * c + (2 * α - Real.pi) / 4
    have hθ_cont : Continuous θ := by dsimp only [θ]; fun_prop
    have hrew : frsft α f = fun w : SpaceTime ↦
        (|(Real.sin α)⁻¹| ^ (3 / 2 : ℝ)) • (S w * expI3 (θ w)) := by
      funext w
      rw [frsft_eq_sft_chirp hsin_ne f w]
      congr 2
      · congr 1
        funext y
        simp only [f, smul_mul_assoc, one_mul, c, mul_comm (‖y.2‖ ^ 2)]
    rw [hrew]
    refine (hS_int.norm.const_mul (|(Real.sin α)⁻¹| ^ (3 / 2 : ℝ))).mono' ?_ (.of_forall fun w ↦ ?_)
    · let R : STA →L[ℝ] STA := (LinearMap.mulRight ℝ i₃).toContinuousLinearMap
      have hasm_mul : AEStronglyMeasurable (fun w : SpaceTime ↦ S w * expI3 (θ w)) volume := by
        have hsum : (fun w : SpaceTime ↦ S w * expI3 (θ w)) =
            fun w ↦ Real.cos (θ w) • S w + Real.sin (θ w) • R (S w) := by
          funext w
          simp only [expI3_def, mul_add, mul_smul_comm, mul_one, R,
            LinearMap.coe_toContinuousLinearMap', LinearMap.mulRight_apply]
        rw [hsum]
        exact ((Real.continuous_cos.comp hθ_cont).aestronglyMeasurable.smul
            hS_int.aestronglyMeasurable).add
          ((Real.continuous_sin.comp hθ_cont).aestronglyMeasurable.smul
            (R.continuous.comp_aestronglyMeasurable hS_int.aestronglyMeasurable))
      exact hasm_mul.const_smul (|(Real.sin α)⁻¹| ^ (3 / 2 : ℝ))
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul_expI3]
  have hpaper_eq : paperInvFrsft α (frsft α f) 0 = (2 : ℝ) ^ (3 / 2 : ℝ) • f 0 := by
    have houter : (|(Real.sin α)⁻¹| ^ (3 / 2 : ℝ)) / (2 * Real.pi) ^ (4 : ℕ) =
        (|(Real.sin α)⁻¹| ^ (3 / 2 : ℝ)) * (1 / (2 * Real.pi)) ^ (4 : ℕ) := by
      ring
    rw [paperInvFrsft_apply, houter, ← smul_smul, ← invFrsft_apply,
      frsft_inversion hsin_ne hf_cont hf_int hfrsft_int 0]
    have hbase : |(Real.sin α)⁻¹| = 2 := by
      rw [hsin_val]
      norm_num
    rw [hbase]
  have hne : paperInvFrsft α (frsft α f) 0 ≠ f 0 := by
    rw [hpaper_eq]
    intro heq
    have htr := congrArg staTrace heq
    have hf0 : f 0 = 1 := by simp [f, gaussReal_apply]
    rw [hf0, map_smul, smul_eq_mul, staTrace_one, mul_one] at htr
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := Real.one_lt_rpow one_lt_two (by norm_num)
    linarith
  exact ⟨hsin_pos, hf_cont, hf_int, hf_mem, hfrsft_int, hpaper_eq, hne⟩

/-! ### 9. Definition 3 (`b = 0`): $\sqrt{d}$ vs $|d|^{3/2}$ in Plancherel -/

/-- Literal $b = 0$ LCST branch from Definition `\ref{df3}` (eq. `\ref{eq27}`, line 294 of
`20240509.tex`), carrying the 1D factor $\sqrt{|d|}$ instead of the 3D unitary scaling $|d|^{3/2}$.
-/
noncomputable def paperLcstB0 (A : SL(2, ℝ)) (f : SpaceTime → STA) (w : SpaceTime) : STA :=
  Real.sqrt |A 1 1| •
    ∫ t : ℝ, expEt (-w.1 * t) * f (t, A 1 1 • w.2) * expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2)

theorem paperLcstB0_apply (A : SL(2, ℝ)) (f : SpaceTime → STA) (w : SpaceTime) :
    paperLcstB0 A f w = Real.sqrt |A 1 1| •
      ∫ t : ℝ, expEt (-w.1 * t) * f (t, A 1 1 • w.2) *
        expI3 (A 1 0 * A 1 1 / 2 * ‖w.2‖ ^ 2) := by rfl

/-- **Erratum 9 (`\label{df3}`, line 294)**:
in `arXiv:2405.10990v1`, Definition `\ref{df3}` writes $\sqrt{d}$ in eq. (`\ref{eq27}`) for
$b = 0$ instead of the 3D spatial scaling $|d|^{3/2}$. On
$A = \begin{pmatrix} 1/2 & 0 \\ 0 & 2 \end{pmatrix} \in SL(2, \mathbb{R})$ ($b = 0, d = 2$) and
the smooth unit Gaussian $f(\boldsymbol{x}) = e^{-x_t^2 - \underline{x}^2}$, the literal formula
scales the $L^2$ norm squared by $|d|^{-2} = 1/4$, refuting Parseval/Plancherel scaling
(`\ref{thm5}`–`\ref{thm6}`). -/
theorem counterexample_eq27_b_eq_zero_plancherel :
    let A : SL(2, ℝ) := ⟨!![1 / 2, 0; 0, 2], by rw [Matrix.det_fin_two]; norm_num⟩
    let f : SpaceTime → STA := fun x ↦ gaussReal 1 1 x • (1 : STA)
    A 0 1 = 0 ∧ Continuous f ∧ Integrable f ∧ MemLp f 2 volume ∧
      ∫ w : SpaceTime, staNorm (paperLcstB0 A f w) ^ 2 =
        (1 / 4 : ℝ) * (2 * Real.pi * ∫ x : SpaceTime, staNorm (f x) ^ 2) ∧
      ∫ w : SpaceTime, staNorm (paperLcstB0 A f w) ^ 2 ≠
        2 * Real.pi * ∫ x : SpaceTime, staNorm (f x) ^ 2 := by
  intro A f
  have hb0 : A 0 1 = 0 := by simp [A]
  have hd : A 1 1 = 2 := by simp [A]
  have hf_cont : Continuous f :=
    (continuous_gaussReal 1 1).smul (continuous_const : Continuous fun _ : SpaceTime ↦ (1 : STA))
  have hf_int : Integrable f := integrable_gaussReal_smul one_pos one_pos (1 : STA)
  have hf_mem : MemLp f 2 volume := memLp_gaussReal_two one_pos one_pos (1 : STA)
  have hrel : ∀ w : SpaceTime, paperLcstB0 A f w = (1 / 2 : ℝ) • lcst A f w := by
    intro w
    rw [paperLcstB0_apply, lcst_apply_of_b_eq_zero hb0, smul_smul]
    congr 1
    have hd_abs : |A 1 1| = 2 := by rw [hd]; norm_num
    rw [hd_abs, Real.sqrt_eq_rpow]
    have hexp : (2 : ℝ) ^ (3 / 2 : ℝ) = (2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) := by
      conv_rhs => lhs; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add two_pos]
      norm_num
    rw [hexp]
    ring
  have hnorm_rel : ∀ w : SpaceTime,
      staNorm (paperLcstB0 A f w) ^ 2 = (1 / 4 : ℝ) * staNorm (lcst A f w) ^ 2 := by
    intro w
    rw [hrel w, ← norm_eq_staNorm, ← norm_eq_staNorm, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
    ring
  have hparseval : ∫ w : SpaceTime, staNorm (paperLcstB0 A f w) ^ 2 =
      (1 / 4 : ℝ) * (2 * Real.pi * ∫ x : SpaceTime, staNorm (f x) ^ 2) := by
    simp_rw [hnorm_rel, integral_const_mul, lcst_parseval A hf_int hf_mem]
  have hf_norm_pos : 0 < ∫ x : SpaceTime, staNorm (f x) ^ 2 := by
    have heq : (fun x : SpaceTime ↦ staNorm (f x) ^ 2) = fun x ↦ gaussReal 2 2 x := by
      funext x
      rw [← norm_eq_staNorm, norm_smul,
        Real.norm_of_nonneg (by rw [gaussReal_apply]; exact (Real.exp_pos _).le), norm_one_sta,
        mul_one, gaussReal_apply, gaussReal_apply, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [heq]
    have hs := sft_gaussReal two_pos two_pos (1 : STA) 0
    have hleft : sft (fun x : SpaceTime ↦ gaussReal 2 2 x • (1 : STA)) 0 =
        (∫ x : SpaceTime, gaussReal 2 2 x) • (1 : STA) := by
      rw [sft_apply]
      have hrew : (fun x : SpaceTime ↦
            expEt (-((0 : SpaceTime).1) * x.1) * (gaussReal 2 2 x • (1 : STA)) *
              expI3 (-⟪x.2, (0 : SpaceTime).2⟫)) = fun x ↦ gaussReal 2 2 x • (1 : STA) := by
        funext x; simp
      rw [hrew, integral_smul_const]
    have h0 : gaussReal (1 / (4 * 2)) (1 / (4 * 2)) 0 = 1 := by simp [gaussReal_apply]
    rw [hleft, h0, mul_one] at hs
    have htr := congrArg staTrace hs
    simp only [map_smul, smul_eq_mul, staTrace_one, mul_one] at htr
    rw [htr, ← Real.rpow_add (div_pos Real.pi_pos two_pos)]
    norm_num
    positivity
  have hne : ∫ w : SpaceTime, staNorm (paperLcstB0 A f w) ^ 2 ≠
      2 * Real.pi * ∫ x : SpaceTime, staNorm (f x) ^ 2 := by
    rw [hparseval]
    have hpos : 0 < 2 * Real.pi * ∫ x : SpaceTime, staNorm (f x) ^ 2 :=
      mul_pos Real.two_pi_pos hf_norm_pos
    linarith
  exact ⟨hb0, hf_cont, hf_int, hf_mem, hparseval, hne⟩

end Papers.arxiv_2405_10990
