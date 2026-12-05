module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Pedro Pérez-Aros,
   Emilio Vilches, "A Newton-Like Dynamical System for Nonsmooth and Nonconvex Optimization",
   arXiv:2412.05952, https://arxiv.org/abs/2412.05952. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05952.WeakLimits

import Papers.arxiv_2412_05952.Asymptotics
import PaperLib.Analysis.Convolution.HolderMollifier
import PaperLib.Analysis.Variational.WeakStarCompactness
import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Local Existence of Energetic Solutions (`arXiv:2412.05952`, Claims 1–7)

Local existence of an energetic extended solution to the Newton-like dynamical system from
*A Newton-Like Dynamical System for Nonsmooth and Nonconvex Optimization* (`arXiv:2412.05952`,
Appendix B, Claims 1–7 of Theorem `main_theorem_prox_reg`), proved under standard Lean axioms:
- existence of a Clarke subgradient point near `x₀` (`exists_mem_innerErealClarkeSubdiff_near`);
- uniform horizon lower bound for Moreau–mollified approximate solutions (Claim 1);
- uniform Hölder and `L²` a priori estimates (Claim 2), Arzelà–Ascoli and weak `L²` extraction
  (Claim 3), integral-equation and subdifferential-inclusion passage (Claims 4–5);
- absolute continuity of `φ ∘ x` (Claim 6) and the energetic descent inequality (Claim 7),
  packaged in `exists_local_energetic_extSol`.
-/

public section

namespace Papers.arxiv_2412_05952

open Filter MeasureTheory Metric Set Topology VariationalAnalysis
open scoped NNReal InnerProductSpace

private lemma le_toReal_of_coe_le {a : ℝ} {b : EReal} (ht : b ≠ ⊤) (hb : b ≠ ⊥)
    (h : (a : EReal) ≤ b) : a ≤ b.toReal :=
  EReal.coe_le_coe_iff.1 (by rwa [EReal.coe_toReal ht hb])

private lemma continuousOn_memLp_two_aux {F : Type*} [NormedAddCommGroup F]
    {a b : ℝ} {f : ℝ → F} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Icc a b)) := by
  have : Fact (volume (Icc a b) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) M
    (ae_restrict_of_forall_mem measurableSet_Icc hM)

private lemma norm_toLp_const_Icc {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 ≤ c) :
    have : Fact (volume (Icc (0 : ℝ) β) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    ‖(memLp_const c (μ := volume.restrict (Icc (0 : ℝ) β)) (p := 2)).toLp _‖ =
      c * Real.sqrt β := by
  have : Fact (volume (Icc (0 : ℝ) β) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  let g := (memLp_const c (μ := volume.restrict (Icc (0 : ℝ) β)) (p := 2)).toLp _
  have hsq : ‖g‖ ^ 2 = (c * Real.sqrt β) ^ 2 := by
    have heq : ∫ a in Icc (0 : ℝ) β, ⟪(g : ℝ → ℝ) a, c⟫_ℝ = ∫ _ in Icc (0 : ℝ) β, c * c :=
      integral_congr_ae ((memLp_const c).coeFn_toLp.mono fun a hr ↦ by
        change ⟪(g : ℝ → ℝ) a, c⟫_ℝ = c * c
        rw [show (g : ℝ → ℝ) a = c from hr, RCLike.inner_apply, conj_trivial])
    rw [← real_inner_self_eq_norm_sq, L2.inner_toLp g (memLp_const c), heq,
      integral_const, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hβ, smul_eq_mul, mul_pow, Real.sq_sqrt hβ]
    ring
  nlinarith [norm_nonneg g, mul_nonneg hc (Real.sqrt_nonneg β)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Near any point `x₀` where a lower semicontinuous proper-below function `φ₁ : E → EReal` is
finite and bounded below on `closedBall x₀ r` (`r > 0`), there exists `(xBar, yBar)` with
`‖xBar - x₀‖ < r` and `yBar ∈ ∂φ₁(xBar)`. -/
theorem exists_mem_innerErealClarkeSubdiff_near {φ₁ : E → EReal} {x₀ : E} {r m₁ : ℝ}
    (hbot : ∀ z, φ₁ z ≠ ⊥) (hlsc₁ : LowerSemicontinuous φ₁) (hx₀_top : φ₁ x₀ ≠ ⊤)
    (hr : 0 < r) (hm₁ : ∀ z ∈ closedBall x₀ r, (m₁ : EReal) ≤ φ₁ z) :
    ∃ xBar yBar : E, ‖xBar - x₀‖ < r ∧ yBar ∈ innerErealClarkeSubdiff φ₁ xBar := by
  have hm₁_le := le_toReal_of_coe_le hx₀_top (hbot x₀) (hm₁ x₀ (mem_closedBall_self hr.le))
  set μ : ℝ := r ^ 2 / (4 * ((φ₁ x₀).toReal - m₁ + 1)); have hμ : 0 < μ := by positivity
  let q : E → ℝ := fun z ↦ (1 / (2 * μ)) * ‖z - x₀‖ ^ 2
  let g : E → EReal := fun z ↦ φ₁ z + (q z : EReal)
  obtain ⟨xBar, hxBar_cb, hxBar_min⟩ := (show LowerSemicontinuousOn g (closedBall x₀ r) from
    fun z _ ↦ (lowerSemicontinuousAt_add_continuousAt_coe (hlsc₁ z)
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousAt
      hbot).lowerSemicontinuousWithinAt _).exists_isMinOn
    ⟨x₀, mem_closedBall_self hr.le⟩ (isCompact_closedBall x₀ r)
  have hxBar_le : g xBar ≤ φ₁ x₀ := by simpa [g, q] using hxBar_min (mem_closedBall_self hr.le)
  have hxBar_top : φ₁ xBar ≠ ⊤ := fun htop ↦ hx₀_top <| top_le_iff.1 <| by
    simpa only [g, htop, EReal.top_add_coe] using hxBar_le
  have hineq : (φ₁ xBar).toReal + q xBar ≤ (φ₁ x₀).toReal := EReal.coe_le_coe_iff.1 <| by
    rwa [EReal.coe_add, EReal.coe_toReal hxBar_top (hbot xBar),
      EReal.coe_toReal hx₀_top (hbot x₀)]
  have hm₁_bar := le_toReal_of_coe_le hxBar_top (hbot xBar) (hm₁ xBar hxBar_cb)
  have hnorm : ‖xBar - x₀‖ < r := by
    have h2 : ‖xBar - x₀‖ ^ 2 ≤ 2 * μ * ((φ₁ x₀).toReal - m₁) := by
      have h := mul_le_mul_of_nonneg_left (show q xBar ≤ (φ₁ x₀).toReal - m₁ by linarith)
        (by positivity : 0 ≤ 2 * μ)
      dsimp [q] at h; rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at h
    have h3 : 2 * μ * ((φ₁ x₀).toReal - m₁ + 1) = r ^ 2 / 2 := by dsimp [μ]; field_simp; ring
    nlinarith [sq_pos_of_pos hr, norm_nonneg (xBar - x₀)]
  have hq_fd : HasFDerivAt q (innerSL ℝ (μ⁻¹ • (xBar - x₀))) xBar := by
    refine (((hasStrictFDerivAt_norm_sq (xBar - x₀)).comp xBar
      ((hasStrictFDerivAt_id xBar).sub_const x₀)).const_mul
        (1 / (2 * μ))).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hμ.ne']
  have hsub := (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hq_fd).1 <|
    zero_mem_frechetSubdiff_of_isLocalMin
      (EReal.add_ne_bot_iff.2 ⟨hbot xBar, EReal.coe_ne_bot _⟩)
      (EReal.add_ne_top hxBar_top (EReal.coe_ne_top _))
      (eventually_of_mem (isOpen_ball.mem_nhds (mem_ball.2 (by rwa [dist_eq_norm])))
        fun _ hz ↦ hxBar_min (ball_subset_closedBall hz))
  refine ⟨xBar, μ⁻¹ • (x₀ - xBar), hnorm, innerFrechetSubdiff_subset_innerErealClarkeSubdiff φ₁
    xBar (mem_innerFrechetSubdiff_iff.2 ?_)⟩
  convert hsub using 1; ext v; simp only [sub_apply, zero_apply, innerSL_apply_apply,
    real_inner_smul_left, ← neg_sub xBar x₀, inner_neg_left]; ring

private lemma gradient_add_of_diff {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun z ↦ f z + g z) x = gradient f x + gradient g x :=
  (hasGradientAt_iff_hasFDerivAt.2 <| by
    rw [map_add]
    exact (hasGradientAt_iff_hasFDerivAt.1 hf.hasGradientAt).add
      (hasGradientAt_iff_hasFDerivAt.1 hg.hasGradientAt)).gradient

private lemma isC1PlusAt_add {f g : E → ℝ} {x : E}
    (hf : IsC1PlusAt f x) (hg : IsC1PlusAt g x) : IsC1PlusAt (fun z ↦ f z + g z) x := by
  obtain ⟨hf_d, Lf, Uf, hUf, hLipf⟩ := isC1PlusAt_iff.1 hf
  obtain ⟨hg_d, Lg, Ug, hUg, hLipg⟩ := isC1PlusAt_iff.1 hg
  refine isC1PlusAt_iff.2 ⟨hf_d.and hg_d |>.mono fun _ h ↦ h.1.add h.2, Lf + Lg,
    {y | DifferentiableAt ℝ f y} ∩ {y | DifferentiableAt ℝ g y} ∩ (Uf ∩ Ug),
    inter_mem (inter_mem hf_d hg_d) (inter_mem hUf hUg),
    LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  rw [gradient_add_of_diff hy₁.1.1 hy₁.1.2, gradient_add_of_diff hy₂.1.1 hy₂.1.2, dist_eq_norm,
    show gradient f y₁ + gradient g y₁ - (gradient f y₂ + gradient g y₂) =
      (gradient f y₁ - gradient f y₂) + (gradient g y₁ - gradient g y₂) by abel]
  have h1 := hLipf.dist_le_mul y₁ hy₁.2.1 y₂ hy₂.2.1
  have h2 := hLipg.dist_le_mul y₁ hy₁.2.2 y₂ hy₂.2.2
  rw [dist_eq_norm] at h1 h2; exact (norm_add_le _ _).trans (by push_cast; linarith)

private lemma clarkeGradSubdiff_eq_singleton_of_isC1PlusAt {f : E → ℝ} {x : E}
    (hf : IsC1PlusAt f x) : clarkeGradSubdiff f x = {gradient f x} :=
  let ⟨hdiff, _, _, hU, hLip⟩ := isC1PlusAt_iff.1 hf
  HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt
    (hdiff.mono fun _ hy ↦ hy.hasGradientAt.hasFDerivAt)
    ((hLip.continuousOn.continuousWithinAt (mem_of_mem_nhds hU)).continuousAt hU)

private lemma innerErealClarkeSubdiff_coe_eq_singleton_of_isC1PlusAt {f : E → ℝ} {x : E}
    (hf : IsC1PlusAt f x) : innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) x = {gradient f x} :=
  (innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff
    (locallyLipschitzAt_iff_isLocallyLipschitzAt.1 hf.contDiffAt.locallyLipschitzAt)).trans
    (clarkeGradSubdiff_eq_singleton_of_isC1PlusAt hf)

private lemma continuousOn_gradient_of_isC1PlusOn {f : E → ℝ} {U : Set E}
    (hf : IsC1PlusOn f U) : ContinuousOn (gradient f) U := fun x hx ↦
  let ⟨_, _, _, hV, hLip⟩ := isC1PlusAt_iff.1 (isC1PlusOn_iff.1 hf x hx)
  ((hLip.continuousOn.continuousWithinAt (mem_of_mem_nhds hV)).continuousAt hV).continuousWithinAt

private lemma lipschitzWith_radialMollification_aux [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith L (radialMollification normalizedRadialBump δ g) := by
  have hmr := rescaledMollifier_nonneg hδ.le (normalizedRadialBump_nonneg (E := E))
  have hint := fun x ↦ integrable_mul_rescaledMollifier_of_locallyIntegrable hδ
    (contDiff_normalizedRadialBump (E := E) (n := 0)).continuous
    (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm) hg.continuous.locallyIntegrable x
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, radialMollification_apply, radialMollification_apply,
    ← integral_sub (hint x₁) (hint x₂), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((integrable_rescaledMollifier hδ integrable_normalizedRadialBump).const_mul
      ((L : ℝ) * dist x₁ x₂)) (Eventually.of_forall fun y ↦ ?_)).trans_eq (by
      rw [integral_const_mul, integral_rescaledMollifier hδ, integral_normalizedRadialBump,
        mul_one])
  dsimp only; rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hmr y)]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq, dist_eq_norm,
    sub_sub_sub_cancel_right] using hg.dist_le_mul (x₁ - y) (x₂ - y)) (hmr y)

private lemma norm_gradient_radialMollification_le_aux [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {δ : ℝ} (hδ : 0 < δ) (z : E) :
    ‖gradient (radialMollification normalizedRadialBump δ g) z‖ ≤ L := by
  have hcd := contDiff_radialMollification (n := 1) hδ (fun _ ↦
    normalizedRadialBump_eq_zero_of_one_le_norm) contDiff_normalizedRadialBump
    hg.continuous.locallyIntegrable
  rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E),
    ← ((hcd.differentiable one_ne_zero z).hasGradientAt.hasFDerivAt).fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_radialMollification_aux hg hδ)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma intervalIntegrable_of_memLp {a b s t : ℝ} (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) {g : ℝ → E} (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    IntervalIntegrable g volume s t :=
  have : Fact (volume (Icc a b) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 <|
    (hg.integrable (by norm_num)).mono_measure
      (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs ht)) le_rfl)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma intervalIntegrable_norm_sq_of_memLp {a b s t : ℝ} (hs : a ≤ s) (hst : s ≤ t)
    (ht : t ≤ b) {g : ℝ → E} (hg : MemLp g 2 (volume.restrict (Icc a b))) :
    IntervalIntegrable (fun τ ↦ ‖g τ‖ ^ 2) volume s t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 <|
    ((hg.integrable_norm_rpow (by norm_num) (by norm_num)).congr (Eventually.of_forall fun _ ↦ by
      simp)).mono_measure (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs ht))
        le_rfl)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma norm_toLp_le_of_ae_le {μ : Measure ℝ} {f : ℝ → E} {g : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (h : ∀ᵐ t ∂μ, ‖f t‖ ≤ g t) :
    ‖hf.toLp f‖ ≤ ‖hg.toLp g‖ :=
  (Lp.norm_toLp f hf).trans_le <|
    (ENNReal.toReal_mono hg.eLpNorm_lt_top.ne
      (eLpNorm_mono_ae_real hf.aestronglyMeasurable h)).trans_eq (Lp.norm_toLp g hg).symm

private lemma norm_sub_le_sqrt_mul_sqrt_integral_aux {x : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hx_ac : ODE.IsAbsolutelyContinuousOn x a b)
    (hdx_lp : MemLp (deriv x) 2 (volume.restrict (Icc a b))) :
    ‖x b - x a‖ ≤ Real.sqrt (b - a) * Real.sqrt (∫ τ in a..b, ‖deriv x τ‖ ^ 2) := by
  rcases hab.eq_or_lt with rfl | hlt; · simp
  have hba : 0 < b - a := sub_pos.2 hlt
  set I₁ : ℝ := ∫ τ in a..b, ‖deriv x τ‖; set I₂ : ℝ := ∫ τ in a..b, ‖deriv x τ‖ ^ 2
  set α : ℝ := I₁ / (b - a); have hnn := intervalIntegral.integral_nonneg (μ := volume) hab
    fun τ _ ↦ sq_nonneg (α - ‖deriv x τ‖)
  rw [show (fun τ ↦ (α - ‖deriv x τ‖) ^ 2) =
      fun τ ↦ (α ^ 2 - (2 * α) * ‖deriv x τ‖) + ‖deriv x τ‖ ^ 2 by ext τ; ring,
    intervalIntegral.integral_add
      (intervalIntegrable_const.sub ((hx_ac.intervalIntegrable_deriv hab).norm.const_mul _))
      (intervalIntegrable_norm_sq_of_memLp le_rfl hab le_rfl hdx_lp),
    intervalIntegral.integral_sub intervalIntegrable_const
      ((hx_ac.intervalIntegrable_deriv hab).norm.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hnn
  have hI₁_sq : I₁ ^ 2 ≤ (b - a) * I₂ := by
    have : α ^ 2 * (b - a) - 2 * α * I₁ = -(I₁ ^ 2 / (b - a)) := by
      dsimp [α]; field_simp [hba.ne']; ring
    exact ((div_le_iff₀ hba).1 (by linarith)).trans_eq (mul_comm I₂ (b - a))
  refine (hx_ac.integral_deriv_eq_sub hab ▸
    intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  rw [← Real.sqrt_mul hba.le, ← Real.sqrt_sq
    (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)]
  exact Real.sqrt_le_sqrt hI₁_sq

omit [FiniteDimensional ℝ E] in
private lemma tendsto_intervalIntegral_inner_of_weak_L2 {β s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htβ : t ≤ β) {u_seq : ℕ → ℝ → E} {u φ : ℝ → E}
    (hu_mem : ∀ n, MemLp (u_seq n) 2 (volume.restrict (Icc 0 β)))
    (hu_lim : MemLp u 2 (volume.restrict (Icc 0 β)))
    (hφ : MemLp φ 2 (volume.restrict (Icc 0 β)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 2 (volume.restrict (Icc 0 β)))
      ((hu_mem n).toLp (u_seq n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 2 (volume.restrict (Icc 0 β))) (hu_lim.toLp u)))) :
    Tendsto (fun n ↦ ∫ τ in s..t, ⟪u_seq n τ, φ τ⟫_ℝ) atTop (𝓝 (∫ τ in s..t, ⟪u τ, φ τ⟫_ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 β)
  have hφ_ind := hφ.indicator (s := Ioc s t) measurableSet_Ioc.nullMeasurableSet
  have heval := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak)
    (innerSL ℝ (hφ_ind.toLp _))
  have hrew : ∀ (g : ℝ → E) (hg : MemLp g 2 μ),
      innerSL ℝ (hφ_ind.toLp _) (hg.toLp g) = ∫ τ in s..t, ⟪g τ, φ τ⟫_ℝ := fun g hg ↦ by
    change ⟪hφ_ind.toLp _, hg.toLp g⟫_ℝ = _
    have h1 : ∫ τ, ⟪(hφ_ind.toLp _) τ, g τ⟫_ℝ ∂μ =
        ∫ τ, (Ioc s t).indicator (fun r ↦ ⟪g r, φ r⟫_ℝ) τ ∂μ := integral_congr_ae <|
      hφ_ind.coeFn_toLp.mono fun τ hτ ↦ by
        dsimp only; rw [hτ, real_inner_comm]; by_cases hmem : τ ∈ Ioc s t <;> simp [hmem]
    rw [L2.inner_toLp _ hg, intervalIntegral.integral_of_le hst, h1,
      integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs htβ))]
  rw [hrew u hu_lim] at heval; exact heval.congr fun n ↦ hrew (u_seq n) (hu_mem n)

private lemma tendsto_intervalIntegral_of_weak_L2 {β s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htβ : t ≤ β) {u_seq : ℕ → ℝ → E} {u : ℝ → E}
    (hu_mem : ∀ n, MemLp (u_seq n) 2 (volume.restrict (Icc 0 β)))
    (hu_lim : MemLp u 2 (volume.restrict (Icc 0 β)))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 2 (volume.restrict (Icc 0 β)))
      ((hu_mem n).toLp (u_seq n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 2 (volume.restrict (Icc 0 β))) (hu_lim.toLp u)))) :
    Tendsto (fun n ↦ ∫ τ in s..t, u_seq n τ) atTop (𝓝 (∫ τ in s..t, u τ)) := by
  have : Fact (volume (Icc (0 : ℝ) β) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  let b := stdOrthonormalBasis ℝ E
  have hcoord : ∀ i, Tendsto (fun n ↦ ⟪b i, ∫ τ in s..t, u_seq n τ⟫_ℝ) atTop
      (𝓝 ⟪b i, ∫ τ in s..t, u τ⟫_ℝ) := fun i ↦ by
    have hrew : ∀ (g : ℝ → E) (hg : MemLp g 2 (volume.restrict (Icc 0 β))),
        ⟪b i, ∫ τ in s..t, g τ⟫_ℝ = ∫ τ in s..t, ⟪g τ, b i⟫_ℝ := fun g hg ↦ by
      simpa only [innerSL_apply_apply, real_inner_comm (b i)] using
        ((innerSL ℝ (b i)).intervalIntegral_comp_comm
          (intervalIntegrable_of_memLp hs hst htβ hg)).symm
    rw [hrew u hu_lim]
    exact (tendsto_intervalIntegral_inner_of_weak_L2 hs hst htβ hu_mem hu_lim (memLp_const (b i))
      hweak).congr fun n ↦ (hrew (u_seq n) (hu_mem n)).symm
  have hsum : ∀ F : Finset (Fin (Module.finrank ℝ E)),
      Tendsto (fun n ↦ ∑ i ∈ F, ⟪b i, ∫ τ in s..t, u_seq n τ⟫_ℝ • b i) atTop
        (𝓝 (∑ i ∈ F, ⟪b i, ∫ τ in s..t, u τ⟫_ℝ • b i)) := fun F ↦ by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F ha ih => simp_rw [Finset.sum_insert ha]; exact ((hcoord a).smul_const _).add ih
  simpa only [b.sum_repr'] using hsum Finset.univ

private lemma local_smooth_sol_in_open {φ₁_s φ₂_s : E → ℝ} {F : E → E} {U : Set E}
    {z₀ : E} {ρ : ℝ} (hρ : 0 < ρ) (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (hφ₁ : IsC1PlusOn φ₁_s U) (hφ₂ : IsC1PlusOn φ₂_s U)
    (hF_lip : IsLocallyLipschitzOn F U) (hF_ld : IsLowerDefiniteOn F U ρ) :
    ∃ T₁ > (0 : ℝ), ∃ y : ℝ → E, y 0 = z₀ ∧ ODE.IsAbsolutelyContinuousOn y 0 T₁ ∧
      (∀ s ∈ Icc (0 : ℝ) T₁, y s ∈ U) ∧ ∀ s ∈ Icc (0 : ℝ) T₁,
        F (y s) = F z₀ - ∫ r in (0 : ℝ)..s, (gradient φ₁_s (y r) + gradient φ₂_s (y r)) := by
  obtain ⟨T, hT, y, hy0, hy_ac, hy_int, _, _, _⟩ := lemma_local_solution hρ
    ⟨U, hU.mem_nhds hz₀, hF_lip⟩ ⟨U, hU.mem_nhds hz₀, hF_ld⟩
    (isC1PlusAt_add (isC1PlusOn_iff.1 hφ₁ z₀ hz₀) (isC1PlusOn_iff.1 hφ₂ z₀ hz₀))
  obtain ⟨δ, hδ, hδ_sub⟩ := mem_nhdsWithin_iff.1 <|
    (hy_ac.continuousOn hT.le).continuousWithinAt ⟨le_rfl, hT.le⟩ (hU.mem_nhds (hy0.symm ▸ hz₀))
  set T₁ : ℝ := min T (δ / 2); have hT₁ : 0 < T₁ := lt_min hT (half_pos hδ)
  have hy_U : ∀ t ∈ Icc (0 : ℝ) T₁, y t ∈ U := fun t ht ↦ hδ_sub ⟨by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ)),
    ⟨ht.1, ht.2.trans (min_le_left _ _)⟩⟩
  refine ⟨T₁, hT₁, y, hy0, hy_ac.mono le_rfl hT₁.le (min_le_left _ _), hy_U, fun t ht ↦ ?_⟩
  rw [hy_int t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩]; congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs; have hs_U := hy_U s ⟨hs.1, hs.2.trans ht.2⟩
  exact gradient_add_of_diff (isC1PlusAt_iff.1 (isC1PlusOn_iff.1 hφ₁ _ hs_U)).1.self_of_nhds
    (isC1PlusAt_iff.1 (isC1PlusOn_iff.1 hφ₂ _ hs_U)).1.self_of_nhds

private lemma mk_smooth_extSol_aux {φ₁_s φ₂_s : E → ℝ} {F : E → E} {U : Set E} {x₀ : E} {ρ b : ℝ}
    {x v w : ℝ → E} (hρ : 0 < ρ) (hb : 0 < b)
    (hφ₁ : IsC1PlusOn φ₁_s U) (hφ₂ : IsC1PlusOn φ₂_s U)
    (hF_lip : IsLocallyLipschitzOn F U) (hF_ld : IsLowerDefiniteOn F U ρ)
    (hx_U : ∀ t ∈ Icc (0 : ℝ) b, x t ∈ U) (hx0 : x 0 = x₀)
    (hx_ac : ODE.IsAbsolutelyContinuousOn x 0 b)
    (hvw_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 b)),
      v t = gradient φ₁_s (x t) ∧ w t = gradient φ₂_s (x t))
    (hF_eq : ∀ t ∈ Icc (0 : ℝ) b, F (x t) = F x₀ - ∫ r in (0 : ℝ)..t, (v r + w r)) :
    (⟨x, v, w, (b : EReal)⟩ : ExtSol E) ∈
      extSolSet (fun z ↦ (φ₁_s z : EReal)) φ₂_s F U x₀ ρ := by
  let φ_s : E → ℝ := fun z ↦ φ₁_s z + φ₂_s z
  have hv_lp : MemLp v 2 (volume.restrict (Icc 0 b)) :=
    (continuousOn_memLp_two_aux ((continuousOn_gradient_of_isC1PlusOn hφ₁).comp
      (hx_ac.continuousOn hb.le) hx_U)).ae_eq (hvw_ae.mono fun _ h ↦ h.1.symm)
  have hw_lp : MemLp w 2 (volume.restrict (Icc 0 b)) :=
    (continuousOn_memLp_two_aux ((continuousOn_gradient_of_isC1PlusOn hφ₂).comp
      (hx_ac.continuousOn hb.le) hx_U)).ae_eq (hvw_ae.mono fun _ h ↦ h.2.symm)
  have hgd_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 b)),
      -(v t + w t) ∈ graphicalDerivSingle F (x t) (deriv x t) := by
    filter_upwards [lemma_cotingent_lips_Icc hF_lip hb.le hx_ac hx_U,
      ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hb.le
        (intervalIntegrable_of_memLp le_rfl hb.le le_rfl (hv_lp.add hw_lp).neg)
        (fun t ht ↦ by simp only [Function.comp_apply, hx0, hF_eq t ht,
          intervalIntegral.integral_neg, sub_eq_add_neg] : ∀ t ∈ Icc (0 : ℝ) b,
          (F ∘ x) t = (F ∘ x) 0 + ∫ r in (0 : ℝ)..t, -(v r + w r))] with t ht_cot ht_der
    rw [graphicalDerivSingle_def, ht_cot, ht_der.deriv]; exact mem_singleton _
  have hdx_lp : MemLp (deriv x) 2 (volume.restrict (Icc 0 b)) := by
    refine ((hv_lp.add hw_lp).const_smul ρ⁻¹).of_le (by
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).1
        (hx_ac.intervalIntegrable_deriv hb.le)).aestronglyMeasurable) ?_
    filter_upwards [hgd_ae, ae_restrict_mem measurableSet_Icc] with t hgd ht
    have hld_t := (isLowerDefiniteOn_iff.1 hF_ld) (x t) (hx_U t ht) (deriv x t) _ hgd
    have hcs := norm_neg (v t + w t) ▸ real_inner_le_norm (-(v t + w t)) (deriv x t)
    change ‖deriv x t‖ ≤ ‖ρ⁻¹ • (v t + w t)‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]; by_cases h0 : deriv x t = 0
    · rw [h0, norm_zero]; positivity
    · exact (le_inv_mul_iff₀ hρ).2 (by nlinarith [norm_pos_iff.2 h0])
  have hV_ac : ODE.IsAbsolutelyContinuousOn (φ_s ∘ x) 0 b :=
    isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn (isLocallyLipschitzOn_iff.2 fun z hz ↦
      locallyLipschitzAt_iff.1 (isC1PlusAt_add (isC1PlusOn_iff.1 hφ₁ z hz)
        (isC1PlusOn_iff.1 hφ₂ z hz)).contDiffAt.locallyLipschitzAt) hb.le hx_ac hx_U
  have hae_desc : ∀ᵐ r ∂(volume.restrict (Icc 0 b)),
      ρ * ‖deriv x r‖ ^ 2 ≤ -deriv (φ_s ∘ x) r := by
    filter_upwards [hgd_ae, hvw_ae, hx_ac.ae_hasDerivAt_deriv hb.le,
      ae_restrict_mem measurableSet_Icc] with r hgd ⟨hvr, hwr⟩ hdx_r hr
    have hφ₁_d := (isC1PlusAt_iff.1 (isC1PlusOn_iff.1 hφ₁ _ (hx_U r hr))).1.self_of_nhds
    have hφ₂_d := (isC1PlusAt_iff.1 (isC1PlusOn_iff.1 hφ₂ _ (hx_U r hr))).1.self_of_nhds
    have hder : deriv (φ_s ∘ x) r = ⟪v r + w r, deriv x r⟫_ℝ := by
      change deriv ((φ₁_s + φ₂_s) ∘ x) r = _
      rw [((hφ₁_d.add hφ₂_d).hasGradientAt.hasFDerivAt.comp_hasDerivAt r hdx_r).deriv]
      dsimp only [Pi.add_def]
      rw [gradient_add_of_diff hφ₁_d hφ₂_d, hvr, hwr, InnerProductSpace.toDual_apply_apply]
    rw [hder, ← inner_neg_left]
    exact (isLowerDefiniteOn_iff.1 hF_ld) (x r) (hx_U r hr) (deriv x r) _ hgd
  refine mem_extSolSet_iff.2 ⟨EReal.coe_pos.2 hb,
    fun t ht hlt ↦ hx_U t ⟨ht, (EReal.coe_lt_coe_iff.1 hlt).le⟩, hx0,
    fun c hc hlt ↦ hx_ac.mono le_rfl hc (EReal.coe_lt_coe_iff.1 hlt).le,
    fun _ _ _ ↦ ⟨objFun_ne_bot (EReal.coe_ne_bot _), objFun_ne_top_iff.2 (EReal.coe_ne_top _)⟩,
    fun c hc hlt ↦ (by ext t; simp [objFun_apply, ← EReal.coe_add, φ_s] :
      (fun t ↦ (objFun (fun z ↦ (φ₁_s z : EReal)) φ₂_s (x t)).toReal) = φ_s ∘ x) ▸
      hV_ac.mono le_rfl hc (EReal.coe_lt_coe_iff.1 hlt).le,
    fun c _ hlt ↦ let hsub := Icc_subset_Icc (le_refl (0 : ℝ)) (EReal.coe_lt_coe_iff.1 hlt).le
      ⟨hv_lp.mono_measure (Measure.restrict_mono hsub le_rfl),
       hw_lp.mono_measure (Measure.restrict_mono hsub le_rfl),
       hdx_lp.mono_measure (Measure.restrict_mono hsub le_rfl)⟩,
    fun c _ hlt ↦ by
      have hsub := Icc_subset_Icc (le_refl (0 : ℝ)) (EReal.coe_lt_coe_iff.1 hlt).le
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hvw_ae,
        ae_restrict_mem measurableSet_Icc] with t ⟨hvt, hwt⟩ ht
      rw [hvt, hwt, innerErealClarkeSubdiff_coe_eq_singleton_of_isC1PlusAt
          (isC1PlusOn_iff.1 hφ₁ _ (hx_U t (hsub ht))),
        clarkeGradSubdiff_eq_singleton_of_isC1PlusAt (isC1PlusOn_iff.1 hφ₂ _ (hx_U t (hsub ht)))]
      exact ⟨mem_singleton _, mem_singleton _⟩,
    fun t ht hlt ↦ hF_eq t ⟨ht, (EReal.coe_lt_coe_iff.1 hlt).le⟩,
    fun s t hs hst hlt ↦ by
      have ht := (EReal.coe_lt_coe_iff.1 hlt).le; have hVs := hV_ac.mono hs hst ht
      have hle := integral_mono_ae (((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1
          (intervalIntegrable_norm_sq_of_memLp hs hst ht hdx_lp)).const_mul ρ)
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1
          (hVs.intervalIntegrable_deriv hst)).neg) (ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs ht)) hae_desc)
      rw [← intervalIntegral.integral_of_le hst, intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_of_le hst, show (∫ r in s..t, (-deriv (φ_s ∘ x)) r) =
          -(∫ r in s..t, deriv (φ_s ∘ x) r) from intervalIntegral.integral_neg,
        hVs.integral_deriv_eq_sub hst] at hle
      simp only [objFun_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
      dsimp [φ_s, Function.comp_def] at hle; linarith⟩

private lemma extSol_smooth_ae_eq {φ₁_s φ₂_s : E → ℝ} {F : E → E}
    {U : Set E} {x₀ : E} {ρ : ℝ} {e : ExtSol E}
    (hφ₁ : IsC1PlusOn φ₁_s U) (hφ₂ : IsC1PlusOn φ₂_s U) (hF_lip : IsLocallyLipschitzOn F U)
    (he : e ∈ extSolSet (fun z ↦ (φ₁_s z : EReal)) φ₂_s F U x₀ ρ)
    {b : ℝ} (hb : 0 ≤ b) (hbt : (b : EReal) < e.tau) :
    (∀ᵐ t ∂(volume.restrict (Icc 0 b)), e.v t = gradient φ₁_s (e.x t) ∧
      e.w t = gradient φ₂_s (e.x t)) ∧
    (∀ᵐ t ∂(volume.restrict (Icc 0 b)),
      -(e.v t + e.w t) ∈ graphicalDerivSingle F (e.x t) (deriv e.x t)) := by
  have hmem := mem_extSolSet_iff.1 he; have hlp := hmem.2.2.2.2.2.2.1 b hb hbt; refine ⟨?_, ?_⟩
  · filter_upwards [hmem.2.2.2.2.2.2.2.1 b hb hbt, ae_restrict_mem measurableSet_Icc] with
      t ⟨hv_t, hw_t⟩ ht
    have ht_U := hmem.2.1 t ht.1 ((EReal.coe_le_coe_iff.2 ht.2).trans_lt hbt)
    rw [innerErealClarkeSubdiff_coe_eq_singleton_of_isC1PlusAt
      (isC1PlusOn_iff.1 hφ₁ _ ht_U)] at hv_t
    rw [clarkeGradSubdiff_eq_singleton_of_isC1PlusAt (isC1PlusOn_iff.1 hφ₂ _ ht_U)] at hw_t
    exact ⟨mem_singleton_iff.1 hv_t, mem_singleton_iff.1 hw_t⟩
  · filter_upwards [lemma_cotingent_lips_Icc hF_lip hb (hmem.2.2.2.1 b hb hbt) fun t ht ↦
        hmem.2.1 t ht.1 ((EReal.coe_le_coe_iff.2 ht.2).trans_lt hbt),
      ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hb
        (intervalIntegrable_of_memLp le_rfl hb le_rfl (hlp.1.add hlp.2.1).neg)
        (fun t ht ↦ by simp only [Function.comp_apply, hmem.2.2.1,
          hmem.2.2.2.2.2.2.2.2.1 t ht.1 ((EReal.coe_le_coe_iff.2 ht.2).trans_lt hbt),
          intervalIntegral.integral_neg, sub_eq_add_neg] : ∀ t ∈ Icc (0 : ℝ) b,
          (F ∘ e.x) t = (F ∘ e.x) 0 + ∫ s in (0 : ℝ)..t, -(e.v s + e.w s))] with t ht_cot ht_der
    rw [graphicalDerivSingle_def, ht_cot, ht_der.deriv]; exact mem_singleton _

private lemma extSol_smooth_apriori {φ₁_s φ₂_s : E → ℝ} {F : E → E}
    {U : Set E} {x₀ : E} {ρ m₁ M₀ : ℝ} {L₂ : ℝ≥0} {e : ExtSol E}
    (hρ : 0 < ρ) (hm₁_le : m₁ ≤ M₀) (hφ₁_x₀ : φ₁_s x₀ ≤ M₀) (hφ₁_low : ∀ z ∈ U, m₁ ≤ φ₁_s z)
    (hφ₂_lip : LipschitzWith L₂ φ₂_s)
    (he : e ∈ extSolSet (fun z ↦ (φ₁_s z : EReal)) φ₂_s F U x₀ ρ)
    {η : ℝ} (hη : 0 ≤ η) (hηt : (η : EReal) < e.tau) :
    Real.sqrt (∫ r in (0 : ℝ)..η, ‖deriv e.x r‖ ^ 2) ≤
        (L₂ : ℝ) * Real.sqrt η / ρ + Real.sqrt ((M₀ - m₁) / ρ) ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ η → ‖e.x t - e.x s‖ ≤
        ((L₂ : ℝ) * Real.sqrt η / ρ + Real.sqrt ((M₀ - m₁) / ρ)) * Real.sqrt (t - s)) := by
  have hmem := mem_extSolSet_iff.1 he
  set I : ℝ := ∫ r in (0 : ℝ)..η, ‖deriv e.x r‖ ^ 2; set X : ℝ := Real.sqrt I
  have hX_sq : X ^ 2 = I :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg hη fun _ _ ↦ sq_nonneg _)
  have hdesc := hmem.2.2.2.2.2.2.2.2.2 0 η le_rfl hη hηt
  simp only [objFun_apply, hmem.2.2.1, ← EReal.coe_add, EReal.coe_le_coe_iff] at hdesc
  have h2_diff : φ₂_s x₀ - φ₂_s (e.x η) ≤ (L₂ : ℝ) * ‖e.x η - x₀‖ := (le_abs_self _).trans <| by
    simpa [Real.dist_eq, dist_eq_norm, norm_sub_rev] using hφ₂_lip.dist_le_mul x₀ (e.x η)
  have hdist_η : ‖e.x η - x₀‖ ≤ Real.sqrt η * X := by
    rw [← hmem.2.2.1]; simpa only [sub_zero] using norm_sub_le_sqrt_mul_sqrt_integral_aux hη
      (hmem.2.2.2.1 η hη hηt) (hmem.2.2.2.2.2.2.1 η hη hηt).2.2
  have hX_le : X ≤ (L₂ : ℝ) * Real.sqrt η / ρ + Real.sqrt ((M₀ - m₁) / ρ) := by
    have hnum := numbers_lemma hρ (by positivity) (sub_nonneg.2 hm₁_le)
      (by nlinarith [hX_sq, hdesc, hφ₁_x₀, hφ₁_low (e.x η) (hmem.2.1 η hη hηt), h2_diff,
        mul_le_mul_of_nonneg_left hdist_η L₂.coe_nonneg] :
        ρ * X ^ 2 ≤ ((L₂ : ℝ) * Real.sqrt η) * X + (M₀ - m₁))
    rwa [abs_of_nonneg (Real.sqrt_nonneg I)] at hnum
  refine ⟨hX_le, fun s t hs hst htη ↦ ?_⟩
  have hint_mono : ∫ r in s..t, ‖deriv e.x r‖ ^ 2 ≤ I := by
    dsimp only [I]; rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hη]
    exact setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le hη).1
        (intervalIntegrable_norm_sq_of_memLp le_rfl hη le_rfl (hmem.2.2.2.2.2.2.1 η hη hηt).2.2))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hr ↦ ⟨hs.trans_lt hr.1, hr.2.trans htη⟩)
  have h1 := norm_sub_le_sqrt_mul_sqrt_integral_aux hst ((hmem.2.2.2.1 η hη hηt).mono hs hst htη)
    ((hmem.2.2.2.2.2.2.1 η hη hηt).2.2.mono_measure
      (Measure.restrict_mono (Icc_subset_Icc hs htη) le_rfl))
  have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hint_mono) (Real.sqrt_nonneg (t - s))
  nlinarith [mul_le_mul_of_nonneg_right hX_le (Real.sqrt_nonneg (t - s))]

/-- Claim 1: every maximal smooth approximate solution has horizon strictly greater than `β₀`. -/
private lemma extSol_maximal_tau_gt {φ₁_s φ₂_s : E → ℝ} {F : E → E}
    {x₀ : E} {r₀ ρ m₁ M₀ β₀ : ℝ} {L₂ : ℝ≥0} {e : ExtSol E}
    (hr₀ : 0 < r₀) (hρ : 0 < ρ) (hm₁_le : m₁ ≤ M₀) (hβ₀ : 0 < β₀)
    (hκ_lt : Real.sqrt β₀ * ((L₂ : ℝ) * Real.sqrt β₀ / ρ + Real.sqrt ((M₀ - m₁) / ρ)) < r₀ / 4)
    (hφ₁ : IsC1PlusOn φ₁_s (ball x₀ r₀)) (hφ₂ : IsC1PlusOn φ₂_s (ball x₀ r₀))
    (hφ₁_x₀ : φ₁_s x₀ ≤ M₀) (hφ₁_low : ∀ z ∈ ball x₀ (r₀ / 2), m₁ ≤ φ₁_s z)
    (hφ₂_lip : LipschitzWith L₂ φ₂_s) (hF_lip : IsLocallyLipschitzOn F (ball x₀ (r₀ / 2)))
    (hF_ld : IsLowerDefiniteOn F (ball x₀ (r₀ / 2)) ρ)
    (he : e ∈ extSolSet (fun z ↦ (φ₁_s z : EReal)) φ₂_s F (ball x₀ (r₀ / 2)) x₀ ρ)
    (he_max : ∀ e' ∈ extSolSet (fun z ↦ (φ₁_s z : EReal)) φ₂_s F (ball x₀ (r₀ / 2)) x₀ ρ,
      extSolRel e e' → e'.tau ≤ e.tau) : (β₀ : EReal) < e.tau := by
  by_contra hnot; have htau_le : e.tau ≤ (β₀ : EReal) := le_of_not_gt hnot
  have hmem := mem_extSolSet_iff.1 he; set τ : ℝ := e.tau.toReal
  have htau_coe : (τ : EReal) = e.tau := EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top β₀) htau_le)
    (ne_of_gt ((EReal.bot_lt_coe (0 : ℝ)).trans hmem.1))
  have hτ_pos : 0 < τ := EReal.coe_pos.1 (htau_coe.symm ▸ hmem.1)
  have hτ_le_β₀ : τ ≤ β₀ := EReal.coe_le_coe_iff.1 (htau_coe.symm ▸ htau_le)
  set κ₀ : ℝ := (L₂ : ℝ) * Real.sqrt β₀ / ρ + Real.sqrt ((M₀ - m₁) / ρ)
  have hx_cb4 : ∀ t ∈ Ico (0 : ℝ) τ, e.x t ∈ closedBall x₀ (r₀ / 4) := fun t ht ↦ by
    have hap := (extSol_smooth_apriori hρ hm₁_le hφ₁_x₀ hφ₁_low hφ₂_lip he ht.1
      (htau_coe ▸ EReal.coe_lt_coe_iff.2 ht.2)).2 0 t le_rfl ht.1 le_rfl
    rw [hmem.2.2.1, sub_zero] at hap; rw [mem_closedBall, dist_eq_norm]
    have hκ_le : (L₂ : ℝ) * Real.sqrt t / ρ + Real.sqrt ((M₀ - m₁) / ρ) ≤ κ₀ := by
      dsimp [κ₀]; gcongr; exact ht.2.le.trans hτ_le_β₀
    linarith only [hap, mul_le_mul_of_nonneg_right hκ_le (Real.sqrt_nonneg t),
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ht.2.le.trans hτ_le_β₀))
        (by positivity : 0 ≤ κ₀), hκ_lt, mul_comm κ₀ (Real.sqrt β₀)]
  have hcb4_sub := closedBall_subset_ball (x := x₀) (by linarith : r₀ / 4 < r₀ / 2)
  have hφ₁_u : IsC1PlusOn φ₁_s (ball x₀ (r₀ / 2)) := isC1PlusOn_iff.2 fun z hz ↦
    isC1PlusOn_iff.1 hφ₁ z (ball_subset_ball (by linarith) hz)
  have hφ₂_u : IsC1PlusOn φ₂_s (ball x₀ (r₀ / 2)) := isC1PlusOn_iff.2 fun z hz ↦
    isC1PlusOn_iff.1 hφ₂ z (ball_subset_ball (by linarith) hz)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x₀ (r₀ / 4)).exists_bound_of_continuousOn
    ((continuousOn_gradient_of_isC1PlusOn hφ₁_u).mono hcb4_sub)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall x₀ (r₀ / 4)).exists_bound_of_continuousOn
    ((continuousOn_gradient_of_isC1PlusOn hφ₂_u).mono hcb4_sub)
  set M_g : ℝ := max M₁ (max M₂ 0); set L_x : ℝ := (2 * M_g) / ρ; have hLx_nn : 0 ≤ L_x := by
    have : 0 ≤ M_g := (le_max_right M₂ 0).trans (le_max_right M₁ _); positivity
  have hx_lip_ico : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t < τ → ‖e.x t - e.x s‖ ≤ L_x * (t - s) := by
    intro s t hs hst htτ; have hlt_e : (t : EReal) < e.tau := htau_coe ▸ EReal.coe_lt_coe_iff.2 htτ
    obtain ⟨hvw, hgd⟩ := extSol_smooth_ae_eq hφ₁_u hφ₂_u hF_lip he (hs.trans hst) hlt_e
    have hdx_ae : ∀ᵐ r ∂(volume.restrict (Icc 0 t)), ‖deriv e.x r‖ ≤ L_x := by
      filter_upwards [hvw, hgd, ae_restrict_mem measurableSet_Icc] with r ⟨hvr, hwr⟩ hgd_r hr
      have hr_cb4 := hx_cb4 r ⟨hr.1, hr.2.trans_lt htτ⟩
      have hld_r := (isLowerDefiniteOn_iff.1 hF_ld) _ (hcb4_sub hr_cb4) (deriv e.x r) _ hgd_r
      have hcs := norm_neg (e.v r + e.w r) ▸ real_inner_le_norm (-(e.v r + e.w r)) (deriv e.x r)
      have hvw_le : ‖e.v r + e.w r‖ ≤ 2 * M_g := by
        rw [hvr, hwr]; linarith [norm_add_le (gradient φ₁_s (e.x r)) (gradient φ₂_s (e.x r)),
          hM₁ _ hr_cb4, hM₂ _ hr_cb4, le_max_left M₁ (max M₂ 0),
          (le_max_left M₂ 0).trans (le_max_right M₁ _)]
      by_cases h0 : deriv e.x r = 0
      · rw [h0, norm_zero]; exact hLx_nn
      · exact (le_div_iff₀ hρ).2 (by nlinarith [norm_pos_iff.2 h0])
    rw [← ((hmem.2.2.2.1 t (hs.trans hst) hlt_e).mono hs hst le_rfl).integral_deriv_eq_sub hst,
      intervalIntegral.integral_of_le hst]
    refine (norm_integral_le_integral_norm _).trans <| (integral_mono_ae
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1
        (((hmem.2.2.2.1 t (hs.trans hst) hlt_e).mono hs hst le_rfl).intervalIntegrable_deriv
          hst)).norm) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs le_rfl)) hdx_ae)).trans_eq (by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.2 hst), smul_eq_mul, mul_comm])
  let seq_t : ℕ → ℝ := fun n ↦ τ * (1 - 1 / ((n : ℝ) + 2))
  have hseq_ico : ∀ n, seq_t n ∈ Ico (0 : ℝ) τ := fun n ↦
    ⟨mul_nonneg hτ_pos.le (sub_nonneg.2 <| div_le_one_of_le₀
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)),
      by nlinarith [one_div_pos.2 (by positivity : (0 : ℝ) < n + 2)]⟩
  have hseq_lim : Tendsto seq_t atTop (𝓝 τ) := by
    simpa only [seq_t, sub_zero, mul_one] using (tendsto_const_nhds (x := τ)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (((tendsto_one_div_add_atTop_nhds_zero_nat
        (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by dsimp; push_cast; ring))
  have hx_lip_abs : ∀ s ∈ Ico (0 : ℝ) τ, ∀ t ∈ Ico (0 : ℝ) τ,
      ‖e.x s - e.x t‖ ≤ L_x * |s - t| := fun s hs t ht ↦ by
    rcases le_total s t with hle | hle
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
      exact hx_lip_ico s t hs.1 hle ht.2
    · rw [abs_of_nonneg (sub_nonneg.2 hle)]; exact hx_lip_ico t s ht.1 hle hs.2
  obtain ⟨xHat, hxHat_lim⟩ := cauchySeq_tendsto_of_complete (u := fun n ↦ e.x (seq_t n)) <|
    Metric.cauchySeq_iff.2 fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hseq_lim.cauchySeq (ε / (L_x + 1)) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
      have hmn : |seq_t m - seq_t n| < ε / (L_x + 1) := by simpa [Real.dist_eq] using hN m hm n hn
      have h1 : L_x / (L_x + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      have := mul_le_mul_of_nonneg_left hmn.le hLx_nn
      nlinarith [hx_lip_abs _ (hseq_ico m) _ (hseq_ico n),
        show L_x * (ε / (L_x + 1)) = ε * (L_x / (L_x + 1)) by ring]
  have hxHat_U : xHat ∈ ball x₀ (r₀ / 2) := hcb4_sub <| isClosed_closedBall.mem_of_tendsto
    hxHat_lim (Eventually.of_forall fun n ↦ hx_cb4 _ (hseq_ico n))
  have hx_dist_xHat : ∀ t ∈ Ico (0 : ℝ) τ, ‖e.x t - xHat‖ ≤ L_x * (τ - t) := fun t ht ↦ by
    have habs : |t - τ| = τ - t := by rw [abs_sub_comm, abs_of_pos (sub_pos.2 ht.2)]
    exact le_of_tendsto_of_tendsto
      (((continuous_const.sub continuous_id).norm.continuousAt.tendsto).comp hxHat_lim)
      (by
        simpa only [habs] using
          (tendsto_const_nhds (x := L_x)).mul (((tendsto_const_nhds (x := t)).sub hseq_lim).abs))
      (Eventually.of_forall fun n ↦ hx_lip_abs t ht (seq_t n) (hseq_ico n))
  have hx_tend_left : Tendsto e.x (𝓝[<] τ) (𝓝 xHat) := tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_of_mem (Ioo_mem_nhdsLT hτ_pos) fun t ht ↦ hx_dist_xHat t ⟨ht.1.le, ht.2⟩)
      (by
        have hc : Continuous (fun t : ℝ ↦ L_x * (τ - t)) :=
          continuous_const.mul (continuous_const.sub continuous_id)
        simpa using (hc.continuousAt (x := τ)).tendsto.mono_left nhdsWithin_le_nhds)
  obtain ⟨T₁, hT₁_pos, y, hy₀_eq, hy_ac, hy_in_U, hy_int⟩ :=
    local_smooth_sol_in_open hρ isOpen_ball hxHat_U hφ₁_u hφ₂_u hF_lip hF_ld
  let x' : ℝ → E := fun t ↦ if t < τ then e.x t else y (t - τ)
  let v' : ℝ → E := fun t ↦ if t < τ then e.v t else gradient φ₁_s (y (t - τ))
  let w' : ℝ → E := fun t ↦ if t < τ then e.w t else gradient φ₂_s (y (t - τ))
  have hl (t) (h : t < τ) : x' t = e.x t ∧ v' t = e.v t ∧ w' t = e.w t := by simp [x', v', w', h]
  have hr (t) (h : t ≥ τ) : x' t = y (t - τ) ∧ v' t = gradient φ₁_s (y (t - τ)) ∧
      w' t = gradient φ₂_s (y (t - τ)) := by simp [x', v', w', not_lt.2 h]
  have hx'_τ : x' τ = xHat := by rw [(hr τ le_rfl).1, sub_self, hy₀_eq]
  have hx'_in_U : ∀ t ∈ Icc (0 : ℝ) (τ + T₁), x' t ∈ ball x₀ (r₀ / 2) := fun t ht ↦ by
    rcases lt_or_ge t τ with hlt | hge
    · rw [(hl t hlt).1]; exact hcb4_sub (hx_cb4 t ⟨ht.1, hlt⟩)
    · rw [(hr t hge).1]; exact hy_in_U (t - τ) ⟨sub_nonneg.2 hge, by linarith [ht.2]⟩
  have hu_all : ODE.IsAbsolutelyContinuousOn x' 0 (τ + T₁) := by
    obtain ⟨u_l, hul_int, hul_rep, _⟩ := ODE.lipschitzOnWith_isAbsolutelyContinuousOn hτ_pos.le
      (LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
        rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal L_x hLx_nn]
        wlog hst : s ≤ t generalizing s t
        · rw [norm_sub_rev, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
        rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
        · rw [(hl s (hst.trans_lt ht_lt)).1, (hl t ht_lt).1, norm_sub_rev]
          exact hx_lip_ico s t hs.1 hst ht_lt
        · rcases lt_or_eq_of_le hs.2 with hs_lt | rfl
          · rw [(hl s hs_lt).1, hx'_τ]; exact hx_dist_xHat s ⟨hs.1, hs_lt⟩
          · simp : LipschitzOnWith L_x.toNNReal x' (Icc 0 τ))
    obtain ⟨u_y, huy_int, huy_rep⟩ := hy_ac
    let u_a : ℝ → E := fun t ↦ if t < τ then u_l t else u_y (t - τ)
    have hua_l : ∀ {c : ℝ}, 0 ≤ c → c ≤ τ → ∀ᵐ t ∂(volume.restrict (uIoc 0 c)), u_a t = u_l t :=
      fun hc hcτ ↦ by
        rw [uIoc_of_le hc, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact ite_eq_left_iff.mpr fun h ↦ absurd (ht.2.trans_le hcτ) h
    have hia_l := hul_int.congr_ae ((hua_l hτ_pos.le le_rfl).mono fun _ h ↦ h.symm)
    have hia_r : IntervalIntegrable u_a volume τ (τ + T₁) :=
      (by simpa only [zero_add, add_comm T₁ τ] using huy_int.comp_sub_right τ :
        IntervalIntegrable (fun t ↦ u_y (t - τ)) volume τ (τ + T₁)).congr_ae <| by
          rw [uIoc_of_le (by linarith)]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 ht.1.le)).symm
    refine ⟨u_a, hia_l.trans hia_r, fun t ht ↦ ?_⟩
    rcases le_or_gt t τ with htτ | hτt
    · rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1
        (hua_l ht.1 htτ))]; exact hul_rep t ⟨ht.1, htτ⟩
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals hia_l (hia_r.mono_set (by
        rw [uIcc_of_le hτt.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right ht.2))
      have hint_l : ∫ r in (0 : ℝ)..τ, u_a r = xHat - x' 0 := by
        rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1
          (hua_l hτ_pos.le le_rfl)), ← hx'_τ, hul_rep τ ⟨hτ_pos.le, le_rfl⟩]; abel
      have hcongr : ∫ r in τ..t, u_a r = ∫ r in τ..t, u_y (r - τ) :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr' ↦ by
          rw [uIoc_of_le hτt.le] at hr'
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hr'.1.le))
      have hint_r : ∫ r in τ..t, u_a r = y (t - τ) - xHat := by
        rw [hcongr, intervalIntegral.integral_comp_sub_right u_y τ, sub_self,
          huy_rep (t - τ) ⟨sub_nonneg.2 hτt.le, by linarith [ht.2]⟩, hy₀_eq]; abel
      rw [← hsplit, hint_l, hint_r, (hr t hτt.le).1]; abel
  have hvw'_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 (τ + T₁))),
      v' t = gradient φ₁_s (x' t) ∧ w' t = gradient φ₂_s (x' t) := by
    have hIoo_u : Ioo (0 : ℝ) τ = ⋃ n : ℕ, Ioo 0 (seq_t n) := by
      ext t; simp only [mem_Ioo, mem_iUnion]
      exact ⟨fun ⟨h1, h2⟩ ↦ let ⟨n, hn⟩ := (hseq_lim.eventually (Ioi_mem_nhds h2)).exists;
        ⟨n, h1, hn⟩, fun ⟨n, h1, h2⟩ ↦ ⟨h1, h2.trans (hseq_ico n).2⟩⟩
    rw [(Ico_union_Icc_eq_Icc hτ_pos.le (by linarith : τ ≤ τ + T₁)).symm, ae_restrict_union_iff]
    refine ⟨?_, ?_⟩
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ico, hIoo_u, ae_restrict_iUnion_iff]; intro n
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self
        (extSol_smooth_ae_eq hφ₁_u hφ₂_u hF_lip he (hseq_ico n).1
          (htau_coe ▸ EReal.coe_lt_coe_iff.2 (hseq_ico n).2)).1,
        ae_restrict_mem measurableSet_Ioo] with t ht htm
      have hlt := htm.2.trans (hseq_ico n).2
      rw [(hl t hlt).1, (hl t hlt).2.1, (hl t hlt).2.2]; exact ht
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [(hr t ht.1).1, (hr t ht.1).2.1, (hr t ht.1).2.2]; exact ⟨rfl, rfl⟩
  have hF_eq : ∀ t ∈ Icc (0 : ℝ) (τ + T₁),
      F (x' t) = F x₀ - ∫ r in (0 : ℝ)..t, (v' r + w' r) := by
    have hv'_lp := (continuousOn_memLp_two_aux ((continuousOn_gradient_of_isC1PlusOn hφ₁_u).comp
      (hu_all.continuousOn (by linarith)) hx'_in_U)).ae_eq (hvw'_ae.mono fun _ h ↦ h.1.symm)
    have hw'_lp := (continuousOn_memLp_two_aux ((continuousOn_gradient_of_isC1PlusOn hφ₂_u).comp
      (hu_all.continuousOn (by linarith)) hx'_in_U)).ae_eq (hvw'_ae.mono fun _ h ↦ h.2.symm)
    have : Fact (volume (Icc (0 : ℝ) (τ + T₁)) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    have hvw_all := intervalIntegrable_of_memLp le_rfl (by linarith) le_rfl (hv'_lp.add hw'_lp)
    have hF_lt : ∀ t ∈ Ico (0 : ℝ) τ, F (x' t) = F x₀ - ∫ r in (0 : ℝ)..t, (v' r + w' r) :=
      fun t ht ↦ by
        rw [(hl t ht.2).1, hmem.2.2.2.2.2.2.2.2.1 t ht.1 (htau_coe ▸ EReal.coe_lt_coe_iff.2 ht.2)]
        congr 1; refine intervalIntegral.integral_congr fun r hr' ↦ ?_
        rw [uIcc_of_le ht.1] at hr'
        rw [(hl r (hr'.2.trans_lt ht.2)).2.1, (hl r (hr'.2.trans_lt ht.2)).2.2]
    have hF_τ : F xHat = F x₀ - ∫ r in (0 : ℝ)..τ, (v' r + w' r) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := τ + T₁)
        (by rw [uIcc_of_le (by linarith)]; exact (hv'_lp.add hw'_lp).integrable (by norm_num))
      rw [uIcc_of_le (by linarith)] at hprim; exact tendsto_nhds_unique_of_eventuallyEq
        (((hF_lip.continuousOn.continuousWithinAt hxHat_U).continuousAt
          (isOpen_ball.mem_nhds hxHat_U)).tendsto.comp hx_tend_left)
        (tendsto_const_nhds.sub ((hprim τ ⟨hτ_pos.le, by linarith⟩).tendsto.mono_left
          (le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsLT hτ_pos)
            fun _ hr' ↦ ⟨hr'.1.le, hr'.2.le.trans (by linarith)⟩)))))
        (eventually_of_mem (Ioo_mem_nhdsLT hτ_pos) fun t ht ↦ by
          change F (e.x t) = _; rw [← (hl t ht.2).1]; exact hF_lt t ⟨ht.1.le, ht.2⟩)
    intro t ht; rcases lt_or_ge t τ with hlt | hge
    · exact hF_lt t ⟨ht.1, hlt⟩
    · rw [(hr t hge).1, hy_int (t - τ) ⟨sub_nonneg.2 hge, by linarith [ht.2]⟩, hF_τ]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hvw_all.mono_set (by rw [uIcc_of_le hτ_pos.le, uIcc_of_le (by linarith)]
                              exact Icc_subset_Icc_right (by linarith)))
        (hvw_all.mono_set (by rw [uIcc_of_le hge, uIcc_of_le (by linarith)]
                              exact Icc_subset_Icc hτ_pos.le ht.2))
      have hr_eq : ∫ s in (0 : ℝ)..(t - τ), (gradient φ₁_s (y s) + gradient φ₂_s (y s)) =
          ∫ r in τ..t, (v' r + w' r) := by
        rw [← sub_self τ, ← intervalIntegral.integral_comp_sub_right (fun s ↦ _ + _) τ]
        refine intervalIntegral.integral_congr fun r hr' ↦ ?_
        rw [uIcc_of_le hge] at hr'; rw [(hr r hr'.1).2.1, (hr r hr'.1).2.2]
      rw [hr_eq, sub_sub]; exact congrArg (F x₀ - ·) hsplit
  have hle_max := he_max ⟨x', v', w', ((τ + T₁ : ℝ) : EReal)⟩
    (mk_smooth_extSol_aux hρ (by linarith : (0 : ℝ) < τ + T₁) hφ₁_u hφ₂_u hF_lip hF_ld
      hx'_in_U (by rw [(hl 0 hτ_pos).1]; exact hmem.2.2.1) hu_all hvw'_ae hF_eq)
    (extSolRel_iff.2 ⟨by rw [← htau_coe]; exact EReal.coe_le_coe_iff.2 (by linarith),
      fun t _ hlt ↦ hl t (EReal.coe_lt_coe_iff.1 (htau_coe.symm ▸ hlt))⟩)
  dsimp only at hle_max; rw [← htau_coe, EReal.coe_le_coe_iff] at hle_max; linarith

private lemma isCompact_holder_half_aux {β R κ : ℝ} {x₀ : E} (hκ : 0 ≤ κ) :
    have : CompactSpace (Icc (0 : ℝ) β) := isCompact_iff_compactSpace.1 isCompact_Icc
    IsCompact {f : C(Icc (0 : ℝ) β, E) | (∀ t, f t ∈ closedBall x₀ R) ∧
      ∀ s t, dist (f s) (f t) ≤ κ * Real.sqrt (dist s t)} := by
  have : CompactSpace (Icc (0 : ℝ) β) := isCompact_iff_compactSpace.1 isCompact_Icc
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ (Metric.equicontinuous_of_continuity_modulus
    (fun r ↦ κ * Real.sqrt r) (by simpa only [Real.sqrt_zero, mul_zero] using
      (tendsto_const_nhds (x := κ)).mul (Real.continuous_sqrt.continuousAt (x := 0)).tendsto) _
    fun s t f ↦ f.2.2 s t)
  have h_img : ContinuousMap.toFun '' {f : C(Icc (0 : ℝ) β, E) |
      (∀ t, f t ∈ closedBall x₀ R) ∧ ∀ s t, dist (f s) (f t) ≤ κ * Real.sqrt (dist s t)} =
      (Set.pi univ fun _ : Icc (0 : ℝ) β ↦ closedBall x₀ R) ∩ ⋂ (s : Icc (0 : ℝ) β)
        (t : Icc (0 : ℝ) β), {g : Icc (0 : ℝ) β → E |
          dist (g s) (g t) ≤ κ * Real.sqrt (dist s t)} := by
    ext g; simp only [mem_image, mem_inter_iff, mem_univ_pi, mem_iInter, mem_ofPred_eq]
    refine ⟨fun ⟨_, h, hr⟩ ↦ hr ▸ h, fun ⟨h1, h2⟩ ↦
      ⟨⟨g, Metric.continuous_iff.2 fun s eps heps ↦ ⟨(eps / (κ + 1)) ^ 2, by positivity,
        fun t ht ↦ by
          have h3 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.le) hκ
          rw [Real.sqrt_sq (by positivity)] at h3; nlinarith [h2 t s,
            (div_lt_one (by positivity : 0 < κ + 1)).2 (by linarith : κ < κ + 1),
            show κ * (eps / (κ + 1)) = eps * (κ / (κ + 1)) by ring]⟩⟩, ⟨h1, h2⟩, rfl⟩⟩
  rw [h_img]; exact (isCompact_univ_pi fun _ ↦ isCompact_closedBall x₀ _).inter_right <|
    isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
      isClosed_le ((continuous_apply s).dist (continuous_apply t)) continuous_const

private lemma abs_cont_phi1_aux
    {φ₁ : E → EReal} {x₀ : E} {c s₁ s₀ m₁ M₁ β : ℝ}
    {lamSeq : ℕ → ℝ} {e1 : ℕ → E → ℝ} {p_map : ℕ → E → E} {x v : ℝ → E}
    (hbot : ∀ z, φ₁ z ≠ ⊥) (hc : 0 ≤ c) (hs₀ : 0 < s₀) (hβ : 0 < β)
    (hcb_s₁ : closedBall x₀ s₀ ⊆ ball x₀ s₁) (hplr_s₁ : IsPlrOnWith c φ₁ (ball x₀ s₁))
    (hm₁_cb : ∀ z ∈ closedBall x₀ s₀, (m₁ : EReal) ≤ φ₁ z) (hm₁_le_M₁ : m₁ ≤ M₁)
    (hlam_pos : ∀ k, 0 < lamSeq k) (he1_c1p : ∀ k, IsC1PlusOn (e1 k) (ball x₀ (s₀ / 18)))
    (he1_le : ∀ k, ∀ z ∈ ball x₀ (s₀ / 18), φ₁ z ≠ ⊤ → e1 k z ≤ (φ₁ z).toReal)
    (he1_step : ∀ k, ∀ z ∈ ball x₀ (s₀ / 18), p_map k z ∈ closedBall x₀ s₀ ∧
      φ₁ (p_map k z) ≠ ⊤ ∧
      e1 k z = (φ₁ (p_map k z)).toReal + (lamSeq k / 2) * ‖gradient (e1 k) z‖ ^ 2 ∧
      gradient (e1 k) z ∈ innerErealClarkeSubdiff φ₁ (p_map k z) ∧
      z - p_map k z = lamSeq k • gradient (e1 k) z)
    (he1_lim : ∀ z ∈ ball x₀ (s₀ / 18), φ₁ z ≠ ⊤ →
      Tendsto (fun k ↦ e1 k z) atTop (𝓝 (φ₁ z).toReal))
    (hx_ac : ODE.IsAbsolutelyContinuousOn x 0 β)
    (hx_ball : ∀ t ∈ Icc (0 : ℝ) β, x t ∈ ball x₀ (s₀ / 18))
    (hx_fin : ∀ t ∈ Icc (0 : ℝ) β, φ₁ (x t) ≠ ⊤ ∧ (φ₁ (x t)).toReal ≤ M₁)
    (hv_lp : MemLp v 2 (volume.restrict (Icc 0 β)))
    (hv_sub_ae : ∀ᵐ t ∂(volume.restrict (Icc 0 β)), v t ∈ innerErealClarkeSubdiff φ₁ (x t))
    (hdx_lp : MemLp (deriv x) 2 (volume.restrict (Icc 0 β))) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ (φ₁ (x t)).toReal) 0 β := by
  set μ : Measure ℝ := volume.restrict (Icc 0 β)
  have : Fact (volume (Icc (0 : ℝ) β) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  set ϱ : ℝ := 2 * (M₁ - m₁); have hϱ_nn : 0 ≤ ϱ := by dsimp [ϱ]; linarith only [hm₁_le_M₁]
  set ζ : ℝ := 3 * c * ϱ + 1; let g_seq (k : ℕ) (s : ℝ) : E := gradient (e1 k) (x s)
  have hg_lp : ∀ k, MemLp (g_seq k) 2 μ := fun k ↦ continuousOn_memLp_two_aux <|
    (continuousOn_gradient_of_isC1PlusOn (he1_c1p k)).comp (hx_ac.continuousOn hβ.le) hx_ball
  have hbound_ae : ∀ k, ∀ᵐ s ∂μ, ‖g_seq k s‖ ≤ ζ * (‖v s‖ + 1) := fun k ↦ by
    have hlk := hlam_pos k
    filter_upwards [hv_sub_ae, ae_restrict_mem measurableSet_Icc] with s hvs hs
    obtain ⟨hp_cb, hp_top, hev_eq, hgk_sub, hxp_eq⟩ := he1_step k (x s) (hx_ball s hs)
    have hlam_g_sq : lamSeq k * ‖g_seq k s‖ ^ 2 ≤ ϱ := by
      have h := (he1_le k (x s) (hx_ball s hs) (hx_fin s hs).1).trans (hx_fin s hs).2
      dsimp [ϱ]; linarith only [h, hev_eq, le_toReal_of_coe_le hp_top (hbot _) (hm₁_cb _ hp_cb)]
    have hx_O : x s ∈ ball x₀ s₁ :=
      hcb_s₁ (ball_subset_closedBall (ball_subset_ball (by linarith only [hs₀]) (hx_ball s hs)))
    have h1 := (isPlrOnWith_iff.1 hplr_s₁).2.2.2 _ (hcb_s₁ hp_cb) (g_seq k s) hgk_sub (x s) hx_O
    have h2 := (isPlrOnWith_iff.1 hplr_s₁).2.2.2 (x s) hx_O (v s) hvs _ (hcb_s₁ hp_cb)
    rw [← EReal.coe_toReal (hx_fin s hs).1 (hbot _), EReal.coe_le_coe_iff] at h1
    rw [← EReal.coe_toReal hp_top (hbot _), EReal.coe_le_coe_iff, norm_sub_rev,
      ← neg_sub (x s), inner_neg_right] at h2
    have hcomb : ⟪g_seq k s - v s, x s - p_map k (x s)⟫_ℝ ≤
        c * (2 + ‖g_seq k s‖ + ‖v s‖) * ‖x s - p_map k (x s)‖ ^ 2 := by
      rw [inner_sub_left]; linarith only [h1, h2]
    rw [hxp_eq, real_inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_of_nonneg hlk.le] at hcomb
    have hdiv := le_of_mul_le_mul_left (by
      linarith only [hcomb, show c * (2 + ‖g_seq k s‖ + ‖v s‖) * (lamSeq k * ‖g_seq k s‖) ^ 2 =
        lamSeq k * (c * (2 + ‖g_seq k s‖ + ‖v s‖) * (lamSeq k * ‖g_seq k s‖ ^ 2)) by ring] :
      lamSeq k * (‖g_seq k s‖ ^ 2 - ⟪v s, g_seq k s⟫_ℝ) ≤
        lamSeq k * (c * (2 + ‖g_seq k s‖ + ‖v s‖) * (lamSeq k * ‖g_seq k s‖ ^ 2))) hlk
    have hnum := numbers_lemma one_pos (by positivity) (by positivity) (by
      linarith only [hdiv, mul_le_mul_of_nonneg_left hlam_g_sq
        (by positivity : 0 ≤ c * (2 + ‖g_seq k s‖ + ‖v s‖)), real_inner_le_norm (v s) (g_seq k s),
        show c * (2 + ‖g_seq k s‖ + ‖v s‖) * ϱ =
          c * ϱ * ‖g_seq k s‖ + c * ϱ * (2 + ‖v s‖) by ring] :
      1 * ‖g_seq k s‖ ^ 2 ≤ (‖v s‖ + c * ϱ) * ‖g_seq k s‖ + c * ϱ * (2 + ‖v s‖))
    rw [abs_of_nonneg (norm_nonneg _), div_one, div_one] at hnum
    have hsq_le : Real.sqrt (c * ϱ * (2 + ‖v s‖)) ≤ c * ϱ * (2 + ‖v s‖) + 1 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ c * ϱ * (2 + ‖v s‖) + 1)]
      exact Real.sqrt_le_sqrt (by
        have hnn : 0 ≤ c * ϱ * (2 + ‖v s‖) := by positivity
        linarith only [sq_nonneg (c * ϱ * (2 + ‖v s‖)), hnn])
    dsimp [ζ]; linarith only [hnum, hsq_le, show 0 ≤ c * ϱ * ‖v s‖ by positivity]
  obtain ⟨g_lp, _, ψ, hψ_mono, hg_weak⟩ := TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded
    (fun k ↦ norm_toLp_le_of_ae_le (hg_lp k)
      ((hv_lp.norm.add (memLp_const (1 : ℝ))).const_mul ζ) (hbound_ae k))
  let g : ℝ → E := g_lp; have hg_mem : MemLp g 2 μ := Lp.memLp g_lp
  have hg_weak' : Tendsto (fun j ↦ toWeakSpace ℝ (Lp E 2 μ) ((hg_lp (ψ j)).toLp (g_seq (ψ j))))
      atTop (𝓝 (toWeakSpace ℝ (Lp E 2 μ) (hg_mem.toLp g))) := by rwa [Lp.toLp_coeFn g_lp hg_mem]
  refine ⟨fun τ ↦ ⟪g τ, deriv x τ⟫_ℝ, (intervalIntegrable_iff_integrableOn_Ioc_of_le hβ.le).2 <|
    (hg_mem.integrable_inner (𝕜 := ℝ) hdx_lp).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl), fun t ht ↦ ?_⟩
  have hftc_j : ∀ j, e1 (ψ j) (x t) - e1 (ψ j) (x 0) =
      ∫ τ in (0 : ℝ)..t, ⟪g_seq (ψ j) τ, deriv x τ⟫_ℝ := fun j ↦ by
    have hac_j := isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn
      (isLocallyLipschitzOn_iff.2 fun z hz ↦ locallyLipschitzAt_iff.1
        (isC1PlusOn_iff.1 (he1_c1p (ψ j)) z hz).contDiffAt.locallyLipschitzAt)
      ht.1 (hx_ac.mono le_rfl ht.1 ht.2) fun r hr ↦ hx_ball r ⟨hr.1, hr.2.trans ht.2⟩
    change (e1 (ψ j) ∘ x) t - (e1 (ψ j) ∘ x) 0 = _
    rw [← hac_j.integral_deriv_eq_sub ht.1]; refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Ioc).1 <| ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) (hx_ac.ae_hasDerivAt_deriv hβ.le)
    filter_upwards [hae] with τ hτ hτ_u; rw [uIoc_of_le ht.1] at hτ_u
    exact (((isC1PlusAt_iff.1 (isC1PlusOn_iff.1 (he1_c1p (ψ j)) _ (hx_ball τ
      ⟨hτ_u.1.le, hτ_u.2.trans ht.2⟩))).1.self_of_nhds.hasGradientAt.hasFDerivAt).comp_hasDerivAt
      τ (hτ hτ_u)).deriv
  have hlhs := ((he1_lim (x t) (hx_ball t ht) (hx_fin t ht).1).comp hψ_mono.tendsto_atTop).sub
    ((he1_lim (x 0) (hx_ball 0 ⟨le_rfl, hβ.le⟩) (hx_fin 0 ⟨le_rfl, hβ.le⟩).1).comp
      hψ_mono.tendsto_atTop)
  linarith only [tendsto_nhds_unique hlhs ((tendsto_intervalIntegral_inner_of_weak_L2 le_rfl
    ht.1 ht.2 (fun j ↦ hg_lp (ψ j)) hg_mem hdx_lp hg_weak').congr fun j ↦ (hftc_j j).symm)]

/-- **Claims 1–7 of Theorem `main_theorem_prox_reg` (`arXiv:2412.05952`, Appendix B)**:
Under local regularity, lower-definiteness, and local lower-boundedness assumptions at `x₀ ∈ Ω`,
there exists an energetic extended solution `e ∈ extSolSet φ₁ φ₂ F Ω x₀ ρ` with finite positive
horizon `e.tau < ⊤` along which `objFun φ₁ φ₂ (e.x t) ≤ objFun φ₁ φ₂ x₀`. -/
theorem exists_local_energetic_extSol {φ₁ : E → EReal} {φ₂ : E → ℝ} {F : E → E}
    {Ω : Set E} {x₀ : E} {ρ : ℝ}
    (hbot : ∀ z, φ₁ z ≠ ⊥) (hlsc₁ : LowerSemicontinuous φ₁) (hlsc₂ : LowerSemicontinuous φ₂)
    (hΩ_open : IsOpen Ω) (hx₀_mem : x₀ ∈ Ω) (hx₀_top : objFun φ₁ φ₂ x₀ ≠ ⊤)
    (hplr₁ : IsPlrOn φ₁ Ω) (hlip₂ : IsLocallyLipschitzOn φ₂ Ω) (hlipF : IsLocallyLipschitzOn F Ω)
    (hρ : 0 < ρ) (hld : IsLowerDefiniteOn F Ω ρ)
    (hlow : ∃ U ∈ 𝓝 x₀, ∃ m : ℝ, ∀ z ∈ U, (m : EReal) ≤ objFun φ₁ φ₂ z) :
    ∃ e ∈ extSolSet φ₁ φ₂ F Ω x₀ ρ, e.tau < ⊤ ∧
      ∀ t : ℝ, 0 ≤ t → (t : EReal) < e.tau → objFun φ₁ φ₂ (e.x t) ≤ objFun φ₁ φ₂ x₀ := by
  let _ := hlsc₂; let : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  have hx₀_top₁ : φ₁ x₀ ≠ ⊤ := objFun_ne_top_iff.1 hx₀_top
  obtain ⟨c, hplrAt⟩ := isPlrAt_iff.1 (isPlrOn_iff.1 hplr₁ x₀ hx₀_mem)
  have hc : 0 ≤ c := (isPlrAtWith_iff.1 hplrAt).1
  obtain ⟨s₁, hs₁, hplr_s₁⟩ := isPlrOnWith_ball_of_isPlrAtWith hplrAt
  obtain ⟨L₂, U₂, hU₂, hLip₂_U⟩ := isLocallyLipschitzOn_iff.1 hlip₂ x₀ hx₀_mem
  obtain ⟨L_F, U_F, hUF, hLipF_U⟩ := isLocallyLipschitzOn_iff.1 hlipF x₀ hx₀_mem
  obtain ⟨U_low, hU_low, m₀, hm₀⟩ := hlow
  obtain ⟨s_all, hs_all, hs_sub⟩ := Metric.mem_nhds_iff.1 <| inter_mem (hΩ_open.mem_nhds hx₀_mem)
    (inter_mem (ball_mem_nhds x₀ hs₁) (inter_mem hU₂ (inter_mem hUF hU_low)))
  set s₀ : ℝ := min (s_all / 4) (1 / (4 * (c + 1)))
  have hs₀ : 0 < s₀ := lt_min (by positivity) (by positivity); have h2cs₀ : 2 * c * s₀ < 1 := by
    have : 4 * (c + 1) * s₀ ≤ 1 := (le_div_iff₀' (by positivity)).1 (min_le_right _ _); nlinarith
  have hcb2_sub : closedBall x₀ (2 * s₀) ⊆ ball x₀ s_all :=
    closedBall_subset_ball (by linarith [min_le_left (s_all / 4) (1 / (4 * (c + 1)))])
  have hcb2_Ω : closedBall x₀ (2 * s₀) ⊆ Ω := fun z hz ↦ (hs_sub (hcb2_sub hz)).1
  have hcb_s₁ : closedBall x₀ s₀ ⊆ ball x₀ s₁ := fun z hz ↦
    (hs_sub (hcb2_sub (closedBall_subset_closedBall (by linarith) hz))).2.1
  have hcb2_U₂ : closedBall x₀ (2 * s₀) ⊆ U₂ := fun z hz ↦ (hs_sub (hcb2_sub hz)).2.2.1
  set m₁ : ℝ := m₀ - (φ₂ x₀ + (L₂ : ℝ) * s₀)
  have hm₁_cb : ∀ z ∈ closedBall x₀ s₀, (m₁ : EReal) ≤ φ₁ z := fun z hz ↦ by
    have hz2 := closedBall_subset_closedBall (by linarith : s₀ ≤ 2 * s₀) hz
    have hlow_z := hm₀ z (hs_sub (hcb2_sub hz2)).2.2.2.2
    have hd := hLip₂_U.dist_le_mul z (hcb2_U₂ hz2) x₀
      (hcb2_U₂ (mem_closedBall_self (by positivity)))
    rw [Real.dist_eq, dist_eq_norm] at hd
    have hnz : ‖z - x₀‖ ≤ s₀ := by simpa [mem_closedBall, dist_eq_norm] using hz
    by_cases hz_top : φ₁ z = ⊤
    · rw [hz_top]; exact le_top
    · rw [objFun_apply, ← EReal.coe_toReal hz_top (hbot z), ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hlow_z
      rw [← EReal.coe_toReal hz_top (hbot z), EReal.coe_le_coe_iff]; dsimp [m₁]
      linarith [(abs_le.1 hd).2, mul_le_mul_of_nonneg_left hnz L₂.coe_nonneg]
  have hr₀ : 0 < s₀ / 18 := by positivity
  obtain ⟨xBar, yBar, hxBar_lt, hyBar⟩ := exists_mem_innerErealClarkeSubdiff_near hbot hlsc₁
    hx₀_top₁ hr₀ fun z hz ↦ hm₁_cb z (closedBall_subset_closedBall (by linarith) hz)
  have hx₀_cb_bar : x₀ ∈ closedBall xBar (s₀ / 2) := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; linarith
  set φBar₁ : E → EReal := localCutoff φ₁ xBar (s₀ / 2); obtain ⟨lam₀, hlam₀, _, henv⟩ :=
    envelope_lemma hbot hlsc₁ hx₀_top₁ hc hs₀ h2cs₀ hcb_s₁ hplr_s₁ hyBar hxBar_lt
  have hφ₂_holder := holderOnWith_one.2 (hLip₂_U.mono hcb2_U₂)
  let g₂ : E → ℝ := holderSupEnvelope L₂ 1 (closedBall x₀ (2 * s₀)) φ₂
  have hg₂_lip : LipschitzWith L₂ g₂ := holderWith_one.1 <|
    holderWith_holderSupEnvelope ⟨x₀, mem_closedBall_self (by positivity)⟩ le_rfl hφ₂_holder
  have hg₂_eq : EqOn g₂ φ₂ (closedBall x₀ (2 * s₀)) := fun _ hz ↦
    holderSupEnvelope_eq_of_mem zero_lt_one le_rfl hφ₂_holder hz
  let e1 (lam : ℝ) : E → ℝ := TauCeti.moreauEnvelope φBar₁ lam.toNNReal
  let p_map (lam : ℝ) : E → E := TauCeti.proximalMap φBar₁ lam.toNNReal
  let e2 (lam : ℝ) : E → ℝ := radialMollification normalizedRadialBump lam g₂
  have hmb_all : ∀ lam > (0 : ℝ), (∀ z : E, m₁ ≤ e1 lam z) ∧
      ∀ y ∈ closedBall xBar (s₀ / 2), φ₁ y ≠ ⊤ → e1 lam y ≤ (φ₁ y).toReal := fun lam hlam ↦ by
    have hm₁_my : ∀ z : E, (m₁ : EReal) ≤ TauCeti.moreauYosida φBar₁ lam.toNNReal z := fun z ↦
      TauCeti.le_moreauYosida_iff.2 fun w _ ↦ (by
        dsimp [φBar₁]; by_cases hw : w ∈ closedBall xBar (s₀ / 2)
        · rw [localCutoff_of_mem hw]; refine hm₁_cb w ?_
          rw [mem_closedBall, dist_eq_norm] at hw ⊢
          linarith [norm_sub_le_norm_sub_add_norm_sub w xBar x₀]
        · rw [localCutoff_of_notMem hw]; exact le_top : (m₁ : EReal) ≤ φBar₁ w).trans
        (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))
    have hmy_bot : ∀ z, TauCeti.moreauYosida φBar₁ lam.toNNReal z ≠ ⊥ := fun z h ↦
      (EReal.bot_lt_coe m₁).not_ge (h ▸ hm₁_my z)
    have hmy_top := TauCeti.moreauYosida_ne_top_of_isProper (TauCeti.isProper_iff.2
      ⟨localCutoff_ne_bot hbot _ _, x₀, by dsimp [φBar₁]; rwa [localCutoff_of_mem hx₀_cb_bar]⟩)
      (Real.toNNReal_pos.2 hlam)
    refine ⟨fun z ↦ by simpa only [e1, TauCeti.moreauEnvelope_def] using
        le_toReal_of_coe_le (hmy_top z) (hmy_bot z) (hm₁_my z), fun y hy hy_top ↦ ?_⟩
    have h1 := TauCeti.moreauYosida_le_self φBar₁ lam.toNNReal y; dsimp [φBar₁] at h1
    rw [localCutoff_of_mem hy, ← EReal.coe_toReal (hmy_top y) (hmy_bot y), ← EReal.coe_toReal
      hy_top (hbot y), EReal.coe_le_coe_iff] at h1
    simpa only [e1, TauCeti.moreauEnvelope_def] using h1
  have he2_c1p : ∀ lam > (0 : ℝ), IsC1PlusOn (e2 lam) (ball x₀ (s₀ / 18)) := fun lam hlam ↦ by
    have hcd := contDiff_radialMollification (n := 2) hlam
      (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
      contDiff_normalizedRadialBump hg₂_lip.continuous.locallyIntegrable
    refine isC1PlusOn_iff.2 fun z _ ↦ ?_
    obtain ⟨L, U, hU, hLip⟩ := locallyLipschitzAt_iff.1
      (hcd.fderiv_right (by norm_num)).contDiffAt.locallyLipschitzAt
    exact isC1PlusAt_iff.2 ⟨Eventually.of_forall fun y ↦ hcd.differentiable (by norm_num) y, L, U,
      hU, LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ by
        simpa only [gradient, LinearIsometryEquiv.dist_map] using hLip.dist_le_mul y₁ hy₁ y₂ hy₂⟩
  have hU_sub_Ω : ball x₀ (s₀ / 18 / 2) ⊆ Ω := fun z hz ↦
    hcb2_Ω (ball_subset_closedBall (ball_subset_ball (by linarith) hz))
  have hF_lip_U : IsLocallyLipschitzOn F (ball x₀ (s₀ / 18 / 2)) := hlipF.mono hU_sub_Ω
  have hF_ld_U : IsLowerDefiniteOn F (ball x₀ (s₀ / 18 / 2)) ρ :=
    isLowerDefiniteOn_iff.2 fun z hz ↦ isLowerDefiniteOn_iff.1 hld z (hU_sub_Ω hz)
  have hm₁_le_x₀ :=
    le_toReal_of_coe_le hx₀_top₁ (hbot x₀) (hm₁_cb x₀ (mem_closedBall_self hs₀.le))
  set K_init : ℝ := (L₂ : ℝ) / ρ + Real.sqrt (((φ₁ x₀).toReal - m₁) / ρ) + 1
  have hK_init_pos : 0 < K_init := by positivity
  set β₀ : ℝ := min 1 ((s₀ / 18 / (5 * K_init)) ^ 2)
  have hβ₀ : 0 < β₀ := lt_min one_pos (by positivity)
  have hκ_lt : Real.sqrt β₀ * ((L₂ : ℝ) * Real.sqrt β₀ / ρ +
      Real.sqrt (((φ₁ x₀).toReal - m₁) / ρ)) < s₀ / 18 / 4 := by
    have hrt1 : Real.sqrt β₀ ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (min_le_left _ _)
    have hrt2 : Real.sqrt β₀ ≤ s₀ / 18 / (5 * K_init) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ s₀ / 18 / (5 * K_init))]
      exact Real.sqrt_le_sqrt (min_le_right _ _)
    have hκ_le : (L₂ : ℝ) * Real.sqrt β₀ / ρ +
        Real.sqrt (((φ₁ x₀).toReal - m₁) / ρ) ≤ K_init := by
      have : (L₂ : ℝ) * Real.sqrt β₀ / ρ ≤ (L₂ : ℝ) / ρ := by
        gcongr; exact mul_le_of_le_one_right L₂.coe_nonneg hrt1
      dsimp [K_init]; linarith
    have : s₀ / 18 / (5 * K_init) * K_init = s₀ / 18 / 5 := by field_simp [hK_init_pos.ne']
    linarith [mul_le_mul hrt2 hκ_le (by positivity) (by positivity)]
  set β : ℝ := β₀ / 2; have hβ : 0 < β := half_pos hβ₀; have hβ_lt_β₀ : β < β₀ := half_lt_self hβ₀
  -- Claim 1: approximate maximal solutions on [0, β₀]
  have hex_max : ∀ lam : ℝ, 0 < lam → lam < lam₀ →
      ∃ e ∈ extSolSet (fun z ↦ (e1 lam z : EReal)) (e2 lam) F (ball x₀ (s₀ / 18 / 2)) x₀ ρ,
        (β₀ : EReal) < e.tau := fun lam hlam hlam_lt ↦ by
    have he1_c1p : IsC1PlusOn (e1 lam) (ball x₀ (s₀ / 18)) := (henv lam hlam hlam_lt).1
    have h1_u : IsC1PlusOn (e1 lam) (ball x₀ (s₀ / 18 / 2)) :=
      isC1PlusOn_iff.2 fun z hz ↦ isC1PlusOn_iff.1 he1_c1p z (ball_subset_ball (by linarith) hz)
    have h2_u : IsC1PlusOn (e2 lam) (ball x₀ (s₀ / 18 / 2)) := isC1PlusOn_iff.2 fun z hz ↦
      isC1PlusOn_iff.1 (he2_c1p lam hlam) z (ball_subset_ball (by linarith) hz)
    obtain ⟨T₁, hT₁, y₀, hy0, hy_ac, hy_U, hy_int⟩ := local_smooth_sol_in_open hρ isOpen_ball
      (mem_ball_self (half_pos hr₀)) h1_u h2_u hF_lip_U hF_ld_U
    obtain ⟨e, he_mem, he_max⟩ := prop_maximal ⟨_, mk_smooth_extSol_aux hρ hT₁ h1_u h2_u hF_lip_U
      hF_ld_U hy_U hy0 hy_ac (Eventually.of_forall fun _ ↦ ⟨rfl, rfl⟩) hy_int⟩
    exact ⟨e, he_mem, extSol_maximal_tau_gt hr₀ hρ hm₁_le_x₀ hβ₀ hκ_lt he1_c1p (he2_c1p lam hlam)
      ((hmb_all lam hlam).2 x₀ hx₀_cb_bar hx₀_top₁) (fun z _ ↦ (hmb_all lam hlam).1 z)
      (lipschitzWith_radialMollification_aux hg₂_lip hlam) hF_lip_U hF_ld_U he_mem he_max⟩
  let lamSeq0 : ℕ → ℝ := fun n ↦ min (lam₀ / 2) (1 / ((n : ℝ) + 1))
  have hlam0_ioo : ∀ n, lamSeq0 n ∈ Ioo 0 lam₀ := fun n ↦
    ⟨lt_min (half_pos hlam₀) (by positivity), (min_le_left _ _).trans_lt (half_lt_self hlam₀)⟩
  have hlam0_lim : Tendsto lamSeq0 atTop (𝓝 0) := squeeze_zero (fun n ↦ (hlam0_ioo n).1.le)
    (fun n ↦ min_le_right _ _) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose e_seq he_mem he_tau using fun n ↦ hex_max (lamSeq0 n) (hlam0_ioo n).1 (hlam0_ioo n).2
  have hβ_lt_tau : ∀ n, (β : EReal) < (e_seq n).tau := fun n ↦
    (EReal.coe_lt_coe_iff.2 hβ_lt_β₀).trans (he_tau n)
  -- Claim 2: uniform Hölder and L² bounds
  set κ_β : ℝ := (L₂ : ℝ) * Real.sqrt β / ρ + Real.sqrt (((φ₁ x₀).toReal - m₁) / ρ)
  have hκβ_nn : 0 ≤ κ_β := by positivity
  have hκβ_lt : Real.sqrt β * κ_β < s₀ / 18 / 4 := (mul_le_mul (Real.sqrt_le_sqrt hβ_lt_β₀.le)
    (by dsimp [κ_β]; gcongr :
      κ_β ≤ (L₂ : ℝ) * Real.sqrt β₀ / ρ + Real.sqrt (((φ₁ x₀).toReal - m₁) / ρ))
    hκβ_nn (Real.sqrt_nonneg _)).trans_lt hκ_lt
  have hap_seq : ∀ n, Real.sqrt (∫ r in (0 : ℝ)..β, ‖deriv (e_seq n).x r‖ ^ 2) ≤ κ_β ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ β →
        ‖(e_seq n).x t - (e_seq n).x s‖ ≤ κ_β * Real.sqrt (t - s) := fun n ↦
    extSol_smooth_apriori hρ hm₁_le_x₀ ((hmb_all _ (hlam0_ioo n).1).2 x₀ hx₀_cb_bar hx₀_top₁)
      (fun z _ ↦ (hmb_all _ (hlam0_ioo n).1).1 z)
      (lipschitzWith_radialMollification_aux hg₂_lip (hlam0_ioo n).1)
      (he_mem n) hβ.le (hβ_lt_tau n)
  have hx0_cb4 : ∀ n, ∀ t ∈ Icc (0 : ℝ) β, (e_seq n).x t ∈ closedBall x₀ (s₀ / 18 / 4) :=
    fun n t ht ↦ by
      rw [mem_closedBall, dist_eq_norm]; have h1 := (hap_seq n).2 0 t le_rfl ht.1 ht.2
      rw [(mem_extSolSet_iff.1 (he_mem n)).2.2.1, sub_zero] at h1
      linarith only [h1, mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) hκβ_nn, hκβ_lt,
        mul_comm κ_β (Real.sqrt β)]
  set μ : Measure ℝ := volume.restrict (Icc 0 β)
  have : Fact (volume (Icc (0 : ℝ) β) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  let v0 (n : ℕ) (t : ℝ) : E := gradient (e1 (lamSeq0 n)) ((e_seq n).x t)
  let w0 (n : ℕ) (t : ℝ) : E := gradient (e2 (lamSeq0 n)) ((e_seq n).x t)
  have hdx0_lp : ∀ n, MemLp (deriv (e_seq n).x) 2 μ := fun n ↦
    ((mem_extSolSet_iff.1 (he_mem n)).2.2.2.2.2.2.1 β hβ.le (hβ_lt_tau n)).2.2
  have hae_both : ∀ n, (∀ᵐ t ∂μ, (e_seq n).v t = v0 n t ∧ (e_seq n).w t = w0 n t) ∧
      (∀ᵐ t ∂μ, -(v0 n t + w0 n t) ∈
        graphicalDerivSingle F ((e_seq n).x t) (deriv (e_seq n).x t)) := fun n ↦ by
    have h := extSol_smooth_ae_eq
      (isC1PlusOn_iff.2 fun z hz ↦ isC1PlusOn_iff.1 (henv _ (hlam0_ioo n).1 (hlam0_ioo n).2).1 z
        (ball_subset_ball (by linarith) hz))
      (isC1PlusOn_iff.2 fun z hz ↦ isC1PlusOn_iff.1 (he2_c1p _ (hlam0_ioo n).1) z
        (ball_subset_ball (by linarith) hz)) hF_lip_U (he_mem n) hβ.le (hβ_lt_tau n)
    exact ⟨h.1, by filter_upwards [h.1, h.2] with t ⟨hvt, hwt⟩ hgd
                   dsimp only [v0, w0, e1]; rwa [← hvt, ← hwt]⟩
  have hv0_lp : ∀ n, MemLp (v0 n) 2 μ := fun n ↦
    ((mem_extSolSet_iff.1 (he_mem n)).2.2.2.2.2.2.1 β hβ.le (hβ_lt_tau n)).1.ae_eq
      ((hae_both n).1.mono fun _ h ↦ h.1)
  have hw0_lp : ∀ n, MemLp (w0 n) 2 μ := fun n ↦
    ((mem_extSolSet_iff.1 (he_mem n)).2.2.2.2.2.2.1 β hβ.le (hβ_lt_tau n)).2.1.ae_eq
      ((hae_both n).1.mono fun _ h ↦ h.2)
  have hdx0_norm_le : ∀ n, ‖(hdx0_lp n).toLp (deriv (e_seq n).x)‖ ≤ κ_β := fun n ↦ by
    have hsq : ‖(hdx0_lp n).toLp (deriv (e_seq n).x)‖ ^ 2 =
        ∫ r in (0 : ℝ)..β, ‖deriv (e_seq n).x r‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_toLp _ (hdx0_lp n),
        intervalIntegral.integral_of_le hβ.le, integral_congr_ae <| (hdx0_lp n).coeFn_toLp.mono
          fun r hr ↦ by rw [hr, real_inner_self_eq_norm_sq]]
      dsimp only [μ]; rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]; exact (hap_seq n).1
  have hw0_norm_le : ∀ n, ‖(hw0_lp n).toLp (w0 n)‖ ≤ (L₂ : ℝ) * Real.sqrt β := fun n ↦
    (norm_toLp_le_of_ae_le (hw0_lp n) (memLp_const (L₂ : ℝ)) (Eventually.of_forall fun _ ↦
      norm_gradient_radialMollification_le_aux hg₂_lip (hlam0_ioo n).1 _)).trans_eq
      (norm_toLp_const_Icc hβ.le L₂.coe_nonneg)
  set C_v0 : ℝ := (L_F : ℝ) * κ_β + (L₂ : ℝ) * Real.sqrt β
  have hv0_norm_le : ∀ n, ‖(hv0_lp n).toLp (v0 n)‖ ≤ C_v0 := fun n ↦ by
    have hle1 := norm_toLp_le_of_ae_le (hv0_lp n)
      (((hdx0_lp n).norm.const_mul (L_F : ℝ)).add (memLp_const (L₂ : ℝ))) <| by
      filter_upwards [(hae_both n).2, ae_restrict_mem measurableSet_Icc] with t hgd ht
      have hvw_le := graphicalDerivSingle_norm_le_of_lipschitzOn ⟨ball x₀ (2 * s₀),
        isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) (hx0_cb4 n t ht)),
        hLipF_U.mono fun z hz ↦ (hs_sub (hcb2_sub (ball_subset_closedBall hz))).2.2.2.1⟩ hgd
      rw [norm_neg] at hvw_le
      have htri : ‖v0 n t‖ ≤ ‖v0 n t + w0 n t‖ + ‖w0 n t‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (v0 n t + w0 n t) (w0 n t)
      have hw0_le :=
        norm_gradient_radialMollification_le_aux hg₂_lip (hlam0_ioo n).1 ((e_seq n).x t)
      change ‖v0 n t‖ ≤ (L_F : ℝ) * ‖deriv (e_seq n).x t‖ + (L₂ : ℝ); linarith
    have hle2 : ‖(((hdx0_lp n).norm.const_mul (L_F : ℝ)).add
        (memLp_const (L₂ : ℝ) (μ := μ) (p := 2))).toLp _‖ ≤
        ‖((hdx0_lp n).norm.const_mul (L_F : ℝ)).toLp _‖ +
        ‖(memLp_const (L₂ : ℝ) (μ := μ) (p := 2)).toLp _‖ := by
      rw [MemLp.toLp_add]; exact norm_add_le _ _
    have hle3 : ‖((hdx0_lp n).norm.const_mul (L_F : ℝ)).toLp _‖ ≤ (L_F : ℝ) * κ_β := by
      rw [Lp.norm_toLp, show (fun t ↦ (L_F : ℝ) * ‖deriv (e_seq n).x t‖) =
          (L_F : ℝ) • fun t ↦ ‖deriv (e_seq n).x t‖ from rfl, eLpNorm_const_smul,
        ENNReal.toReal_mul, Real.eNorm_eq_ofReal L_F.coe_nonneg,
        ENNReal.toReal_ofReal L_F.coe_nonneg, eLpNorm_norm _ (hdx0_lp n).aestronglyMeasurable,
        ← Lp.norm_toLp (deriv (e_seq n).x) (hdx0_lp n)]
      exact mul_le_mul_of_nonneg_left (hdx0_norm_le n) L_F.coe_nonneg
    dsimp [C_v0]; linarith [norm_toLp_const_Icc hβ.le L₂.coe_nonneg]
  -- Claim 3: Arzelà–Ascoli + 3 weak L² extractions
  have : CompactSpace (Icc (0 : ℝ) β) := isCompact_iff_compactSpace.1 isCompact_Icc
  let f_seq : ℕ → C(Icc (0 : ℝ) β, E) := fun n ↦ ⟨fun t ↦ (e_seq n).x t.1,
    ((mem_extSolSet_iff.1 (he_mem n)).2.2.2.1 β hβ.le (hβ_lt_tau n) |>.continuousOn
      hβ.le).comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  obtain ⟨x_c, hx_c_mem, φ₁_idx, hφ₁_mono, hx_unif_c⟩ :=
    (isCompact_holder_half_aux (β := β) (R := s₀ / 18 / 4) (x₀ := x₀) hκβ_nn).isSeqCompact
      (x := f_seq) fun n ↦ ⟨fun t ↦ hx0_cb4 n t.1 t.2, fun s t ↦ by
      dsimp [f_seq]; rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
      rcases le_total s.1 t.1 with hle | hle
      · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
        exact (hap_seq n).2 s.1 t.1 s.2.1 hle t.2.2
      · rw [abs_of_nonneg (sub_nonneg.2 hle)]; exact (hap_seq n).2 t.1 s.1 t.2.1 hle s.2.2⟩
  obtain ⟨u_lp, _, φ₂_idx, hφ₂_mono, hdx_weak1⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded (fun k ↦ hdx0_norm_le (φ₁_idx k))
  obtain ⟨v_lp, _, φ₃_idx, hφ₃_mono, hv_weak1⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded (fun k ↦ hv0_norm_le (φ₁_idx (φ₂_idx k)))
  obtain ⟨w_lp, _, φ₄_idx, hφ₄_mono, hw_weak1⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded
      (fun k ↦ hw0_norm_le (φ₁_idx (φ₂_idx (φ₃_idx k))))
  let σ : ℕ → ℕ := fun k ↦ φ₁_idx (φ₂_idx (φ₃_idx (φ₄_idx k)))
  have hσ_mono : StrictMono σ := hφ₁_mono.comp (hφ₂_mono.comp (hφ₃_mono.comp hφ₄_mono))
  let x : ℝ → E := fun t ↦ x_c (Set.projIcc 0 β hβ.le t)
  let u : ℝ → E := u_lp; let v : ℝ → E := v_lp; let w : ℝ → E := w_lp
  have hu_lp : MemLp u 2 μ := Lp.memLp u_lp; have hv_lp : MemLp v 2 μ := Lp.memLp v_lp
  have hw_lp : MemLp w 2 μ := Lp.memLp w_lp
  have hx_unif : ∀ eps > (0 : ℝ), ∃ N, ∀ k ≥ N, ∀ t ∈ Icc (0 : ℝ) β,
      ‖(e_seq (σ k)).x t - x t‖ < eps := fun eps heps ↦ by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
      (hx_unif_c.comp (hφ₂_mono.comp (hφ₃_mono.comp hφ₄_mono)).tendsto_atTop) eps heps
    exact ⟨N, fun k hk t ht ↦ by
      simpa [f_seq, x, Set.projIcc_of_mem hβ.le ht, dist_eq_norm] using
        (ContinuousMap.dist_apply_le_dist ⟨t, ht⟩).trans_lt (hN k hk)⟩
  have hx_pt : ∀ t ∈ Icc (0 : ℝ) β, Tendsto (fun k ↦ (e_seq (σ k)).x t) atTop (𝓝 (x t)) :=
    fun t ht ↦ Metric.tendsto_atTop.2 fun eps heps ↦ let ⟨N, hN⟩ := hx_unif eps heps
      ⟨N, fun k hk ↦ by rw [dist_eq_norm]; exact hN k hk t ht⟩
  have hdx_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp E 2 μ)
      ((hdx0_lp (σ k)).toLp (deriv (e_seq (σ k)).x))) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 2 μ) (hu_lp.toLp u))) := by
    rw [Lp.toLp_coeFn u_lp hu_lp]; exact hdx_weak1.comp (hφ₃_mono.comp hφ₄_mono).tendsto_atTop
  have hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp E 2 μ) ((hv0_lp (σ k)).toLp (v0 (σ k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 2 μ) (hv_lp.toLp v))) := by
    rw [Lp.toLp_coeFn v_lp hv_lp]; exact hv_weak1.comp hφ₄_mono.tendsto_atTop
  have hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp E 2 μ) ((hw0_lp (σ k)).toLp (w0 (σ k)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp E 2 μ) (hw_lp.toLp w))) := by
    rw [Lp.toLp_coeFn w_lp hw_lp]; exact hw_weak1
  have hu_int := intervalIntegrable_of_memLp le_rfl hβ.le le_rfl hu_lp
  have hx_rep : ∀ t ∈ Icc (0 : ℝ) β, x t = x 0 + ∫ τ in (0 : ℝ)..t, u τ := fun t ht ↦ by
    have hsub := tendsto_nhds_unique ((hx_pt t ht).sub (hx_pt 0 ⟨le_rfl, hβ.le⟩))
      ((tendsto_intervalIntegral_of_weak_L2 le_rfl ht.1 ht.2 (fun k ↦ hdx0_lp (σ k)) hu_lp
        hdx_weak).congr fun k ↦ (((mem_extSolSet_iff.1 (he_mem (σ k))).2.2.2.1 β hβ.le
          (hβ_lt_tau (σ k))).mono le_rfl ht.1 ht.2).integral_deriv_eq_sub ht.1)
    rw [← hsub]; abel
  have hx_ac : ODE.IsAbsolutelyContinuousOn x 0 β := ⟨u, hu_int, hx_rep⟩
  have hdx_eq : ∀ᵐ t ∂μ, deriv x t = u t :=
    (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hβ.le hu_int hx_rep).mono fun _ h ↦ h.deriv
  have hx₀_eq : x 0 = x₀ := tendsto_nhds_unique (hx_pt 0 ⟨le_rfl, hβ.le⟩)
    (tendsto_const_nhds.congr fun k ↦ ((mem_extSolSet_iff.1 (he_mem (σ k))).2.2.1).symm)
  have hx_cb4 : ∀ t ∈ Icc (0 : ℝ) β, x t ∈ closedBall x₀ (s₀ / 18 / 4) := fun t ht ↦ by
    dsimp [x]; rw [Set.projIcc_of_mem hβ.le ht]; exact hx_c_mem.1 ⟨t, ht⟩
  -- Claim 4: integral equation
  have hF_int : ∀ t ∈ Icc (0 : ℝ) β, F (x t) = F x₀ - ∫ r in (0 : ℝ)..t, (v r + w r) :=
    fun t ht ↦ by
      have hx_Ω : x t ∈ Ω := hU_sub_Ω (closedBall_subset_ball (by linarith) (hx_cb4 t ht))
      have h_rhs : Tendsto (fun k ↦ F x₀ - ((∫ r in (0 : ℝ)..t, v0 (σ k) r) +
          ∫ r in (0 : ℝ)..t, w0 (σ k) r)) atTop (𝓝 (F x₀ - ∫ r in (0 : ℝ)..t, (v r + w r))) := by
        rw [intervalIntegral.integral_add (intervalIntegrable_of_memLp le_rfl ht.1 ht.2 hv_lp)
          (intervalIntegrable_of_memLp le_rfl ht.1 ht.2 hw_lp)]
        exact tendsto_const_nhds.sub
          ((tendsto_intervalIntegral_of_weak_L2 le_rfl ht.1 ht.2 (fun k ↦ hv0_lp (σ k)) hv_lp
            hv_weak).add (tendsto_intervalIntegral_of_weak_L2 le_rfl ht.1 ht.2
              (fun k ↦ hw0_lp (σ k)) hw_lp hw_weak))
      refine tendsto_nhds_unique (((hlipF.continuousOn.continuousWithinAt hx_Ω).continuousAt
        (hΩ_open.mem_nhds hx_Ω)).tendsto.comp (hx_pt t ht)) (h_rhs.congr fun k ↦ ?_)
      have hfk := (mem_extSolSet_iff.1 (he_mem (σ k))).2.2.2.2.2.2.2.2.1 t ht.1
        ((EReal.coe_le_coe_iff.2 ht.2).trans_lt (hβ_lt_tau (σ k)))
      dsimp only [Function.comp_apply]
      rw [hfk, ← intervalIntegral.integral_add
        (intervalIntegrable_of_memLp le_rfl ht.1 ht.2 (hv0_lp (σ k)))
        (intervalIntegrable_of_memLp le_rfl ht.1 ht.2 (hw0_lp (σ k)))]
      congr 1; refine (intervalIntegral.integral_congr_ae ?_).symm
      have hae := (ae_restrict_iff' measurableSet_Ioc).1 <| ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) (hae_both (σ k)).1
      filter_upwards [hae] with r hr hr_u
      rw [uIoc_of_le ht.1] at hr_u; rw [(hr hr_u).1, (hr hr_u).2]
  -- Claims 5–7: subdifferential inclusions, AC of φ ∘ x, and energetic descent
  let lams : ℕ → ℝ := fun k ↦ lamSeq0 (σ k); let xs : ℕ → ℝ → E := fun k ↦ (e_seq (σ k)).x
  have hxs0 : ∀ k, xs k 0 = x₀ := fun k ↦ (mem_extSolSet_iff.1 (he_mem (σ k))).2.2.1
  have happrox_desc : ∀ k, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ β →
      ρ * ∫ r in s..t, ‖deriv (xs k) r‖ ^ 2 ≤ (e1 (lams k) (xs k s) + e2 (lams k) (xs k s)) -
        (e1 (lams k) (xs k t) + e2 (lams k) (xs k t)) := fun k s t hs hst htβ ↦ by
    have hd := (mem_extSolSet_iff.1 (he_mem (σ k))).2.2.2.2.2.2.2.2.2 s t hs hst
      ((EReal.coe_le_coe_iff.2 htβ).trans_lt (hβ_lt_tau (σ k)))
    simp only [objFun_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hd; linarith only [hd]
  clear hplr₁ hlipF hld hplrAt hs₁ hU₂ hLip₂_U hUF hLipF_U hU_low hm₀ hs_all hs_sub h2cs₀
    hcb2_sub hcb2_U₂ hr₀ hyBar hφ₂_holder he2_c1p hU_sub_Ω hF_lip_U hF_ld_U hK_init_pos hβ₀
    hκ_lt hβ_lt_β₀ hex_max hκβ_nn hκβ_lt hap_seq hae_both hdx0_norm_le hw0_norm_le
    hx_c_mem hφ₁_mono hx_unif_c hφ₂_mono hdx_weak1 hφ₃_mono hv_weak1 hφ₄_mono hw_weak1 hu_int
    hx_rep hΩ_open hx₀_mem f_seq he_mem he_tau hβ_lt_tau
  have hlams_ioo : ∀ k, lams k ∈ Ioo 0 lam₀ := fun k ↦ hlam0_ioo (σ k)
  have hlams_lim : Tendsto lams atTop (𝓝 0) := hlam0_lim.comp hσ_mono.tendsto_atTop
  have hx_ball : ∀ t ∈ Icc (0 : ℝ) β, x t ∈ ball x₀ (s₀ / 18) := fun t ht ↦
    closedBall_subset_ball (by linarith only [hs₀]) (hx_cb4 t ht)
  have he1_le : ∀ lam ∈ Ioo 0 lam₀, ∀ z ∈ ball x₀ (s₀ / 18), φ₁ z ≠ ⊤ →
      e1 lam z ≤ (φ₁ z).toReal := fun lam h z hz hz_top ↦ (hmb_all lam h.1).2 z (by
    rw [mem_closedBall, dist_eq_norm]
    have hz' : ‖z - x₀‖ < s₀ / 18 := by simpa [mem_ball, dist_eq_norm] using hz
    have := norm_sub_le_norm_sub_add_norm_sub z x₀ xBar; rw [norm_sub_rev x₀ xBar] at this
    linarith only [hs₀, hxBar_lt, hz', this]) hz_top
  have he1_step : ∀ lam ∈ Ioo 0 lam₀, ∀ z ∈ ball x₀ (s₀ / 18),
      p_map lam z ∈ closedBall x₀ s₀ ∧ φ₁ (p_map lam z) ≠ ⊤ ∧
        e1 lam z = (φ₁ (p_map lam z)).toReal + (lam / 2) * ‖gradient (e1 lam) z‖ ^ 2 ∧
        gradient (e1 lam) z ∈ innerErealClarkeSubdiff φ₁ (p_map lam z) ∧
        z - p_map lam z = lam • gradient (e1 lam) z := fun lam h z hz ↦ by
    have he := henv lam h.1 h.2; have hp_x₀ : ‖p_map lam z - x₀‖ < 63 / 8 * (s₀ / 18) := by
      simpa [mem_ball, dist_eq_norm] using he.2.2.2.1.1 ⟨z, hz, rfl⟩
    have hp_cb_bar : p_map lam z ∈ closedBall xBar (s₀ / 2) := by
      rw [mem_closedBall, dist_eq_norm]
      have := norm_sub_le_norm_sub_add_norm_sub (p_map lam z) x₀ xBar
      rw [norm_sub_rev x₀ xBar] at this; linarith only [hs₀, hxBar_lt, hp_x₀, this]
    have hsub : gradient (e1 lam) z ∈ innerErealClarkeSubdiff φ₁ (p_map lam z) :=
      he.2.2.2.2.1 z hz
    have hp_top : φ₁ (p_map lam z) ≠ ⊤ := innerErealClarkeSubdiff_ne_top hsub
    have hzp : z - p_map lam z = lam • gradient (e1 lam) z := by
      change z - TauCeti.proximalMap φBar₁ lam.toNNReal z =
        lam • gradient (TauCeti.moreauEnvelope φBar₁ lam.toNNReal) z
      rw [he.2.2.1 z hz, smul_smul, mul_inv_cancel₀ h.1.ne', one_smul]
    have hmy := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1
      (TauCeti.proximalMap_mem_of_nonempty (he.2.1.1 z hz).1)).2
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (Real.toNNReal_pos.2 h.1),
      dist_eq_norm] at hmy
    change φBar₁ (p_map lam z) +
      (((‖z - p_map lam z‖ ^ 2 / (2 * (lam.toNNReal : ℝ)) : ℝ) : EReal)) = _ at hmy
    dsimp only [φBar₁] at hmy
    rw [localCutoff_of_mem hp_cb_bar, ← EReal.coe_toReal hp_top (hbot _), ← EReal.coe_add] at hmy
    refine ⟨by rw [mem_closedBall, dist_eq_norm]; linarith only [hs₀, hp_x₀],
      hp_top, ?_, hsub, hzp⟩
    dsimp only [e1]
    rw [TauCeti.moreauEnvelope_def, ← hmy, EReal.toReal_coe, Real.coe_toNNReal lam h.1.le,
      hzp, norm_smul, Real.norm_of_nonneg h.1.le]
    dsimp only [e1]; field_simp [h.1.ne']
  have he1_liminf := fun z hz ↦
    ((henv (lamSeq0 0) (hlam0_ioo 0).1 (hlam0_ioo 0).2).2.2.2.2.2.2 z hz).2.1
  have he1_lim := fun z hz hz_top ↦
    ((henv (lamSeq0 0) (hlam0_ioo 0).1 (hlam0_ioo 0).2).2.2.2.2.2.2 z hz).2.2.2 hz_top
  have he2_pt : ∀ t ∈ Icc (0 : ℝ) β,
      Tendsto (fun k ↦ e2 (lams k) (xs k t)) atTop (𝓝 (φ₂ (x t))) := fun t ht ↦ by
    rw [← hg₂_eq (closedBall_subset_closedBall (by linarith only [hs₀]) (hx_cb4 t ht)),
      tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
      simpa [mul_zero, add_zero] using (hlams_lim.const_mul (L₂ : ℝ)).add
        ((tendsto_iff_norm_sub_tendsto_zero.1 (hx_pt t ht)).const_mul (L₂ : ℝ)))
    rw [Real.norm_eq_abs]
    have h1 := abs_radialMollification_sub_le_of_lipschitzWith (hlams_ioo k).1
      normalizedRadialBump_nonneg (fun _ ↦ normalizedRadialBump_eq_zero_of_one_le_norm)
      integral_normalizedRadialBump hg₂_lip (x := xs k t)
    have h2 : |g₂ (xs k t) - g₂ (x t)| ≤ (L₂ : ℝ) * ‖xs k t - x t‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hg₂_lip.dist_le_mul (xs k t) (x t)
    linarith only [h1, h2, abs_sub_le (e2 (lams k) (xs k t)) (g₂ (xs k t)) (g₂ (x t))]
  have he1_ub : ∀ k, ∀ t ∈ Icc (0 : ℝ) β, e1 (lams k) (xs k t) ≤
      (φ₁ x₀).toReal + (e2 (lams k) x₀ - e2 (lams k) (xs k t)) := fun k t ht ↦ by
    have hd := happrox_desc k 0 t le_rfl ht.1 ht.2; rw [hxs0 k] at hd
    have hnn : 0 ≤ ρ * ∫ r in (0 : ℝ)..t, ‖deriv (xs k) r‖ ^ 2 :=
      mul_nonneg hρ.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
    linarith only [hd, hnn, he1_le _ (hlams_ioo k) x₀ (mem_ball_self (by positivity)) hx₀_top₁]
  have hx_obj_le : ∀ t ∈ Icc (0 : ℝ) β, objFun φ₁ φ₂ (x t) ≤ objFun φ₁ φ₂ x₀ := fun t ht ↦ by
    have he2_x₀ : Tendsto (fun k ↦ e2 (lams k) x₀) atTop (𝓝 (φ₂ x₀)) := by
      simpa only [hxs0, hx₀_eq] using he2_pt 0 ⟨le_rfl, hβ.le⟩
    have hφ₁_le : φ₁ (x t) ≤ (((φ₁ x₀).toReal + (φ₂ x₀ - φ₂ (x t)) : ℝ) : EReal) :=
      (he1_liminf (x t) (hx_ball t ht) (fun k ↦ xs k t) lams (hx_pt t ht)
        (fun k ↦ (hlams_ioo k).1) hlams_lim).trans <| by
        rw [← (EReal.tendsto_coe.2 (tendsto_const_nhds.add (he2_x₀.sub (he2_pt t ht)))).liminf_eq]
        exact liminf_le_liminf <| Eventually.of_forall fun k ↦
          EReal.coe_le_coe_iff.2 (he1_ub k t ht)
    have hxt_top := ne_top_of_le_ne_top (EReal.coe_ne_top _) hφ₁_le
    rw [objFun_apply, objFun_apply, ← EReal.coe_toReal hxt_top (hbot _), ← EReal.coe_add,
      ← EReal.coe_toReal hx₀_top₁ (hbot x₀), ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [← EReal.coe_toReal hxt_top (hbot _), EReal.coe_le_coe_iff] at hφ₁_le
    linarith only [hφ₁_le]
  set M₁ : ℝ := (φ₁ x₀).toReal + (L₂ : ℝ) * (s₀ / 18 / 4) + 1; have hm₁_le_M₁ : m₁ ≤ M₁ := by
    dsimp [M₁]; linarith only [hm₁_le_x₀, show 0 ≤ (L₂ : ℝ) * (s₀ / 18 / 4) by positivity]
  have he1_le_M₁ : ∀ k, ∀ t ∈ Icc (0 : ℝ) β, e1 (lams k) (xs k t) ≤ M₁ := fun k t ht ↦ by
    have hlip := (lipschitzWith_radialMollification_aux hg₂_lip (hlams_ioo k).1).dist_le_mul
      x₀ (xs k t)
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hlip
    have hxt_d : ‖xs k t - x₀‖ ≤ s₀ / 18 / 4 := by
      simpa [mem_closedBall, dist_eq_norm] using hx0_cb4 (σ k) t ht
    dsimp [M₁]; linarith only [he1_ub k t ht, (abs_le.1 hlip).2,
      mul_le_mul_of_nonneg_left hxt_d L₂.coe_nonneg]
  have hx_fin : ∀ t ∈ Icc (0 : ℝ) β, φ₁ (x t) ≠ ⊤ ∧ (φ₁ (x t)).toReal ≤ M₁ := fun t ht ↦ by
    have h1 := hx_obj_le t ht; have htop := objFun_ne_top_iff.1 (ne_top_of_le_ne_top hx₀_top h1)
    rw [objFun_apply, objFun_apply, ← EReal.coe_toReal htop (hbot _), ← EReal.coe_add,
      ← EReal.coe_toReal hx₀_top₁ (hbot x₀), ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    have hd := hg₂_lip.dist_le_mul x₀ (x t)
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev, hg₂_eq (mem_closedBall_self (by positivity)),
      hg₂_eq (closedBall_subset_closedBall (by linarith only [hs₀]) (hx_cb4 t ht))] at hd
    have hxt_d : ‖x t - x₀‖ ≤ s₀ / 18 / 4 := by
      simpa [mem_closedBall, dist_eq_norm] using hx_cb4 t ht
    refine ⟨htop, by
      dsimp [M₁]; linarith only [h1, (abs_le.1 hd).2,
        mul_le_mul_of_nonneg_left hxt_d L₂.coe_nonneg]⟩
  let p_seq (k : ℕ) (t : ℝ) : E := p_map (lams k) (xs k t)
  have hp_step : ∀ k, ∀ t ∈ Icc (0 : ℝ) β, p_seq k t ∈ closedBall x₀ s₀ ∧ φ₁ (p_seq k t) ≠ ⊤ ∧
        e1 (lams k) (xs k t) = (φ₁ (p_seq k t)).toReal + (lams k / 2) * ‖v0 (σ k) t‖ ^ 2 ∧
        v0 (σ k) t ∈ innerErealClarkeSubdiff φ₁ (p_seq k t) ∧
        xs k t - p_seq k t = lams k • v0 (σ k) t := fun k t ht ↦
    he1_step _ (hlams_ioo k) (xs k t)
      (closedBall_subset_ball (by linarith only [hs₀]) (hx0_cb4 (σ k) t ht))
  have hp_unif : ∀ eps > (0 : ℝ), ∃ N, ∀ k ≥ N, ∀ t ∈ Icc (0 : ℝ) β,
      ‖p_seq k t - x t‖ < eps := fun eps heps ↦ by
    obtain ⟨N₁, hN₁⟩ := hx_unif (eps / 2) (half_pos heps)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 (show Tendsto
      (fun k ↦ Real.sqrt (2 * lams k * (M₁ - m₁))) atTop (𝓝 0) by
        simpa [mul_zero, zero_mul] using ((hlams_lim.const_mul 2).mul_const (M₁ - m₁)).sqrt)
      (eps / 2) (half_pos heps)
    refine ⟨max N₁ N₂, fun k hk t ht ↦ ?_⟩
    obtain ⟨hp_cb, hp_top, he1_eq, _, hxp_eq⟩ := hp_step k t ht
    have hpx_sq : ‖p_seq k t - xs k t‖ ^ 2 ≤ 2 * lams k * (M₁ - m₁) := by
      rw [norm_sub_rev, hxp_eq, norm_smul, Real.norm_of_nonneg (hlams_ioo k).1.le, mul_pow]
      nlinarith [he1_le_M₁ k t ht, (hlams_ioo k).1, he1_eq,
        le_toReal_of_coe_le hp_top (hbot _) (hm₁_cb _ hp_cb)]
    have hpx_lt : ‖p_seq k t - xs k t‖ < eps / 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact (Real.sqrt_le_sqrt hpx_sq).trans_lt (by
        simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using
          hN₂ k (le_trans (le_max_right _ _) hk))
    linarith only [hpx_lt, norm_sub_le_norm_sub_add_norm_sub (p_seq k t) (xs k t) (x t),
      hN₁ k (le_trans (le_max_left _ _) hk) t ht]
  have hv_sub_ae : ∀ᵐ t ∂μ, v t ∈ innerErealClarkeSubdiff φ₁ (x t) :=
    mem_innerErealClarkeSubdiff_ae_of_tendsto_weak_L2 hbot hlsc₁ isOpen_ball hc hplr_s₁
      (fun k t ht ↦ hcb_s₁ (hp_step k t ht).1) (fun t ht ↦ hcb_s₁ (ball_subset_closedBall
        (ball_subset_ball (by linarith only [hs₀]) (hx_ball t ht))))
      (fun t ht ↦ (hx_fin t ht).1) (hx_ac.continuousOn hβ.le) hp_unif (fun k ↦ hv0_lp (σ k))
      hv_lp hv_weak (fun k ↦ ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
        (hp_step k t ht).2.2.2.1)
  have hw_sub_ae : ∀ᵐ t ∂μ, w t ∈ clarkeGradSubdiff φ₂ (x t) := by
    have h1 := mem_clarkeGradSubdiff_ae_of_tendsto_radialMollification_weak_L2 hg₂_lip
      (hx_ac.continuousOn hβ.le) hx_unif (fun k ↦ (hlams_ioo k).1) hlams_lim hw_lp
      (fun k ↦ hw0_lp (σ k)) hw_weak
    filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with t ht ht_icc
    rwa [← clarkeGradSubdiff_eq_of_eqOn isOpen_ball (fun z hz ↦ hg₂_eq (ball_subset_closedBall hz))
      (closedBall_subset_ball (by linarith only [hs₀]) (hx_cb4 t ht_icc))]
  have hdx_lp_x : MemLp (deriv x) 2 μ := hu_lp.ae_eq (hdx_eq.mono fun _ h ↦ h.symm)
  -- Claim 6: absolute continuity of `t ↦ (objFun φ₁ φ₂ (x t)).toReal` on `[0, β]`
  have hV_ac : ODE.IsAbsolutelyContinuousOn (fun t ↦ (objFun φ₁ φ₂ (x t)).toReal) 0 β := by
    obtain ⟨w₁, hw₁, hr₁⟩ := abs_cont_phi1_aux hbot hc hs₀ hβ hcb_s₁ hplr_s₁ hm₁_cb hm₁_le_M₁
      (fun k ↦ (hlam0_ioo k).1) (fun k ↦ (henv _ (hlam0_ioo k).1 (hlam0_ioo k).2).1)
      (fun k ↦ he1_le _ (hlam0_ioo k)) (fun k ↦ he1_step _ (hlam0_ioo k))
      (fun z hz hzt ↦ (he1_lim z hz hzt).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlam0_lim
          (Eventually.of_forall fun k ↦ (hlam0_ioo k).1)))
      hx_ac hx_ball hx_fin hv_lp hv_sub_ae hdx_lp_x
    obtain ⟨w₂, hw₂, hr₂⟩ := isAbsolutelyContinuousOn_comp_of_locallyLipschitzOn
      (hlip₂.mono fun z hz ↦ hcb2_Ω (ball_subset_closedBall
        (ball_subset_ball (by linarith only [hs₀]) hz))) hβ.le hx_ac hx_ball
    refine ⟨fun t ↦ w₁ t + w₂ t, hw₁.add hw₂, fun t ht ↦ ?_⟩
    have hsub : uIcc 0 t ⊆ uIcc 0 β := by
      rw [uIcc_of_le ht.1, uIcc_of_le hβ.le]; exact Icc_subset_Icc_right ht.2
    have h1 := hr₁ t ht; have h2 := hr₂ t ht; dsimp only [Function.comp_def] at h1 h2 ⊢
    rw [toReal_objFun (hbot (x t)) (hx_fin t ht).1, toReal_objFun (hbot (x 0))
      (hx_fin 0 ⟨le_rfl, hβ.le⟩).1, h1, h2, intervalIntegral.integral_add
        (hw₁.mono_set hsub) (hw₂.mono_set hsub)]; ring
  -- Claim 7: energetic descent inequality on `[0, β]`
  have hdesc : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ β →
      ((ρ * ∫ r in s..t, ‖deriv x r‖ ^ 2 : ℝ) : EReal) + objFun φ₁ φ₂ (x t) ≤
        objFun φ₁ φ₂ (x s) := by
    have hV_cont := hV_ac.continuousOn hβ.le
    clear hlsc₁ hx₀_top hx₀_top₁ hlip₂ hcb2_Ω hm₁_cb hxBar_lt hx₀_cb_bar henv hg₂_lip hg₂_eq
      hmb_all hm₁_le_x₀ hlam0_ioo hlam0_lim hx0_cb4 hw0_lp hσ_mono hv_lp hw_lp hx_unif hv_weak
      hw_weak hx_ac hx₀_eq hx_cb4 hF_int hxs0 he1_le he1_step he1_lim he1_ub hx_obj_le hm₁_le_M₁
      he1_le_M₁ hv_sub_ae hw_sub_ae hdx_lp_x hV_ac
    have hfatou : ∀ᵐ s ∂μ, liminf (fun k ↦ ENNReal.ofReal ‖v0 (σ k) s‖) atTop < ⊤ := by
      have hC_v : ∀ k, ∫ τ in Icc (0 : ℝ) β, ‖v0 (σ k) τ‖ ∂volume ≤ Real.sqrt β * max C_v0 0 :=
        fun k ↦ by
          have h1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 μ := memLp_const 1
          have hcs := real_inner_le_norm (h1.toLp _) ((hv0_lp (σ k)).norm.toLp _)
          rw [L2.inner_toLp _ (hv0_lp (σ k)).norm, integral_congr_ae (h1.coeFn_toLp.mono fun τ hτ ↦
            by change ⟪(h1.toLp _) τ, ‖v0 (σ k) τ‖⟫_ℝ = ‖v0 (σ k) τ‖
               rw [hτ, RCLike.inner_apply, conj_trivial, mul_one]), show ‖h1.toLp _‖ =
                 Real.sqrt β by simpa only [one_mul] using norm_toLp_const_Icc hβ.le zero_le_one]
            at hcs
          refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
          rw [Lp.norm_toLp, eLpNorm_norm _ (hv0_lp (σ k)).aestronglyMeasurable,
            ← Lp.norm_toLp (v0 (σ k)) (hv0_lp (σ k))]
          exact (hv0_norm_le (σ k)).trans (le_max_left _ _)
      have hf_aem : ∀ k, AEMeasurable (fun τ ↦ ENNReal.ofReal ‖v0 (σ k) τ‖) μ := fun k ↦
        ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (hv0_lp (σ k)).aestronglyMeasurable.norm.aemeasurable
      refine ae_lt_top' (AEMeasurable.liminf hf_aem) (((lintegral_liminf_le' hf_aem).trans <|
        liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal ((hv0_lp (σ k)).norm.integrable (by norm_num))
            (Eventually.of_forall fun _ ↦ norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hC_v k))).trans_lt ENNReal.ofReal_lt_top).ne
    have hae_desc : ∀ t ∈ Icc (0 : ℝ) β, ∀ᵐ s ∂μ, s ≤ t → ρ * ∫ r in s..t, ‖u r‖ ^ 2 ≤
          (objFun φ₁ φ₂ (x s)).toReal - (objFun φ₁ φ₂ (x t)).toReal := fun t ht ↦ by
      filter_upwards [hfatou, ae_restrict_mem measurableSet_Icc] with s hs_fin hs hst
      set M_s : ℝ := (liminf (fun k ↦ ENNReal.ofReal ‖v0 (σ k) s‖) atTop).toReal + 1
      have hlt_li : liminf (fun k ↦ ENNReal.ofReal ‖v0 (σ k) s‖) atTop < ENNReal.ofReal M_s := by
        rw [← ENNReal.ofReal_toReal hs_fin.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by dsimp [M_s]; linarith)
      obtain ⟨ψ, hψ_mono, hψ_bdd⟩ := extraction_of_frequently_atTop <|
        (frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_li).mono fun k hk ↦
          ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hk).le
      refine le_of_forall_pos_le_add fun eps heps ↦ ?_
      have hev_t : ∀ᶠ j in atTop, (φ₁ (x t)).toReal - eps < e1 (lams (ψ j)) (xs (ψ j) t) :=
        (eventually_lt_of_lt_liminf ((by
          conv_rhs => rw [← EReal.coe_toReal (hx_fin t ht).1 (hbot (x t))]
          exact EReal.coe_lt_coe_iff.2 (by linarith only [heps]) :
          (((φ₁ (x t)).toReal - eps : ℝ) : EReal) < φ₁ (x t)).trans_le
          (he1_liminf (x t) (hx_ball t ht) (fun j ↦ xs (ψ j) t) (fun j ↦ lams (ψ j))
            ((hx_pt t ht).comp hψ_mono.tendsto_atTop) (fun j ↦ (hlams_ioo (ψ j)).1)
            (hlams_lim.comp hψ_mono.tendsto_atTop)))).mono fun _ hj ↦ EReal.coe_lt_coe_iff.1 hj
      let err (j : ℕ) : ℝ := M_s * ‖x s - p_seq (ψ j) s‖ +
        c * (1 + M_s) * ‖x s - p_seq (ψ j) s‖ ^ 2 + (lams (ψ j) / 2) * M_s ^ 2
      have herr_lim : Tendsto err atTop (𝓝 0) := by
        have hp_lim : Tendsto (fun k ↦ p_seq k s) atTop (𝓝 (x s)) :=
          Metric.tendsto_atTop.2 fun e he ↦
            let ⟨N, hN⟩ := hp_unif e he; ⟨N, fun k hk ↦ by rw [dist_eq_norm]; exact hN k hk s hs⟩
        have hdn : Tendsto (fun j ↦ ‖x s - p_seq (ψ j) s‖) atTop (𝓝 0) :=
          (tendsto_iff_norm_sub_tendsto_zero.1 (hp_lim.comp hψ_mono.tendsto_atTop)).congr
            fun _ ↦ norm_sub_rev _ _
        simpa [mul_zero, zero_div, add_zero] using
          ((tendsto_const_nhds.mul hdn).add (tendsto_const_nhds.mul (hdn.pow 2))).add
            (((hlams_lim.comp hψ_mono.tendsto_atTop).div_const 2).mul tendsto_const_nhds)
      have hlhs_lim : Tendsto (fun j ↦
          ρ * (2 * (∫ r in s..t, ⟪deriv (xs (ψ j)) r, u r⟫_ℝ) - ∫ r in s..t, ‖u r‖ ^ 2))
          atTop (𝓝 (ρ * ∫ r in s..t, ‖u r‖ ^ 2)) := by
        have h1 := tendsto_intervalIntegral_inner_of_weak_L2 hs.1 hst ht.2
          (fun j ↦ hdx0_lp (σ (ψ j))) hu_lp hu_lp (hdx_weak.comp hψ_mono.tendsto_atTop)
        rw [intervalIntegral.integral_congr fun r _ ↦ real_inner_self_eq_norm_sq (u r)] at h1
        have hlim := (tendsto_const_nhds (x := ρ)).mul (((tendsto_const_nhds (x := (2 : ℝ))).mul
          h1).sub (tendsto_const_nhds (x := ∫ r in s..t, ‖u r‖ ^ 2)))
        rwa [show ρ * (2 * (∫ r in s..t, ‖u r‖ ^ 2) - ∫ r in s..t, ‖u r‖ ^ 2) =
          ρ * ∫ r in s..t, ‖u r‖ ^ 2 by ring] at hlim
      have hrhs_lim : Tendsto (fun j ↦ (φ₁ (x s)).toReal + err j + e2 (lams (ψ j)) (xs (ψ j) s) -
          ((φ₁ (x t)).toReal - eps) - e2 (lams (ψ j)) (xs (ψ j) t))
          atTop (𝓝 ((objFun φ₁ φ₂ (x s)).toReal - (objFun φ₁ φ₂ (x t)).toReal + eps)) := by
        have hlim := ((((tendsto_const_nhds (x := (φ₁ (x s)).toReal)).add herr_lim).add
          ((he2_pt s hs).comp hψ_mono.tendsto_atTop)).sub
            (tendsto_const_nhds (x := (φ₁ (x t)).toReal - eps))).sub
          ((he2_pt t ht).comp hψ_mono.tendsto_atTop)
        rwa [show (φ₁ (x s)).toReal + 0 + φ₂ (x s) - ((φ₁ (x t)).toReal - eps) - φ₂ (x t) =
          (objFun φ₁ φ₂ (x s)).toReal - (objFun φ₁ φ₂ (x t)).toReal + eps by
            rw [toReal_objFun (hbot (x s)) (hx_fin s hs).1,
              toReal_objFun (hbot (x t)) (hx_fin t ht).1]; ring] at hlim
      refine le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ?_
      filter_upwards [hev_t] with j hj
      have hdesc_j := happrox_desc (ψ j) s t hs.1 hst ht.2
      have hlin_j : ρ * (2 * (∫ r in s..t, ⟪deriv (xs (ψ j)) r, u r⟫_ℝ) -
          ∫ r in s..t, ‖u r‖ ^ 2) ≤ ρ * ∫ r in s..t, ‖deriv (xs (ψ j)) r‖ ^ 2 := by
        have hgu : IntervalIntegrable (fun τ ↦ ⟪deriv (xs (ψ j)) τ, u τ⟫_ℝ) volume s t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 <|
            ((hdx0_lp (σ (ψ j))).integrable_inner (𝕜 := ℝ) hu_lp).mono_measure <|
              Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)) le_rfl
        have hd2 := intervalIntegrable_norm_sq_of_memLp hs.1 hst ht.2 (hdx0_lp (σ (ψ j)))
        have hu2 := intervalIntegrable_norm_sq_of_memLp hs.1 hst ht.2 hu_lp
        have hnn := intervalIntegral.integral_nonneg (μ := volume) hst
          fun τ _ ↦ sq_nonneg ‖deriv (xs (ψ j)) τ - u τ‖
        rw [show (fun τ ↦ ‖deriv (xs (ψ j)) τ - u τ‖ ^ 2) = fun τ ↦
            (‖deriv (xs (ψ j)) τ‖ ^ 2 - 2 * ⟪deriv (xs (ψ j)) τ, u τ⟫_ℝ) + ‖u τ‖ ^ 2 by
              ext τ; rw [norm_sub_sq_real],
          intervalIntegral.integral_add (hd2.sub (hgu.const_mul 2)) hu2,
          intervalIntegral.integral_sub hd2 (hgu.const_mul 2),
          intervalIntegral.integral_const_mul] at hnn
        exact mul_le_mul_of_nonneg_left (by linarith only [hnn]) hρ.le
      obtain ⟨hp_cb, _, he1_eq, hv_sub, _⟩ := hp_step (ψ j) s hs
      have hplr_s := (isPlrOnWith_iff.1 hplr_s₁).2.2.2 (p_seq (ψ j) s) (hcb_s₁ hp_cb)
        (v0 (σ (ψ j)) s) hv_sub (x s) (hcb_s₁ (ball_subset_closedBall
          (ball_subset_ball (by linarith only [hs₀]) (hx_ball s hs))))
      rw [← EReal.coe_toReal (hx_fin s hs).1 (hbot (x s)), EReal.coe_le_coe_iff] at hplr_s
      have hcs_s : -M_s * ‖x s - p_seq (ψ j) s‖ ≤ ⟪v0 (σ (ψ j)) s, x s - p_seq (ψ j) s⟫_ℝ := by
        linarith only [neg_le_of_abs_le (abs_real_inner_le_norm (v0 (σ (ψ j)) s)
          (x s - p_seq (ψ j) s)), mul_le_mul_of_nonneg_right (hψ_bdd j)
            (norm_nonneg (x s - p_seq (ψ j) s))]
      have hqc_s : c * (1 + ‖v0 (σ (ψ j)) s‖) * ‖x s - p_seq (ψ j) s‖ ^ 2 ≤
          c * (1 + M_s) * ‖x s - p_seq (ψ j) s‖ ^ 2 := by gcongr; exact hψ_bdd j
      have hsq_v : (lams (ψ j) / 2) * ‖v0 (σ (ψ j)) s‖ ^ 2 ≤ (lams (ψ j) / 2) * M_s ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hψ_bdd j) 2)
          (by linarith only [(hlams_ioo (ψ j)).1])
      dsimp only [err]; linarith only [hj, hdesc_j, hlin_j, he1_eq, hplr_s, hcs_s, hqc_s, hsq_v]
    intro s t hs hst htβ
    have hdx_eq_int : ∫ r in s..t, ‖deriv x r‖ ^ 2 = ∫ r in s..t, ‖u r‖ ^ 2 :=
      intervalIntegral.integral_congr_ae <| by
        have hae := (ae_restrict_iff' measurableSet_Ioc).1 <| ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs htβ)) hdx_eq
        filter_upwards [hae] with r hr hr_u; rw [uIoc_of_le hst] at hr_u; rw [hr hr_u]
    rw [← EReal.coe_toReal (objFun_ne_top_iff.2 (hx_fin t ⟨hs.trans hst, htβ⟩).1)
        (objFun_ne_bot (hbot (x t))), ← EReal.coe_toReal (objFun_ne_top_iff.2
        (hx_fin s ⟨hs, hst.trans htβ⟩).1) (objFun_ne_bot (hbot (x s))),
      ← EReal.coe_add, EReal.coe_le_coe_iff, hdx_eq_int]
    rcases hst.eq_or_lt with rfl | hst_lt; · simp
    have hseq : ∀ k : ℕ, ∃ s_k ∈ Ioo s (min t (s + 1 / ((k : ℝ) + 1))),
        ρ * ∫ r in s_k..t, ‖u r‖ ^ 2 ≤
          (objFun φ₁ φ₂ (x s_k)).toReal - (objFun φ₁ φ₂ (x t)).toReal := fun k ↦ by
      set hi : ℝ := min t (s + 1 / ((k : ℝ) + 1)); have hhi_gt : s < hi :=
        lt_min hst_lt (by linarith [one_div_pos.2 (by positivity : (0 : ℝ) < k + 1)])
      have hae_oo := ae_restrict_of_ae_restrict_of_subset (show Ioo s hi ⊆ Icc 0 β from
        fun _ hr ↦ ⟨hs.trans hr.1.le, hr.2.le.trans ((min_le_left _ _).trans htβ)⟩)
        (hae_desc t ⟨hs.trans hst, htβ⟩)
      by_contra hnone; push Not at hnone
      have hvol0 := ae_iff.1 (by
        filter_upwards [hae_oo, ae_restrict_mem measurableSet_Ioo] with r hr hr_m
        exact not_le.2 (hnone r hr_m) (hr (hr_m.2.le.trans (min_le_left _ _))) :
        ∀ᵐ r ∂(volume.restrict (Ioo s hi)), False)
      simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ, Real.volume_Ioo,
        ENNReal.ofReal_eq_zero] at hvol0; linarith only [hhi_gt, hvol0]
    choose sk hsk_oo hsk_ineq using hseq
    have hsk_lim_t : Tendsto sk atTop (𝓝[Icc (0 : ℝ) t] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
          simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          (fun k ↦ (hsk_oo k).1.le) (fun k ↦ (hsk_oo k).2.le.trans (min_le_right _ _)))
        (Eventually.of_forall fun k ↦
          ⟨hs.trans (hsk_oo k).1.le, (hsk_oo k).2.le.trans (min_le_left _ _)⟩)
    have hprim := intervalIntegral.continuousOn_primitive_interval_left (b := t) (by
      rw [uIcc_of_le (hs.trans hst)]
      exact ((hu_lp.integrable_norm_rpow (by norm_num) (by norm_num)).congr
        (Eventually.of_forall fun _ ↦ by simp)).mono_measure
          (Measure.restrict_mono (Icc_subset_Icc_right htβ) le_rfl) :
      IntegrableOn (fun r ↦ ‖u r‖ ^ 2) (uIcc 0 t) volume)
    rw [uIcc_of_le (hs.trans hst)] at hprim; linarith only [le_of_tendsto_of_tendsto
      (tendsto_const_nhds.mul (((hprim s ⟨hs, hst⟩).tendsto).comp hsk_lim_t))
      ((((hV_cont.mono (Icc_subset_Icc_right htβ)) s ⟨hs, hst⟩).tendsto.comp hsk_lim_t).sub
        tendsto_const_nhds) (Eventually.of_forall hsk_ineq)]
  refine ⟨⟨x, v, w, (β : EReal)⟩, mem_extSolSet_iff.2 ⟨EReal.coe_pos.2 hβ,
    fun t ht hlt ↦ hcb2_Ω (closedBall_subset_closedBall (by linarith only [hs₀])
      (hx_cb4 t ⟨ht, (EReal.coe_lt_coe_iff.1 hlt).le⟩)), hx₀_eq,
    fun b hb hlt ↦ hx_ac.mono le_rfl hb (EReal.coe_lt_coe_iff.1 hlt).le,
    fun t ht hlt ↦ ⟨objFun_ne_bot (hbot (x t)),
      objFun_ne_top_iff.2 (hx_fin t ⟨ht, (EReal.coe_lt_coe_iff.1 hlt).le⟩).1⟩,
    fun b hb hlt ↦ hV_ac.mono le_rfl hb (EReal.coe_lt_coe_iff.1 hlt).le,
    fun b _ hlt ↦ let hs := Icc_subset_Icc_right (EReal.coe_lt_coe_iff.1 hlt).le
      ⟨hv_lp.mono_measure (Measure.restrict_mono hs le_rfl), hw_lp.mono_measure
        (Measure.restrict_mono hs le_rfl), hdx_lp_x.mono_measure (Measure.restrict_mono hs le_rfl)⟩,
    fun b _ hlt ↦ let hs := Icc_subset_Icc_right (EReal.coe_lt_coe_iff.1 hlt).le
      (ae_restrict_of_ae_restrict_of_subset hs hv_sub_ae).and
        (ae_restrict_of_ae_restrict_of_subset hs hw_sub_ae),
    fun t ht hlt ↦ hF_int t ⟨ht, (EReal.coe_lt_coe_iff.1 hlt).le⟩,
    fun s t hs hst hlt ↦ hdesc s t hs hst (EReal.coe_lt_coe_iff.1 hlt).le⟩,
    EReal.coe_lt_top β, fun t ht hlt ↦ hx_obj_le t ⟨ht, (EReal.coe_lt_coe_iff.1 hlt).le⟩⟩

end Papers.arxiv_2412_05952
