module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anis Allagui, Ahmed Elwakil, "Generalized
   Distribution Function of Relaxation Times with the Davidson-Cole Model as a Kernel",
   arXiv:2401.06490 (v1), https://arxiv.org/abs/2401.06490v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06490.ElementaryModels
public import Papers.arxiv_2401_06490.FoxHLaplace
public import Papers.arxiv_2401_06490.IteratedLaplace

import PaperLib.Analysis.MellinTransform.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Havriliak–Negami Fox-$H$ DFRT & Self-Similar Ladder–Tree Circuit

Formalizes Section 3.3 (Eqs. (35), (38)–(39), (42)–(45), Fig. 3 `fig3.eps.png`) of Allagui and
Elwakil (`arXiv:2401.06490v1`):
1. **Fox-$H$ representation of $(1 + x)^{-\beta}$ and $Q_{\mathrm{HN}}(s)$ (Eqs. (38)–(39))**:
   real representation `one_add_rpow_neg_eq_foxHReal`, complex slit-plane analytic continuation
   `one_sub_cpow_neg_eq_foxHComplex`, and Havriliak–Negami representations
   `havriliakNegamiNormalized_eq_foxHReal` and `havriliakNegamiNormalizedComplex_eq_foxHComplex`.
2. **Havriliak–Negami generalized DFRT (Eqs. (35), (42))**: definition `hnDfrt`, contour invariance
   `hnDfrt_abscissa_eq`, two-step iterated Laplace derivation
   (`realLaplaceTransform_dualDistribution_hnDfrt`, `iteratedLaplace_hnDfrt_eq`), Mellin–Parseval
   integral verification `genDfrtTransform_hnDfrt`, Cole–Cole reduction ($\beta = 1$)
   `genDfrtTransform_hnDfrt_one_right`, and the $\alpha = 1, \Delta^* = 0$ Davidson–Cole kernel
   cancellation (`hasMellin_dcDfrt_reduced`, `hasMellin_dcDfrt_eq_foxHKernelGeneral`).
3. **Self-similar 1D ladder + binary tree circuit (Eqs. (43)–(45), Fig. 3)**: finite-$n$
   recurrences `binaryTreeStep`, `ladderStep` (and real versions), fixed-point characterizations,
   global contraction convergence (`tendsto_iterate_binaryTreeStepReal`,
   `tendsto_iterate_ladderStepReal`), complex impedances `binaryTreeImpedance`, `ladderImpedance`,
   and the Havriliak–Negami admittance identity ($\alpha = \beta = 1/2$, $\tau_{eq} = 16 L / R$)
   `ladderAdmittanceNormalized_eq_havriliakNegami` with its DFRT representation.

## Main declarations

- `Papers.arxiv_2401_06490.one_add_rpow_neg_eq_foxHReal`, `one_sub_cpow_neg_eq_foxHComplex`,
  `havriliakNegamiNormalized_eq_foxHReal`, `havriliakNegamiNormalizedComplex`,
  `havriliakNegamiNormalizedComplex_eq_foxHComplex`
- `Papers.arxiv_2401_06490.hnDfrt`, `hnDfrt_abscissa_eq`,
  `realLaplaceTransform_dualDistribution_hnDfrt`, `iteratedLaplace_hnDfrt_eq`,
  `genDfrtTransform_hnDfrt`, `genDfrtTransform_hnDfrt_one_right`
- `Papers.arxiv_2401_06490.hasMellin_dcDfrt_reduced`,
  `hasMellin_dcDfrt_eq_foxHKernelGeneral`
- `Papers.arxiv_2401_06490.binaryTreeStep`, `binaryTreeStepReal`, `ladderStep`, `ladderStepReal`,
  `tendsto_iterate_binaryTreeStepReal`, `tendsto_iterate_ladderStepReal`,
  `binaryTreeImpedance`, `ladderImpedance`, `ladderImpedanceNormalized`,
  `ladderAdmittanceNormalized`, `binaryTreeImpedance_fixed`, `ladderImpedance_fixed`,
  `two_mul_ladderImpedance_eq`, `ladderImpedanceNormalized_eq`,
  `ladderAdmittanceNormalized_eq_havriliakNegami`

## Source correspondence

- `man-v0.tex`: Section 3.3, lines 351–497 (Eqs. (35), (38)–(39),
  (42)–(45), Fig. 3 `fig3.eps.png`).

## Formalization Notes

None for the Havriliak–Negami DFRT and ladder–tree circuit formulas in Section 3.3 (Eqs. (35),
(38)–(39), (42)–(45)); note that `ladderImpedance_fixed` requires `Zt ≠ 0` because Lean's division
assigns `0⁻¹ = 0` at a short-circuit branch.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2401_06490

/-! ### 1. Fox-$H$ Representation of $(1 + x)^{-\beta}$ and $Q_{\mathrm{HN}}(s)$ (Eqs. (38)–(39)) -/

private lemma stripValid_one_add_rpow_neg {β : ℝ} (hβ : 0 < β) :
    FoxHStripValid 1 1 [(1 - (β : ℂ), 1)] [(0, 1)] 0 β := by
  rw [foxHStripValid_iff]
  refine ⟨hβ, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq σ hσ ↦ ?_, fun q hq σ hσ ↦ ?_⟩
  · simp only [List.mem_singleton] at hq; subst hq; norm_num
  · simp only [List.mem_singleton] at hq; subst hq; norm_num
  · simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hq
    subst hq; simpa using hσ
  · simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hq
    subst hq; simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, one_mul]; linarith

private lemma ha_re_one_add_rpow_neg (β : ℝ) :
    ∀ q ∈ ([(1 - (β : ℂ), 1)] : List (ℂ × ℝ)), q.1.im = 0 := by
  intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp

private lemma hb_re_one_add_rpow_neg :
    ∀ q ∈ ([(0, 1)] : List (ℂ × ℝ)), q.1.im = 0 := by
  intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp

private lemma kernel_one_add_rpow_neg (β : ℝ) (s : ℂ) :
    foxHKernelGeneral 1 1 [(1 - (β : ℂ), 1)] [(0, 1)] s =
      Complex.Gamma s * Complex.Gamma ((β : ℂ) - s) := by
  simp only [foxHKernelGeneral_apply, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    div_one, Complex.ofReal_one, one_mul]
  congr 1 <;> congr 1 <;> ring

private lemma mellinConvergent_const_mul {f : ℝ → ℂ} {s : ℂ} (a : ℂ) (hf : MellinConvergent f s) :
    MellinConvergent (fun x : ℝ ↦ a * f x) s :=
  MeasureTheory.IntegrableOn.congr_fun (hf.const_mul a)
    (fun x _ ↦ by simp only [smul_eq_mul]; ring) measurableSet_Ioi

private lemma mellin_const_mul {f : ℝ → ℂ} (a : ℂ) (s : ℂ) :
    mellin (fun x : ℝ ↦ a * f x) s = a * mellin f s := by
  rw [mellin, mellin, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp only [smul_eq_mul]; ring

/-- Fox-$H$ representation of $(1 + x)^{-\beta}$ for $\beta > 0$, $0 < c < \beta$, and $x > 0$:
$$(1 + x)^{-\beta} = \frac{1}{\Gamma(\beta)} H^{1,1}_{1,1}\!\left[x \;\middle|\;
\begin{array}{c}(1-\beta, 1)\\(0, 1)\end{array}\right].$$ -/
theorem one_add_rpow_neg_eq_foxHReal {β c x : ℝ} (hβ : 0 < β) (hc : c ∈ Ioo 0 β) (hx : 0 < x) :
    (1 + x) ^ (-β) =
      (Real.Gamma β)⁻¹ * foxHReal 1 1 c [(1 - (β : ℂ), 1)] [(0, 1)] x := by
  have hv := stripValid_one_add_rpow_neg hβ
  have hΔ : 0 < foxHDeltaStar 1 1 [(1 - (β : ℂ), 1)] [(0, 1)] := by
    rw [foxHDeltaStar_def]; norm_num
  let f : ℝ → ℂ := fun t ↦ (((1 + t) ^ (-β) : ℝ) : ℂ)
  let g : ℝ → ℂ := fun t ↦
    ((Real.Gamma β)⁻¹ : ℂ) * (foxHReal 1 1 c [(1 - (β : ℂ), 1)] [(0, 1)] t : ℂ)
  have hf_m : ∀ y : ℝ, HasMellin f ((c : ℂ) + (y : ℂ) * I)
      (Complex.Gamma ((c : ℂ) + (y : ℂ) * I) *
        Complex.Gamma ((β : ℂ) - ((c : ℂ) + (y : ℂ) * I)) / Complex.Gamma (β : ℂ)) :=
    fun y ↦ hasMellin_one_add_rpow_neg hβ (by simpa using hc.1) (by simpa using hc.2)
  have hg_m : ∀ y : ℝ, HasMellin g ((c : ℂ) + (y : ℂ) * I)
      (((Real.Gamma β)⁻¹ : ℂ) *
        (Complex.Gamma ((c : ℂ) + (y : ℂ) * I) *
          Complex.Gamma ((β : ℂ) - ((c : ℂ) + (y : ℂ) * I)))) := by
    intro y
    have hm := hasMellin_foxHReal hv hΔ hc (ha_re_one_add_rpow_neg β) hb_re_one_add_rpow_neg
      (s := (c : ℂ) + (y : ℂ) * I) (by simpa using hc.1) (by simpa using hc.2)
    rw [kernel_one_add_rpow_neg] at hm
    exact ⟨mellinConvergent_const_mul _ hm.1, by rw [mellin_const_mul, hm.2]⟩
  have hf_cont : ContinuousOn f (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.add continuousOn_id).rpow_const fun t ht ↦
        Or.inl (by dsimp; linarith [mem_Ioi.mp ht]))
  have hg_cont : ContinuousOn g (Ioi 0) :=
    continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_foxHReal (verticalIntegrable_foxHKernelGeneral hv hΔ hc)))
  have heq_vert : ∀ y : ℝ,
      mellin f ((c : ℂ) + (y : ℂ) * I) = mellin g ((c : ℂ) + (y : ℂ) * I) := fun y ↦ by
    rw [(hf_m y).2, (hg_m y).2, Complex.Gamma_ofReal, div_eq_mul_inv,
      mul_comm _ (((Real.Gamma β : ℝ) : ℂ)⁻¹)]
  have heq := MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq (by simpa using (hf_m 0).1)
    (by simpa using (hg_m 0).1) hf_cont hg_cont heq_vert hx
  simpa [f, g] using congrArg Complex.re heq

private lemma isPreconnected_slitPlane_inter_abs_arg_lt {θ₀ : ℝ} (hθπ : θ₀ ≤ Real.pi) :
    IsPreconnected {u : ℂ | u ∈ Complex.slitPlane ∧ |u.arg| < θ₀} := by
  let S : Set ℂ := {z : ℂ | |z.im| < θ₀}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    simp only [S, Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul] at hx hy ⊢
    have hle : |a * x.im + b * y.im| ≤ a * |x.im| + b * |y.im| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    have hlt : a * |x.im| + b * |y.im| < a * θ₀ + b * θ₀ := by
      rcases eq_or_lt_of_le ha with rfl | ha0
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy
      · have hb_le : b * |y.im| ≤ b * θ₀ := mul_le_mul_of_nonneg_left hy.le hb
        linarith [mul_lt_mul_of_pos_left hx ha0]
    have him_eq : (↑a * x).im + (↑b * y).im = a * x.im + b * y.im := by simp
    rw [him_eq]
    linarith [show a * θ₀ + b * θ₀ = θ₀ by linear_combination θ₀ * hab]
  have himg : Complex.exp '' S = {u : ℂ | u ∈ Complex.slitPlane ∧ |u.arg| < θ₀} := by
    ext u
    simp only [mem_image, S, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz_io : z.im ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
        have h := abs_lt.mp hz
        exact ⟨by linarith, by linarith⟩
      have harg : (Complex.exp z).arg = z.im := by
        rw [Complex.arg_exp, toIocMod_eq_self Real.two_pi_pos]; exact hz_io
      have hne_pi : (Complex.exp z).arg ≠ Real.pi := by
        rw [harg]; exact ((abs_lt.mp hz).2.trans_le hθπ).ne
      exact ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨hne_pi, Complex.exp_ne_zero z⟩, by rwa [harg]⟩
    · rintro ⟨hu_slit, hu_arg⟩
      refine ⟨Complex.log u, ?_, Complex.exp_log (Complex.slitPlane_ne_zero hu_slit)⟩
      simpa [Complex.log_im] using hu_arg
  rw [← himg]
  exact hS_conv.isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn

/-- Complex Fox-$H$ representation of $(1 - z)^{-\beta}$, Eq. (39) (`man-v0.tex:408-415`):
$$(1 - z)^{-\beta} = \frac{1}{\Gamma(\beta)} H^{1,1}_{1,1}\!\left[-z \;\middle|\;
\begin{array}{c}(1-\beta, 1)\\(0, 1)\end{array}\right]$$
for $\beta > 0$, $0 < c < \beta$, and $-z \in \mathbb{C} \setminus (-\infty, 0]$. -/
theorem one_sub_cpow_neg_eq_foxHComplex {β c : ℝ} {z : ℂ} (hβ : 0 < β) (hc : c ∈ Ioo 0 β)
    (hz : -z ∈ Complex.slitPlane) :
    (1 - z) ^ (-(β : ℂ)) =
      (Complex.Gamma (β : ℂ))⁻¹ * foxHComplex 1 1 c [(1 - (β : ℂ), 1)] [(0, 1)] (-z) := by
  have hv := stripValid_one_add_rpow_neg hβ
  let w : ℂ := -z
  have hw_arg_lt : |w.arg| < Real.pi :=
    abs_lt.mpr ⟨Complex.neg_pi_lt_arg w,
      lt_of_le_of_ne (Complex.arg_le_pi w) (Complex.mem_slitPlane_iff_arg.mp hz).1⟩
  let θ₀ : ℝ := (|w.arg| + Real.pi) / 2
  have hθ0 : 0 < θ₀ := by dsimp [θ₀]; linarith [abs_nonneg w.arg, Real.pi_pos]
  have hθπ : θ₀ < Real.pi := by dsimp [θ₀]; linarith
  have hθ : θ₀ < Real.pi * foxHDeltaStar 1 1 [(1 - (β : ℂ), 1)] [(0, 1)] / 2 := by
    rw [foxHDeltaStar_def]; norm_num; linarith
  let U : Set ℂ := {u : ℂ | u ∈ Complex.slitPlane ∧ |u.arg| < θ₀}
  let F : ℂ → ℂ := fun u ↦ (1 + u) ^ (-(β : ℂ))
  let G : ℂ → ℂ := fun u ↦
    (Complex.Gamma (β : ℂ))⁻¹ * foxHComplex 1 1 c [(1 - (β : ℂ), 1)] [(0, 1)] u
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro u ⟨hu_slit, hu_arg⟩
    exact Metric.mem_nhds_iff.mp ((Complex.isOpen_slitPlane.eventually_mem hu_slit).and
      ((Complex.continuousAt_arg hu_slit).abs.eventually (Iio_mem_nhds hu_arg)))
  have hF_an : AnalyticOnNhd ℂ F U := by
    refine DifferentiableOn.analyticOnNhd (fun u hu ↦ ?_) hU_open
    have hu1 : 1 + u ∈ Complex.slitPlane := by
      rcases Complex.mem_slitPlane_iff.mp hu.1 with hre | him
      · exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
      · exact Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using him))
    exact ((differentiableAt_const (1 : ℂ) |>.add differentiableAt_id).cpow_const
      hu1).differentiableWithinAt
  have hG_an : AnalyticOnNhd ℂ G U :=
    (analyticOnNhd_const (𝕜 := ℂ)).mul (analyticOnNhd_foxHComplex hv hc hθ)
  have hfreq : ∃ᶠ u in 𝓝[≠] (1 : ℂ), F u = G u := by
    let seq : ℕ → ℂ := fun n ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, .of_forall fun n ↦ ?_⟩
      · have hre : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
          simpa [one_div] using tendsto_const_nhds.add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa only [Function.comp_def, Complex.ofReal_one] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp hre
      · simp only [seq, mem_compl_iff, mem_singleton_iff, ← Complex.ofReal_one,
          Complex.ofReal_inj]
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
    refine htend.frequently (.of_forall fun n ↦ ?_)
    have hx_pos : 0 < (1 : ℝ) + ((n : ℝ) + 1)⁻¹ := by positivity
    let x : ℝ := 1 + ((n : ℝ) + 1)⁻¹
    have hFx : F (x : ℂ) = (((1 + x) ^ (-β) : ℝ) : ℂ) := by
      dsimp only [F]
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, show -(β : ℂ) = ((-β : ℝ) : ℂ) by simp,
        ← Complex.ofReal_cpow (by linarith)]
    have hGx : G (x : ℂ) =
        (((Real.Gamma β)⁻¹ * foxHReal 1 1 c [(1 - (β : ℂ), 1)] [(0, 1)] x : ℝ) : ℂ) := by
      dsimp only [G]
      rw [← ofReal_foxHReal_eq_foxHComplex (ha_re_one_add_rpow_neg β) hb_re_one_add_rpow_neg
        hx_pos, Complex.Gamma_ofReal, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    rw [hFx, hGx, one_add_rpow_neg_eq_foxHReal hβ hc hx_pos]
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an
    (isPreconnected_slitPlane_inter_abs_arg_lt hθπ.le)
    ⟨Complex.one_mem_slitPlane, by simpa using hθ0⟩ hfreq ⟨hz, by dsimp [θ₀]; linarith⟩

/-- Fox-$H$ representation of the normalized Havriliak–Negami relaxation function
$Q_{\mathrm{HN}}(s) = (1 + (s \tau_\nu)^\alpha)^{-\beta}$ on $(0, \infty)$, Eq. (38). -/
theorem havriliakNegamiNormalized_eq_foxHReal {τν α β c s : ℝ} (hτ : 0 < τν) (hβ : 0 < β)
    (hc : c ∈ Ioo 0 β) (hs : 0 < s) :
    havriliakNegamiNormalized τν α β s =
      (Real.Gamma β)⁻¹ *
        foxHReal 1 1 c [(1 - (β : ℂ), 1)] [(0, 1)] ((s * τν) ^ α) := by
  rw [havriliakNegamiNormalized_apply]
  exact one_add_rpow_neg_eq_foxHReal hβ hc (Real.rpow_pos_of_pos (mul_pos hs hτ) α)

/-- Complex normalized Havriliak–Negami relaxation function
$Q_{\mathrm{HN}}(s) = (1 + (s \tau_\nu)^\alpha)^{-\beta}$. -/
def havriliakNegamiNormalizedComplex (τν α β : ℝ) (s : ℂ) : ℂ :=
  (1 + (s * (τν : ℂ)) ^ (α : ℂ)) ^ (-(β : ℂ))

lemma havriliakNegamiNormalizedComplex_def (τν α β : ℝ) :
    havriliakNegamiNormalizedComplex τν α β =
      fun s ↦ (1 + (s * (τν : ℂ)) ^ (α : ℂ)) ^ (-(β : ℂ)) := by rfl

@[simp]
lemma havriliakNegamiNormalizedComplex_apply (τν α β : ℝ) (s : ℂ) :
    havriliakNegamiNormalizedComplex τν α β s =
      (1 + (s * (τν : ℂ)) ^ (α : ℂ)) ^ (-(β : ℂ)) := by rfl

theorem havriliakNegamiNormalizedComplex_ofReal {τν α β s : ℝ} (hτ : 0 < τν) (hs : 0 < s) :
    havriliakNegamiNormalizedComplex τν α β (s : ℂ) =
      (havriliakNegamiNormalized τν α β s : ℂ) := by
  rw [havriliakNegamiNormalizedComplex_apply, havriliakNegamiNormalized_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_cpow (mul_pos hs hτ).le, ← Complex.ofReal_one,
    ← Complex.ofReal_add, show -(β : ℂ) = ((-β : ℝ) : ℂ) by simp,
    ← Complex.ofReal_cpow (by positivity)]

/-- Complex Fox-$H$ representation of `havriliakNegamiNormalizedComplex` when
$(s \tau_\nu)^\alpha \in \mathbb{C} \setminus (-\infty, 0]$, Eq. (38). -/
theorem havriliakNegamiNormalizedComplex_eq_foxHComplex {τν α β c : ℝ} {s : ℂ}
    (hβ : 0 < β) (hc : c ∈ Ioo 0 β) (hslit : (s * (τν : ℂ)) ^ (α : ℂ) ∈ Complex.slitPlane) :
    havriliakNegamiNormalizedComplex τν α β s =
      (Complex.Gamma (β : ℂ))⁻¹ *
        foxHComplex 1 1 c [(1 - (β : ℂ), 1)] [(0, 1)] ((s * (τν : ℂ)) ^ (α : ℂ)) := by
  have h := one_sub_cpow_neg_eq_foxHComplex hβ hc
    (z := -((s * (τν : ℂ)) ^ (α : ℂ))) (by simpa using hslit)
  simpa [havriliakNegamiNormalizedComplex_apply, sub_neg_eq_add] using h

/-! ### 2. Havriliak–Negami Generalized DFRT (Eqs. (35), (42)) & Reductions -/

/-- Havriliak–Negami generalized DFRT density $g_\nu(\tau)$, Eq. (42) (`man-v0.tex:459-464`):
$$g_\nu(\tau) = \frac{\Gamma(p)}{\tau_\nu\,\Gamma(\beta)}
H^{1,1}_{2,2}\!\left[(\tau/\tau_\nu)^\alpha \;\middle|\;
\begin{array}{c}(1 - 1/\alpha, 1), (p - 1, \alpha)\\
(\beta - 1/\alpha, 1), (0, \alpha)\end{array}\right].$$ -/
def hnDfrt (τν α β p c τ : ℝ) : ℝ :=
  (Real.Gamma p / (τν * Real.Gamma β)) *
    foxHReal 1 1 c [(((1 - α⁻¹ : ℝ) : ℂ), 1), (((p - 1 : ℝ) : ℂ), α)]
      [(((β - α⁻¹ : ℝ) : ℂ), 1), (0, α)] ((τ / τν) ^ α)

lemma hnDfrt_def (τν α β p c : ℝ) :
    hnDfrt τν α β p c = fun τ ↦
      (Real.Gamma p / (τν * Real.Gamma β)) *
        foxHReal 1 1 c [(((1 - α⁻¹ : ℝ) : ℂ), 1), (((p - 1 : ℝ) : ℂ), α)]
          [(((β - α⁻¹ : ℝ) : ℂ), 1), (0, α)] ((τ / τν) ^ α) := by rfl

@[simp]
lemma hnDfrt_apply (τν α β p c τ : ℝ) :
    hnDfrt τν α β p c τ =
      (Real.Gamma p / (τν * Real.Gamma β)) *
        foxHReal 1 1 c [(((1 - α⁻¹ : ℝ) : ℂ), 1), (((p - 1 : ℝ) : ℂ), α)]
          [(((β - α⁻¹ : ℝ) : ℂ), 1), (0, α)] ((τ / τν) ^ α) := by rfl

private lemma stripValid_hnDfrt {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    FoxHStripValid 1 1 [(((1 - α⁻¹ : ℝ) : ℂ), 1), (((p - 1 : ℝ) : ℂ), α)]
      [(((β - α⁻¹ : ℝ) : ℂ), 1), (0, α)] (α⁻¹ - β) α⁻¹ := by
  rw [foxHStripValid_iff]
  refine ⟨by linarith, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq σ hσ ↦ ?_, fun q hq σ hσ ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> [exact one_pos; exact hα]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> [exact one_pos; exact hα]
  · simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hq
    subst hq; simp only [Complex.ofReal_re, one_mul]; linarith
  · simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hq
    subst hq; simp only [Complex.ofReal_re, one_mul]; linarith

private lemma deltaStar_hnDfrt (α β p : ℝ) :
    foxHDeltaStar 1 1 [(((1 - α⁻¹ : ℝ) : ℂ), 1), (((p - 1 : ℝ) : ℂ), α)]
      [(((β - α⁻¹ : ℝ) : ℂ), 1), (0, α)] = 2 * (1 - α) := by
  rw [foxHDeltaStar_def]; simp; ring

private lemma ha_re_hnDfrt (α p : ℝ) :
    ∀ q ∈ ([(((1 - α⁻¹ : ℝ) : ℂ), 1), (((p - 1 : ℝ) : ℂ), α)] : List (ℂ × ℝ)), q.1.im = 0 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> simp

private lemma hb_re_hnDfrt (α β : ℝ) :
    ∀ q ∈ ([(((β - α⁻¹ : ℝ) : ℂ), 1), (0, α)] : List (ℂ × ℝ)), q.1.im = 0 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> simp

/-- Contour invariance of `hnDfrt` for abscissae $c_1, c_2 \in (\alpha^{-1} - \beta, \alpha^{-1})$
when $0 < \alpha < 1$ and $\beta > 0$. -/
theorem hnDfrt_abscissa_eq {τν α β p c₁ c₂ τ : ℝ} (hτ : 0 < τν) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hc₁ : c₁ ∈ Ioo (α⁻¹ - β) α⁻¹) (hc₂ : c₂ ∈ Ioo (α⁻¹ - β) α⁻¹) (hτ_pos : 0 < τ) :
    hnDfrt τν α β p c₁ τ = hnDfrt τν α β p c₂ τ := by
  rw [hnDfrt_apply, hnDfrt_apply]
  congr 1
  refine foxHReal_abscissa_eq (stripValid_hnDfrt hα0 hβ) ?_ hc₁ hc₂
    (Real.rpow_pos_of_pos (div_pos hτ_pos hτ) α)
  rw [deltaStar_hnDfrt]; linarith

private lemma stripValid_hn_one_left {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (aTail : List (ℂ × ℝ))
    (haTail : ∀ q ∈ aTail, 0 < q.2) :
    FoxHStripValid 1 1 ((1, 1) :: aTail) [((β : ℂ), 1), (1, α)] (-β) 0 := by
  rw [foxHStripValid_iff]
  refine ⟨by linarith, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq σ hσ ↦ ?_, fun q hq σ hσ ↦ ?_⟩
  · rw [List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact one_pos
    · exact haTail q hq'
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> [exact one_pos; exact hα]
  · simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hq
    subst hq; simp only [Complex.ofReal_re, one_mul]; linarith
  · simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hq
    subst hq; simp only [Complex.one_re, sub_self, one_mul, zero_sub]; linarith

/-- First step of the two-stage iterated Laplace derivation of Eq. (42):
$$\mathcal{L}\bigl[\mathrm{dualDistribution}_p(g_\nu)\bigr](x) =
\frac{\Gamma(p)}{\Gamma(\beta)} x^{-p}
H^{1,1}_{1,2}\!\left[(x/\tau_\nu)^\alpha \;\middle|\;
\begin{array}{c}(1, 1)\\(\beta, 1), (1, \alpha)\end{array}\right].$$ -/
theorem realLaplaceTransform_dualDistribution_hnDfrt {τν α β p c x : ℝ}
    (hτ : 0 < τν) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hp : 0 < p)
    (hc : c ∈ Ioo (α⁻¹ - β) α⁻¹) (hx : 0 < x) :
    LaplaceTransform.realLaplaceTransform (dualDistribution p (hnDfrt τν α β p c)) x =
      (Real.Gamma p / Real.Gamma β) * x ^ (-p) *
        foxHReal 1 1 (c - α⁻¹) [(1, 1)] [((β : ℂ), 1), (1, α)] (τν ^ (-α) * x ^ α) := by
  let c₀ : ℝ := α⁻¹ - min β (p / α) / 2
  have hmin_pos : 0 < min β (p / α) := lt_min hβ (div_pos hp hα0)
  have hc₀_mem : c₀ ∈ Ioo (α⁻¹ - β) α⁻¹ :=
    ⟨by dsimp [c₀]; linarith [min_le_left β (p / α)], by dsimp [c₀]; linarith⟩
  have hshift_in :
      LaplaceTransform.realLaplaceTransform (dualDistribution p (hnDfrt τν α β p c)) x =
        (Real.Gamma p / Real.Gamma β) *
          LaplaceTransform.realLaplaceTransform
            (fun t : ℝ ↦ t ^ (p - 1) *
              foxHReal 1 1 (c₀ - α⁻¹) ([(1, 1)] ++ [((p : ℂ), α)])
                [((β : ℂ), 1), (1, α)] (τν ^ (-α) * t ^ (-α))) x := by
    rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have harg_pos : 0 < τν ^ (-α) * t ^ (-α) :=
      mul_pos (Real.rpow_pos_of_pos hτ (-α)) (Real.rpow_pos_of_pos ht0 (-α))
    have harg_eq : (t⁻¹ / τν) ^ α = τν ^ (-α) * t ^ (-α) := by
      rw [div_eq_mul_inv, mul_comm t⁻¹ τν⁻¹, Real.mul_rpow (inv_nonneg.mpr hτ.le)
        (inv_nonneg.mpr ht0.le), Real.inv_rpow hτ.le, Real.inv_rpow ht0.le,
        ← Real.rpow_neg hτ.le, ← Real.rpow_neg ht0.le]
    have hpow_r : (τν ^ (-α) * t ^ (-α)) ^ α⁻¹ = τν⁻¹ * t⁻¹ := by
      rw [Real.mul_rpow (Real.rpow_pos_of_pos hτ (-α)).le
          (Real.rpow_pos_of_pos ht0 (-α)).le,
        ← Real.rpow_mul hτ.le, ← Real.rpow_mul ht0.le,
        show -α * α⁻¹ = -1 by field_simp [hα0.ne'], Real.rpow_neg_one, Real.rpow_neg_one]
    have hαc_cancel : (α⁻¹ : ℂ) * (α : ℂ) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hα0.ne', Complex.ofReal_one]
    have hmap_a : ([(((1 - α⁻¹ : ℝ) : ℂ), 1), (((p - 1 : ℝ) : ℂ), α)].map
        fun q ↦ (q.1 + ((α⁻¹ : ℝ) : ℂ) * q.2, q.2)) = [(1, 1)] ++ [((p : ℂ), α)] := by
      simp only [List.map_cons, List.map_nil, List.singleton_append]
      congr 1
      · ext <;> simp
      · congr 1; ext <;> simp [Complex.ofReal_inv, hαc_cancel]
    have hmap_b : ([(((β - α⁻¹ : ℝ) : ℂ), 1), (0, α)].map
        fun q ↦ (q.1 + ((α⁻¹ : ℝ) : ℂ) * q.2, q.2)) = [((β : ℂ), 1), (1, α)] := by
      simp only [List.map_cons, List.map_nil]
      congr 1
      · ext <;> simp
      · congr 1; ext <;> simp [Complex.ofReal_inv, hαc_cancel]
    have hmul_fox := foxHReal_rpow_mul 1 1 c₀ α⁻¹
      [(((1 - α⁻¹ : ℝ) : ℂ), 1), (((p - 1 : ℝ) : ℂ), α)]
      [(((β - α⁻¹ : ℝ) : ℂ), 1), (0, α)] harg_pos
    rw [hmap_a, hmap_b] at hmul_fox
    have hpow_t : t ^ (p - 2) = t ^ (p - 1) * t⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; congr 1; ring
    rw [dualDistribution_apply, hnDfrt_abscissa_eq hτ hα0 hα1 hβ hc hc₀_mem (inv_pos.mpr ht0),
      hnDfrt_apply, harg_eq]
    calc Real.exp (-x * t) * (t ^ (p - 2) * ((Real.Gamma p / (τν * Real.Gamma β)) *
            foxHReal 1 1 c₀ [(((1 - α⁻¹ : ℝ) : ℂ), 1), (((p - 1 : ℝ) : ℂ), α)]
              [(((β - α⁻¹ : ℝ) : ℂ), 1), (0, α)] (τν ^ (-α) * t ^ (-α))))
        = (Real.Gamma p / Real.Gamma β) * (Real.exp (-x * t) * (t ^ (p - 1) *
            ((τν ^ (-α) * t ^ (-α)) ^ α⁻¹ *
              foxHReal 1 1 c₀ [(((1 - α⁻¹ : ℝ) : ℂ), 1), (((p - 1 : ℝ) : ℂ), α)]
                [(((β - α⁻¹ : ℝ) : ℂ), 1), (0, α)] (τν ^ (-α) * t ^ (-α))))) := by
          rw [hpow_t, hpow_r]; ring
      _ = _ := by rw [hmul_fox]
  have hv_sh := stripValid_hn_one_left hα0 hβ [((p : ℂ), α)]
    (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; exact hα0)
  have hΔ_sh : 0 < foxHDeltaStar 1 1 ([(1, 1)] ++ [((p : ℂ), α)]) [((β : ℂ), 1), (1, α)] := by
    rw [foxHDeltaStar_def]; simp; linarith
  have hc₀_sh : c₀ - α⁻¹ ∈ Ioo (-β) 0 := ⟨by linarith [hc₀_mem.1], by linarith [hc₀_mem.2]⟩
  have hρ_sh : 0 < p + α * (c₀ - α⁻¹) := by
    have hmul : α * min β (p / α) ≤ p := by
      calc α * min β (p / α) ≤ α * (p / α) := mul_le_mul_of_nonneg_left (min_le_right _ _) hα0.le
        _ = p := mul_div_cancel₀ p hα0.ne'
    dsimp [c₀]; nlinarith
  have hlt := realLaplaceTransform_rpow_mul_foxHReal_append (m := 1) (n := 1)
    (aParams := [(1, 1)]) (bParams := [((β : ℂ), 1), (1, α)]) (c := c₀ - α⁻¹) (ρ := p)
    (σ := α) (a := τν ^ (-α)) (u := x) (by simp) (Real.rpow_pos_of_pos hτ (-α)) hx hρ_sh
    (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; simp)
    (fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp)
    (verticalIntegrable_foxHKernelGeneral hv_sh hΔ_sh hc₀_sh)
  have hv_rhs := stripValid_hn_one_left hα0 hβ [] (fun _ hq ↦ by simp at hq)
  have hΔ_rhs : 0 < foxHDeltaStar 1 1 [(1, 1)] [((β : ℂ), 1), (1, α)] := by
    rw [foxHDeltaStar_def]; simp; linarith
  have hshift_out := foxHReal_abscissa_eq (c₂ := c - α⁻¹) hv_rhs hΔ_rhs hc₀_sh
    ⟨by linarith [hc.1], by linarith [hc.2]⟩
    (mul_pos (Real.rpow_pos_of_pos hτ (-α)) (Real.rpow_pos_of_pos hx α))
  rw [hshift_in, hlt, hshift_out]
  ring

/-- Second step of the two-stage iterated Laplace derivation of Eq. (42):
$$\frac{1}{\Gamma(p)} \mathcal{L}\bigl[x \mapsto x^{p-1}
\mathcal{L}[\mathrm{dualDistribution}_p(g_\nu)](x)\bigr](s) = Q_{\mathrm{HN}}(s).$$ -/
theorem iteratedLaplace_hnDfrt_eq {τν α β p c s : ℝ}
    (hτ : 0 < τν) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hp : 0 < p)
    (hc : c ∈ Ioo (α⁻¹ - β) α⁻¹) (hs : 0 < s) :
    (Real.Gamma p)⁻¹ * LaplaceTransform.realLaplaceTransform
      (fun x : ℝ ↦ x ^ (p - 1) *
        LaplaceTransform.realLaplaceTransform (dualDistribution p (hnDfrt τν α β p c)) x) s =
      havriliakNegamiNormalized τν α β s := by
  let c₀ : ℝ := α⁻¹ - min β (p / α) / 2
  have hmin_pos : 0 < min β (p / α) := lt_min hβ (div_pos hp hα0)
  have hc₀_mem : c₀ ∈ Ioo (α⁻¹ - β) α⁻¹ :=
    ⟨by dsimp [c₀]; linarith [min_le_left β (p / α)], by dsimp [c₀]; linarith⟩
  have hmc₀ : -(c₀ - α⁻¹) ∈ Ioo 0 β :=
    ⟨by dsimp [c₀]; linarith, by dsimp [c₀]; linarith [min_le_left β (p / α)]⟩
  have hcongr :
      (Real.Gamma p)⁻¹ * LaplaceTransform.realLaplaceTransform
        (fun x : ℝ ↦ x ^ (p - 1) *
          LaplaceTransform.realLaplaceTransform (dualDistribution p (hnDfrt τν α β p c)) x) s =
        (Real.Gamma β)⁻¹ * LaplaceTransform.realLaplaceTransform
          (fun x : ℝ ↦ x ^ ((0 : ℝ) - 1) *
            foxHReal 1 1 (-(c₀ - α⁻¹)) ([(((1 - β : ℝ) : ℂ), 1)] ++ [((0 : ℂ), α)])
              [(0, 1)] (τν ^ α * x ^ (-α))) s := by
    rw [LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    have hc_sh :
        LaplaceTransform.realLaplaceTransform (dualDistribution p (hnDfrt τν α β p c)) x =
          LaplaceTransform.realLaplaceTransform (dualDistribution p (hnDfrt τν α β p c₀)) x := by
      simp only [LaplaceTransform.realLaplaceTransform_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [dualDistribution_apply, dualDistribution_apply,
          hnDfrt_abscissa_eq hτ hα0 hα1 hβ hc hc₀_mem (inv_pos.mpr ht)]
    rw [hc_sh, realLaplaceTransform_dualDistribution_hnDfrt hτ hα0 hα1 hβ hp hc₀_mem hx0]
    have harg_inv : τν ^ (-α) * x ^ α = (τν ^ α * x ^ (-α))⁻¹ := by
      rw [mul_inv, ← Real.rpow_neg hτ.le, ← Real.rpow_neg hx0.le, neg_neg]
    have hinv := foxHReal_inv 1 1 (c₀ - α⁻¹) [(1, 1)] [((β : ℂ), 1), (1, α)]
      (mul_pos (Real.rpow_pos_of_pos hτ α) (Real.rpow_pos_of_pos hx0 (-α)))
    have hmap_a : (([((β : ℂ), 1), (1, α)] : List (ℂ × ℝ)).map
        fun q ↦ (1 - q.1, q.2)) = [(((1 - β : ℝ) : ℂ), 1)] ++ [((0 : ℂ), α)] := by
      simp only [List.map_cons, List.map_nil, List.singleton_append, sub_self]
      congr 1; ext <;> simp
    have hmap_b : (([(1, 1)] : List (ℂ × ℝ)).map fun q ↦ (1 - q.1, q.2)) = [(0, 1)] := by simp
    rw [hmap_a, hmap_b] at hinv
    have hxpow : x ^ (p - 1) * x ^ (-p) = x ^ ((0 : ℝ) - 1) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hGne : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
    rw [harg_inv, hinv]
    calc (Real.Gamma p)⁻¹ * (Real.exp (-s * x) * (x ^ (p - 1) * ((Real.Gamma p / Real.Gamma β) *
            x ^ (-p) * foxHReal 1 1 (-(c₀ - α⁻¹)) ([(((1 - β : ℝ) : ℂ), 1)] ++ [((0 : ℂ), α)])
              [(0, 1)] (τν ^ α * x ^ (-α)))))
        = ((Real.Gamma p)⁻¹ * Real.Gamma p) * (Real.Gamma β)⁻¹ *
            (Real.exp (-s * x) * ((x ^ (p - 1) * x ^ (-p)) *
              foxHReal 1 1 (-(c₀ - α⁻¹)) ([(((1 - β : ℝ) : ℂ), 1)] ++ [((0 : ℂ), α)])
                [(0, 1)] (τν ^ α * x ^ (-α)))) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hGne, one_mul, hxpow]
  have hv2 : FoxHStripValid 1 1 [(((1 - β : ℝ) : ℂ), 1), (0, α)] [(0, 1)] 0 β := by
    rw [foxHStripValid_iff]
    refine ⟨hβ, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq σ hσ ↦ ?_, fun q hq σ hσ ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> [exact one_pos; exact hα0]
    · simp only [List.mem_singleton] at hq; subst hq; exact one_pos
    · simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hq
      subst hq; simpa using hσ
    · simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at hq
      subst hq; simp only [Complex.ofReal_re, one_mul]; linarith
  have hΔ2 : 0 < foxHDeltaStar 1 1 [(((1 - β : ℝ) : ℂ), 1), (0, α)] [(0, 1)] := by
    rw [foxHDeltaStar_def]; simp; linarith
  have hlt := realLaplaceTransform_rpow_mul_foxHReal_append (m := 1) (n := 1)
    (aParams := [(((1 - β : ℝ) : ℂ), 1)]) (bParams := [(0, 1)]) (c := -(c₀ - α⁻¹))
    (ρ := 0) (σ := α) (a := τν ^ α) (u := s) (by simp) (Real.rpow_pos_of_pos hτ α) hs
    (by rw [zero_add]; exact mul_pos hα0 hmc₀.1)
    (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; simp)
    (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; simp)
    (verticalIntegrable_foxHKernelGeneral hv2 hΔ2 hmc₀)
  rw [Complex.ofReal_zero] at hlt
  rw [hcongr, hlt]
  have harg_s : τν ^ α * s ^ α = (s * τν) ^ α := by rw [mul_comm, Real.mul_rpow hs.le hτ.le]
  have hs0 : s ^ (-(0 : ℝ)) = 1 := by simp
  rw [hs0, one_mul, harg_s]
  simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
    (havriliakNegamiNormalized_eq_foxHReal hτ hβ hmc₀ hs).symm

/-- Generalized DFRT transform Eqs. (35) and (42) (`man-v0.tex:369, 459`):
$$\int_0^\infty \frac{g_\nu(\tau)}{(1 + s \tau)^p}\,\mathrm{d}\tau
= (1 + (s \tau_\nu)^\alpha)^{-\beta}$$
for $0 < \alpha < 1$, $\beta, p, \tau_\nu, s > 0$, and
$c \in (\alpha^{-1} - \beta, \alpha^{-1})$, proved via the dual-line Mellin–Parseval
product formula. -/
theorem genDfrtTransform_hnDfrt {τν α β p c s : ℝ}
    (hτ : 0 < τν) (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hp : 0 < p)
    (hc : c ∈ Ioo (α⁻¹ - β) α⁻¹) (hs : 0 < s) :
    genDfrtTransform p (hnDfrt τν α β p c) s = havriliakNegamiNormalized τν α β s := by
  let aHN : List (ℂ × ℝ) := [(((1 - α⁻¹ : ℝ) : ℂ), 1), (((p - 1 : ℝ) : ℂ), α)]
  let bHN : List (ℂ × ℝ) := [(((β - α⁻¹ : ℝ) : ℂ), 1), (0, α)]
  let C : ℝ := Real.Gamma p / (τν * Real.Gamma β)
  let σ : ℝ := 1 - min (α * β) p / 2
  have hmin : 0 < min (α * β) p := lt_min (mul_pos hα0 hβ) hp
  have hσ_hi : σ < 1 := by dsimp [σ]; linarith
  have hσ_lo_ab : 1 - α * β < σ := by dsimp [σ]; linarith [min_le_left (α * β) p]
  have hσ_lo_p : 1 - p < σ := by dsimp [σ]; linarith [min_le_right (α * β) p]
  have hσα_mem : σ / α ∈ Ioo (α⁻¹ - β) α⁻¹ :=
    ⟨(lt_div_iff₀ hα0).mpr (by calc (α⁻¹ - β) * α = 1 - α * β := by field_simp [hα0.ne']
        _ < σ := hσ_lo_ab),
     (div_lt_iff₀ hα0).mpr (by calc σ < 1 := hσ_hi
        _ = α⁻¹ * α := by field_simp [hα0.ne'])⟩
  let H : ℝ → ℂ := fun x ↦ (foxHReal 1 1 c aHN bHN x : ℂ)
  let f₀ : ℝ → ℂ := fun τ ↦ (C : ℂ) * H (τν ^ (-α) * τ ^ α)
  let f : ℝ → ℂ := fun τ ↦ (hnDfrt τν α β p c τ : ℂ)
  let g : ℝ → ℂ := fun τ ↦ (((1 + s * τ) ^ (-p) : ℝ) : ℂ)
  have hv := stripValid_hnDfrt (p := p) hα0 hβ
  have hΔ : 0 < foxHDeltaStar 1 1 aHN bHN := by rw [deltaStar_hnDfrt]; linarith
  have hf_eq : EqOn f f₀ (Ioi 0) := fun τ hτ_pos ↦ by
    simp only [f, f₀, H, C, hnDfrt_apply, Complex.ofReal_mul]
    congr 2
    rw [div_eq_mul_inv, mul_comm τ τν⁻¹, Real.mul_rpow (inv_nonneg.mpr hτ.le) hτ_pos.le,
      Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le]
  have hf₀_memLp : MemLp f₀ 2 (MeasureTheory.mellinMeasure σ) :=
    (memLp_two_mellinMeasure_comp_mul_rpow (Real.rpow_pos_of_pos hτ (-α)) hα0
      (memLp_two_mellinMeasure_foxHReal hv hΔ hc (ha_re_hnDfrt α p) (hb_re_hnDfrt α β)
        hσα_mem)).const_smul (C : ℂ)
  have hf_memLp : MemLp f 2 (MeasureTheory.mellinMeasure σ) := by
    rw [MeasureTheory.memLp_two_mellinMeasure_iff_rpow_smul] at hf₀_memLp ⊢
    exact hf₀_memLp.ae_eq (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ_pos ↦ by
      dsimp only; rw [hf_eq hτ_pos])
  have hf_mellin : ∀ z : ℂ, z.re = σ → HasMellin f z
      ((C : ℂ) * (((τν ^ (-α) : ℝ) : ℂ) ^ (-(z / (α : ℂ))) / (α : ℂ) *
        foxHKernelGeneral 1 1 aHN bHN (z / (α : ℂ)))) := by
    intro z hz
    have hm := hasMellin_comp_mul_rpow (Real.rpow_pos_of_pos hτ (-α)) hα0
      (hasMellin_foxHReal hv hΔ hc (ha_re_hnDfrt α p) (hb_re_hnDfrt α β)
        (by rw [Complex.div_ofReal_re, hz]; exact hσα_mem.1)
        (by rw [Complex.div_ofReal_re, hz]; exact hσα_mem.2))
    refine ⟨MeasureTheory.IntegrableOn.congr_fun (mellinConvergent_const_mul (C : ℂ) hm.1)
      (fun τ hτ_pos ↦ congr_arg _ (hf_eq hτ_pos).symm) measurableSet_Ioi, ?_⟩
    rw [← hm.2, ← mellin_const_mul, mellin, mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ_pos ↦ congr_arg _ (hf_eq hτ_pos)
  have hg_conv : MellinConvergent g ((1 : ℂ).re - σ) :=
    (hasMellin_one_add_mul_rpow_neg hp hs (by simp; linarith) (by simp; linarith)).1
  have hg_memLp : MemLp g 2 (MeasureTheory.mellinMeasure ((1 : ℂ).re - σ)) :=
    memLp_two_mellinMeasure_one_add_mul_rpow_neg hp hs (by simp; linarith) (by simp; linarith)
  have hparseval := MeasureTheory.integral_cpow_mul_eq_mellin_parseval
    (hf_mellin (σ : ℂ) rfl).1 hf_memLp hg_conv hg_memLp (w := (1 : ℂ))
  have hlhs : (∫ τ : ℝ in Ioi 0, (τ : ℂ) ^ ((1 : ℂ) - 1) * f τ * g τ) =
      (genDfrtTransform p (hnDfrt τν α β p c) s : ℂ) := by
    have hofReal : ((∫ τ in Ioi (0 : ℝ), hnDfrt τν α β p c τ / (1 + s * τ) ^ p : ℝ) : ℂ) =
        ∫ τ in Ioi (0 : ℝ), ((hnDfrt τν α β p c τ / (1 + s * τ) ^ p : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [genDfrtTransform_apply, hofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ_pos ↦ ?_
    have hτ_pos' : 0 < τ := hτ_pos
    have hτ_nn : 0 ≤ 1 + s * τ := by positivity
    simp only [f, g, sub_self, Complex.cpow_zero, one_mul, div_eq_mul_inv,
      Real.rpow_neg hτ_nn, Complex.ofReal_mul]
  let c₀ : ℝ := (1 - σ) / α
  have hc₀ : c₀ ∈ Ioo 0 β :=
    ⟨div_pos (by linarith) hα0,
     (div_lt_iff₀ hα0).mpr (by calc 1 - σ < α * β := by linarith [hσ_lo_ab]
       _ = β * α := by ring)⟩
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα0.ne'
  have hτ0 : (τν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hrhs_fn : ∀ t : ℝ,
      mellin f ((σ : ℂ) + (-(α * t) : ℝ) * I) * mellin g (1 - ((σ : ℂ) + (-(α * t) : ℝ) * I)) =
        ((α : ℂ)⁻¹ * ((Real.Gamma β)⁻¹ : ℂ)) *
          ((((s * τν) ^ α : ℝ) : ℂ) ^ (-((c₀ : ℂ) + (t : ℂ) * I)) *
            foxHKernelGeneral 1 1 [(1 - (β : ℂ), 1)] [(0, 1)] ((c₀ : ℂ) + (t : ℂ) * I)) := by
    intro t
    set z : ℂ := (σ : ℂ) + (-(α * t) : ℝ) * I
    have hz_re : z.re = σ := by simp [z]
    rw [(hf_mellin z hz_re).2, (hasMellin_one_add_mul_rpow_neg hp hs (s := 1 - z)
      (by simp [hz_re]; linarith) (by simp [hz_re]; linarith)).2]
    set v : ℂ := (c₀ : ℂ) + (t : ℂ) * I
    have hv_eq : (1 - z) / (α : ℂ) = v := by
      apply Complex.ext
      · simp [z, v, c₀]
      · simp [z, v]; field_simp [hα0.ne']
    have hza_eq : z / (α : ℂ) = ((α⁻¹ : ℝ) : ℂ) - v := by
      rw [← hv_eq, Complex.ofReal_inv]; field_simp [hαc]; ring
    have hker : foxHKernelGeneral 1 1 aHN bHN (z / (α : ℂ)) =
        Complex.Gamma (β - v) * Complex.Gamma v /
          (Complex.Gamma (1 - z) * Complex.Gamma (((p - 1 : ℝ) : ℂ) + z)) := by
      rw [foxHKernelGeneral_apply]
      simp only [aHN, bHN, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
        List.drop_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Complex.ofReal_one, one_mul]
      rw [show (((β - α⁻¹ : ℝ) : ℂ) + z / (α : ℂ)) = (β : ℂ) - v by
          rw [hza_eq]; push_cast; ring,
        show 1 - ((1 - α⁻¹ : ℝ) : ℂ) - z / (α : ℂ) = v by rw [hza_eq]; push_cast; ring,
        show 1 - (0 : ℂ) - (α : ℂ) * (z / (α : ℂ)) = 1 - z by field_simp [hαc]; ring,
        show ((p - 1 : ℝ) : ℂ) + (α : ℂ) * (z / (α : ℂ)) = ((p - 1 : ℝ) : ℂ) + z by
          field_simp [hαc]]
    have hpow_tau : ((τν ^ (-α) : ℝ) : ℂ) ^ (-(z / (α : ℂ))) = (τν : ℂ) ^ z := by
      have hτa0 : ((τν ^ (-α) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hτ (-α)).ne'
      rw [Complex.cpow_def_of_ne_zero hτa0, Complex.cpow_def_of_ne_zero hτ0,
        ← Complex.ofReal_log (Real.rpow_pos_of_pos hτ (-α)).le, Real.log_rpow hτ,
        ← Complex.ofReal_log hτ.le]
      congr 1; push_cast; field_simp [hαc]
    have hpow_st : (τν : ℂ)⁻¹ * (τν : ℂ) ^ z * (s : ℂ) ^ (-(1 - z)) =
        (((s * τν) ^ α : ℝ) : ℂ) ^ (-v) := by
      have hst0 : (((s * τν) ^ α : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (mul_pos hs hτ) α).ne'
      have hτ_inv : (τν : ℂ)⁻¹ * (τν : ℂ) ^ z = (τν : ℂ) ^ (-(1 - z)) := by
        rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hτ0]; congr 1; ring
      rw [hτ_inv, Complex.cpow_def_of_ne_zero hτ0, Complex.cpow_def_of_ne_zero hs0,
        Complex.cpow_def_of_ne_zero hst0, ← Complex.exp_add,
        ← Complex.ofReal_log (Real.rpow_pos_of_pos (mul_pos hs hτ) α).le,
        Real.log_rpow (mul_pos hs hτ), Real.log_mul hs.ne' hτ.ne',
        ← Complex.ofReal_log hτ.le, ← Complex.ofReal_log hs.le]
      congr 1; rw [← hv_eq]; push_cast; field_simp [hαc]; ring
    have hGp : Complex.Gamma (p : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hp)
    have hG1z : Complex.Gamma (1 - z) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp [hz_re]; linarith)
    have hGpz : Complex.Gamma (((p - 1 : ℝ) : ℂ) + z) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp [hz_re]; linarith)
    have hGβ : Complex.Gamma (β : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hβ)
    rw [hker, hpow_tau, show (p : ℂ) - (1 - z) = ((p - 1 : ℝ) : ℂ) + z by push_cast; ring,
      show (C : ℂ) = Complex.Gamma (p : ℂ) / ((τν : ℂ) * Complex.Gamma (β : ℂ)) by
        simp [C, Complex.Gamma_ofReal],
      kernel_one_add_rpow_neg, ← Complex.Gamma_ofReal]
    calc (Complex.Gamma (p : ℂ) / ((τν : ℂ) * Complex.Gamma (β : ℂ))) * ((τν : ℂ) ^ z / (α : ℂ) *
          (Complex.Gamma ((β : ℂ) - v) * Complex.Gamma v /
            (Complex.Gamma (1 - z) * Complex.Gamma (((p - 1 : ℝ) : ℂ) + z)))) *
          ((s : ℂ) ^ (-(1 - z)) * (Complex.Gamma (1 - z) *
            Complex.Gamma (((p - 1 : ℝ) : ℂ) + z) / Complex.Gamma (p : ℂ)))
        = (α : ℂ)⁻¹ * (Complex.Gamma (β : ℂ))⁻¹ *
            ((τν : ℂ)⁻¹ * (τν : ℂ) ^ z * (s : ℂ) ^ (-(1 - z))) *
            (Complex.Gamma v * Complex.Gamma ((β : ℂ) - v)) := by
          field_simp [hτ0, hαc, hGβ, hGp, hG1z, hGpz]
      _ = _ := by rw [hpow_st]; ring
  have hchange :
      (∫ y : ℝ, mellin f ((σ : ℂ) + (y : ℂ) * I) * mellin g (1 - ((σ : ℂ) + (y : ℂ) * I))) =
        (α : ℂ) * ∫ t : ℝ, mellin f ((σ : ℂ) + (-(α * t) : ℝ) * I) *
          mellin g (1 - ((σ : ℂ) + (-(α * t) : ℝ) * I)) := by
    let F : ℝ → ℂ := fun y ↦
      mellin f ((σ : ℂ) + (y : ℂ) * I) * mellin g (1 - ((σ : ℂ) + (y : ℂ) * I))
    have h2 := Measure.integral_comp_mul_left (fun y : ℝ ↦ F (-y)) α
    rw [abs_of_pos (inv_pos.mpr hα0)] at h2
    have h2' : (∫ t : ℝ, F (-(α * t))) = α⁻¹ • ∫ y : ℝ, F (-y) := by simpa [neg_mul] using h2
    rw [← (integral_neg_eq_self F volume), h2', Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ hαc, one_mul]
  have hhrhs :
      ((2 * Real.pi : ℂ)⁻¹ *
          ∫ y : ℝ, mellin f ((σ : ℂ) + (y : ℂ) * I) * mellin g (1 - ((σ : ℂ) + (y : ℂ) * I))) =
        (havriliakNegamiNormalized τν α β s : ℂ) := by
    rw [hchange, integral_congr_ae (.of_forall hrhs_fn), integral_const_mul]
    have hm_inv :
        (2 * Real.pi : ℂ)⁻¹ *
            ∫ t : ℝ, ((((s * τν) ^ α : ℝ) : ℂ) ^ (-((c₀ : ℂ) + (t : ℂ) * I)) *
              foxHKernelGeneral 1 1 [(1 - (β : ℂ), 1)] [(0, 1)] ((c₀ : ℂ) + (t : ℂ) * I)) =
          (foxHReal 1 1 c₀ [(1 - (β : ℂ), 1)] [(0, 1)] ((s * τν) ^ α) : ℂ) := by
      rw [ofReal_foxHReal_eq_mellinInv (ha_re_one_add_rpow_neg β) hb_re_one_add_rpow_neg
        (Real.rpow_pos_of_pos (mul_pos hs hτ) α), mellinInv, one_div, Complex.real_smul,
        Complex.ofReal_inv]
      simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    calc (2 * Real.pi : ℂ)⁻¹ * ((α : ℂ) * (((α : ℂ)⁻¹ * ((Real.Gamma β)⁻¹ : ℂ)) *
            ∫ t : ℝ, ((((s * τν) ^ α : ℝ) : ℂ) ^ (-((c₀ : ℂ) + (t : ℂ) * I)) *
              foxHKernelGeneral 1 1 [(1 - (β : ℂ), 1)] [(0, 1)] ((c₀ : ℂ) + (t : ℂ) * I))))
        = ((α : ℂ) * (α : ℂ)⁻¹) * ((Real.Gamma β)⁻¹ : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
            ∫ t : ℝ, ((((s * τν) ^ α : ℝ) : ℂ) ^ (-((c₀ : ℂ) + (t : ℂ) * I)) *
              foxHKernelGeneral 1 1 [(1 - (β : ℂ), 1)] [(0, 1)] ((c₀ : ℂ) + (t : ℂ) * I))) := by
          ring
      _ = (((Real.Gamma β)⁻¹ : ℝ) : ℂ) *
            (foxHReal 1 1 c₀ [(1 - (β : ℂ), 1)] [(0, 1)] ((s * τν) ^ α) : ℂ) := by
          rw [mul_inv_cancel₀ hαc, one_mul, hm_inv, Complex.ofReal_inv]
      _ = (havriliakNegamiNormalized τν α β s : ℂ) := by
          rw [← Complex.ofReal_mul, ← havriliakNegamiNormalized_eq_foxHReal hτ hβ hc₀ hs]
  rw [hlhs] at hparseval
  exact Complex.ofReal_injective (hparseval.trans hhrhs)

/-- Cole–Cole ($\beta = 1$) specialization of `genDfrtTransform_hnDfrt`:
$$\int_0^\infty \frac{g_\nu(\tau)}{(1 + s\tau)^p}\,\mathrm{d}\tau = (1 + (s \tau_\nu)^\alpha)^{-1}
= Q_{\mathrm{CC}}(s).$$ -/
theorem genDfrtTransform_hnDfrt_one_right {τν α p c s : ℝ}
    (hτ : 0 < τν) (hα0 : 0 < α) (hα1 : α < 1) (hp : 0 < p)
    (hc : c ∈ Ioo (α⁻¹ - 1) α⁻¹) (hs : 0 < s) :
    genDfrtTransform p (hnDfrt τν α 1 p c) s = coleColeNormalized τν α s := by
  rw [genDfrtTransform_hnDfrt hτ hα0 hα1 one_pos hp hc hs,
    (havriliakNegamiNormalized_specializations τν s).1 α]

/-- Mellin transform of the Davidson–Cole DFRT density `dcDfrt` on $1 - \beta < \mathrm{Re}(s)$
(for $0 < \beta < p$, $\tau_\nu > 0$):
$$\mathcal{M}[g_\beta](s) = \frac{\Gamma(p)}{\Gamma(\beta)} \tau_\nu^{s - 1}
\frac{\Gamma(\beta - 1 + s)}{\Gamma(p - 1 + s)}.$$ -/
theorem hasMellin_dcDfrt_reduced {τν β p : ℝ} (hτ : 0 < τν) (hβ : 0 < β) (hβp : β < p)
    {s : ℂ} (hs : 1 - β < s.re) :
    HasMellin (fun τ : ℝ ↦ (dcDfrt τν β p τ : ℂ)) s
      ((Complex.Gamma (p : ℂ) / Complex.Gamma (β : ℂ)) * (τν : ℂ) ^ (s - 1) *
        (Complex.Gamma (((β - 1 : ℝ) : ℂ) + s) / Complex.Gamma (((p - 1 : ℝ) : ℂ) + s))) := by
  let u : ℂ := ((β - 1 : ℝ) : ℂ) + s
  let v : ℂ := ((p - β : ℝ) : ℂ)
  have hu : 0 < u.re := by simp [u]; linarith
  have hv : 0 < v.re := by simp [v]; linarith
  have hbeta_Ioo : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1))
      (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hu hv)).mono_set Ioo_subset_Ioc_self
  let C_fac : ℂ := Complex.Gamma (p : ℂ) / ((τν : ℂ) * Complex.Gamma (β : ℂ) *
    Complex.Gamma ((p - β : ℝ) : ℂ))
  let F : ℝ → ℂ := fun τ ↦ (τ : ℂ) ^ (s - 1) • (dcDfrt τν β p τ : ℂ)
  let G : ℝ → ℂ := fun x ↦
    C_fac * (τν : ℂ) ^ (s - 1) * ((x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1))
  have hrel : ∀ x ∈ Ioi (0 : ℝ), F (τν * x) = (Ioo (0 : ℝ) 1).indicator G x := by
    intro x hx0
    by_cases hx1 : x < 1
    · rw [Set.indicator_of_mem (s := Ioo (0 : ℝ) 1) ⟨hx0, hx1⟩]
      have h1x : 0 < 1 - x := sub_pos.mpr hx1
      have hsub : (τν * x)⁻¹ - τν⁻¹ = τν⁻¹ * x⁻¹ * (1 - x) := by
        field_simp [hτ.ne', hx0.ne']
      have hrpow : ((τν * x) ^ (p - 2) * ((τν * x)⁻¹ - τν⁻¹) ^ (p - β - 1) : ℝ) =
          τν ^ (β - 1) * (x ^ (β - 1) * (1 - x) ^ (p - β - 1)) := by
        rw [hsub, Real.mul_rpow hτ.le hx0.le,
          Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hτ.le) (inv_nonneg.mpr hx0.le)) h1x.le,
          Real.mul_rpow (inv_nonneg.mpr hτ.le) (inv_nonneg.mpr hx0.le),
          Real.inv_rpow hτ.le, Real.inv_rpow hx0.le, ← Real.rpow_neg hτ.le, ← Real.rpow_neg hx0.le]
        have hτ_e : τν ^ (p - 2) * τν ^ (-(p - β - 1)) = τν ^ (β - 1) := by
          rw [← Real.rpow_add hτ]; congr 1; ring
        have hx_e : x ^ (p - 2) * x ^ (-(p - β - 1)) = x ^ (β - 1) := by
          rw [← Real.rpow_add hx0]; congr 1; ring
        calc (τν ^ (p - 2) * x ^ (p - 2)) *
                ((τν ^ (-(p - β - 1)) * x ^ (-(p - β - 1))) * (1 - x) ^ (p - β - 1))
            = (τν ^ (p - 2) * τν ^ (-(p - β - 1))) *
                ((x ^ (p - 2) * x ^ (-(p - β - 1))) * (1 - x) ^ (p - β - 1)) := by ring
          _ = τν ^ (β - 1) * (x ^ (β - 1) * (1 - x) ^ (p - β - 1)) := by rw [hτ_e, hx_e]
      have hcp_τ : (τν : ℂ) ^ (s - 1) * (((τν ^ (-β) : ℝ) : ℂ) * ((τν ^ (β - 1) : ℝ) : ℂ)) =
          (τν : ℂ)⁻¹ * (τν : ℂ) ^ (s - 1) := by
        have hreal : τν ^ (-β) * τν ^ (β - 1) = τν⁻¹ := by
          rw [← Real.rpow_add hτ, show -β + (β - 1) = -1 by ring, Real.rpow_neg_one]
        rw [← Complex.ofReal_mul, hreal, Complex.ofReal_inv, mul_comm]
      have hcp_x : (x : ℂ) ^ (s - 1) * ((x ^ (β - 1) : ℝ) : ℂ) = (x : ℂ) ^ (u - 1) := by
        rw [Complex.ofReal_cpow hx0.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne')]
        dsimp [u]; congr 1; push_cast; ring
      have hcp_1x : (((1 - x) ^ (p - β - 1) : ℝ) : ℂ) = (1 - (x : ℂ)) ^ (v - 1) := by
        rw [Complex.ofReal_cpow h1x.le, Complex.ofReal_sub, Complex.ofReal_one]
        dsimp [v]; congr 1; push_cast; ring
      simp only [F, G, smul_eq_mul, dcDfrt_apply]
      split_ifs with hcond
      · rw [mul_assoc (Real.Gamma p * τν ^ (-β) / (Real.Gamma β * Real.Gamma (p - β))),
          hrpow, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hτ.le hx0.le]
        simp only [Complex.ofReal_mul, Complex.ofReal_div, ← Complex.Gamma_ofReal]
        rw [hcp_1x]
        calc (τν : ℂ) ^ (s - 1) * (x : ℂ) ^ (s - 1) * (Complex.Gamma (p : ℂ) *
              ((τν ^ (-β) : ℝ) : ℂ) / (Complex.Gamma (β : ℂ) * Complex.Gamma ((p - β : ℝ) : ℂ)) *
              (((τν ^ (β - 1) : ℝ) : ℂ) * (((x ^ (β - 1) : ℝ) : ℂ) * (1 - (x : ℂ)) ^ (v - 1))))
            = (Complex.Gamma (p : ℂ) / (Complex.Gamma (β : ℂ) * Complex.Gamma ((p - β : ℝ) : ℂ))) *
                ((τν : ℂ) ^ (s - 1) * (((τν ^ (-β) : ℝ) : ℂ) * ((τν ^ (β - 1) : ℝ) : ℂ))) *
                (((x : ℂ) ^ (s - 1) * ((x ^ (β - 1) : ℝ) : ℂ)) * (1 - (x : ℂ)) ^ (v - 1)) := by ring
          _ = C_fac * (τν : ℂ) ^ (s - 1) * ((x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) := by
              rw [hcp_τ, hcp_x]; dsimp [C_fac]; ring
      · exact absurd ⟨mul_pos hτ hx0, by nlinarith⟩ hcond
    · have hnot : ¬ (0 < τν * x ∧ τν * x < τν) := fun h ↦ hx1 (by nlinarith)
      rw [Set.indicator_of_notMem (s := Ioo (0 : ℝ) 1) (fun h ↦ hx1 h.2)]
      simp [F, dcDfrt_apply, hnot]
  have hG_int : IntegrableOn ((Ioo (0 : ℝ) 1).indicator G) (Ioi 0) := by
    rw [integrableOn_indicator_iff measurableSet_Ioo.nullMeasurableSet,
      Set.inter_eq_left.mpr Ioo_subset_Ioi_self]
    exact hbeta_Ioo.const_mul _
  have hconv : MellinConvergent (fun τ : ℝ ↦ (dcDfrt τν β p τ : ℂ)) s := by
    change IntegrableOn F (Ioi 0)
    rw [← mul_zero τν]
    exact (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff F 0 hτ).mp
      (hG_int.congr_fun (fun x hx ↦ (hrel x hx).symm) measurableSet_Ioi)
  refine ⟨hconv, ?_⟩
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi' F 0 hτ
  rw [mul_zero] at hsub
  have hIoi_val : (∫ τ in Ioi (0 : ℝ), F τ) = (τν : ℂ) * (C_fac * (τν : ℂ) ^ (s - 1) *
      ∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) := by
    rw [← hsub, setIntegral_congr_fun measurableSet_Ioi hrel,
      setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr Ioo_subset_Ioi_self,
      Complex.real_smul, integral_const_mul]
  have hbeta_val : (∫ x in Ioo (0 : ℝ) 1, (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) =
      Complex.Gamma u * Complex.Gamma v / Complex.Gamma (u + v) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    simpa [Complex.betaIntegral] using Complex.betaIntegral_eq_Gamma_mul_div u v hu hv
  have hGv_ne : Complex.Gamma ((p - β : ℝ) : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hv
  have hτ_ne : (τν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hGβ_ne : Complex.Gamma (β : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hβ)
  change (∫ τ in Ioi (0 : ℝ), F τ) = _
  rw [hIoi_val, hbeta_val, show u + v = ((p - 1 : ℝ) : ℂ) + s by push_cast [u, v]; ring]
  dsimp [C_fac, u, v]
  field_simp [hτ_ne, hGβ_ne, hGv_ne]

/-- At the Davidson–Cole limit $\alpha = 1$ ($\Delta^* = 0$), away from the poles
$1 - s \in -\mathbb{N}$, the Mellin transform of `dcDfrt` matches the $\alpha = 1$ Fox-$H$
kernel `foxHKernelGeneral` of `hnDfrt` via cancellation of $\Gamma(1 - s)$. -/
theorem hasMellin_dcDfrt_eq_foxHKernelGeneral {τν β p : ℝ} (hτ : 0 < τν) (hβ : 0 < β)
    (hβp : β < p) {s : ℂ} (hs : 1 - β < s.re) (hs1 : ∀ k : ℕ, 1 - s ≠ -(k : ℂ)) :
    HasMellin (fun τ : ℝ ↦ (dcDfrt τν β p τ : ℂ)) s
      ((Complex.Gamma (p : ℂ) / ((τν : ℂ) * Complex.Gamma (β : ℂ))) * (τν : ℂ) ^ s *
        foxHKernelGeneral 1 1 [(((1 - (1 : ℝ)⁻¹ : ℝ) : ℂ), 1), (((p - 1 : ℝ) : ℂ), 1)]
          [(((β - (1 : ℝ)⁻¹ : ℝ) : ℂ), 1), (0, 1)] s) := by
  have hm := hasMellin_dcDfrt_reduced hτ hβ hβp hs
  have hG1s : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero hs1
  have hτ0 : (τν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hpow : (τν : ℂ) ^ s * (τν : ℂ)⁻¹ = (τν : ℂ) ^ (s - 1) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hτ0, sub_eq_add_neg]
  have hker :
      foxHKernelGeneral 1 1 [(((1 - (1 : ℝ)⁻¹ : ℝ) : ℂ), 1), (((p - 1 : ℝ) : ℂ), 1)]
        [(((β - (1 : ℝ)⁻¹ : ℝ) : ℂ), 1), (0, 1)] s =
        Complex.Gamma (((β - 1 : ℝ) : ℂ) + s) / Complex.Gamma (((p - 1 : ℝ) : ℂ) + s) := by
    rw [foxHKernelGeneral_apply]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, inv_one, sub_self,
      Complex.ofReal_zero, Complex.ofReal_one, one_mul, sub_zero]
    rw [mul_comm (Complex.Gamma (1 - s)), mul_div_mul_right _ _ hG1s]
  convert hm using 1
  rw [hker]
  calc (Complex.Gamma (p : ℂ) / ((τν : ℂ) * Complex.Gamma (β : ℂ))) * (τν : ℂ) ^ s *
        (Complex.Gamma (((β - 1 : ℝ) : ℂ) + s) / Complex.Gamma (((p - 1 : ℝ) : ℂ) + s))
      = (Complex.Gamma (p : ℂ) / Complex.Gamma (β : ℂ)) * ((τν : ℂ) ^ s * (τν : ℂ)⁻¹) *
          (Complex.Gamma (((β - 1 : ℝ) : ℂ) + s) / Complex.Gamma (((p - 1 : ℝ) : ℂ) + s)) := by
        ring
    _ = _ := by rw [hpow]

/-! ### 3. Self-Similar 1D Ladder + Binary Tree Circuit (Eqs. (43)–(45), Fig. 3) -/

/-- One finite stage of the semi-infinite binary tree impedance recursion (`man-v0.tex:478`,
Fig. 3 `fig3.eps.png`): parallel combination of `Z₁ + w` and `Z₂ + w`. -/
def binaryTreeStep (Z₁ Z₂ w : ℂ) : ℂ :=
  ((Z₁ + w)⁻¹ + (Z₂ + w)⁻¹)⁻¹

lemma binaryTreeStep_def (Z₁ Z₂ : ℂ) :
    binaryTreeStep Z₁ Z₂ = fun w ↦ ((Z₁ + w)⁻¹ + (Z₂ + w)⁻¹)⁻¹ := by rfl

@[simp]
lemma binaryTreeStep_apply (Z₁ Z₂ w : ℂ) :
    binaryTreeStep Z₁ Z₂ w = ((Z₁ + w)⁻¹ + (Z₂ + w)⁻¹)⁻¹ := by rfl

/-- Real-valued one-step binary tree impedance recursion. -/
def binaryTreeStepReal (Z₁ Z₂ w : ℝ) : ℝ :=
  ((Z₁ + w)⁻¹ + (Z₂ + w)⁻¹)⁻¹

lemma binaryTreeStepReal_def (Z₁ Z₂ : ℝ) :
    binaryTreeStepReal Z₁ Z₂ = fun w ↦ ((Z₁ + w)⁻¹ + (Z₂ + w)⁻¹)⁻¹ := by rfl

@[simp]
lemma binaryTreeStepReal_apply (Z₁ Z₂ w : ℝ) :
    binaryTreeStepReal Z₁ Z₂ w = ((Z₁ + w)⁻¹ + (Z₂ + w)⁻¹)⁻¹ := by rfl

/-- One finite stage of the 1D self-similar ladder recursion (`man-v0.tex:475-477`, Fig. 3):
series `Z₁` plus parallel combination of shunt tree `Zt` and continuation `w`. -/
def ladderStep (Z₁ Zt w : ℂ) : ℂ :=
  Z₁ + (Zt⁻¹ + w⁻¹)⁻¹

lemma ladderStep_def (Z₁ Zt : ℂ) :
    ladderStep Z₁ Zt = fun w ↦ Z₁ + (Zt⁻¹ + w⁻¹)⁻¹ := by rfl

@[simp]
lemma ladderStep_apply (Z₁ Zt w : ℂ) :
    ladderStep Z₁ Zt w = Z₁ + (Zt⁻¹ + w⁻¹)⁻¹ := by rfl

/-- Real-valued one-step 1D ladder impedance recursion. -/
def ladderStepReal (Z₁ Zt w : ℝ) : ℝ :=
  Z₁ + (Zt⁻¹ + w⁻¹)⁻¹

lemma ladderStepReal_def (Z₁ Zt : ℝ) :
    ladderStepReal Z₁ Zt = fun w ↦ Z₁ + (Zt⁻¹ + w⁻¹)⁻¹ := by rfl

@[simp]
lemma ladderStepReal_apply (Z₁ Zt w : ℝ) :
    ladderStepReal Z₁ Zt w = Z₁ + (Zt⁻¹ + w⁻¹)⁻¹ := by rfl

/-- Fixed-point characterization `binaryTreeStep Z₁ Z₂ w = w ↔ w ^ 2 = Z₁ * Z₂` when
`Z₁ + w ≠ 0`, `Z₂ + w ≠ 0`, and `w ≠ 0`. -/
theorem binaryTreeStep_fixed_iff {Z₁ Z₂ w : ℂ} (h1 : Z₁ + w ≠ 0) (h2 : Z₂ + w ≠ 0)
    (hw : w ≠ 0) :
    binaryTreeStep Z₁ Z₂ w = w ↔ w ^ 2 = Z₁ * Z₂ := by
  rw [binaryTreeStep_apply]
  have hadd : (Z₁ + w)⁻¹ + (Z₂ + w)⁻¹ = (Z₁ + Z₂ + 2 * w) / ((Z₁ + w) * (Z₂ + w)) := by
    field_simp [h1, h2]; ring
  rw [hadd, inv_div]
  constructor
  · intro heq
    have hsum : Z₁ + Z₂ + 2 * w ≠ 0 := by
      intro h0; rw [h0, div_zero] at heq; exact hw heq.symm
    have hmul := (div_eq_iff hsum).mp heq
    linear_combination -hmul
  · intro hsq
    have hsq1 : (Z₁ + w) ^ 2 = Z₁ * (Z₁ + Z₂ + 2 * w) := by linear_combination hsq
    have hsum : Z₁ + Z₂ + 2 * w ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hsq1; exact h1 (sq_eq_zero_iff.mp hsq1)
    rw [div_eq_iff hsum]
    linear_combination -hsq

/-- Fixed-point characterization `binaryTreeStepReal Z₁ Z₂ w = w ↔ w ^ 2 = Z₁ * Z₂` for positive
real impedances. -/
theorem binaryTreeStepReal_fixed_iff {Z₁ Z₂ w : ℝ} (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) (hw : 0 < w) :
    binaryTreeStepReal Z₁ Z₂ w = w ↔ w ^ 2 = Z₁ * Z₂ := by
  have hc := binaryTreeStep_fixed_iff (Z₁ := (Z₁ : ℂ)) (Z₂ := (Z₂ : ℂ)) (w := (w : ℂ))
    (by exact_mod_cast (by linarith : Z₁ + w ≠ 0))
    (by exact_mod_cast (by linarith : Z₂ + w ≠ 0))
    (Complex.ofReal_ne_zero.mpr hw.ne')
  have heq : (binaryTreeStepReal Z₁ Z₂ w : ℂ) = binaryTreeStep (Z₁ : ℂ) (Z₂ : ℂ) (w : ℂ) := by
    simp [binaryTreeStepReal_apply, binaryTreeStep_apply]
  exact ⟨fun h ↦ Complex.ofReal_injective (by simpa using hc.mp (by rw [← heq, h])),
    fun h ↦ Complex.ofReal_injective (by rw [heq]; exact hc.mpr (by exact_mod_cast h))⟩

/-- Fixed-point characterization `ladderStep Z₁ Zt w = w ↔ w ^ 2 = Z₁ * (w + Zt)` when `Zt ≠ 0`,
`w ≠ 0`, and `Zt + w ≠ 0`. -/
theorem ladderStep_fixed_iff {Z₁ Zt w : ℂ} (hZt : Zt ≠ 0) (hw : w ≠ 0) (hsum : Zt + w ≠ 0) :
    ladderStep Z₁ Zt w = w ↔ w ^ 2 = Z₁ * (w + Zt) := by
  rw [ladderStep_apply]
  have hpar : (Zt⁻¹ + w⁻¹)⁻¹ = Zt * w / (Zt + w) := by
    have h1 : Zt⁻¹ + w⁻¹ = (Zt + w) / (Zt * w) := by field_simp [hZt, hw]; ring
    rw [h1, inv_div]
  rw [hpar]
  have heq : Z₁ + Zt * w / (Zt + w) = w ↔ Z₁ * (Zt + w) + Zt * w = w * (Zt + w) := by
    rw [← sub_eq_zero, add_sub_assoc,
      show Zt * w / (Zt + w) - w = (Zt * w - w * (Zt + w)) / (Zt + w) by field_simp [hsum],
      show Z₁ + (Zt * w - w * (Zt + w)) / (Zt + w) =
        (Z₁ * (Zt + w) + Zt * w - w * (Zt + w)) / (Zt + w) by field_simp [hsum]; ring,
      div_eq_zero_iff, or_iff_left hsum, sub_eq_zero]
  rw [heq]
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- Fixed-point characterization `ladderStepReal Z₁ Zt w = w ↔ w ^ 2 = Z₁ * (w + Zt)` for
positive real impedances. -/
theorem ladderStepReal_fixed_iff {Z₁ Zt w : ℝ} (hZt : 0 < Zt) (hw : 0 < w) :
    ladderStepReal Z₁ Zt w = w ↔ w ^ 2 = Z₁ * (w + Zt) := by
  have hc := ladderStep_fixed_iff (Z₁ := (Z₁ : ℂ)) (Zt := (Zt : ℂ)) (w := (w : ℂ))
    (Complex.ofReal_ne_zero.mpr hZt.ne') (Complex.ofReal_ne_zero.mpr hw.ne')
    (by exact_mod_cast (by linarith : Zt + w ≠ 0))
  have heq : (ladderStepReal Z₁ Zt w : ℂ) = ladderStep (Z₁ : ℂ) (Zt : ℂ) (w : ℂ) := by
    simp [ladderStepReal_apply, ladderStep_apply]
  exact ⟨fun h ↦ Complex.ofReal_injective (by simpa using hc.mp (by rw [← heq, h])),
    fun h ↦ Complex.ofReal_injective (by rw [heq]; exact hc.mpr (by exact_mod_cast h))⟩

private lemma tendsto_iterate_of_contraction {f : ℝ → ℝ} {w₀ wstar r : ℝ}
    (hw₀ : 0 < w₀) (hr_nn : 0 ≤ r) (hr_lt : r < 1)
    (hstep : ∀ w : ℝ, 0 < w → 0 < f w)
    (hcontract : ∀ w : ℝ, 0 < w → |f w - wstar| ≤ r * |w - wstar|) :
    Tendsto (fun n : ℕ ↦ f^[n] w₀) atTop (𝓝 wstar) := by
  have hiter : ∀ n : ℕ, 0 < f^[n] w₀ ∧ |f^[n] w₀ - wstar| ≤ r ^ n * |w₀ - wstar| := by
    intro n
    induction n with
    | zero => simpa using hw₀
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply']; exact hstep _ ih.1
      · rw [Function.iterate_succ_apply']
        calc |f (f^[k] w₀) - wstar| ≤ r * |f^[k] w₀ - wstar| := hcontract _ ih.1
          _ ≤ r * (r ^ k * |w₀ - wstar|) := mul_le_mul_of_nonneg_left ih.2 hr_nn
          _ = r ^ (k + 1) * |w₀ - wstar| := by rw [pow_succ']; ring
  have hlim : Tendsto (fun n : ℕ ↦ r ^ n * |w₀ - wstar|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const |w₀ - wstar|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ norm_nonneg _) fun n ↦ by simpa [Real.norm_eq_abs] using (hiter n).2

/-- Finite-$n$ convergence of the binary tree recurrence to $\sqrt{Z_1 Z_2}$ for any positive
initial impedance $w_0 > 0$. -/
theorem tendsto_iterate_binaryTreeStepReal {Z₁ Z₂ w₀ : ℝ} (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂)
    (hw₀ : 0 < w₀) :
    Tendsto (fun n : ℕ ↦ (binaryTreeStepReal Z₁ Z₂)^[n] w₀) atTop (𝓝 √(Z₁ * Z₂)) := by
  let wstar : ℝ := √(Z₁ * Z₂)
  have hwstar_pos : 0 < wstar := Real.sqrt_pos.mpr (mul_pos hZ₁ hZ₂)
  have hwstar_sq : wstar ^ 2 = Z₁ * Z₂ := Real.sq_sqrt (mul_pos hZ₁ hZ₂).le
  have hAMGM : 2 * wstar ≤ Z₁ + Z₂ := by nlinarith [sq_nonneg (Z₁ - Z₂), hwstar_sq]
  let c : ℝ := min (1 / 2) (wstar / (Z₁ + Z₂))
  have hc_pos : 0 < c := lt_min (by norm_num) (div_pos hwstar_pos (by linarith))
  let r : ℝ := 1 - c
  refine tendsto_iterate_of_contraction (f := binaryTreeStepReal Z₁ Z₂) (wstar := wstar)
    (r := r) hw₀ (by dsimp [r]; linarith [min_le_left (1 / 2) (wstar / (Z₁ + Z₂))])
    (by dsimp [r]; linarith) (fun w hw ↦ by rw [binaryTreeStepReal_apply]; positivity) fun w hw ↦ ?_
  have h1 : 0 < Z₁ + w := by linarith
  have h2 : 0 < Z₂ + w := by linarith
  have hden : 0 < Z₁ + Z₂ + 2 * w := by linarith
  have hrat : binaryTreeStepReal Z₁ Z₂ w = (Z₁ + w) * (Z₂ + w) / (Z₁ + Z₂ + 2 * w) := by
    rw [binaryTreeStepReal_apply]; field_simp [h1.ne', h2.ne', hden.ne']; ring
  have hdiff : binaryTreeStepReal Z₁ Z₂ w - wstar =
      (w - wstar) * ((Z₁ + Z₂ + w - wstar) / (Z₁ + Z₂ + 2 * w)) := by
    rw [hrat]; field_simp [hden.ne']; linear_combination -hwstar_sq
  have hnum_nn : 0 ≤ Z₁ + Z₂ + w - wstar := by linarith
  have hnum_le : Z₁ + Z₂ + w - wstar ≤ r * (Z₁ + Z₂ + 2 * w) := by
    have hc_mul : c * (Z₁ + Z₂) ≤ wstar :=
      (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    have hc_half : c ≤ 1 / 2 := min_le_left _ _
    dsimp [r]; nlinarith
  have hfac_nn : 0 ≤ (Z₁ + Z₂ + w - wstar) / (Z₁ + Z₂ + 2 * w) := div_nonneg hnum_nn hden.le
  have hfac_le : (Z₁ + Z₂ + w - wstar) / (Z₁ + Z₂ + 2 * w) ≤ r := (div_le_iff₀ hden).mpr hnum_le
  rw [hdiff, abs_mul, abs_of_nonneg hfac_nn, mul_comm |w - wstar|]
  exact mul_le_mul_of_nonneg_right hfac_le (abs_nonneg _)

/-- Finite-$n$ convergence of the 1D ladder recurrence to
$\frac{Z_1}{2}\bigl(1 + \sqrt{1 + 4 Z_t / Z_1}\bigr)$ for positive $Z_1, Z_t, w_0 > 0$. -/
theorem tendsto_iterate_ladderStepReal {Z₁ Zt w₀ : ℝ} (hZ₁ : 0 < Z₁) (hZt : 0 < Zt)
    (hw₀ : 0 < w₀) :
    Tendsto (fun n : ℕ ↦ (ladderStepReal Z₁ Zt)^[n] w₀) atTop
      (𝓝 ((Z₁ / 2) * (1 + √(1 + 4 * Zt / Z₁)))) := by
  let s : ℝ := √(1 + 4 * Zt / Z₁)
  let wstar : ℝ := (Z₁ / 2) * (1 + s)
  have hrad : 0 < 1 + 4 * Zt / Z₁ := by positivity
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hwstar_pos : 0 < wstar := by positivity
  have hwstar_fix : ladderStepReal Z₁ Zt wstar = wstar := by
    rw [ladderStepReal_fixed_iff hZt hwstar_pos]
    have hsq : s ^ 2 = 1 + 4 * Zt / Z₁ := Real.sq_sqrt hrad.le
    have hZ₁s : Z₁ * s ^ 2 = Z₁ + 4 * Zt := by
      rw [hsq, mul_add, mul_one, mul_div_cancel₀ _ hZ₁.ne']
    dsimp [wstar]
    nlinarith [hZ₁s]
  let r : ℝ := Zt / (Zt + wstar)
  refine tendsto_iterate_of_contraction (f := ladderStepReal Z₁ Zt) (wstar := wstar) (r := r) hw₀
    (by positivity) (by dsimp [r]; rw [div_lt_one (by positivity)]; linarith)
    (fun w hw ↦ by rw [ladderStepReal_apply]; positivity) fun w hw ↦ ?_
  have hdiff : ladderStepReal Z₁ Zt w - wstar =
      (Zt ^ 2 / ((Zt + w) * (Zt + wstar))) * (w - wstar) := by
    calc ladderStepReal Z₁ Zt w - wstar
        = ladderStepReal Z₁ Zt w - ladderStepReal Z₁ Zt wstar := by rw [hwstar_fix]
      _ = (Zt⁻¹ + w⁻¹)⁻¹ - (Zt⁻¹ + wstar⁻¹)⁻¹ := by simp only [ladderStepReal_apply]; ring
      _ = (Zt ^ 2 / ((Zt + w) * (Zt + wstar))) * (w - wstar) := by
        have h1 : Zt + w ≠ 0 := by positivity
        have h2 : Zt + wstar ≠ 0 := by positivity
        field_simp [hZt.ne', hw.ne', hwstar_pos.ne', h1, h2]; ring
  have hfac_nn : 0 ≤ Zt ^ 2 / ((Zt + w) * (Zt + wstar)) := by positivity
  have hfac_le : Zt ^ 2 / ((Zt + w) * (Zt + wstar)) ≤ r := by
    dsimp [r]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hZt hw, hwstar_pos]
  rw [hdiff, abs_mul, abs_of_nonneg hfac_nn]
  exact mul_le_mul_of_nonneg_right hfac_le (abs_nonneg _)

/-- Equivalent impedance of the semi-infinite binary tree (`man-v0.tex:478`):
$Z_{eq}^T = \sqrt{Z_1 Z_2}$. -/
def binaryTreeImpedance (Z₁ Z₂ : ℂ) : ℂ :=
  (Z₁ * Z₂) ^ (1 / 2 : ℂ)

lemma binaryTreeImpedance_def (Z₁ Z₂ : ℂ) :
    binaryTreeImpedance Z₁ Z₂ = (Z₁ * Z₂) ^ (1 / 2 : ℂ) := by rfl

@[simp]
lemma binaryTreeImpedance_apply (Z₁ Z₂ : ℂ) :
    binaryTreeImpedance Z₁ Z₂ = (Z₁ * Z₂) ^ (1 / 2 : ℂ) := by rfl

/-- Equivalent impedance of the 1D semi-infinite ladder shunted by `Zt` (`man-v0.tex:476`,
Eq. (43)):
$Z_{eq}^L = \frac{Z_1}{2}\bigl(1 + \sqrt{1 + 4 Z_t / Z_1}\bigr)$. -/
def ladderImpedance (Z₁ Zt : ℂ) : ℂ :=
  (Z₁ / 2) * (1 + (1 + 4 * Zt / Z₁) ^ (1 / 2 : ℂ))

lemma ladderImpedance_def (Z₁ Zt : ℂ) :
    ladderImpedance Z₁ Zt = (Z₁ / 2) * (1 + (1 + 4 * Zt / Z₁) ^ (1 / 2 : ℂ)) := by rfl

@[simp]
lemma ladderImpedance_apply (Z₁ Zt : ℂ) :
    ladderImpedance Z₁ Zt = (Z₁ / 2) * (1 + (1 + 4 * Zt / Z₁) ^ (1 / 2 : ℂ)) := by rfl

/-- Normalized ladder–tree impedance $Z^{L*}_{eq} = 2 Z_{eq}^L / R - 1$ for $Z_1 = R$ and
$Z_2 = s L$ (`man-v0.tex:482-485`, Eq. (45)). -/
def ladderImpedanceNormalized (R L : ℝ) (s : ℂ) : ℂ :=
  2 * ladderImpedance (R : ℂ) (binaryTreeImpedance (R : ℂ) (s * (L : ℂ))) / (R : ℂ) - 1

lemma ladderImpedanceNormalized_def (R L : ℝ) :
    ladderImpedanceNormalized R L = fun s ↦
      2 * ladderImpedance (R : ℂ) (binaryTreeImpedance (R : ℂ) (s * (L : ℂ))) / (R : ℂ) - 1 :=
  by rfl

@[simp]
lemma ladderImpedanceNormalized_apply (R L : ℝ) (s : ℂ) :
    ladderImpedanceNormalized R L s =
      2 * ladderImpedance (R : ℂ) (binaryTreeImpedance (R : ℂ) (s * (L : ℂ))) / (R : ℂ) - 1 :=
  by rfl

/-- Normalized ladder–tree admittance $Y^{L*}_{eq} = (Z^{L*}_{eq})^{-1}$ (`man-v0.tex:486`). -/
def ladderAdmittanceNormalized (R L : ℝ) (s : ℂ) : ℂ :=
  (ladderImpedanceNormalized R L s)⁻¹

lemma ladderAdmittanceNormalized_def (R L : ℝ) :
    ladderAdmittanceNormalized R L = fun s ↦ (ladderImpedanceNormalized R L s)⁻¹ := by rfl

@[simp]
lemma ladderAdmittanceNormalized_apply (R L : ℝ) (s : ℂ) :
    ladderAdmittanceNormalized R L s = (ladderImpedanceNormalized R L s)⁻¹ := by rfl

private lemma cpow_one_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; norm_num
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul,
    show (2 : ℕ) * (Complex.log z * (1 / 2 : ℂ)) = Complex.log z by push_cast; ring,
    Complex.exp_log hz]

private lemma cpow_ofReal_mul_left {r : ℝ} (hr : 0 < r) (z w : ℂ) :
    ((r : ℂ) * z) ^ w = (r : ℂ) ^ w * z ^ w := by
  by_cases hz : z = 0
  · subst hz
    by_cases hw : w = 0
    · subst hw; simp
    · simp [Complex.zero_cpow hw]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hr_arg : (r : ℂ).arg = 0 := Complex.arg_eq_zero_iff.mpr ⟨hr.le, Complex.ofReal_im r⟩
  have harg : (r : ℂ).arg + z.arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [hr_arg, zero_add]
    exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.cpow_def_of_ne_zero hr0,
    Complex.cpow_def_of_ne_zero hz, Complex.log_mul hr0 hz harg, add_mul, Complex.exp_add]

private lemma re_cpow_one_half_pos_of_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (z ^ (1 / 2 : ℂ)).re := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hne : z ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hz0]; exact Complex.exp_ne_zero _
  have harg_lt : |z.arg| < Real.pi :=
    abs_lt.mpr ⟨Complex.neg_pi_lt_arg z,
      lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.mem_slitPlane_iff_arg.mp hz).1⟩
  have him : (Complex.log z * (1 / 2 : ℂ)).im ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    have hlog : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
      simp [Complex.log_im]; ring
    rw [hlog]
    exact ⟨by linarith [abs_lt.mp harg_lt], by linarith [abs_lt.mp harg_lt]⟩
  have harg_eq : (z ^ (1 / 2 : ℂ)).arg = z.arg / 2 := by
    rw [Complex.cpow_def_of_ne_zero hz0, Complex.arg_exp,
      (toIocMod_eq_self Real.two_pi_pos).mpr him]
    simp [Complex.log_im]; ring
  have harg_half : |(z ^ (1 / 2 : ℂ)).arg| < Real.pi / 2 := by
    rw [harg_eq, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  exact (Complex.abs_arg_lt_pi_div_two_iff.mp harg_half).resolve_right hne

private lemma abs_arg_le_pi_div_two_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) :
    |z.arg| ≤ Real.pi / 2 := by
  by_cases hz0 : z = 0
  · subst hz0; simp only [Complex.arg_zero, abs_zero]; positivity
  have hcos : 0 ≤ Real.cos z.arg := by
    rw [Complex.cos_arg hz0]; exact div_nonneg hz (norm_nonneg z)
  rw [abs_le]
  constructor
  · by_contra hbad
    push Not at hbad
    have hneg : Real.cos z.arg < 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith)
        (by linarith [Complex.neg_pi_lt_arg z])
    linarith
  · by_contra hbad
    push Not at hbad
    rcases eq_or_lt_of_le (Complex.arg_le_pi z) with hpi | hlt_pi
    · rw [hpi, Real.cos_pi] at hcos; linarith
    · exact absurd hcos (not_le_of_gt (Real.cos_neg_of_pi_div_two_lt_of_lt hbad
        (by linarith [Real.pi_pos])))

/-- Fixed-point property of the complex binary tree impedance `binaryTreeImpedance`:
`binaryTreeStep Z₁ Z₂ (binaryTreeImpedance Z₁ Z₂) = binaryTreeImpedance Z₁ Z₂` for
`0 < Z₁.re`, `0 ≤ Z₂.re`, and `Z₂ ≠ 0`. -/
theorem binaryTreeImpedance_fixed {Z₁ Z₂ : ℂ} (hZ₁ : 0 < Z₁.re) (hZ₂ : 0 ≤ Z₂.re)
    (hZ₂_ne : Z₂ ≠ 0) :
    binaryTreeStep Z₁ Z₂ (binaryTreeImpedance Z₁ Z₂) = binaryTreeImpedance Z₁ Z₂ := by
  have hZ₁_ne : Z₁ ≠ 0 := fun h ↦ by simp [h] at hZ₁
  have harg1 : |Z₁.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hZ₁)
  have harg2 : |Z₂.arg| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_of_re_nonneg hZ₂
  have harg_sum : Z₁.arg + Z₂.arg ∈ Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [(abs_lt.mp harg1).1, (abs_le.mp harg2).1],
     by linarith [(abs_lt.mp harg1).2, (abs_le.mp harg2).2]⟩
  have harg_mul : (Z₁ * Z₂).arg = Z₁.arg + Z₂.arg :=
    Complex.arg_mul hZ₁_ne hZ₂_ne (Ioo_subset_Ioc_self harg_sum)
  have hslit : Z₁ * Z₂ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr ⟨by rw [harg_mul]; exact harg_sum.2.ne,
      mul_ne_zero hZ₁_ne hZ₂_ne⟩
  have hw_pos : 0 < (binaryTreeImpedance Z₁ Z₂).re :=
    re_cpow_one_half_pos_of_slitPlane hslit
  have h1 : Z₁ + binaryTreeImpedance Z₁ Z₂ ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp only [Complex.add_re, Complex.zero_re] at hre; linarith
  have h2 : Z₂ + binaryTreeImpedance Z₁ Z₂ ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp only [Complex.add_re, Complex.zero_re] at hre; linarith
  have hw_ne : binaryTreeImpedance Z₁ Z₂ ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hw_pos; exact lt_irrefl _ hw_pos
  exact (binaryTreeStep_fixed_iff h1 h2 hw_ne).mpr (cpow_one_half_sq (Z₁ * Z₂))

/-- Fixed-point property of the complex 1D ladder impedance `ladderImpedance`:
`ladderStep Z₁ Zt (ladderImpedance Z₁ Zt) = ladderImpedance Z₁ Zt` for `Z₁ ≠ 0` and `Zt ≠ 0`. -/
theorem ladderImpedance_fixed {Z₁ Zt : ℂ} (hZ₁_ne : Z₁ ≠ 0) (hZt_ne : Zt ≠ 0) :
    ladderStep Z₁ Zt (ladderImpedance Z₁ Zt) = ladderImpedance Z₁ Zt := by
  let r : ℂ := (1 + 4 * Zt / Z₁) ^ (1 / 2 : ℂ)
  have hr : r ^ 2 = 1 + 4 * Zt / Z₁ := cpow_one_half_sq (1 + 4 * Zt / Z₁)
  have hsq : (ladderImpedance Z₁ Zt) ^ 2 = Z₁ * (ladderImpedance Z₁ Zt + Zt) := by
    change ((Z₁ / 2) * (1 + r)) ^ 2 = Z₁ * ((Z₁ / 2) * (1 + r) + Zt)
    have hZ₁r : Z₁ * r ^ 2 = Z₁ + 4 * Zt := by
      rw [hr, mul_add, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ hZ₁_ne]
    linear_combination (Z₁ / 4) * hZ₁r
  have hw_ne : ladderImpedance Z₁ Zt ≠ 0 := fun hw ↦ by
    rw [hw, zero_pow two_ne_zero, zero_add] at hsq
    exact mul_ne_zero hZ₁_ne hZt_ne hsq.symm
  have hsum : Zt + ladderImpedance Z₁ Zt ≠ 0 := fun hs ↦ by
    have h1 : ladderImpedance Z₁ Zt + Zt = 0 := by rw [add_comm]; exact hs
    rw [h1, mul_zero] at hsq
    exact hw_ne (sq_eq_zero_iff.mp hsq)
  exact (ladderStep_fixed_iff hZt_ne hw_ne hsum).mpr hsq

/-- Ladder–tree impedance identities Eqs. (43)–(44) (`man-v0.tex:476, 480`):
$$2 Z_{eq}^L = Z_1\bigl(1 + \sqrt{1 + 4\sqrt{Z_2 / Z_1}}\bigr)$$
for $\mathrm{Re}(Z_1) > 0$ and $\mathrm{Re}(Z_2) \ge 0$. -/
theorem two_mul_ladderImpedance_eq {Z₁ Z₂ : ℂ} (hZ₁ : 0 < Z₁.re) (hZ₂ : 0 ≤ Z₂.re) :
    2 * ladderImpedance Z₁ (binaryTreeImpedance Z₁ Z₂) =
      Z₁ * (1 + (1 + 4 * (Z₂ / Z₁) ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) := by
  rw [ladderImpedance_apply, binaryTreeImpedance_apply]
  have hratio : (Z₁ * Z₂) ^ (1 / 2 : ℂ) / Z₁ = (Z₂ / Z₁) ^ (1 / 2 : ℂ) := by
    by_cases hZ₂_ne : Z₂ = 0
    · subst hZ₂_ne; simp
    have hZ₁_ne : Z₁ ≠ 0 := fun h ↦ by simp [h] at hZ₁
    have harg1 : |Z₁.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hZ₁)
    have harg2 : |Z₂.arg| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_of_re_nonneg hZ₂
    have harg_add : Z₁.arg + Z₂.arg ∈ Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [(abs_lt.mp harg1).1, (abs_le.mp harg2).1],
       by linarith [(abs_lt.mp harg1).2, (abs_le.mp harg2).2]⟩
    have harg1_ne_pi : Z₁.arg ≠ Real.pi :=
      ((abs_lt.mp harg1).2.trans (by linarith [Real.pi_pos])).ne
    have hinv_arg : Z₁⁻¹.arg = -Z₁.arg := by simp [Complex.arg_inv, harg1_ne_pi]
    have harg_sub : Z₂.arg + Z₁⁻¹.arg ∈ Ioc (-Real.pi) Real.pi := by
      rw [hinv_arg]
      exact ⟨by linarith [(abs_lt.mp harg1).2, (abs_le.mp harg2).1],
        by linarith [(abs_lt.mp harg1).1, (abs_le.mp harg2).2]⟩
    rw [div_eq_mul_inv (Z₂ : ℂ) Z₁, div_eq_mul_inv _ Z₁,
      Complex.cpow_def_of_ne_zero (mul_ne_zero hZ₁_ne hZ₂_ne),
      Complex.cpow_def_of_ne_zero (mul_ne_zero hZ₂_ne (inv_ne_zero hZ₁_ne)),
      Complex.log_mul hZ₁_ne hZ₂_ne harg_add,
      Complex.log_mul hZ₂_ne (inv_ne_zero hZ₁_ne) harg_sub,
      Complex.log_inv Z₁ harg1_ne_pi]
    calc Complex.exp ((Complex.log Z₁ + Complex.log Z₂) * (1 / 2 : ℂ)) * Z₁⁻¹
        = Complex.exp ((Complex.log Z₁ + Complex.log Z₂) * (1 / 2 : ℂ)) *
            Complex.exp (-Complex.log Z₁) := by
          rw [Complex.exp_neg, Complex.exp_log hZ₁_ne]
      _ = Complex.exp ((Complex.log Z₂ + -Complex.log Z₁) * (1 / 2 : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
  rw [mul_div_assoc, hratio]
  ring

/-- Normalized ladder–tree impedance Eq. (45) (`man-v0.tex:484`):
$$Z^{L*}_{eq} = \frac{2 Z_{eq}^L}{R} - 1 = \sqrt{1 + \sqrt{s \tau_{eq}}}, \qquad
\tau_{eq} = \frac{16 L}{R},$$
for $R > 0$, $L \in \mathbb{R}$, and $s \in \mathbb{C}$. -/
theorem ladderImpedanceNormalized_eq {R : ℝ} (hR : 0 < R) (L : ℝ) (s : ℂ) :
    ladderImpedanceNormalized R L s =
      (1 + (s * ((16 * L / R : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) := by
  have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  rw [ladderImpedanceNormalized_apply, ladderImpedance_apply, binaryTreeImpedance_apply]
  have hhalf_R : (R : ℂ) ^ (1 / 2 : ℂ) * (R : ℂ) ^ (1 / 2 : ℂ) = (R : ℂ) := by
    simpa [sq] using cpow_one_half_sq (R : ℂ)
  have h4 : (4 : ℂ) = ((16 : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
    have hr : ((16 : ℝ) ^ (1 / 2 : ℝ) : ℝ) = 4 := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 16), hr]
    norm_num
  have hpow1 : ((R : ℂ) * (s * (L : ℂ))) ^ (1 / 2 : ℂ) =
      (R : ℂ) ^ (1 / 2 : ℂ) * (s * (L : ℂ)) ^ (1 / 2 : ℂ) :=
    cpow_ofReal_mul_left hR (s * (L : ℂ)) (1 / 2 : ℂ)
  have hpow2 : (s * ((16 * L / R : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((16 / R : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (s * (L : ℂ)) ^ (1 / 2 : ℂ) := by
    rw [show s * ((16 * L / R : ℝ) : ℂ) = ((16 / R : ℝ) : ℂ) * (s * (L : ℂ)) by push_cast; ring]
    exact cpow_ofReal_mul_left (div_pos (by norm_num) hR) (s * (L : ℂ)) (1 / 2 : ℂ)
  have h16R : ((16 / R : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 4 / (R : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by norm_num) hR.le, ← h4]
  have harg : 4 * ((R : ℂ) * (s * (L : ℂ))) ^ (1 / 2 : ℂ) / (R : ℂ) =
      (s * ((16 * L / R : ℝ) : ℂ)) ^ (1 / 2 : ℂ) := by
    have hRhalf_ne : (R : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hhalf_R; exact hR_ne hhalf_R.symm
    rw [hpow1, hpow2, h16R]
    calc 4 * ((R : ℂ) ^ (1 / 2 : ℂ) * (s * (L : ℂ)) ^ (1 / 2 : ℂ)) / (R : ℂ)
        = 4 * ((R : ℂ) ^ (1 / 2 : ℂ) * (s * (L : ℂ)) ^ (1 / 2 : ℂ)) /
            ((R : ℂ) ^ (1 / 2 : ℂ) * (R : ℂ) ^ (1 / 2 : ℂ)) := by rw [hhalf_R]
      _ = 4 / (R : ℂ) ^ (1 / 2 : ℂ) * (s * (L : ℂ)) ^ (1 / 2 : ℂ) := by
          field_simp [hRhalf_ne]
  have h2Z : 2 * ((R : ℂ) / 2 * (1 + (1 + 4 * ((R : ℂ) * (s * (L : ℂ))) ^ (1 / 2 : ℂ) /
      (R : ℂ)) ^ (1 / 2 : ℂ))) / (R : ℂ) - 1 =
      (1 + (1 + 4 * ((R : ℂ) * (s * (L : ℂ))) ^ (1 / 2 : ℂ) / (R : ℂ)) ^ (1 / 2 : ℂ)) - 1 := by
    field_simp [hR_ne]
  rw [h2Z, add_sub_cancel_left, harg]

/-- Normalized ladder–tree admittance (`man-v0.tex:486`):
$$Y^{L*}_{eq} = \frac{1}{Z^{L*}_{eq}} = \bigl(1 + (s \tau_{eq})^{1/2}\bigr)^{-1/2},
\qquad \tau_{eq} = \frac{16 L}{R},$$
of Havriliak–Negami type $\alpha = \beta = 1/2$. -/
theorem ladderAdmittanceNormalized_eq_havriliakNegami {R : ℝ} (hR : 0 < R) (L : ℝ) (s : ℂ) :
    ladderAdmittanceNormalized R L s =
      havriliakNegamiNormalizedComplex (16 * L / R) (1 / 2) (1 / 2) s := by
  rw [ladderAdmittanceNormalized_apply, ladderImpedanceNormalized_eq hR L s,
    havriliakNegamiNormalizedComplex_apply, ← Complex.cpow_neg]
  norm_num

/-- For positive real $s > 0$, the real part of `ladderAdmittanceNormalized R L s` equals
`havriliakNegamiNormalized (16 * L / R) (1 / 2) (1 / 2) s` and is represented by the
generalized DFRT integral Eq. (35)/(42) (`man-v0.tex:486`). -/
theorem ladderAdmittanceNormalized_ofReal_eq_genDfrtTransform {R L p c s : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hp : 0 < p) (hc : c ∈ Ioo (3 / 2 : ℝ) 2) (hs : 0 < s) :
    (ladderAdmittanceNormalized R L (s : ℂ)).re =
      genDfrtTransform p (hnDfrt (16 * L / R) (1 / 2) (1 / 2) p c) s := by
  have hτ : 0 < 16 * L / R := by positivity
  have hc' : c ∈ Ioo ((1 / 2 : ℝ)⁻¹ - 1 / 2) (1 / 2 : ℝ)⁻¹ :=
    ⟨by linarith [hc.1], by linarith [hc.2]⟩
  rw [ladderAdmittanceNormalized_eq_havriliakNegami hR L (s : ℂ),
    havriliakNegamiNormalizedComplex_ofReal hτ hs, Complex.ofReal_re,
    genDfrtTransform_hnDfrt hτ (by norm_num) (by norm_num) (by norm_num) hp hc' hs]

end Papers.arxiv_2401_06490

end
