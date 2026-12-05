module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alonso-Orán, Rafael
   Granero-Belinchón, "Well-posedness and decay for a nonlinear propagation wave model in
   atmospheric flows", arXiv:2401.09564, https://arxiv.org/abs/2401.09564. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09564.Defs
public import Papers.arxiv_2401_09564.PointwiseDecay
public import Papers.arxiv_2401_09564.EnergyEstimates
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A Priori Closure, Unconditional Energy Identities, and Uniqueness

Closes Section 2 a priori estimates (`main.tex`:223–367) directly from
`IsAtmosphericWaveSolution` (plus `ContDiff ℝ 2 (Function.uncurry u)` for $\dot{H}^1$ and
$L^2(0, \infty; H^2)$ closure), using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_09564

open MeasureTheory Set Real intervalIntegral Topology

/-! ### Section 1: `ContDiff` Bridges, Mixed Partials, and Unconditional Spatial IBP -/

/-- For spatially differentiable $f$, $\partial_x f(z) = Df(z)(1, 0)$. -/
theorem partX_eq_fderiv {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f z) :
    partX f z = fderiv ℝ f z (1, 0) :=
  partX_def f z ▸ (hf.hasFDerivAt.comp_hasDerivAt z.1
    (HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2))).deriv

/-- For spatially differentiable $f$, $\partial_y f(z) = Df(z)(0, 1)$. -/
theorem partY_eq_fderiv {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hf : DifferentiableAt ℝ f z) :
    partY f z = fderiv ℝ f z (0, 1) :=
  partY_def f z ▸ (hf.hasFDerivAt.comp_hasDerivAt z.2
    (HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id z.2))).deriv

/-- If $f$ is $C^n$ with $m + 1 \le n$, then $\partial_x f$ is $C^m$. -/
theorem contDiff_partX {f : ℝ × ℝ → ℝ} {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (partX f) := by
  have hd := hf.differentiable (ne_of_gt (lt_of_lt_of_le (by norm_num) (le_trans le_add_self hmn)))
  rw [show partX f = fun z ↦ fderiv ℝ f z (1, 0) from funext fun z ↦ partX_eq_fderiv (hd z)]
  exact (hf.fderiv_right hmn).clm_apply contDiff_const

/-- If $f$ is $C^n$ with $m + 1 \le n$, then $\partial_y f$ is $C^m$. -/
theorem contDiff_partY {f : ℝ × ℝ → ℝ} {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hmn : m + 1 ≤ n) : ContDiff ℝ m (partY f) := by
  have hd := hf.differentiable (ne_of_gt (lt_of_lt_of_le (by norm_num) (le_trans le_add_self hmn)))
  rw [show partY f = fun z ↦ fderiv ℝ f z (0, 1) from funext fun z ↦ partY_eq_fderiv (hd z)]
  exact (hf.fderiv_right hmn).clm_apply contDiff_const

private theorem add_two_le_imp {m n : WithTop ℕ∞} (h : m + 2 ≤ n) : (m + 1) + 1 ≤ n := by
  rwa [add_assoc, show (1 : WithTop ℕ∞) + 1 = 2 by norm_num]

/-- If $f$ is $C^n$ with $m + 2 \le n$, then $\partial_{xx} f$ is $C^m$. -/
theorem contDiff_partXX {f : ℝ × ℝ → ℝ} {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hmn : m + 2 ≤ n) : ContDiff ℝ m (partXX f) :=
  (show partXX f = partX (partX f) from funext (partXX_def f)) ▸
    contDiff_partX (contDiff_partX hf (add_two_le_imp hmn)) le_rfl

/-- If $f$ is $C^n$ with $m + 2 \le n$, then $\partial_{yy} f$ is $C^m$. -/
theorem contDiff_partYY {f : ℝ × ℝ → ℝ} {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hmn : m + 2 ≤ n) : ContDiff ℝ m (partYY f) :=
  (show partYY f = partY (partY f) from funext (partYY_def f)) ▸
    contDiff_partY (contDiff_partY hf (add_two_le_imp hmn)) le_rfl

/-- If $f$ is $C^n$ with $m + 2 \le n$, then $\partial_{xy} f$ is $C^m$. -/
theorem contDiff_partXY {f : ℝ × ℝ → ℝ} {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f)
    (hmn : m + 2 ≤ n) : ContDiff ℝ m (partXY f) :=
  (show partXY f = partX (partY f) from funext (partXY_def f)) ▸
    contDiff_partX (contDiff_partY hf (add_two_le_imp hmn)) le_rfl

/-- Continuity of $\partial_x f$ for $C^1$ functions. -/
theorem continuous_partX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (partX f) :=
  (contDiff_partX hf (m := 0) (by norm_num)).continuous

/-- Continuity of $\partial_y f$ for $C^1$ functions. -/
theorem continuous_partY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (partY f) :=
  (contDiff_partY hf (m := 0) (by norm_num)).continuous

/-- Continuity of $\partial_{xx} f$ for $C^2$ functions. -/
theorem continuous_partXX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (partXX f) :=
  (contDiff_partXX hf (m := 0) (by norm_num)).continuous

/-- Continuity of $\partial_{yy} f$ for $C^2$ functions. -/
theorem continuous_partYY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (partYY f) :=
  (contDiff_partYY hf (m := 0) (by norm_num)).continuous

/-- Continuity of $\partial_{xy} f$ for $C^2$ functions. -/
theorem continuous_partXY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (partXY f) :=
  (contDiff_partXY hf (m := 0) (by norm_num)).continuous

/-- Continuity of $\Delta f$ for $C^2$ functions. -/
theorem continuous_laplacian2D {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (laplacian2D f) :=
  (show laplacian2D f = fun z ↦ partXX f z + partYY f z from funext (laplacian2D_def f)) ▸
    (continuous_partXX hf).add (continuous_partYY hf)

private theorem hasDerivAt_fderiv_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg' : Differentiable ℝ (fderiv ℝ g)) {γ : ℝ → E} {s : ℝ} {w v : E}
    (hγ : HasDerivAt γ w s) :
    HasDerivAt (fun τ ↦ fderiv ℝ g (γ τ) v) (fderiv ℝ (fderiv ℝ g) (γ s) w v) s :=
  (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt s
    ((hg' (γ s)).hasFDerivAt.comp_hasDerivAt s hγ)

/-- Symmetry of mixed partial derivatives $\partial_{xy} f = \partial_{yx} f$ for $C^2$ $f$. -/
theorem partXY_eq_partYX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℝ × ℝ) :
    partXY f z = partY (partX f) z := by
  have hf1 := hf.differentiable (by norm_num)
  have hf' := (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
    one_ne_zero
  have hxy : HasDerivAt (fun x ↦ partY f (x, z.2))
      (fderiv ℝ (fderiv ℝ f) z (1, 0) (0, 1)) z.1 := by
    rw [show (fun x ↦ partY f (x, z.2)) = fun x ↦ fderiv ℝ f (x, z.2) (0, 1) from
      funext fun x ↦ partY_eq_fderiv (hf1 (x, z.2))]
    exact hasDerivAt_fderiv_eval hf' (HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const _ _))
  have hyx : HasDerivAt (fun y ↦ partX f (z.1, y))
      (fderiv ℝ (fderiv ℝ f) z (0, 1) (1, 0)) z.2 := by
    rw [show (fun y ↦ partX f (z.1, y)) = fun y ↦ fderiv ℝ f (z.1, y) (1, 0) from
      funext fun y ↦ partX_eq_fderiv (hf1 (z.1, y))]
    exact hasDerivAt_fderiv_eval hf' (HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id z.2))
  rw [partXY_def, partX_def, partY_def, hxy.deriv, hyx.deriv,
    ((hf.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)]

/-- Differentiating $f(x, 0) = f(x, 1) = 0$ in $x$ preserves Dirichlet BCs for $\partial_x f$. -/
theorem hasChannelDirichletBC_partX {f : ℝ × ℝ → ℝ} (hbc : HasChannelDirichletBC f) :
    HasChannelDirichletBC (partX f) := by
  rw [hasChannelDirichletBC_iff] at hbc ⊢; intro x
  rw [partX_def, partX_def, show (fun s ↦ f (s, 0)) = fun _ ↦ 0 from funext fun s ↦ (hbc s).1,
    show (fun s ↦ f (s, 1)) = fun _ ↦ 0 from funext fun s ↦ (hbc s).2, deriv_const]
  exact ⟨rfl, rfl⟩

/-- Differentiating twice in $x$ preserves Dirichlet BCs for $\partial_{xx} f$. -/
theorem hasChannelDirichletBC_partXX {f : ℝ × ℝ → ℝ} (hbc : HasChannelDirichletBC f) :
    HasChannelDirichletBC (partXX f) :=
  (show partXX f = partX (partX f) from funext (partXX_def f)) ▸
    hasChannelDirichletBC_partX (hasChannelDirichletBC_partX hbc)

private theorem ci01 {f : ℝ → ℝ} (hc : Continuous f) : IntervalIntegrable f volume 0 1 :=
  hc.intervalIntegrable 0 1

private theorem ci2p {f : ℝ → ℝ} (hc : Continuous f) :
    IntervalIntegrable f volume 0 (2 * π) :=
  hc.intervalIntegrable 0 (2 * π)

private theorem diff_x {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (y : ℝ) :
    Differentiable ℝ (fun x ↦ f (x, y)) :=
  (hf.differentiable one_ne_zero).comp (differentiable_id.prodMk (differentiable_const y))

private theorem diff_y {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x : ℝ) :
    Differentiable ℝ (fun y ↦ f (x, y)) :=
  (hf.differentiable one_ne_zero).comp ((differentiable_const x).prodMk differentiable_id)

private theorem hasDerivAt_x {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    HasDerivAt (fun s ↦ f (s, y)) (partX f (x, y)) x :=
  partX_def f (x, y) ▸ (diff_x hf y x).hasDerivAt

private theorem hasDerivAt_y {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (x y : ℝ) :
    HasDerivAt (fun s ↦ f (x, s)) (partY f (x, y)) y :=
  partY_def f (x, y) ▸ (diff_y hf x y).hasDerivAt

private theorem isXPeriodic_partX_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : IsXPeriodic f) : IsXPeriodic (partX f) :=
  isXPeriodic_partX hper fun y ↦ diff_x hf y

private theorem channelIntegral_neg {f : ℝ × ℝ → ℝ} :
    channelIntegral (fun z ↦ -f z) = -channelIntegral f := by
  simp only [channelIntegral_def, intervalIntegral.integral_neg]

/-- Unconditional cancellation $\int_\Omega \partial_x f = 0$ for $C^1$ $x$-periodic functions. -/
theorem channelIntegral_partX_eq_zero_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : IsXPeriodic f) : channelIntegral (partX f) = 0 := by
  have hc := continuous_partX hf; rw [channelIntegral_eq_swap hc]
  simp [fun y ↦ horizontal_integral_partX_eq_zero hper y (fun x _ ↦ diff_x hf y x)
    (ci2p (hc.comp (Continuous.prodMk_left y)))]

/-- Unconditional cancellation $\int_\Omega f \partial_x f = 0$ for $C^1$ $x$-periodic $f$. -/
theorem channelIntegral_mul_partX_eq_zero_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : IsXPeriodic f) : channelIntegral (fun z ↦ f z * partX f z) = 0 := by
  have hf_c := hf.continuous; have hpx_c := continuous_partX hf
  rw [channelIntegral_eq_swap (by fun_prop : Continuous fun z ↦ f z * partX f z)]
  simp [fun y ↦ horizontal_integral_mul_partX_eq_zero hper y (fun x _ ↦ diff_x hf y x)
    (ci2p ((hf_c.mul hpx_c).comp (Continuous.prodMk_left y)))]

/-- Unconditional cancellation $\int_\Omega f^2 \partial_x f = 0$ for $C^1$ $x$-periodic $f$. -/
theorem channelIntegral_sq_mul_partX_eq_zero_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : IsXPeriodic f) : channelIntegral (fun z ↦ f z ^ 2 * partX f z) = 0 := by
  have hf_c := hf.continuous; have hpx_c := continuous_partX hf
  rw [channelIntegral_eq_swap (by fun_prop : Continuous fun z ↦ f z ^ 2 * partX f z)]
  simp only [show ∀ y : ℝ, (∫ x in (0 : ℝ)..(2 * π), f (x, y) ^ 2 * partX f (x, y)) = 0 from
    fun y ↦ by
      have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
          convert ((hasDerivAt_x hf x y).fun_pow 3).const_mul (1 / 3 : ℝ) using 1; norm_num; ring)
        (ci2p (by fun_prop : Continuous fun x ↦ f (x, y) ^ 2 * partX f (x, y)))
      rw [hF, hper.eval_two_pi y, sub_self], intervalIntegral.integral_zero]

/-- Horizontal integration by parts $(f, \partial_x g)_{L^2} = -(\partial_x f, g)_{L^2}$. -/
theorem l2Inner_partX_eq_neg {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hper_f : IsXPeriodic f) (hper_g : IsXPeriodic g) :
    l2Inner f (partX g) = -l2Inner (partX f) g := by
  have hf_c := hf.continuous; have hg_c := hg.continuous
  have hfx_c := continuous_partX hf; have hgx_c := continuous_partX hg
  rw [l2Inner_def, l2Inner_def, channelIntegral_eq_swap (by fun_prop),
    channelIntegral_eq_swap (by fun_prop), ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hi1 := ci2p (by fun_prop : Continuous fun x ↦ partX f (x, y) * g (x, y))
  have hi2 := ci2p (by fun_prop : Continuous fun x ↦ f (x, y) * partX g (x, y))
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hasDerivAt_x hf x y).fun_mul (hasDerivAt_x hg x y)) (hi1.add hi2)
  rw [hper_f.eval_two_pi y, hper_g.eval_two_pi y, sub_self,
    intervalIntegral.integral_add hi1 hi2] at hF; linarith

/-- Vertical integration by parts $(f, \partial_y g)_{L^2} = -(\partial_y f, g)_{L^2}$ when
$f g$ vanishes on $\{y = 0, 1\}$. -/
theorem l2Inner_partY_eq_neg {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hbc : ∀ x : ℝ, f (x, 0) * g (x, 0) = 0 ∧ f (x, 1) * g (x, 1) = 0) :
    l2Inner f (partY g) = -l2Inner (partY f) g := by
  have hf_c := hf.continuous; have hg_c := hg.continuous
  have hfy_c := continuous_partY hf; have hgy_c := continuous_partY hg
  rw [l2Inner_def, l2Inner_def, channelIntegral_def, channelIntegral_def,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hi1 := ci01 (by fun_prop : Continuous fun y ↦ partY f (x, y) * g (x, y))
  have hi2 := ci01 (by fun_prop : Continuous fun y ↦ f (x, y) * partY g (x, y))
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ (hasDerivAt_y hf x y).fun_mul (hasDerivAt_y hg x y)) (hi1.add hi2)
  rw [(hbc x).2, (hbc x).1, sub_self, intervalIntegral.integral_add hi1 hi2] at hF; linarith

/-- Unconditional cancellation $\int_\Omega Tf = 0$ for $C^1$ $x$-periodic $f$ via Fubini. -/
theorem channelIntegral_nonlocalT_eq_zero_of_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hper : IsXPeriodic f) : channelIntegral (nonlocalT f) = 0 := by
  have hpx_c := continuous_partX hf; have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  rw [channelIntegral_eq_swap (continuous_nonlocalT hpx_c),
    intervalIntegral.integral_of_le zero_le_one]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  simp only [nonlocalT_def, intervalIntegral.integral_of_le h2pi,
    intervalIntegral.integral_of_le (le_of_lt hy.1)]
  have hint : Integrable (Function.uncurry fun x ξ : ℝ ↦ partX f (x, ξ))
      ((volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Ioc (0 : ℝ) y))) := by
    rw [Measure.prod_restrict]
    exact (hpx_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [MeasureTheory.integral_integral_swap hint]
  exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun ξ _ ↦ by
    rw [← intervalIntegral.integral_of_le h2pi]
    exact horizontal_integral_partX_eq_zero hper ξ (fun x _ ↦ diff_x hf ξ x)
      (ci2p (hpx_c.comp (Continuous.prodMk_left ξ)))

/-- Unconditional cancellation $\int_\Omega Tf \, \partial_y f = 0$ for $C^1$ $x$-periodic $f$
with homogeneous Dirichlet boundary conditions. -/
theorem channelIntegral_nonlocalT_mul_partY_eq_zero_of_contDiff {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hper : IsXPeriodic f) (hbc : HasChannelDirichletBC f) :
    channelIntegral (fun z ↦ nonlocalT f z * partY f z) = 0 := by
  have hf_c := hf.continuous; have hpx_c := continuous_partX hf
  have hpy_c := continuous_partY hf; have hT_c := continuous_nonlocalT hpx_c
  rw [channelIntegral_nonlocalT_mul_partY_eq_neg hbc
    (fun x ↦ hpx_c.comp (Continuous.prodMk_right x))
    (fun x y _ ↦ diff_y hf x y) (fun _ ↦ ci01 (by fun_prop)) (fun _ ↦ ci01 (by fun_prop)),
    show (fun z ↦ partX f z * f z) = fun z ↦ f z * partX f z from by ext z; ring,
    channelIntegral_mul_partX_eq_zero_of_contDiff hf hper, neg_zero]

/-- Integration by parts $(v, \Delta f)_{L^2} = -(\nabla v, \nabla f)_{L^2}$. -/
theorem l2Inner_grad_eq_neg_laplacian2D {v f : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v)
    (hf : ContDiff ℝ 2 f) (hper_v : IsXPeriodic v) (hper_f : IsXPeriodic f)
    (hbc_v : HasChannelDirichletBC v) :
    l2Inner (partX v) (partX f) + l2Inner (partY v) (partY f) = -l2Inner v (laplacian2D f) := by
  have hx := l2Inner_partX_eq_neg hv (contDiff_partX hf (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    hper_v (isXPeriodic_partX_of_contDiff (hf.of_le (by norm_num)) hper_f)
  have hy := l2Inner_partY_eq_neg hv (contDiff_partY hf (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    fun x ↦ ⟨by rw [hbc_v.eval_zero x, zero_mul], by rw [hbc_v.eval_one x, zero_mul]⟩
  rw [show partX (partX f) = partXX f from funext fun z ↦ (partXX_def f z).symm] at hx
  rw [show partY (partY f) = partYY f from funext fun z ↦ (partYY_def f z).symm] at hy
  have hv_c := hv.continuous; have hxx_c := continuous_partXX hf; have hyy_c := continuous_partYY hf
  have hsplit : l2Inner v (laplacian2D f) = l2Inner v (partXX f) + l2Inner v (partYY f) := by
    rw [l2Inner_def, l2Inner_def, l2Inner_def, ← channelIntegral_add (by fun_prop) (by fun_prop)]
    congr 1; ext z; rw [laplacian2D_def]; ring
  linarith

/-- Unconditional Laplacian IBP $(f, \Delta f)_{L^2} = -\|\nabla f\|_{L^2}^2$. -/
theorem l2Inner_laplacian2D_eq_neg_dotH1NormSq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hper : IsXPeriodic f) (hbc : HasChannelDirichletBC f) :
    l2Inner f (laplacian2D f) = -dotH1NormSq f := by
  have h := l2Inner_grad_eq_neg_laplacian2D (hf.of_le (by norm_num)) hf hper hper hbc
  rw [← l2NormSq_eq_l2Inner, ← l2NormSq_eq_l2Inner, ← dotH1NormSq_def] at h; linarith

/-- Swapped Laplacian IBP $(\Delta f, f)_{L^2} = -\|\nabla f\|_{L^2}^2$. -/
theorem l2Inner_laplacian2D_left_eq_neg_dotH1NormSq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hper : IsXPeriodic f) (hbc : HasChannelDirichletBC f) :
    l2Inner (laplacian2D f) f = -dotH1NormSq f :=
  (l2Inner_comm _ _).trans (l2Inner_laplacian2D_eq_neg_dotH1NormSq hf hper hbc)

/-- Unconditional mixed second-derivative IBP
$(\partial_{xx} f, \partial_{yy} f)_{L^2} = \|\partial_{xy} f\|_{L^2}^2$. -/
theorem l2Inner_partXX_partYY_eq_l2NormSq_partXY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 3 f)
    (hper : IsXPeriodic f) (hbc : HasChannelDirichletBC f) :
    l2Inner (partXX f) (partYY f) = l2NormSq (partXY f) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hbc_xx := hasChannelDirichletBC_partXX hbc
  have h1 : l2Inner (partXX f) (partYY f) = -l2Inner (partY (partXX f)) (partY f) := by
    rw [show partYY f = partY (partY f) from funext (partYY_def f)]
    exact l2Inner_partY_eq_neg (contDiff_partXX hf (by norm_num : (1 : WithTop ℕ∞) + 2 ≤ 3))
      (contDiff_partY hf (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)) fun x ↦
        ⟨by rw [hbc_xx.eval_zero x, zero_mul], by rw [hbc_xx.eval_one x, zero_mul]⟩
  have hyxx : partY (partXX f) = partX (partXY f) := by
    ext z; have hpx2 : ContDiff ℝ 2 (partX f) := contDiff_partX hf (by norm_num)
    rw [show partXX f = partX (partX f) from funext (partXX_def f), ← partXY_eq_partYX hpx2 z,
      partXY_def, show partY (partX f) = partXY f from funext fun w ↦ (partXY_eq_partYX hf2 w).symm]
  have hper_xy : IsXPeriodic (partXY f) :=
    (show partXY f = partX (partY f) from funext (partXY_def f)) ▸
      isXPeriodic_partX_of_contDiff (contDiff_partY hf (by norm_num)) (isXPeriodic_partY hper)
  have h2 := l2Inner_partX_eq_neg (contDiff_partXY hf (by norm_num : (1 : WithTop ℕ∞) + 2 ≤ 3))
    (contDiff_partY hf (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)) hper_xy (isXPeriodic_partY hper)
  rw [h1, hyxx, ← h2, show partX (partY f) = partXY f from funext fun z ↦ (partXY_def f z).symm,
    l2NormSq_eq_l2Inner]

/-- Channel Poincaré inequality $\|f\|_{L^2(\Omega)}^2 \le \|\partial_y f\|_{L^2(\Omega)}^2 \le
\|\nabla f\|_{L^2(\Omega)}^2$ for $C^1$ functions with $f(x, 0) = 0$. -/
theorem poincare_channel_l2_le_dotH1 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hbc : HasChannelDirichletBC f) :
    l2NormSq f ≤ l2NormSq (partY f) ∧ l2NormSq f ≤ dotH1NormSq f := by
  have hf_c := hf.continuous; have hpy_c := continuous_partY hf
  have hG_c : Continuous fun z : ℝ × ℝ ↦ ∫ ξ in (0 : ℝ)..1, partY f (z.1, ξ) ^ 2 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun x ξ ↦ partY f (x, ξ) ^ 2) (by fun_prop) 0 1).comp continuous_fst
  have hpt : ∀ z ∈ closedChannelDomain, f z ^ 2 ≤ ∫ ξ in (0 : ℝ)..1, partY f (z.1, ξ) ^ 2 := by
    rintro ⟨x, y⟩ hz; obtain ⟨_, hy⟩ := mem_closedChannelDomain_iff.mp hz
    have hpy : Continuous fun ξ ↦ partY f (x, ξ) := hpy_c.comp (Continuous.prodMk_right x)
    rcases eq_or_lt_of_le hy.1 with rfl | hypos
    · simp [hbc.eval_zero x, intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _]
    · have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hasDerivAt_y hf x ξ)
        (hpy.intervalIntegrable (μ := volume) 0 y)
      rw [hbc.eval_zero x, sub_zero] at hFTC
      set I := f (x, y); set J := ∫ ξ in (0 : ℝ)..y, partY f (x, ξ) ^ 2
      have hA := ((hpy.fun_pow 2).intervalIntegrable (μ := volume) 0 y).const_mul (y ^ 2)
      have hB := (hpy.intervalIntegrable (μ := volume) 0 y).const_mul (2 * y * I)
      have hnn := intervalIntegral.integral_nonneg (μ := volume) hy.1 fun ξ _ ↦
        sq_nonneg (y * partY f (x, ξ) - I)
      rw [show (fun ξ ↦ (y * partY f (x, ξ) - I) ^ 2) = fun ξ ↦
          (y ^ 2 * partY f (x, ξ) ^ 2 - (2 * y * I) * partY f (x, ξ)) + I ^ 2 from by
          ext ξ; ring, intervalIntegral.integral_add (hA.sub hB) intervalIntegrable_const,
        intervalIntegral.integral_sub hA hB, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero, hFTC] at hnn
      have hfac : (y ^ 2 * J - 2 * y * I * I) + y * I ^ 2 = y * (y * J - I ^ 2) := by ring
      have hsq : I ^ 2 ≤ y * J := by
        linarith [nonneg_of_mul_nonneg_right
          (hfac ▸ (hnn : 0 ≤ (y ^ 2 * J - 2 * y * I * I) + y * I ^ 2)) hypos]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hpy.fun_pow 2).intervalIntegrable (μ := volume) 0 y)
        ((hpy.fun_pow 2).intervalIntegrable (μ := volume) y 1)
      have hJnn := intervalIntegral.integral_nonneg (μ := volume) hy.1 fun ξ _ ↦
        sq_nonneg (partY f (x, ξ))
      have hrem := intervalIntegral.integral_nonneg (μ := volume) hy.2 fun ξ _ ↦
        sq_nonneg (partY f (x, ξ))
      nlinarith [hy.2]
  have h1 := channelIntegral_mono (by fun_prop : Continuous fun z ↦ f z ^ 2) hG_c hpt
  rw [← l2NormSq_def] at h1
  have h2 : channelIntegral (fun z ↦ ∫ ξ in (0 : ℝ)..1, partY f (z.1, ξ) ^ 2) =
      l2NormSq (partY f) := by simp [channelIntegral_def, l2NormSq_def]
  exact ⟨h2 ▸ h1, by rw [dotH1NormSq_def]; linarith [h2 ▸ h1, l2NormSq_nonneg (partX f)]⟩

/-! ### Parametric Channel Integral Differentiation and Continuity Helpers -/

private noncomputable def channelMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) (2 * π))).prod (volume.restrict (Ioc (0 : ℝ) 1))

private theorem integrable_channelMeasure {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g closedChannelDomain) : Integrable g channelMeasure := by
  rw [channelMeasure, Measure.prod_restrict, ← IntegrableOn]
  exact (hg.integrableOn_compact isCompact_closedChannelDomain).mono_set
    (closedChannelDomain_def ▸ prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem integral_channelMeasure_eq {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g closedChannelDomain) : ∫ z, g z ∂channelMeasure = channelIntegral g := by
  rw [channelMeasure, MeasureTheory.integral_prod g (integrable_channelMeasure hg),
    channelIntegral_def, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
  simp_rw [intervalIntegral.integral_of_le zero_le_one]

private theorem ae_mem_closedChannelDomain : ∀ᵐ z ∂channelMeasure, z ∈ closedChannelDomain := by
  rw [channelMeasure, Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
  exact closedChannelDomain_def ▸ prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self hz

private theorem channelIntegral_congr_closedChannelDomain {f g : ℝ × ℝ → ℝ}
    (h : Set.EqOn f g closedChannelDomain) : channelIntegral f = channelIntegral g := by
  rw [channelIntegral_def, channelIntegral_def]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le (by positivity)] at hx; rw [uIcc_of_le zero_le_one] at hy
  exact h (mem_closedChannelDomain_iff.mpr ⟨hx, hy⟩)

private theorem closedBall_subset_Ici {t : ℝ} (ht : 0 < t) :
    Metric.closedBall t (t / 2) ⊆ Ici (0 : ℝ) := fun _ hs ↦ by
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs; change (0 : ℝ) ≤ _; linarith

private theorem continuousOn_uncurry_sol_cb {μ α β : ℝ} {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α β u₀ u) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (Function.uncurry u) (Metric.closedBall t (t / 2) ×ˢ closedChannelDomain) :=
  (continuous_uncurry_of_isAtmosphericWaveSolution hsol).mono
    (prod_mono (closedBall_subset_Ici ht) (subset_univ _))

private theorem continuousOn_uncurry_sol_Icc {μ α β : ℝ} {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α β u₀ u) {b : ℝ} :
    ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) b ×ˢ closedChannelDomain) :=
  (continuous_uncurry_of_isAtmosphericWaveSolution hsol).mono
    (prod_mono Icc_subset_Ici_self (subset_univ _))

private theorem hasDerivAt_channelIntegral_of_continuousOn {F F' : ℝ → (ℝ × ℝ) → ℝ}
    {s₀ r : ℝ} (hr : 0 < r)
    (hF : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2)
      (Metric.closedBall s₀ r ×ˢ closedChannelDomain))
    (hF' : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ F' p.1 p.2)
      (Metric.closedBall s₀ r ×ˢ closedChannelDomain))
    (hdiff : ∀ s ∈ Metric.ball s₀ r, ∀ z ∈ closedChannelDomain,
      HasDerivAt (fun τ ↦ F τ z) (F' s z) s) :
    HasDerivAt (fun s ↦ channelIntegral (F s)) (channelIntegral (F' s₀)) s₀ := by
  have : IsFiniteMeasure channelMeasure := by dsimp [channelMeasure]; infer_instance
  obtain ⟨M, hM⟩ := (((isCompact_closedBall s₀ r).prod
    isCompact_closedChannelDomain).image_of_continuousOn hF'.abs).bddAbove
  have hFs : ∀ s ∈ Metric.ball s₀ r, ContinuousOn (F s) closedChannelDomain := fun s hs ↦
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun z hz ↦
      ⟨Metric.ball_subset_closedBall hs, hz⟩
  have hF's : ContinuousOn (F' s₀) closedChannelDomain := hF'.comp
    (continuousOn_const.prodMk continuousOn_id) fun z hz ↦
      ⟨Metric.mem_closedBall_self (le_of_lt hr), hz⟩
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hr)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ hr) fun s hs ↦
      (integrable_channelMeasure (hFs s hs)).aestronglyMeasurable)
    (integrable_channelMeasure (hFs s₀ (Metric.mem_ball_self hr)))
    (integrable_channelMeasure hF's).aestronglyMeasurable
    (by filter_upwards [ae_mem_closedChannelDomain] with z hz s hs
        simpa [Real.norm_eq_abs] using hM ⟨(s, z), ⟨Metric.ball_subset_closedBall hs, hz⟩, rfl⟩)
    (integrable_const M)
    (by filter_upwards [ae_mem_closedChannelDomain] with z hz s hs; exact hdiff s hs z hz)).2
  rw [integral_channelMeasure_eq hF's] at hd
  exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ hr)
    fun s hs ↦ (integral_channelMeasure_eq (hFs s hs)).symm)

private theorem hasDerivAt_l2NormSq_channel {F F' : ℝ → (ℝ × ℝ) → ℝ}
    {s₀ r : ℝ} (hr : 0 < r)
    (hF : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2)
      (Metric.closedBall s₀ r ×ˢ closedChannelDomain))
    (hF' : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ F' p.1 p.2)
      (Metric.closedBall s₀ r ×ˢ closedChannelDomain))
    (hdiff : ∀ s ∈ Metric.ball s₀ r, ∀ z ∈ closedChannelDomain,
      HasDerivAt (fun τ ↦ F τ z) (F' s z) s) :
    HasDerivAt (fun s ↦ l2NormSq (F s)) (2 * l2Inner (F s₀) (F' s₀)) s₀ := by
  have hd := hasDerivAt_channelIntegral_of_continuousOn hr (F := fun s z ↦ F s z ^ 2)
    (F' := fun s z ↦ 2 * (F s z * F' s z)) (hF.fun_pow 2)
    ((continuousOn_const (c := (2 : ℝ))).fun_mul (hF.fun_mul hF')) fun s hs z hz ↦ by
      convert (hdiff s hs z hz).fun_pow 2 using 1; norm_num; ring
  simp_rw [← l2NormSq_def] at hd; rwa [channelIntegral_const_mul 2, ← l2Inner_def] at hd

private theorem continuousOn_channelIntegral_Icc {F : ℝ → (ℝ × ℝ) → ℝ} {a b : ℝ}
    (hF : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2) (Icc a b ×ˢ closedChannelDomain)) :
    ContinuousOn (fun s ↦ channelIntegral (F s)) (Icc a b) := by
  have : IsFiniteMeasure channelMeasure := by dsimp [channelMeasure]; infer_instance
  obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_closedChannelDomain).image_of_continuousOn
    hF.abs).bddAbove
  have hFs : ∀ s ∈ Icc a b, ContinuousOn (F s) closedChannelDomain := fun s hs ↦
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun z hz ↦ ⟨hs, hz⟩
  intro s₀ hs₀
  have ht := tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
    (eventually_nhdsWithin_of_forall fun s hs ↦
      (integrable_channelMeasure (hFs s hs)).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun s hs ↦ by
      filter_upwards [ae_mem_closedChannelDomain] with z hz
      simpa [Real.norm_eq_abs] using hM ⟨(s, z), ⟨hs, hz⟩, rfl⟩) (integrable_const M)
    (by filter_upwards [ae_mem_closedChannelDomain] with z hz
        exact (hF.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hz⟩) s₀ hs₀)
  dsimp only [Function.comp_apply, id_eq] at ht; rw [integral_channelMeasure_eq (hFs s₀ hs₀)] at ht
  exact ht.congr' (eventually_nhdsWithin_of_forall fun s hs ↦
    integral_channelMeasure_eq (hFs s hs))

private theorem continuousOn_channelIntegral_Ici {F : ℝ → (ℝ × ℝ) → ℝ}
    (hF : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2) (Ici (0 : ℝ) ×ˢ closedChannelDomain)) :
    ContinuousOn (fun s ↦ channelIntegral (F s)) (Ici (0 : ℝ)) := fun s₀ hs₀ ↦
  ((continuousOn_channelIntegral_Icc
    (hF.mono (prod_mono (Icc_subset_Ici_self : Icc 0 (s₀ + 1) ⊆ Ici 0) le_rfl))) s₀
      ⟨hs₀, by linarith⟩).mono_left (nhdsWithin_le_iff.mpr <|
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio (s₀ + 1), Iio_mem_nhds (by linarith), fun _ ⟨h1, h2⟩ ↦ ⟨h2, le_of_lt h1⟩⟩)

private theorem continuousOn_l2NormSq_Icc {F : ℝ → (ℝ × ℝ) → ℝ} {a b : ℝ}
    (hF : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2) (Icc a b ×ˢ closedChannelDomain)) :
    ContinuousOn (fun s ↦ l2NormSq (F s)) (Icc a b) := by
  simp_rw [l2NormSq_def]; exact continuousOn_channelIntegral_Icc (hF.fun_pow 2)

private theorem continuousOn_l2NormSq_Ici {F : ℝ → (ℝ × ℝ) → ℝ}
    (hF : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2) (Ici (0 : ℝ) ×ˢ closedChannelDomain)) :
    ContinuousOn (fun s ↦ l2NormSq (F s)) (Ici (0 : ℝ)) := by
  simp_rw [l2NormSq_def]; exact continuousOn_channelIntegral_Ici (hF.fun_pow 2)

private theorem continuousOn_l2Inner_Icc {F G : ℝ → (ℝ × ℝ) → ℝ} {a b : ℝ}
    (hF : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2) (Icc a b ×ˢ closedChannelDomain))
    (hG : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ G p.1 p.2) (Icc a b ×ˢ closedChannelDomain)) :
    ContinuousOn (fun s ↦ l2Inner (F s) (G s)) (Icc a b) := by
  simp_rw [l2Inner_def]; exact continuousOn_channelIntegral_Icc (hF.fun_mul hG)

/-! ### Section 2: Mean Evolution Directly from `IsAtmosphericWaveSolution` -/

/-- Differentiating $\int_\Omega u(s, z) \, dz$ wrt $s$ from `IsAtmosphericWaveSolution`. -/
theorem hasDerivAt_channelIntegral_of_isAtmosphericWaveSolution {μ α β : ℝ}
    {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α β u₀ u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ channelIntegral (u s)) (channelIntegral (partT u t)) t := by
  refine hasDerivAt_channelIntegral_of_continuousOn (half_pos ht)
    (continuousOn_uncurry_sol_cb hsol ht) hsol.continuous_partT.continuousOn fun s hs z _ ↦ ?_
  rw [partT_def]; exact (hsol.timeDifferentiable z s
    (closedBall_subset_Ici ht (Metric.ball_subset_closedBall hs))).hasDerivAt

private theorem channelIntegral_partT_eq_of_sol {μ α β : ℝ} {u₀ : ℝ × ℝ → ℝ}
    {u : ℝ → ℝ × ℝ → ℝ} (hsol : IsAtmosphericWaveSolution μ α β u₀ u) {s : ℝ} (hs : 0 ≤ s) :
    channelIntegral (partT u s) =
      μ * channelIntegral (laplacian2D (u s)) + α * channelIntegral (u s) ∧
      channelIntegral (laplacian2D (u s)) =
        ∫ x in (0 : ℝ)..(2 * π), (partY (u s) (x, 1) - partY (u s) (x, 0)) := by
  have hus := hsol.spatialSmooth s hs; have hus2 : ContDiff ℝ 2 (u s) := hus.of_le (by norm_num)
  have hus1 : ContDiff ℝ 1 (u s) := hus.of_le (by norm_num)
  have hper := hsol.xPeriodic s hs; have hbc := hsol.dirichletBC s hs
  have hu_c := hus.continuous; have hux_c := continuous_partX hus1
  have huy_c := continuous_partY hus1
  have hT_c := continuous_nonlocalT hux_c; have hlap_c := continuous_laplacian2D hus2
  rw [channelIntegral_congr_closedChannelDomain (g := fun z ↦
      (((-(u s z * partX (u s) z) + nonlocalT (u s) z * partY (u s) z) +
        μ * laplacian2D (u s) z) + α * u s z) - β * nonlocalT (u s) z)
      fun z hz ↦ by linarith [hsol.pde s hs z hz]]
  simp (discharger := fun_prop) only [channelIntegral_sub, channelIntegral_add,
    channelIntegral_neg, channelIntegral_const_mul]
  rw [channelIntegral_mul_partX_eq_zero_of_contDiff hus1 hper,
    channelIntegral_nonlocalT_mul_partY_eq_zero_of_contDiff hus1 hper hbc,
    channelIntegral_nonlocalT_eq_zero_of_contDiff hus1 hper]
  refine ⟨by ring, ?_⟩
  have hxx_c := continuous_partXX hus2; have hyy_c := continuous_partYY hus2
  have hxx0 : channelIntegral (partXX (u s)) = 0 :=
    (show partXX (u s) = partX (partX (u s)) from funext (partXX_def (u s))) ▸
      channelIntegral_partX_eq_zero_of_contDiff (contDiff_partX hus (by norm_num))
        (isXPeriodic_partX_of_contDiff hus1 hper)
  rw [show channelIntegral (laplacian2D (u s)) =
      channelIntegral (partXX (u s)) + channelIntegral (partYY (u s)) from by
        rw [← channelIntegral_add hxx_c hyy_c]; congr 1; ext z; exact laplacian2D_def (u s) z,
    hxx0, zero_add, channelIntegral_def]
  refine intervalIntegral.integral_congr fun x _ ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ by rw [partYY_def]; exact hasDerivAt_y (contDiff_partY hus (by norm_num)) x y)
    (ci01 (by fun_prop : Continuous fun y ↦ partYY (u s) (x, y)))

private theorem channelIntegral_evolution_formula_of_sol {μ α β : ℝ} {u₀ : ℝ × ℝ → ℝ}
    {u : ℝ → ℝ × ℝ → ℝ} (hsol : IsAtmosphericWaveSolution μ α β u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    channelIntegral (u t) = channelIntegral u₀ * Real.exp (α * t) +
      ∫ s in (0 : ℝ)..t, μ * Real.exp (α * (t - s)) *
        ∫ x in (0 : ℝ)..(2 * π), (partY (u s) (x, 1) - partY (u s) (x, 0)) := by
  let flux : ℝ → ℝ := fun s ↦ ∫ x in (0 : ℝ)..(2 * π), (partY (u s) (x, 1) - partY (u s) (x, 0))
  have hu_Ici := continuousOn_channelIntegral_Ici
    ((continuous_uncurry_of_isAtmosphericWaveSolution hsol).mono (prod_mono le_rfl (subset_univ _)))
  have hpt_Ici := continuousOn_channelIntegral_Ici hsol.continuous_partT.continuousOn
  have hexp_c : Continuous fun s : ℝ ↦ Real.exp (-α * s) := by fun_prop
  have hflux_cont : ContinuousOn (fun s ↦ Real.exp (-α * s) * (μ * flux s)) (Icc 0 t) :=
    (hexp_c.continuousOn.fun_mul ((hpt_Ici.mono Icc_subset_Ici_self).fun_sub
      ((continuousOn_const (c := α)).fun_mul (hu_Ici.mono Icc_subset_Ici_self)))).congr
      fun s hs ↦ by
        obtain ⟨h1, h2⟩ := channelIntegral_partT_eq_of_sol hsol hs.1
        dsimp [flux]; rw [← h2, h1]; ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hexp_c.continuousOn.fun_mul (hu_Ici.mono Icc_subset_Ici_self))
    (fun s hs ↦ by
      obtain ⟨h1, h2⟩ := channelIntegral_partT_eq_of_sol hsol (le_of_lt hs.1)
      have hx : HasDerivAt (fun τ ↦ Real.exp (-α * τ)) (-α * Real.exp (-α * s)) s := by
        convert ((hasDerivAt_id' s).const_mul (-α)).exp using 1; ring
      have hm := hx.fun_mul (hasDerivAt_channelIntegral_of_isAtmosphericWaveSolution hsol hs.1)
      rw [h1, h2] at hm; convert hm using 1; ring) (hflux_cont.intervalIntegrable_of_Icc ht)
  rw [mul_zero, Real.exp_zero, one_mul, show u 0 = u₀ from funext hsol.init] at hFTC
  have hcongr := congrArg (fun x ↦ Real.exp (α * t) * x) hFTC
  have hrhs_mul : Real.exp (α * t) * ∫ s in (0 : ℝ)..t, Real.exp (-α * s) * (μ * flux s) =
      ∫ s in (0 : ℝ)..t, μ * Real.exp (α * (t - s)) * flux s := by
    rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [show Real.exp (α * t) * (Real.exp (-α * s) * (μ * flux s)) =
        μ * (Real.exp (α * t) * Real.exp (-α * s)) * flux s by ring,
      ← Real.exp_add, show α * t + -α * s = α * (t - s) by ring]
  have hcancel : Real.exp (α * t) * Real.exp (-α * t) = 1 := by rw [← Real.exp_add]; simp
  rw [hrhs_mul] at hcongr
  calc channelIntegral (u t)
      = Real.exp (α * t) * (Real.exp (-α * t) * channelIntegral (u t) - channelIntegral u₀) +
          channelIntegral u₀ * Real.exp (α * t) := by
            linear_combination -channelIntegral (u t) * hcancel
    _ = _ := by rw [← hcongr]; ring

/-- Spatial mean ODE and Duhamel formula at $t > 0$ (`\label{mean:zero:eq}` with flux). -/
theorem mean_evolution_of_sol {μ α β : ℝ} {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α β u₀ u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ channelIntegral (u s))
        (μ * channelIntegral (laplacian2D (u t)) + α * channelIntegral (u t)) t ∧
      channelIntegral (u t) = channelIntegral u₀ * Real.exp (α * t) +
        ∫ s in (0 : ℝ)..t, μ * Real.exp (α * (t - s)) *
          ∫ x in (0 : ℝ)..(2 * π), (partY (u s) (x, 1) - partY (u s) (x, 0)) := by
  have hd := hasDerivAt_channelIntegral_of_isAtmosphericWaveSolution hsol ht
  rw [(channelIntegral_partT_eq_of_sol hsol (le_of_lt ht)).1] at hd
  exact ⟨hd, channelIntegral_evolution_formula_of_sol hsol (le_of_lt ht)⟩

/-- Conservation of zero mean whenever $u_0$ has zero mean and $\mu = 0$ or flux vanishes. -/
theorem hasZeroMean_conserved_of_flux_zero {μ α β : ℝ} {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α β u₀ u) (h0 : HasZeroMean u₀) {t : ℝ} (ht : 0 ≤ t)
    (hflux : μ = 0 ∨ ∀ s ∈ Icc (0 : ℝ) t,
      (∫ x in (0 : ℝ)..(2 * π), (partY (u s) (x, 1) - partY (u s) (x, 0))) = 0) :
    HasZeroMean (u t) := by
  rw [hasZeroMean_iff] at h0 ⊢
  rw [channelIntegral_evolution_formula_of_sol hsol ht, h0, zero_mul, zero_add]
  rcases hflux with rfl | hf; · simp
  have hz : ∫ s in (0 : ℝ)..t, μ * Real.exp (α * (t - s)) *
      ∫ x in (0 : ℝ)..(2 * π), (partY (u s) (x, 1) - partY (u s) (x, 0)) =
      ∫ _s in (0 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le ht] at hs; rw [hf s hs, mul_zero]
  rw [hz, intervalIntegral.integral_zero]

/-! ### Section 3: $L^2(\Omega)$ Energy Identity and Grönwall Bounds -/

private theorem l2Inner_u_partT_eq_of_sol {μ α β : ℝ} {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α β u₀ u) {s : ℝ} (hs : 0 ≤ s) :
    l2Inner (u s) (partT u s) =
      -μ * dotH1NormSq (u s) + α * l2NormSq (u s) - β * l2Inner (nonlocalT (u s)) (u s) := by
  have hus := hsol.spatialSmooth s hs; have hus2 : ContDiff ℝ 2 (u s) := hus.of_le (by norm_num)
  have hus1 : ContDiff ℝ 1 (u s) := hus.of_le (by norm_num)
  have hper := hsol.xPeriodic s hs; have hbc := hsol.dirichletBC s hs
  have hu_c := hus.continuous; have hux_c := continuous_partX hus1
  have huy_c := continuous_partY hus1
  have hT_c := continuous_nonlocalT hux_c; have hlap_c := continuous_laplacian2D hus2
  have hcongr : l2Inner (u s) (partT u s) = channelIntegral (fun z ↦
      (((-(u s z ^ 2 * partX (u s) z) + nonlocalT (u s) z * partY (u s) z * u s z) +
        μ * (u s z * laplacian2D (u s) z)) + α * u s z ^ 2) - β * (nonlocalT (u s) z * u s z)) := by
    rw [l2Inner_def]; refine channelIntegral_congr_closedChannelDomain fun z hz ↦ ?_
    linear_combination u s z * hsol.pde s hs z hz
  have hnl := (l2_nonlocal_convective_cancellation hper hbc hu_c hux_c huy_c
    (fun x y ↦ diff_x hus1 y x) (fun x y ↦ diff_y hus1 x y)).2
  rw [hcongr]
  simp (discharger := fun_prop) only [channelIntegral_sub, channelIntegral_add,
    channelIntegral_neg, channelIntegral_const_mul]
  rw [channelIntegral_sq_mul_partX_eq_zero_of_contDiff hus1 hper, hnl, ← l2Inner_def,
    ← l2Inner_def, ← l2NormSq_def, l2Inner_laplacian2D_eq_neg_dotH1NormSq hus2 hper hbc]; ring

/-- Unconditional $L^2(\Omega)$ energy identity (`\label{eq:L2:1}`, `main.tex`:297) at $t > 0$. -/
theorem l2_energy_identity_of_sol {μ α β : ℝ} {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α β u₀ u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ l2NormSq (u s))
      (2 * (-μ * dotH1NormSq (u t) + α * l2NormSq (u t) - β * l2Inner (nonlocalT (u t)) (u t)))
      t := by
  have hd := hasDerivAt_l2NormSq_channel (half_pos ht) (continuousOn_uncurry_sol_cb hsol ht)
    hsol.continuous_partT.continuousOn fun s hs z _ ↦ by
      rw [partT_def]; exact (hsol.timeDifferentiable z s
        (closedBall_subset_Ici ht (Metric.ball_subset_closedBall hs))).hasDerivAt
  rwa [l2Inner_u_partT_eq_of_sol hsol (le_of_lt ht)] at hd

/-- Unconditional differential $L^2(\Omega)$ energy inequality at $t > 0$. -/
theorem l2_energy_differential_of_sol {μ α β : ℝ} (hμ : 0 < μ) (hα : α ≤ 0)
    {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α β u₀ u) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ l2NormSq (u s)) t + μ * dotH1NormSq (u t) ≤ (β ^ 2 / μ) * l2NormSq (u t) := by
  have hus1 : ContDiff ℝ 1 (u t) := (hsol.spatialSmooth t (le_of_lt ht)).of_le (by norm_num)
  have hper := hsol.xPeriodic t (le_of_lt ht); have hbc := hsol.dirichletBC t (le_of_lt ht)
  have hu_c := (hsol.spatialSmooth t (le_of_lt ht)).continuous
  have hux_c := continuous_partX hus1; have huy_c := continuous_partY hus1
  have hnl := (l2_nonlocal_convective_cancellation hper hbc hu_c hux_c huy_c
    (fun x y ↦ diff_x hus1 y x) (fun x y ↦ diff_y hus1 x y)).2
  refine l2_energy_differential_ineq hμ hα hper hbc hu_c hux_c huy_c
    (fun x y ↦ diff_x hus1 y x) (fun x y ↦ diff_y hus1 x y) ?_
  rw [(l2_energy_identity_of_sol hsol ht).deriv, hnl, neg_zero, zero_add]; ring

private theorem l2_gronwall_with_diss_on_Icc {E E' D : ℝ → ℝ} {c γ t : ℝ} (hc : 0 ≤ c)
    (hγ : 0 ≤ γ) (ht : 0 ≤ t) (hE_cont : ContinuousOn E (Icc 0 t))
    (hE_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt E (E' s) s) (hE'_cont : ContinuousOn E' (Icc 0 t))
    (hD_cont : ContinuousOn D (Icc 0 t)) (hD_nn : ∀ s ∈ Icc 0 t, 0 ≤ D s)
    (hineq : ∀ s ∈ Icc 0 t, E' s + c * D s ≤ γ * E s) :
    E t + c * (∫ s in (0 : ℝ)..t, D s) ≤ E 0 * Real.exp (γ * t) := by
  have hexp_c : Continuous fun s : ℝ ↦ Real.exp (-γ * s) := by fun_prop
  have hF'_cont : ContinuousOn (fun s ↦ Real.exp (-γ * s) * (E' s - γ * E s)) (Icc 0 t) :=
    hexp_c.continuousOn.fun_mul (hE'_cont.fun_sub ((continuousOn_const (c := γ)).fun_mul hE_cont))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hexp_c.continuousOn.fun_mul hE_cont)
    (fun s hs ↦ by
      have hx : HasDerivAt (fun τ ↦ Real.exp (-γ * τ)) (-γ * Real.exp (-γ * s)) s := by
        convert ((hasDerivAt_id' s).const_mul (-γ)).exp using 1; ring
      convert hx.fun_mul (hE_deriv s hs) using 1; ring) (hF'_cont.intervalIntegrable_of_Icc ht)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ht
    (hF'_cont.intervalIntegrable_of_Icc ht)
    (((continuousOn_const (c := (-c * Real.exp (-γ * t)))).fun_mul
      hD_cont).intervalIntegrable_of_Icc ht) fun s hs ↦ by
      have h1 := mul_le_mul_of_nonneg_left (show E' s - γ * E s ≤ -c * D s by
        linarith [hineq s hs]) (le_of_lt (Real.exp_pos (-γ * s)))
      have h2 := Real.exp_le_exp.mpr (by nlinarith [hs.2] : -γ * t ≤ -γ * s)
      nlinarith [mul_nonneg hc (hD_nn s hs)]
  rw [hFTC, intervalIntegral.integral_const_mul, mul_zero, Real.exp_zero, one_mul] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (le_of_lt (Real.exp_pos (γ * t)))
  have hcancel : Real.exp (γ * t) * Real.exp (-γ * t) = 1 := by rw [← Real.exp_add]; simp
  calc E t + c * (∫ s in (0 : ℝ)..t, D s)
      = (Real.exp (γ * t) * Real.exp (-γ * t)) * (E t + c * (∫ s in (0 : ℝ)..t, D s)) := by
        rw [hcancel, one_mul]
    _ ≤ E 0 * Real.exp (γ * t) := by linarith

private theorem partT_eq_fderiv_uncurry {F : ℝ × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (t : ℝ) (z : ℝ × ℝ) : deriv (fun s ↦ F (s, z)) t = fderiv ℝ F (t, z) (1, (0, 0)) :=
  ((hF.differentiable one_ne_zero (t, z)).hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t z))).deriv

private theorem partX_slice_eq_fderiv {F : ℝ × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (t : ℝ) (z : ℝ × ℝ) : partX (fun w ↦ F (t, w)) z = fderiv ℝ F (t, z) (0, (1, 0)) :=
  partX_def _ z ▸ ((hF.differentiable one_ne_zero (t, z)).hasFDerivAt.comp_hasDerivAt z.1
    (HasDerivAt.prodMk (hasDerivAt_const z.1 t)
      (HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2)))).deriv

private theorem partY_slice_eq_fderiv {F : ℝ × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (t : ℝ) (z : ℝ × ℝ) : partY (fun w ↦ F (t, w)) z = fderiv ℝ F (t, z) (0, (0, 1)) :=
  partY_def _ z ▸ ((hF.differentiable one_ne_zero (t, z)).hasFDerivAt.comp_hasDerivAt z.2
    (HasDerivAt.prodMk (hasDerivAt_const z.2 t)
      (HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id z.2)))).deriv

private theorem continuous_partX_uncurry {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    Continuous fun p : ℝ × (ℝ × ℝ) ↦ partX (u p.1) p.2 :=
  (((hu.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
    contDiff_const).continuous).congr fun p ↦ (partX_slice_eq_fderiv hu p.1 p.2).symm

private theorem continuous_partY_uncurry {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) :
    Continuous fun p : ℝ × (ℝ × ℝ) ↦ partY (u p.1) p.2 :=
  (((hu.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).clm_apply
    contDiff_const).continuous).congr fun p ↦ (partY_slice_eq_fderiv hu p.1 p.2).symm

/-- Joint continuity of $s \mapsto \|u(s)\|_{\dot{H}^1(\Omega)}^2$ when
`Function.uncurry u` is $C^1$. -/
theorem continuous_dotH1NormSq_of_contDiff {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) : Continuous (fun s ↦ dotH1NormSq (u s)) := by
  have hcont_l2 : ∀ {F : ℝ → (ℝ × ℝ) → ℝ},
      Continuous (fun p : ℝ × (ℝ × ℝ) ↦ F p.1 p.2) → Continuous (fun s ↦ l2NormSq (F s)) := by
    intro F hF; rw [continuous_iff_continuousAt]; intro s₀
    exact (continuousOn_l2NormSq_Icc (a := s₀ - 1) (b := s₀ + 1) hF.continuousOn).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  rw [show (fun s ↦ dotH1NormSq (u s)) =
      fun s ↦ l2NormSq (partX (u s)) + l2NormSq (partY (u s)) from
        funext fun s ↦ dotH1NormSq_def (u s)]
  exact (hcont_l2 (continuous_partX_uncurry hu)).add (hcont_l2 (continuous_partY_uncurry hu))

private theorem l2_setup_of_sol {μ α β : ℝ} {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α β u₀ u) {t : ℝ} :
    ContinuousOn (fun s ↦ l2NormSq (u s)) (Icc 0 t) ∧
      ContinuousOn (fun s ↦ l2Inner (u s) (partT u s)) (Icc 0 t) ∧
      (∀ s ∈ Ioo 0 t, HasDerivAt (fun τ ↦ l2NormSq (u τ)) (2 * l2Inner (u s) (partT u s)) s) :=
  ⟨continuousOn_l2NormSq_Icc (continuousOn_uncurry_sol_Icc hsol),
    continuousOn_l2Inner_Icc (continuousOn_uncurry_sol_Icc hsol)
      hsol.continuous_partT.continuousOn,
    fun s hs ↦ by
      have hd := l2_energy_identity_of_sol hsol hs.1
      rwa [← l2Inner_u_partT_eq_of_sol hsol (le_of_lt hs.1)] at hd⟩

/-- Integrated $L^2(\Omega)$ Grönwall bound (`\label{estimateL2}`, `main.tex`:313). -/
theorem l2_energy_gronwall_of_sol {μ α β : ℝ} (hμ : 0 < μ) (hα : α ≤ 0)
    {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α β u₀ u)
    (hu_joint : ContDiff ℝ 2 (Function.uncurry u))
    {T t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    IntervalIntegrable (fun s ↦ dotH1NormSq (u s)) volume 0 t ∧
      l2NormSq (u t) + μ * (∫ s in (0 : ℝ)..t, dotH1NormSq (u s)) ≤
        l2NormSq u₀ * Real.exp ((β ^ 2 / μ) * t) ∧
      l2NormSq (u t) + μ * (∫ s in (0 : ℝ)..t, dotH1NormSq (u s)) ≤
        l2NormSq u₀ * Real.exp ((β ^ 2 / μ) * T) := by
  have hH1_c := continuous_dotH1NormSq_of_contDiff (hu_joint.of_le (by norm_num))
  obtain ⟨hu_c, hin_c, hE_deriv⟩ := l2_setup_of_sol hsol (t := t)
  have hineq : ∀ s ∈ Icc (0 : ℝ) t,
      2 * l2Inner (u s) (partT u s) + μ * dotH1NormSq (u s) ≤ (β ^ 2 / μ) * l2NormSq (u s) := by
    intro s hs; have hus1 : ContDiff ℝ 1 (u s) := (hsol.spatialSmooth s hs.1).of_le (by norm_num)
    have hper := hsol.xPeriodic s hs.1; have hbc := hsol.dirichletBC s hs.1
    have hnl := (l2_nonlocal_convective_cancellation hper hbc (hsol.spatialSmooth s hs.1).continuous
      (continuous_partX hus1) (continuous_partY hus1)
      (fun x y ↦ diff_x hus1 y x) (fun x y ↦ diff_y hus1 x y)).2
    refine l2_energy_differential_ineq hμ hα hper hbc (hsol.spatialSmooth s hs.1).continuous
      (continuous_partX hus1) (continuous_partY hus1)
      (fun x y ↦ diff_x hus1 y x) (fun x y ↦ diff_y hus1 x y)
      (by rw [l2Inner_u_partT_eq_of_sol hsol hs.1, hnl, neg_zero, zero_add]; ring)
  have hγ : 0 ≤ β ^ 2 / μ := div_nonneg (sq_nonneg β) (le_of_lt hμ)
  have h1 := l2_gronwall_with_diss_on_Icc (le_of_lt hμ) hγ ht0 hu_c hE_deriv
    ((continuousOn_const (c := (2 : ℝ))).fun_mul hin_c) hH1_c.continuousOn
    (fun _ _ ↦ dotH1NormSq_nonneg _) hineq
  rw [show u 0 = u₀ from funext hsol.init] at h1
  exact ⟨hH1_c.intervalIntegrable 0 t, h1, le_trans h1 (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT hγ)) (l2NormSq_nonneg u₀))⟩

/-- Unconditional global $L^2(\Omega)$ energy and $\dot{H}^1$ dissipation bound for $\beta = 0$. -/
theorem l2_energy_beta_zero_of_sol {μ α : ℝ} (hμ : 0 < μ) (hα : α ≤ 0)
    {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α 0 u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ dotH1NormSq (u s)) volume 0 t ∧
      l2NormSq (u t) + (2 * μ) * (∫ s in (0 : ℝ)..t, dotH1NormSq (u s)) ≤ l2NormSq u₀ := by
  obtain ⟨hu_c, hin_c, hE_deriv⟩ := l2_setup_of_sol hsol (t := t)
  have hH1_c : ContinuousOn (fun s ↦ dotH1NormSq (u s)) (Icc 0 t) :=
    ((((continuousOn_const (c := α)).fun_mul hu_c).fun_sub hin_c).div_const μ).congr fun s hs ↦ by
      have h := l2Inner_u_partT_eq_of_sol hsol hs.1; rw [zero_mul, sub_zero] at h
      field_simp [ne_of_gt hμ]; linarith
  have hineq : ∀ s ∈ Icc (0 : ℝ) t,
      2 * l2Inner (u s) (partT u s) + (2 * μ) * dotH1NormSq (u s) ≤ 0 * l2NormSq (u s) := by
    intro s hs; have h := l2Inner_u_partT_eq_of_sol hsol hs.1; rw [zero_mul, sub_zero] at h
    linarith [mul_nonpos_of_nonpos_of_nonneg hα (l2NormSq_nonneg (u s))]
  have h1 := l2_gronwall_with_diss_on_Icc (by positivity : 0 ≤ 2 * μ) le_rfl ht hu_c hE_deriv
    ((continuousOn_const (c := (2 : ℝ))).fun_mul hin_c) hH1_c (fun _ _ ↦ dotH1NormSq_nonneg _) hineq
  rw [show u 0 = u₀ from funext hsol.init, zero_mul, Real.exp_zero, mul_one] at h1
  exact ⟨hH1_c.intervalIntegrable_of_Icc ht, h1⟩

/-! ### Section 4: $\dot{H}^1(\Omega)$ and $L^2(0, \infty; H^2(\Omega))$ Closure -/

private theorem contDiff_partT_uncurry {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    ContDiff ℝ 1 (fun p : ℝ × (ℝ × ℝ) ↦ partT u p.1 p.2) := by
  have hu1 := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  rw [show (fun p : ℝ × (ℝ × ℝ) ↦ partT u p.1 p.2) =
      fun p ↦ fderiv ℝ (Function.uncurry u) p (1, (0, 0)) from
    funext fun p ↦ by rw [partT_def]; exact partT_eq_fderiv_uncurry hu1 p.1 p.2]
  exact (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

private theorem hasDerivAt_fderiv_time_comm {g : ℝ × (ℝ × ℝ) → ℝ} (hg : ContDiff ℝ 2 g)
    (v : ℝ × ℝ) (t : ℝ) (z : ℝ × ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ g (s, z) (0, v))
      (fderiv ℝ (fderiv ℝ g) (t, z) (0, v) (1, (0, 0))) t := by
  have hg1 := hg.differentiable (by norm_num)
  have hg' := (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
    one_ne_zero
  have hd := hasDerivAt_fderiv_eval hg' (v := (0, v))
    (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t z))
  dsimp only [id_eq] at hd; have h0 : ((1 : ℝ), (0 : ℝ × ℝ)) = (1, (0, 0)) := rfl
  rwa [h0, second_derivative_symmetric (fun p ↦ (hg1 p).hasFDerivAt) (hg' (t, z)).hasFDerivAt
    (1, (0, 0)) (0, v)] at hd

private theorem deriv_partT_along {u : ℝ → ℝ × ℝ → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) {γ : ℝ → ℝ × ℝ} {s₀ : ℝ} {v : ℝ × ℝ} (hγ : HasDerivAt γ v s₀) :
    deriv (fun τ ↦ partT u t (γ τ)) s₀ =
      fderiv ℝ (fderiv ℝ (Function.uncurry u)) (t, γ s₀) (0, v) (1, (0, 0)) := by
  have hu1 := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hg' := (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
    one_ne_zero
  rw [show (fun τ ↦ partT u t (γ τ)) =
      fun τ ↦ fderiv ℝ (Function.uncurry u) (t, γ τ) (1, (0, 0)) from
    funext fun τ ↦ by rw [partT_def]; exact partT_eq_fderiv_uncurry hu1 t (γ τ)]
  have hd := hasDerivAt_fderiv_eval hg' (v := (1, (0, 0))) ((hasDerivAt_const s₀ t).prodMk hγ)
  have h0 : ((0 : ℝ), v) = (0, v) := rfl; rw [h0] at hd; exact hd.deriv

private theorem hasDerivAt_partX_eq_partX_partT {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (z : ℝ × ℝ) :
    HasDerivAt (fun s ↦ partX (u s) z) (partX (partT u t) z) t := by
  have hu1 := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  rw [partX_def, deriv_partT_along hu t
    (HasDerivAt.prodMk (hasDerivAt_id' z.1) (hasDerivAt_const z.1 z.2)),
    show (fun s ↦ partX (u s) z) = fun s ↦ fderiv ℝ (Function.uncurry u) (s, z) (0, (1, 0)) from
      funext fun s ↦ partX_slice_eq_fderiv hu1 s z]
  exact hasDerivAt_fderiv_time_comm hu (1, 0) t z

private theorem hasDerivAt_partY_eq_partY_partT {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (t : ℝ) (z : ℝ × ℝ) :
    HasDerivAt (fun s ↦ partY (u s) z) (partY (partT u t) z) t := by
  have hu1 := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  rw [partY_def, deriv_partT_along hu t
    (HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id' z.2)),
    show (fun s ↦ partY (u s) z) = fun s ↦ fderiv ℝ (Function.uncurry u) (s, z) (0, (0, 1)) from
      funext fun s ↦ partY_slice_eq_fderiv hu1 s z]
  exact hasDerivAt_fderiv_time_comm hu (0, 1) t z

/-- Exact $\dot{H}^1(\Omega)$ energy identity (`main.tex`:317) at $t > 0$. -/
theorem dotH1_energy_identity_of_sol {μ α β : ℝ} {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α β u₀ u)
    (hu_joint : ContDiff ℝ 2 (Function.uncurry u)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ dotH1NormSq (u s))
      (2 * (-μ * l2NormSq (laplacian2D (u t)) -
        channelIntegral (fun z ↦ nonlocalT (u t) z * partY (u t) z * laplacian2D (u t) z) +
        channelIntegral (fun z ↦ u t z * partX (u t) z * laplacian2D (u t) z) -
        α * l2Inner (u t) (laplacian2D (u t)) +
        β * l2Inner (nonlocalT (u t)) (laplacian2D (u t)))) t := by
  have hr := half_pos ht; have hu1 := hu_joint.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hpt_c1 := contDiff_partT_uncurry hu_joint
  have hdx := hasDerivAt_l2NormSq_channel (s₀ := t) hr
    (F := fun s z ↦ partX (u s) z) (F' := fun s z ↦ partX (partT u s) z)
    (continuous_partX_uncurry hu1).continuousOn (continuous_partX_uncurry hpt_c1).continuousOn
    fun s _ z _ ↦ hasDerivAt_partX_eq_partX_partT hu_joint s z
  have hdy := hasDerivAt_l2NormSq_channel (s₀ := t) hr
    (F := fun s z ↦ partY (u s) z) (F' := fun s z ↦ partY (partT u s) z)
    (continuous_partY_uncurry hu1).continuousOn (continuous_partY_uncurry hpt_c1).continuousOn
    fun s _ z _ ↦ hasDerivAt_partY_eq_partY_partT hu_joint s z
  have hsum := hdx.fun_add hdy; simp_rw [← dotH1NormSq_def] at hsum
  have hut3 := hsol.spatialSmooth t (le_of_lt ht)
  have hut2 : ContDiff ℝ 2 (u t) := hut3.of_le (by norm_num)
  have hut1 : ContDiff ℝ 1 (u t) := hut3.of_le (by norm_num)
  have hper_pt : IsXPeriodic (partT u t) := by
    rw [isXPeriodic_iff]; intro x y; rw [partT_def, partT_def]
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      (isXPeriodic_iff.mp (hsol.xPeriodic s (le_of_lt hs))) x y)
  have hbc_pt : HasChannelDirichletBC (partT u t) := by
    rw [hasChannelDirichletBC_iff]; intro x; rw [partT_def, partT_def]
    have h0 := Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      (hsol.dirichletBC s (le_of_lt hs)).eval_zero x)
    have h1 := Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      (hsol.dirichletBC s (le_of_lt hs)).eval_one x)
    rw [h0, h1, deriv_const]; exact ⟨rfl, rfl⟩
  have hibp := l2Inner_grad_eq_neg_laplacian2D (hpt_c1.comp (contDiff_const.prodMk contDiff_id))
    hut2 hper_pt (hsol.xPeriodic t (le_of_lt ht)) hbc_pt
  dsimp only [Function.comp_def, id_eq] at hibp
  have hu_c := hut2.continuous; have hux_c := continuous_partX hut1
  have huy_c := continuous_partY hut1
  have hT_c := continuous_nonlocalT hux_c; have hlap_c := continuous_laplacian2D hut2
  have hcongr : -l2Inner (partT u t) (laplacian2D (u t)) = channelIntegral (fun z ↦
      (((-μ * laplacian2D (u t) z ^ 2 -
        nonlocalT (u t) z * partY (u t) z * laplacian2D (u t) z) +
        u t z * partX (u t) z * laplacian2D (u t) z) -
        α * (u t z * laplacian2D (u t) z)) + β * (nonlocalT (u t) z * laplacian2D (u t) z)) := by
    rw [l2Inner_def, ← channelIntegral_neg]
    refine channelIntegral_congr_closedChannelDomain fun z hz ↦ ?_
    linear_combination -laplacian2D (u t) z * hsol.pde t (le_of_lt ht) z hz
  rw [show 2 * l2Inner (partX (u t)) (partX (partT u t)) +
      2 * l2Inner (partY (u t)) (partY (partT u t)) =
      2 * (l2Inner (partX (partT u t)) (partX (u t)) +
        l2Inner (partY (partT u t)) (partY (u t))) by
        rw [l2Inner_comm (partX (u t)), l2Inner_comm (partY (u t))]; ring, hibp, hcongr] at hsum
  simp (discharger := fun_prop) only [channelIntegral_add, channelIntegral_sub,
    channelIntegral_const_mul] at hsum
  simpa only [← l2NormSq_def, ← l2Inner_def (u t) (laplacian2D (u t)),
    ← l2Inner_def (nonlocalT (u t)) (laplacian2D (u t))] using hsum

private theorem dotH1_convective_bound_of_sol {μ α β : ℝ} {u₀ : ℝ × ℝ → ℝ}
    {u : ℝ → ℝ × ℝ → ℝ} (hsol : IsAtmosphericWaveSolution μ α β u₀ u) {s : ℝ} (hs : 0 ≤ s) :
    -channelIntegral (fun z ↦ nonlocalT (u s) z * partY (u s) z * laplacian2D (u s) z) +
      channelIntegral (fun z ↦ u s z * partX (u s) z * laplacian2D (u s) z) ≤
      (3 * linfNorm (u s) + (1 / 2 : ℝ) * linfNorm (u s) ^ 2) * l2NormSq (laplacian2D (u s)) +
        (1 / 2 : ℝ) * dotH1NormSq (u s) := by
  have hs3 := hsol.spatialSmooth s hs; have hs2 : ContDiff ℝ 2 (u s) := hs3.of_le (by norm_num)
  have hs1 : ContDiff ℝ 1 (u s) := hs3.of_le (by norm_num)
  have hper := hsol.xPeriodic s hs; have hbc := hsol.dirichletBC s hs
  have h12 := (convective_dotH1_bound hper (isXPeriodic_partX_of_contDiff hs1 hper) hbc
    hs3.continuous (continuous_partX hs1) (continuous_partY hs1) (continuous_partXX hs2)
    (continuous_partYY hs2) (fun x y ↦ diff_x hs1 y x)
    (fun x y ↦ diff_x (contDiff_partX hs2 (by norm_num)) y x)
    (fun x y ↦ diff_y hs1 x y) (fun x y ↦ diff_y (contDiff_partY hs2 (by norm_num)) x y)
    (l2Inner_partXX_partYY_eq_l2NormSq_partXY hs3 hper hbc)).2
  rw [show -channelIntegral (fun z ↦ nonlocalT (u s) z * partY (u s) z * laplacian2D (u s) z) +
      channelIntegral (fun z ↦ u s z * partX (u s) z * laplacian2D (u s) z) =
      -(channelIntegral (fun z ↦ nonlocalT (u s) z * partY (u s) z * laplacian2D (u s) z) +
        -channelIntegral (fun z ↦ u s z * partX (u s) z * laplacian2D (u s) z)) by ring]
  exact le_trans (neg_le_abs _) h12

/-- $\dot{H}^1(\Omega)$ differential energy inequality (`main.tex`:347) at $t > 0$. -/
theorem dotH1_energy_differential_of_sol {μ α β ε : ℝ} (hε : 0 < ε)
    {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α β u₀ u)
    (hu_joint : ContDiff ℝ 2 (Function.uncurry u)) {t : ℝ} (ht : 0 < t) :
    (1 / 2 : ℝ) * deriv (fun s ↦ dotH1NormSq (u s)) t + μ * l2NormSq (laplacian2D (u t)) ≤
      (3 * linfNorm (u t) + (1 / 2 : ℝ) * linfNorm (u t) ^ 2 + ε) *
        l2NormSq (laplacian2D (u t)) +
      ((1 / 2 : ℝ) + |β| ^ 2 / (2 * ε)) * dotH1NormSq (u t) +
      (|α| ^ 2 / (2 * ε)) * l2NormSq (u t) := by
  have hd := (dotH1_energy_identity_of_sol hsol hu_joint ht).deriv
  have hut3 := hsol.spatialSmooth t (le_of_lt ht)
  have hut2 : ContDiff ℝ 2 (u t) := hut3.of_le (by norm_num)
  have hut1 : ContDiff ℝ 1 (u t) := hut3.of_le (by norm_num)
  have hI12 := dotH1_convective_bound_of_sol hsol (le_of_lt ht)
  obtain ⟨ha1, ha2⟩ := linear_alpha_dotH1_bound α ε hε hut3.continuous (continuous_laplacian2D hut2)
  obtain ⟨hb1, hb2⟩ := linear_beta_dotH1_bound β ε hε (continuous_partX hut1)
    (continuous_laplacian2D hut2)
  linarith [le_trans (le_abs_self _) (le_trans ha1 ha2),
    le_trans (le_abs_self _) (le_trans hb1 hb2)]

private theorem continuous_laplacian2D_uncurry {u : ℝ → ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    Continuous fun p : ℝ × (ℝ × ℝ) ↦ laplacian2D (u p.1) p.2 := by
  have hu1 := hu.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hpx : ContDiff ℝ 1 (Function.uncurry fun s z ↦ partX (u s) z) := by
    rw [show (Function.uncurry fun s z ↦ partX (u s) z) =
        fun p ↦ fderiv ℝ (Function.uncurry u) p (0, (1, 0)) from
      funext fun p ↦ partX_slice_eq_fderiv hu1 p.1 p.2]
    exact (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hpy : ContDiff ℝ 1 (Function.uncurry fun s z ↦ partY (u s) z) := by
    rw [show (Function.uncurry fun s z ↦ partY (u s) z) =
        fun p ↦ fderiv ℝ (Function.uncurry u) p (0, (0, 1)) from
      funext fun p ↦ partY_slice_eq_fderiv hu1 p.1 p.2]
    exact (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  rw [show (fun p : ℝ × (ℝ × ℝ) ↦ laplacian2D (u p.1) p.2) =
      fun p ↦ partXX (u p.1) p.2 + partYY (u p.1) p.2 from
    funext fun p ↦ laplacian2D_def (u p.1) p.2]
  exact ((continuous_partX_uncurry hpx).congr fun p ↦ (partXX_def (u p.1) p.2).symm).add
    ((continuous_partY_uncurry hpy).congr fun p ↦ (partYY_def (u p.1) p.2).symm)

/-- Global $\dot{H}^1(\Omega)$ and $L^2(0, \infty; H^2(\Omega))$ regularity closure for
$\beta = 0$, $\alpha \le 0$, $\mu > 0$, and $3 \|u_0\|_{L^\infty} + \frac{1}{2}
\|u_0\|_{L^\infty}^2 < \mu$, yielding `HasGlobalH1L2H2Regularity u` (`main.tex`:202, 347–357). -/
theorem dotH1_energy_integrated_of_beta_zero {μ α : ℝ} (hμ : 0 < μ) (hα : α ≤ 0)
    {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α 0 u₀ u)
    (hu_joint : ContDiff ℝ 2 (Function.uncurry u))
    (hsmall : 3 * linfNorm u₀ + (1 / 2 : ℝ) * linfNorm u₀ ^ 2 < μ) :
    (∀ t : ℝ, 0 ≤ t →
      dotH1NormSq (u t) +
        2 * (μ - (3 * linfNorm u₀ + (1 / 2 : ℝ) * linfNorm u₀ ^ 2)) *
          (∫ s in (0 : ℝ)..t, dotH2NormSq (u s)) ≤
        dotH1NormSq u₀ + l2NormSq u₀ / (2 * μ)) ∧
      HasGlobalH1L2H2Regularity u := by
  let c : ℝ := μ - (3 * linfNorm u₀ + (1 / 2 : ℝ) * linfNorm u₀ ^ 2)
  have hc_pos : 0 < c := sub_pos.mpr hsmall
  have hu1 := hu_joint.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hH1_c := continuous_dotH1NormSq_of_contDiff hu1
  have hlap_u_c := continuous_laplacian2D_uncurry hu_joint
  have hlap_Ici := continuousOn_l2NormSq_Ici (F := fun s z ↦ laplacian2D (u s) z)
    hlap_u_c.continuousOn
  have hH2_Ici : ContinuousOn (fun s ↦ dotH2NormSq (u s)) (Ici 0) :=
    hlap_Ici.congr fun s hs ↦ by
      have hs3 := hsol.spatialSmooth s hs; have hs2 : ContDiff ℝ 2 (u s) := hs3.of_le (by norm_num)
      exact (l2NormSq_laplacian2D_eq_dotH2NormSq (continuous_partXX hs2) (continuous_partYY hs2)
        (l2Inner_partXX_partYY_eq_l2NormSq_partXY hs3 (hsol.xPeriodic s hs)
          (hsol.dirichletBC s hs))).symm
  have hux_c := continuous_partX_uncurry hu1; have huy_c := continuous_partY_uncurry hu1
  have hu_Ici : ContinuousOn (Function.uncurry u) (Ici (0 : ℝ) ×ˢ closedChannelDomain) :=
    (continuous_uncurry_of_isAtmosphericWaveSolution hsol).mono (prod_mono le_rfl (subset_univ _))
  have hT_c : Continuous fun p : ℝ × (ℝ × ℝ) ↦ nonlocalT (u p.1) p.2 := by
    have hci := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume)
      (a₀ := 0) (f := fun p : ℝ × (ℝ × ℝ) ↦ fun ξ ↦ partX (u p.1) (p.2.1, ξ))
      (hux_c.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)))
      (continuous_snd.comp continuous_snd)
    convert hci using 1; ext ⟨s, z⟩; exact nonlocalT_def (u s) z
  have hbound_pt : ∀ t : ℝ, 0 ≤ t → dotH1NormSq (u t) +
      2 * c * (∫ s in (0 : ℝ)..t, dotH2NormSq (u s)) ≤ dotH1NormSq u₀ + l2NormSq u₀ / (2 * μ) := by
    intro t ht
    let H' : ℝ → ℝ := fun s ↦ 2 * (-μ * l2NormSq (laplacian2D (u s)) -
      channelIntegral (fun z ↦ nonlocalT (u s) z * partY (u s) z * laplacian2D (u s) z) +
      channelIntegral (fun z ↦ u s z * partX (u s) z * laplacian2D (u s) z) -
      α * l2Inner (u s) (laplacian2D (u s)))
    have hH'_c : ContinuousOn H' (Icc 0 t) := by
      have hu_Icc := continuousOn_uncurry_sol_Icc hsol (b := t)
      have hI1 := continuousOn_channelIntegral_Icc
        (F := fun s z ↦ nonlocalT (u s) z * partY (u s) z * laplacian2D (u s) z) (a := 0) (b := t)
        ((hT_c.continuousOn.fun_mul huy_c.continuousOn).fun_mul hlap_u_c.continuousOn)
      have hI2 := continuousOn_channelIntegral_Icc
        (F := fun s z ↦ u s z * partX (u s) z * laplacian2D (u s) z) (a := 0) (b := t)
        ((hu_Icc.fun_mul hux_c.continuousOn).fun_mul hlap_u_c.continuousOn)
      have hI3 := continuousOn_l2Inner_Icc (G := fun s z ↦ laplacian2D (u s) z) hu_Icc
        hlap_u_c.continuousOn
      exact (continuousOn_const (c := (2 : ℝ))).fun_mul
        ((((continuousOn_const (c := -μ)).fun_mul (hlap_Ici.mono Icc_subset_Ici_self)).fun_sub
          hI1).fun_add hI2 |>.fun_sub ((continuousOn_const (c := α)).fun_mul hI3))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hH1_c.continuousOn
      (fun s hs ↦ by simpa only [zero_mul, add_zero] using
        dotH1_energy_identity_of_sol hsol hu_joint hs.1) (hH'_c.intervalIntegrable_of_Icc ht)
    have hineq : ∀ s ∈ Icc (0 : ℝ) t, H' s + (2 * c) * dotH2NormSq (u s) ≤ dotH1NormSq (u s) := by
      intro s hs; have hs3 := hsol.spatialSmooth s hs.1
      have hs2 : ContDiff ℝ 2 (u s) := hs3.of_le (by norm_num)
      have hper := hsol.xPeriodic s hs.1; have hbc := hsol.dirichletBC s hs.1
      have hI12 := dotH1_convective_bound_of_sol hsol hs.1
      have hlinf := linfNorm_le_init_of_beta_zero (le_of_lt hμ) hα hsol hs.1
      have hsq := pow_le_pow_left₀
        (linfNorm_nonneg (isCompact_closedChannelDomain.image hs3.continuous.abs).bddAbove) hlinf 2
      have hmul := mul_le_mul_of_nonneg_right (by linarith :
          3 * linfNorm (u s) + (1 / 2 : ℝ) * linfNorm (u s) ^ 2 ≤
            3 * linfNorm u₀ + (1 / 2 : ℝ) * linfNorm u₀ ^ 2) (l2NormSq_nonneg (laplacian2D (u s)))
      have hI3 : -α * l2Inner (u s) (laplacian2D (u s)) ≤ 0 := by
        rw [l2Inner_laplacian2D_eq_neg_dotH1NormSq hs2 hper hbc]
        linarith [mul_nonpos_of_nonpos_of_nonneg hα (dotH1NormSq_nonneg (u s))]
      have hlap_eq := l2NormSq_laplacian2D_eq_dotH2NormSq (continuous_partXX hs2)
        (continuous_partYY hs2) (l2Inner_partXX_partYY_eq_l2NormSq_partXY hs3 hper hbc)
      dsimp only [H', c]; rw [← hlap_eq]; linarith
    have hH2_sub := hH2_Ici.mono (Icc_subset_Ici_self (b := 0) (a := t))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ht
      ((hH'_c.fun_add ((continuousOn_const (c := 2 * c)).fun_mul
        hH2_sub)).intervalIntegrable_of_Icc ht) (hH1_c.continuousOn.intervalIntegrable_of_Icc ht)
      hineq
    rw [intervalIntegral.integral_add (hH'_c.intervalIntegrable_of_Icc ht)
        (((continuousOn_const (c := 2 * c)).fun_mul hH2_sub).intervalIntegrable_of_Icc ht),
      hFTC, intervalIntegral.integral_const_mul, show u 0 = u₀ from funext hsol.init] at hmono
    have hl2_int : (∫ s in (0 : ℝ)..t, dotH1NormSq (u s)) ≤ l2NormSq u₀ / (2 * μ) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * μ)]
      linarith [(l2_energy_beta_zero_of_sol hμ hα hsol ht).2, l2NormSq_nonneg (u t)]
    linarith
  refine ⟨hbound_pt, ?_⟩
  have hL2_Ici := continuousOn_l2NormSq_Ici hu_Ici
  have hu0_nn := l2NormSq_nonneg u₀; have hH1_nn := dotH1NormSq_nonneg u₀
  refine ⟨?_, ?_, ⟨l2NormSq u₀ + (dotH1NormSq u₀ + l2NormSq u₀ / (2 * μ)), by positivity,
    fun t ht ↦ ?_⟩,
    ⟨l2NormSq u₀ / (2 * μ) + (dotH1NormSq u₀ + l2NormSq u₀ / (2 * μ)) / (2 * c),
      by positivity, fun T hT ↦ ?_, fun T hT ↦ ?_⟩⟩
  · rw [show (fun s ↦ h1NormSq (u s)) = fun s ↦ l2NormSq (u s) + dotH1NormSq (u s) from
      funext fun s ↦ h1NormSq_def (u s)]
    exact hL2_Ici.fun_add hH1_c.continuousOn
  · intro t₀ ht₀
    have hsub_u : ContDiff ℝ 1 (Function.uncurry fun t z ↦ u t z - u t₀ z) :=
      hu1.sub (hu1.comp (contDiff_const.prodMk contDiff_snd))
    have hsub_l2 : ContinuousOn (fun t ↦ l2NormSq (fun z ↦ u t z - u t₀ z)) (Ici 0) :=
      continuousOn_l2NormSq_Ici hsub_u.continuous.continuousOn
    have hsub_h1 : Continuous fun t ↦ dotH1NormSq (fun z ↦ u t z - u t₀ z) :=
      continuous_dotH1NormSq_of_contDiff hsub_u
    have hcont_diff : ContinuousOn (fun t ↦ h1NormSq (fun z ↦ u t z - u t₀ z)) (Ici 0) := by
      rw [show (fun t ↦ h1NormSq (fun z ↦ u t z - u t₀ z)) =
          fun t ↦ l2NormSq (fun z ↦ u t z - u t₀ z) + dotH1NormSq (fun z ↦ u t z - u t₀ z) from
        funext fun t ↦ h1NormSq_def _]
      exact hsub_l2.fun_add hsub_h1.continuousOn
    simpa only [sub_self, h1NormSq_zero] using (hcont_diff.continuousWithinAt ht₀).tendsto
  · have hL2_le : l2NormSq (u t) ≤ l2NormSq u₀ := by
      linarith [(l2_energy_beta_zero_of_sol hμ hα hsol ht).2, mul_nonneg (by positivity : 0 ≤ 2 * μ)
        (intervalIntegral.integral_nonneg (μ := volume) ht fun s _ ↦ dotH1NormSq_nonneg (u s))]
    have hH1_le : dotH1NormSq (u t) ≤ dotH1NormSq u₀ + l2NormSq u₀ / (2 * μ) := by
      linarith [hbound_pt t ht, mul_nonneg (by positivity : 0 ≤ 2 * c)
        (intervalIntegral.integral_nonneg (μ := volume) ht fun s _ ↦ dotH2NormSq_nonneg (u s))]
    rw [h1NormSq_def]; linarith
  · rw [show (fun s ↦ h2NormSq (u s)) = fun s ↦ l2NormSq (u s) + dotH2NormSq (u s) from
      funext fun s ↦ h2NormSq_def (u s)]
    exact ((hL2_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hT).add
      ((hH2_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hT)
  · have hL2_i := (hL2_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hT
    have hH2_i := (hH2_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (μ := volume) hT
    have hL2_le_H1 := intervalIntegral.integral_mono_on hT hL2_i
      (hH1_c.continuousOn.intervalIntegrable_of_Icc hT) fun s hs ↦
        (poincare_channel_l2_le_dotH1 ((hsol.spatialSmooth s hs.1).of_le (by norm_num))
          (hsol.dirichletBC s hs.1)).2
    have hH1_int : (∫ s in (0 : ℝ)..T, dotH1NormSq (u s)) ≤ l2NormSq u₀ / (2 * μ) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * μ)]
      linarith [(l2_energy_beta_zero_of_sol hμ hα hsol hT).2, l2NormSq_nonneg (u T)]
    have hH2_int : (∫ s in (0 : ℝ)..T, dotH2NormSq (u s)) ≤
        (dotH1NormSq u₀ + l2NormSq u₀ / (2 * μ)) / (2 * c) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * c)]
      linarith [hbound_pt T hT, dotH1NormSq_nonneg (u T)]
    rw [show (fun s ↦ h2NormSq (u s)) = fun s ↦ l2NormSq (u s) + dotH2NormSq (u s) from
      funext fun s ↦ h2NormSq_def (u s), intervalIntegral.integral_add hL2_i hH2_i]; linarith

/-! ### Section 5: Unconditional $L^2(\Omega)$ Uniqueness and Velocity-System Equivalence -/

/-- Any solution of the reduced problem `IsAtmosphericWaveSolution μ α β u₀ u` together with the
recovered vertical velocity $v(t) = -Tu(t)$ satisfies the unforced 2D incompressible atmospheric
flow system `\label{eq:1}` and boundary condition `\label{bc:eq1}` (`main.tex`:147–161). -/
theorem eq1_of_isAtmosphericWaveSolution {μ α β : ℝ} {u₀ : ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsAtmosphericWaveSolution μ α β u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    let v : ℝ × ℝ → ℝ := recoveredVerticalVel (u t)
    HasBottomZeroBC v ∧
      (∀ z : ℝ × ℝ, partX (u t) z + partY v z = 0) ∧
      (∀ z ∈ closedChannelDomain,
        partT u t z + u t z * partX (u t) z + v z * partY (u t) z =
          μ * laplacian2D (u t) z + α * u t z + β * v z) := by
  intro v
  have hux := continuous_partX ((hsol.spatialSmooth t ht).of_le (by norm_num))
  refine ⟨recoveredVerticalVel_hasBottomZeroBC (u t), fun z ↦
      incompressibility_recoveredVerticalVel z (hux.comp (Continuous.prodMk_right z.1)),
    fun z hz ↦ ?_⟩
  have hpde := hsol.pde t ht z hz
  dsimp only [v]; rw [recoveredVerticalVel_def]; linarith

private theorem partX_sub_eq {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (z : ℝ × ℝ) : partX (fun w ↦ f w - g w) z = partX f z - partX g z := by
  rw [partX_def, partX_def, partX_def]; exact deriv_sub (diff_x hf z.2 z.1) (diff_x hg z.2 z.1)

private theorem partY_sub_eq {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (z : ℝ × ℝ) : partY (fun w ↦ f w - g w) z = partY f z - partY g z := by
  rw [partY_def, partY_def, partY_def]; exact deriv_sub (diff_y hf z.1 z.2) (diff_y hg z.1 z.2)

private theorem hasDerivAt_nonlocalT_y {U : ℝ × ℝ → ℝ} (hUx : Continuous (partX U)) (x y : ℝ) :
    HasDerivAt (fun s ↦ nonlocalT U (x, s)) (partX U (x, y)) y := by
  have hc := hUx.comp (Continuous.prodMk_right x); simp_rw [nonlocalT_def]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 y)
    (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt

private theorem channelIntegral_nonlocalT_mul_derivY {A : ℝ × ℝ → ℝ} {g g' : ℝ → ℝ → ℝ}
    (hAx : Continuous (partX A)) (hg : ∀ x, Continuous fun y ↦ g x y)
    (hg' : ∀ x, Continuous fun y ↦ g' x y) (hd : ∀ x y, HasDerivAt (g x) (g' x y) y)
    (hbc : ∀ x, g x 0 = 0 ∧ g x 1 = 0) :
    channelIntegral (fun z ↦ nonlocalT A z * g' z.1 z.2) =
      -channelIntegral (fun z ↦ partX A z * g z.1 z.2) := by
  rw [channelIntegral_def, channelIntegral_def, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hT := continuous_nonlocalT hAx
  have h1 := ci01 (by have := hg x; fun_prop : Continuous fun y ↦ partX A (x, y) * g x y)
  have h2 := ci01 (by have := hg' x; fun_prop : Continuous fun y ↦ nonlocalT A (x, y) * g' x y)
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ (hasDerivAt_nonlocalT_y hAx x y).fun_mul (hd x y)) (h1.add h2)
  rw [(hbc x).2, (hbc x).1, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add h1 h2] at hF; linarith

private theorem channelIntegral_sq_mul_partX_eq {U g : ℝ × ℝ → ℝ}
    (hU : ContDiff ℝ 1 U) (hg : ContDiff ℝ 1 g) (hperU : IsXPeriodic U) (hperg : IsXPeriodic g) :
    channelIntegral (fun z ↦ U z ^ 2 * partX g z) =
      -2 * channelIntegral (fun z ↦ g z * U z * partX U z) := by
  have hU_c := hU.continuous; have hg_c := hg.continuous
  have hUx_c := continuous_partX hU; have hgx_c := continuous_partX hg
  rw [channelIntegral_eq_swap (by fun_prop), channelIntegral_eq_swap (by fun_prop),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hi1 := ci2p (by fun_prop : Continuous fun x ↦ U (x, y) ^ 2 * partX g (x, y))
  have hi2 := ci2p (by fun_prop : Continuous fun x ↦ 2 * (g (x, y) * U (x, y) * partX U (x, y)))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
      convert ((hasDerivAt_x hU x y).fun_pow 2).fun_mul (hasDerivAt_x hg x y) using 1
      norm_num; ring) (hi2.add hi1)
  rw [hperU.eval_two_pi y, hperg.eval_two_pi y, sub_self,
    intervalIntegral.integral_add hi2 hi1, intervalIntegral.integral_const_mul] at hFTC; linarith

private theorem uniqueness_l2_deriv_bound {μ α β W : ℝ} (hμ : 0 < μ) (hα : α ≤ 0) (hW : 0 ≤ W)
    {u₀ : ℝ × ℝ → ℝ} {u w : ℝ → ℝ × ℝ → ℝ}
    (hu : IsAtmosphericWaveSolution μ α β u₀ u) (hw : IsAtmosphericWaveSolution μ α β u₀ w)
    {s : ℝ} (hs : 0 ≤ s) (hsu : linfNorm (u s) ≤ μ) (hsw : linfNorm (w s) ≤ W) :
    2 * l2Inner (fun z ↦ u s z - w s z) (fun z ↦ partT u s z - partT w s z) ≤
      ((2 * μ + 3 * W + |β|) ^ 2 / μ) * l2NormSq (fun z ↦ u s z - w s z) := by
  let U : ℝ × ℝ → ℝ := fun z ↦ u s z - w s z
  have hu3 := hu.spatialSmooth s hs; have hw3 := hw.spatialSmooth s hs
  have hu2 : ContDiff ℝ 2 (u s) := hu3.of_le (by norm_num)
  have hw2 : ContDiff ℝ 2 (w s) := hw3.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 (u s) := hu3.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 (w s) := hw3.of_le (by norm_num)
  have hU3 := hu3.sub hw3; have hU2 : ContDiff ℝ 2 U := hU3.of_le (by norm_num)
  have hU1 : ContDiff ℝ 1 U := hU3.of_le (by norm_num)
  have hper_U : IsXPeriodic U := by
    rw [isXPeriodic_iff]; intro x y; dsimp [U]
    rw [(isXPeriodic_iff.mp (hu.xPeriodic s hs)) x y, (isXPeriodic_iff.mp (hw.xPeriodic s hs)) x y]
  have hbc_U : HasChannelDirichletBC U := by
    rw [hasChannelDirichletBC_iff]; intro x; dsimp [U]
    rw [(hu.dirichletBC s hs).eval_zero x, (hw.dirichletBC s hs).eval_zero x,
      (hu.dirichletBC s hs).eval_one x, (hw.dirichletBC s hs).eval_one x, sub_self]
    exact ⟨rfl, rfl⟩
  have hU_c := hU3.continuous; have hu_c := hu3.continuous; have hw_c := hw3.continuous
  have hUx_c := continuous_partX hU1; have hUy_c := continuous_partY hU1
  have hux_c := continuous_partX hu1; have huy_c := continuous_partY hu1
  have hwx_c := continuous_partX hw1; have hTU_c := continuous_nonlocalT hUx_c
  have hTw_c := continuous_nonlocalT hwx_c; have hlapU_c := continuous_laplacian2D hU2
  have hlap_sub : ∀ z, laplacian2D U z = laplacian2D (u s) z - laplacian2D (w s) z := fun z ↦ by
    rw [laplacian2D_def, laplacian2D_def, laplacian2D_def, partXX_def, partXX_def, partXX_def,
      partYY_def, partYY_def, partYY_def, show partX U = fun q ↦ partX (u s) q - partX (w s) q from
        funext (partX_sub_eq hu1 hw1), show partY U = fun q ↦ partY (u s) q - partY (w s) q from
        funext (partY_sub_eq hu1 hw1), partX_sub_eq (contDiff_partX hu2 (by norm_num))
        (contDiff_partX hw2 (by norm_num)), partY_sub_eq (contDiff_partY hu2 (by norm_num))
        (contDiff_partY hw2 (by norm_num))]; ring
  have hcongr : l2Inner U (fun z ↦ partT u s z - partT w s z) = channelIntegral (fun z ↦
      (((((-(u s z * partX U z * U z) + nonlocalT U z * partY (u s) z * U z) -
        U z ^ 2 * partX (w s) z) + nonlocalT (w s) z * partY U z * U z) +
        μ * (U z * laplacian2D U z)) + α * U z ^ 2) - β * (nonlocalT U z * U z)) := by
    rw [l2Inner_def]; refine channelIntegral_congr_closedChannelDomain fun z hz ↦ ?_
    have hpde := difference_pde_identity hu hw hs hz
    have hT := (nonlocalT_sub z (hux_c.comp (Continuous.prodMk_right z.1))
      (hwx_c.comp (Continuous.prodMk_right z.1)) (fun ξ ↦ diff_x hu1 ξ z.1)
      (fun ξ ↦ diff_x hw1 ξ z.1)).symm
    rw [(partX_sub_eq hu1 hw1 z).symm, (partY_sub_eq hu1 hw1 z).symm, ← hlap_sub z, hT] at hpde
    change U z * (partT u s z - partT w s z) = _; rw [hpde]; dsimp [U]; ring
  have hT_ibp1 : channelIntegral (fun z ↦ nonlocalT U z * partY (u s) z * U z) =
      -channelIntegral (fun z ↦ partX U z * u s z * U z) -
        channelIntegral (fun z ↦ nonlocalT U z * u s z * partY U z) := by
    have hibp := channelIntegral_nonlocalT_mul_derivY (A := U)
      (g := fun x y ↦ u s (x, y) * U (x, y))
      (g' := fun x y ↦ partY (u s) (x, y) * U (x, y) + u s (x, y) * partY U (x, y)) hUx_c
      (fun x ↦ by fun_prop) (fun x ↦ by fun_prop)
      (fun x y ↦ (hasDerivAt_y hu1 x y).fun_mul (hasDerivAt_y hU1 x y))
      (fun x ↦ ⟨by simp [hbc_U.eval_zero x], by simp [hbc_U.eval_one x]⟩)
    rw [show (fun z ↦ nonlocalT U z * (partY (u s) z * U z + u s z * partY U z)) =
        fun z ↦ nonlocalT U z * partY (u s) z * U z + nonlocalT U z * u s z * partY U z from by
        ext z; ring, channelIntegral_add (by fun_prop) (by fun_prop),
      show (fun z ↦ partX U z * (u s z * U z)) = fun z ↦ partX U z * u s z * U z from by
        ext z; ring] at hibp; linarith
  have hT_ibp2 : channelIntegral (fun z ↦ nonlocalT (w s) z * partY U z * U z) =
      channelIntegral (fun z ↦ w s z * U z * partX U z) := by
    have hibp := channelIntegral_nonlocalT_mul_derivY (A := w s)
      (g := fun x y ↦ (1 / 2 : ℝ) * U (x, y) ^ 2) (g' := fun x y ↦ U (x, y) * partY U (x, y))
      hwx_c (fun x ↦ by fun_prop) (fun x ↦ by fun_prop)
      (fun x y ↦ by convert ((hasDerivAt_y hU1 x y).fun_pow 2).const_mul (1 / 2 : ℝ) using 1
                    norm_num; ring)
      (fun x ↦ ⟨by simp [hbc_U.eval_zero x], by simp [hbc_U.eval_one x]⟩)
    rw [show (fun z ↦ nonlocalT (w s) z * (U z * partY U z)) =
        fun z ↦ nonlocalT (w s) z * partY U z * U z from by ext z; ring,
      show (fun z ↦ partX (w s) z * ((1 / 2 : ℝ) * U z ^ 2)) =
        fun z ↦ (1 / 2 : ℝ) * (U z ^ 2 * partX (w s) z) from by ext z; ring,
      channelIntegral_const_mul, channelIntegral_sq_mul_partX_eq hU1 hw1 hper_U
        (hw.xPeriodic s hs)] at hibp; linarith
  rw [hcongr]
  simp (discharger := fun_prop) only [channelIntegral_sub, channelIntegral_add,
    channelIntegral_neg, channelIntegral_const_mul]
  rw [← l2Inner_def U (laplacian2D U), ← l2NormSq_def U, ← l2Inner_def (nonlocalT U) U,
    l2Inner_laplacian2D_eq_neg_dotH1NormSq hU2 hper_U hbc_U, hT_ibp1,
    channelIntegral_sq_mul_partX_eq hU1 hw1 hper_U (hw.xPeriodic s hs), hT_ibp2]
  have ht1 := abs_channelIntegral_linf_mul_le hu_c hUx_c hU_c
  have ht2a : |channelIntegral (fun z ↦ partX U z * u s z * U z)| ≤
      linfNorm (u s) * l2Norm (partX U) * l2Norm U := by
    rw [show (fun z ↦ partX U z * u s z * U z) = fun z ↦ u s z * partX U z * U z from by
      ext z; ring]; exact ht1
  have ht2b : |channelIntegral (fun z ↦ nonlocalT U z * u s z * partY U z)| ≤
      linfNorm (u s) * l2Norm (nonlocalT U) * l2Norm (partY U) := by
    rw [show (fun z ↦ nonlocalT U z * u s z * partY U z) =
      fun z ↦ u s z * nonlocalT U z * partY U z from by ext z; ring]
    exact abs_channelIntegral_linf_mul_le hu_c hTU_c hUy_c
  have ht34 : |channelIntegral (fun z ↦ w s z * U z * partX U z)| ≤
      linfNorm (w s) * l2Norm (partX U) * l2Norm U := by
    have h := abs_channelIntegral_linf_mul_le hw_c hU_c hUx_c
    rwa [mul_right_comm (linfNorm (w s)) (l2Norm U) (l2Norm (partX U))] at h
  have ht7 : |β * l2Inner (nonlocalT U) U| ≤ |β| * l2Norm (partX U) * l2Norm U := by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left
      (le_trans (abs_l2Inner_le_l2Norm_mul hTU_c hU_c) (mul_le_mul_of_nonneg_right
        (l2Norm_nonlocalT_le_l2Norm_partX hUx_c) (l2Norm_nonneg U))) (abs_nonneg β)
  have hTU_bd : l2Norm (nonlocalT U) * l2Norm (partY U) ≤ (1 / 2 : ℝ) * dotH1NormSq U := by
    have h2 := mul_le_mul_of_nonneg_right (l2Norm_nonlocalT_le_l2Norm_partX hUx_c)
      (l2Norm_nonneg (partY U))
    have hsq := sq_nonneg (l2Norm (partX U) - l2Norm (partY U))
    rw [sub_sq, sq_l2Norm, sq_l2Norm] at hsq; rw [dotH1NormSq_def]; linarith
  have hu_nn := linfNorm_nonneg (isCompact_closedChannelDomain.image hu_c.abs).bddAbove
  have ht2b_diss : linfNorm (u s) * l2Norm (nonlocalT U) * l2Norm (partY U) ≤
      (μ / 2) * dotH1NormSq U := by
    have h1 := mul_le_mul_of_nonneg_left hTU_bd hu_nn
    have h2 := mul_le_mul_of_nonneg_right hsu (mul_nonneg (by positivity) (dotH1NormSq_nonneg U))
    nlinarith
  have hC0 : (2 * linfNorm (u s) + 3 * linfNorm (w s) + |β|) * l2Norm (partX U) * l2Norm U ≤
      (2 * μ + 3 * W + |β|) * Real.sqrt (dotH1NormSq U) * l2Norm U :=
    mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (l2Norm_partX_le_sqrt_dotH1NormSq U)
      (l2Norm_nonneg _) (by positivity)) (l2Norm_nonneg U)
  set C := 2 * μ + 3 * W + |β|; set a := Real.sqrt (dotH1NormSq U); set b := l2Norm U
  have hsq := sq_nonneg (Real.sqrt μ * a - (C / Real.sqrt μ) * b)
  have hexp : (Real.sqrt μ * a - (C / Real.sqrt μ) * b) ^ 2 =
      (Real.sqrt μ) ^ 2 * a ^ 2 - 2 * (C * a * b) + (C ^ 2 / (Real.sqrt μ) ^ 2) * b ^ 2 := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hμ)]; ring
  rw [hexp, Real.sq_sqrt (le_of_lt hμ), Real.sq_sqrt (dotH1NormSq_nonneg U), sq_l2Norm] at hsq
  have hdiv : C ^ 2 / μ * l2NormSq U = 2 * (C ^ 2 / (2 * μ) * l2NormSq U) := by ring
  linarith [mul_nonpos_of_nonpos_of_nonneg hα (l2NormSq_nonneg U),
    neg_le_abs (channelIntegral (fun z ↦ u s z * partX U z * U z)),
    neg_le_abs (channelIntegral (fun z ↦ partX U z * u s z * U z)),
    neg_le_abs (channelIntegral (fun z ↦ nonlocalT U z * u s z * partY U z)),
    le_abs_self (channelIntegral (fun z ↦ w s z * U z * partX U z)),
    neg_le_abs (β * l2Inner (nonlocalT U) U)]

private theorem eq_zero_on_channel_strip_of_l2NormSq_eq_zero {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hper : IsXPeriodic f) (hl2 : l2NormSq f = 0) :
    ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → f z = 0 := by
  have hsq_c : Continuous fun z ↦ f z ^ 2 := by fun_prop
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun z ↦ sq_nonneg (f z))
    (integrable_channelMeasure hsq_c.continuousOn)).mp
    (by rw [integral_channelMeasure_eq hsq_c.continuousOn, ← l2NormSq_def, hl2])
  rw [channelMeasure, Measure.prod_restrict] at hae
  have hsub_open : channelDomain ⊆ Ioc (0 : ℝ) (2 * π) ×ˢ Ioc (0 : ℝ) 1 :=
    channelDomain_def ▸ prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self
  have hopen : IsOpen channelDomain := channelDomain_def ▸ isOpen_Ioo.prod isOpen_Ioo
  have hEq_open := MeasureTheory.Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset hsub_open hae) hopen hsq_c.continuousOn continuousOn_const
  have hclos : closedChannelDomain ⊆ closure channelDomain := by
    rw [closedChannelDomain_def, channelDomain_def, closure_prod_eq,
      closure_Ioo (by positivity : (0 : ℝ) ≠ 2 * π), closure_Ioo zero_ne_one]
  have hEq_closed := hEq_open.of_subset_closure hsq_c.continuousOn continuousOn_const
    channelDomain_subset_closedChannelDomain hclos
  intro z hz
  have hper_z : Function.Periodic (fun x ↦ f (x, z.2)) (2 * π) :=
    fun x ↦ (isXPeriodic_iff.mp hper) x z.2
  obtain ⟨x', hx', hxeq⟩ := hper_z.exists_mem_Ico₀ (by positivity) z.1
  calc f z = f (x', z.2) := hxeq
    _ = 0 := sq_eq_zero_iff.mp (hEq_closed (mem_closedChannelDomain_iff.mpr
        ⟨⟨hx'.1, le_of_lt hx'.2⟩, hz⟩))

/-- Unconditional $L^2(\Omega)$ uniqueness directly from `IsAtmosphericWaveSolution`
(`main.tex`:359–366), requiring no auxiliary energy derivative or joint-regularity hypotheses. -/
theorem uniqueness_of_isAtmosphericWaveSolution {μ α β : ℝ} (hμ : 0 < μ) (hα : α ≤ 0)
    {u₀ : ℝ × ℝ → ℝ} {u w : ℝ → ℝ × ℝ → ℝ}
    (hu : IsAtmosphericWaveSolution μ α β u₀ u)
    (hw : IsAtmosphericWaveSolution μ α β u₀ w)
    {T : ℝ} (hT : 0 ≤ T)
    (hsmall : ∀ t ∈ Icc (0 : ℝ) T, linfNorm (u t) ≤ μ) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → u t z = w t z := by
  have hw_c : ContinuousOn (Function.uncurry w) (Icc (0 : ℝ) T ×ˢ closedChannelDomain) :=
    continuousOn_uncurry_sol_Icc hw
  obtain ⟨W, hW⟩ := ((isCompact_Icc.prod isCompact_closedChannelDomain).image_of_continuousOn
    hw_c.abs).bddAbove
  have hW_nn : 0 ≤ W :=
    le_trans (abs_nonneg (w 0 (0, 0))) (hW ⟨(0, (0, 0)), ⟨left_mem_Icc.mpr hT,
      mem_closedChannelDomain_iff.mpr ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, zero_le_one⟩⟩⟩, rfl⟩)
  have hW_bd : ∀ s ∈ Icc (0 : ℝ) T, linfNorm (w s) ≤ W := fun s hs ↦ by
    rw [linfNorm_def]; refine csSup_le (closedChannelDomain_nonempty.image (fun z ↦ |w s z|)) ?_
    rintro _ ⟨z, hz, rfl⟩; exact hW ⟨(s, z), ⟨hs, hz⟩, rfl⟩
  let U : ℝ → ℝ × ℝ → ℝ := fun s z ↦ u s z - w s z
  have hU_c : ContinuousOn (Function.uncurry U) (Icc (0 : ℝ) T ×ˢ closedChannelDomain) :=
    (continuousOn_uncurry_sol_Icc hu).fun_sub hw_c
  have hE_c := continuousOn_l2NormSq_Icc hU_c
  have hE'_c := (continuousOn_const (c := (2 : ℝ))).fun_mul
    (continuousOn_l2Inner_Icc (G := fun s z ↦ partT u s z - partT w s z) hU_c
      (hu.continuous_partT.continuousOn.fun_sub hw.continuous_partT.continuousOn))
  intro t ht
  have hl2_zero : l2NormSq (U t) = 0 := by
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht.2
    have hE_deriv : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt (fun τ ↦ l2NormSq (U τ))
        (2 * l2Inner (U s) (fun z ↦ partT u s z - partT w s z)) s := fun s hs ↦ by
      refine hasDerivAt_l2NormSq_channel (half_pos hs.1) (F := U)
        (F' := fun τ z ↦ partT u τ z - partT w τ z)
        ((continuousOn_uncurry_sol_cb hu hs.1).fun_sub (continuousOn_uncurry_sol_cb hw hs.1))
        (hu.continuous_partT.continuousOn.fun_sub hw.continuous_partT.continuousOn)
        fun τ hτ z _ ↦ ?_
      have hτ0 := closedBall_subset_Ici hs.1 (Metric.ball_subset_closedBall hτ)
      rw [partT_def, partT_def]
      exact (hu.timeDifferentiable z τ hτ0).hasDerivAt.sub
        (hw.timeDifferentiable z τ hτ0).hasDerivAt
    have hgron := l2_gronwall_with_diss_on_Icc (D := fun _ ↦ (0 : ℝ)) (c := 0) le_rfl
      (div_nonneg (sq_nonneg _) (le_of_lt hμ)) ht.1 (hE_c.mono hsub) hE_deriv (hE'_c.mono hsub)
      continuousOn_const (fun _ _ ↦ le_rfl) fun s hs ↦ by
        simpa using uniqueness_l2_deriv_bound hμ hα hW_nn hu hw hs.1 (hsmall s (hsub hs))
          (hW_bd s (hsub hs))
    have hU0 : l2NormSq (U 0) = 0 := by
      rw [show U 0 = fun _ ↦ (0 : ℝ) from by ext z; dsimp [U]; rw [hu.init z, hw.init z, sub_self],
        l2NormSq_zero]
    rw [hU0, zero_mul, add_zero, zero_mul] at hgron; exact le_antisymm hgron (l2NormSq_nonneg _)
  have hper_U : IsXPeriodic (U t) := by
    rw [isXPeriodic_iff]; intro x y; dsimp [U]
    rw [(isXPeriodic_iff.mp (hu.xPeriodic t ht.1)) x y,
      (isXPeriodic_iff.mp (hw.xPeriodic t ht.1)) x y]
  intro z hz
  have hz0 := eq_zero_on_channel_strip_of_l2NormSq_eq_zero
    ((hu.spatialSmooth t ht.1).continuous.sub (hw.spatialSmooth t ht.1).continuous)
    hper_U hl2_zero z hz
  dsimp [U] at hz0; linarith

/-- Unconditional $L^2(\Omega)$ uniqueness for $\beta = 0$ and $\|u_0\|_{L^\infty(\Omega)} \le \mu$
(`main.tex`:291, 359–366). -/
theorem uniqueness_of_isAtmosphericWaveSolution_beta_zero {μ α : ℝ} (hμ : 0 < μ) (hα : α ≤ 0)
    {u₀ : ℝ × ℝ → ℝ} {u w : ℝ → ℝ × ℝ → ℝ}
    (hu : IsAtmosphericWaveSolution μ α 0 u₀ u)
    (hw : IsAtmosphericWaveSolution μ α 0 u₀ w)
    (hsmall₀ : linfNorm u₀ ≤ μ) {T : ℝ} (hT : 0 ≤ T) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ z : ℝ × ℝ, z.2 ∈ Icc (0 : ℝ) 1 → u t z = w t z :=
  uniqueness_of_isAtmosphericWaveSolution hμ hα hu hw hT fun _ ht ↦
    le_trans (linfNorm_le_init_of_beta_zero (le_of_lt hμ) hα hu ht.1) hsmall₀

end Papers.arxiv_2401_09564
