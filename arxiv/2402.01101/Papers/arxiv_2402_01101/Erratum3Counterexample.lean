module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyan Wang, Huiting Chang, "Some Hardy
   and Rellich type inequalities for affine connections", arXiv:2402.01101 (v1),
   https://arxiv.org/abs/2402.01101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2402_01101.Euclidean3Model

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Source Erratum 3 Counterexample (`arXiv:2402.01101v1`)

Provides a formal, compiling Lean 4 disproof on Euclidean $3$-space $E_3 = \mathbb{R}^3$ equipped
with its standard flat Riemannian metric (`TauCeti.riemannianVolume 𝓘(ℝ, E3) E3`), punctured domain
$\Omega = \{x \in E_3 \mid 0 < \|x\|\}$, and smooth compactly supported test functions
$\phi_L(x) = x_0 \|x\|^{-1/2} f(\ln \|x\| / L) \in C^\infty_c(\Omega)$ for Erratum 3:

- **Erratum 3 (`07Sec2thm10` in the proof of `thm10(2)`, `main.tex:1364-1368`)**: the proof of
  `thm10(2)` under $C > 1$ applies `thm7(ii)` at $\alpha = 0$ to claim
  $$\frac{(C+1)^2}{4}\int_M \frac{|\nabla^D \phi|^2}{\rho^2} V^{\tau+\lambda-\mu}\,dv_g
  \leq \int_M (\Delta^D \phi)^2 V^{\tau+\mu-\lambda}\,dv_g.$$
  Because `(7 - C) / 3 < 0` requires $C > 7$, this intermediate inequality fails for $C = 2$ on
  $(E_3, g_{\mathrm{Euc}}, 1)$ (`λ = μ = 0`, `u = 0`, `ρ = ‖·‖`): the normalized ratio of the
  left-hand side to the right-hand side converges as $L \to +\infty$ to
  $\frac{9}{4} \cdot \frac{3}{4} = \frac{81}{48} > \frac{25}{48}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Laplacian Manifold Topology

noncomputable section

namespace Papers.arxiv_2402_01101

local instance instIsContMDiffRiemannianBundleE3Erratum3 :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)

local instance instIsContinuousRiemannianBundleE3Erratum3 :
    IsContinuousRiemannianBundle E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E3)) (n := ω)

private noncomputable def f3 (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t) * Real.smoothTransition (4 * (1 - t))

private lemma contDiff_f3 : ContDiff ℝ ∞ f3 :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma f3_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : f3 t = 0 := by
  simp [f3, Real.smoothTransition.zero_of_nonpos (show 4 * t ≤ 0 by linarith)]

private lemma f3_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : f3 t = 0 := by
  simp [f3, Real.smoothTransition.zero_of_nonpos (show 4 * (1 - t) ≤ 0 by linarith)]

private lemma f3_eq_one_of_mem {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 3 / 4) : f3 t = 1 := by
  have ha : 1 ≤ 4 * t := by linarith
  have hb : 1 ≤ 4 * (1 - t) := by linarith
  simp [f3, Real.smoothTransition.one_of_one_le ha, Real.smoothTransition.one_of_one_le hb]

private lemma contDiff_deriv_f3 : ContDiff ℝ 1 (deriv f3) :=
  ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp (contDiff_f3.of_le (by norm_cast))).2.2

private lemma continuous_deriv_f3 : Continuous (deriv f3) :=
  contDiff_deriv_f3.continuous

private lemma continuous_deriv_deriv_f3 : Continuous (deriv (deriv f3)) :=
  (contDiff_one_iff_deriv.mp contDiff_deriv_f3).2

private lemma continuous_eq_zero_of_Iio {k : ℝ → ℝ} {a : ℝ} (hk : Continuous k)
    (hz : ∀ t < a, k t = 0) {t : ℝ} (ht : t ≤ a) : k t = 0 := by
  rcases lt_or_eq_of_le ht with h | rfl
  · exact hz t h
  · exact (closure_minimal (s := Iio t) (fun _ hlt ↦ hz _ hlt)
      (isClosed_eq hk continuous_const)) (by rw [closure_Iio]; exact le_rfl)

private lemma continuous_eq_zero_of_Ioi {k : ℝ → ℝ} {a : ℝ} (hk : Continuous k)
    (hz : ∀ t, a < t → k t = 0) {t : ℝ} (ht : a ≤ t) : k t = 0 := by
  rcases lt_or_eq_of_le ht with h | rfl
  · exact hz t h
  · exact (closure_minimal (s := Ioi a) (fun _ hlt ↦ hz _ hlt)
      (isClosed_eq hk continuous_const)) (by rw [closure_Ioi]; exact le_rfl)

private noncomputable def h3 (L r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else r ^ (-1 / 2 : ℝ) * f3 (Real.log r / L)

private noncomputable def phi3 (L : ℝ) (x : E3) : ℝ :=
  x 0 * h3 L ‖x‖

private lemma h3_zero_of_le_one {L r : ℝ} (hL : 0 < L) (hr : r ≤ 1) : h3 L r = 0 := by
  by_cases hr0 : r ≤ 0
  · simp [h3, hr0]
  · have hrp : 0 < r := lt_of_not_ge hr0
    have hlt : Real.log r / L ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hrp.le hr) hL.le
    simp [h3, hr0, f3_zero_of_nonpos hlt]

private lemma h3_zero_of_exp_le {L r : ℝ} (hL : 0 < L) (hr : Real.exp L ≤ r) : h3 L r = 0 := by
  have hr0 : 0 < r := (Real.exp_pos L).trans_le hr
  have hge : 1 ≤ Real.log r / L := (one_le_div hL).mpr ((Real.le_log_iff_exp_le hr0).mpr hr)
  simp [h3, hr0.not_ge, f3_zero_of_one_le hge]

private lemma contDiff_h3 {L : ℝ} (hL : 0 < L) : ContDiff ℝ ∞ (h3 L) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases lt_or_ge r 1 with hr | hr
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr] with s hs
    exact h3_zero_of_le_one hL hs.le
  · have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hcd : ContDiffAt ℝ ∞ (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ) * f3 (Real.log s / L)) r :=
      (contDiffAt_id.rpow_const_of_ne hr0.ne').mul
        (contDiff_f3.contDiffAt.comp r ((Real.contDiffAt_log.mpr hr0.ne').div_const L))
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr0] with s hs
    simp [h3, hs.not_ge]

private lemma contDiff_deriv_h3 {L : ℝ} (hL : 0 < L) : ContDiff ℝ 1 (deriv (h3 L)) :=
  ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp ((contDiff_h3 hL).of_le (by norm_cast))).2.2

private lemma continuous_deriv_h3 {L : ℝ} (hL : 0 < L) : Continuous (deriv (h3 L)) :=
  (contDiff_deriv_h3 hL).continuous

private lemma continuous_deriv_deriv_h3 {L : ℝ} (hL : 0 < L) :
    Continuous (deriv (deriv (h3 L))) :=
  (contDiff_one_iff_deriv.mp (contDiff_deriv_h3 hL)).2

private lemma deriv_h3_zero_of_le_one {L r : ℝ} (hL : 0 < L) (hr : r ≤ 1) :
    deriv (h3 L) r = 0 := by
  refine continuous_eq_zero_of_Iio (continuous_deriv_h3 hL) (fun s hs ↦ ?_) hr
  have hev : h3 L =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hs] with y hy; exact h3_zero_of_le_one hL hy.le
  simp [hev.deriv_eq]

private lemma deriv_h3_zero_of_exp_le {L r : ℝ} (hL : 0 < L) (hr : Real.exp L ≤ r) :
    deriv (h3 L) r = 0 := by
  refine continuous_eq_zero_of_Ioi (continuous_deriv_h3 hL) (fun s hs ↦ ?_) hr
  have hev : h3 L =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hs] with y hy; exact h3_zero_of_exp_le hL hy.le
  simp [hev.deriv_eq]

private lemma deriv_deriv_h3_zero_of_le_one {L r : ℝ} (hL : 0 < L) (hr : r ≤ 1) :
    deriv (deriv (h3 L)) r = 0 := by
  refine continuous_eq_zero_of_Iio (continuous_deriv_deriv_h3 hL) (fun s hs ↦ ?_) hr
  have hev : deriv (h3 L) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hs] with y hy; exact deriv_h3_zero_of_le_one hL hy.le
  simp [hev.deriv_eq]

private lemma deriv_deriv_h3_zero_of_exp_le {L r : ℝ} (hL : 0 < L) (hr : Real.exp L ≤ r) :
    deriv (deriv (h3 L)) r = 0 := by
  refine continuous_eq_zero_of_Ioi (continuous_deriv_deriv_h3 hL) (fun s hs ↦ ?_) hr
  have hev : deriv (h3 L) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hs] with y hy; exact deriv_h3_zero_of_exp_le hL hy.le
  simp [hev.deriv_eq]

private lemma hasDerivAt_h3 {L r : ℝ} (_hL : 0 < L) (hr : 0 < r) :
    HasDerivAt (h3 L)
      (r ^ (-3 / 2 : ℝ) * (-1 / 2 * f3 (Real.log r / L) + L⁻¹ * deriv f3 (Real.log r / L))) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ)) ((-1 / 2 : ℝ) * r ^ (-3 / 2 : ℝ)) r := by
    simpa [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num] using
      (hasDerivAt_id r).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hr.ne')
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log s / L) (r⁻¹ / L) r :=
    (Real.hasDerivAt_log hr.ne').div_const L
  have hf : HasDerivAt (fun s : ℝ ↦ f3 (Real.log s / L))
      (deriv f3 (Real.log r / L) * (r⁻¹ / L)) r :=
    ((contDiff_f3.differentiable (by simp) _).hasDerivAt).comp r hlog
  have heq : h3 L =ᶠ[𝓝 r] fun s : ℝ ↦ s ^ (-1 / 2 : ℝ) * f3 (Real.log s / L) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs; simp [h3, hs.not_ge]
  have hpow : r ^ (-1 / 2 : ℝ) * r⁻¹ = r ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]; norm_num
  refine ((h1.fun_mul hf).congr_of_eventuallyEq heq).congr_deriv ?_
  calc (-1 / 2 : ℝ) * r ^ (-3 / 2 : ℝ) * f3 (Real.log r / L) +
        r ^ (-1 / 2 : ℝ) * (deriv f3 (Real.log r / L) * (r⁻¹ / L))
      = r ^ (-3 / 2 : ℝ) * (-1 / 2 * f3 (Real.log r / L)) +
          (r ^ (-1 / 2 : ℝ) * r⁻¹) * (L⁻¹ * deriv f3 (Real.log r / L)) := by ring
    _ = _ := by rw [hpow]; ring

private lemma deriv_h3_eq {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    deriv (h3 L) r =
      r ^ (-3 / 2 : ℝ) * (-1 / 2 * f3 (Real.log r / L) + L⁻¹ * deriv f3 (Real.log r / L)) :=
  (hasDerivAt_h3 hL hr).deriv

private lemma deriv_deriv_h3_eq {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    deriv (deriv (h3 L)) r = r ^ (-5 / 2 : ℝ) *
      (3 / 4 * f3 (Real.log r / L) - 2 * L⁻¹ * deriv f3 (Real.log r / L) +
        L⁻¹ ^ 2 * deriv (deriv f3) (Real.log r / L)) := by
  have hev : deriv (h3 L) =ᶠ[𝓝 r] fun s : ℝ ↦
      s ^ (-3 / 2 : ℝ) * (-1 / 2 * f3 (Real.log s / L) + L⁻¹ * deriv f3 (Real.log s / L)) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs; exact deriv_h3_eq hL hs
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (-3 / 2 : ℝ)) ((-3 / 2 : ℝ) * r ^ (-5 / 2 : ℝ)) r := by
    simpa [show (-3 / 2 : ℝ) - 1 = -5 / 2 by norm_num] using
      (hasDerivAt_id r).rpow_const (p := (-3 / 2 : ℝ)) (Or.inl hr.ne')
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log s / L) (r⁻¹ / L) r :=
    (Real.hasDerivAt_log hr.ne').div_const L
  have hf1 : HasDerivAt (fun s : ℝ ↦ f3 (Real.log s / L))
      (deriv f3 (Real.log r / L) * (r⁻¹ / L)) r :=
    ((contDiff_f3.differentiable (by simp) _).hasDerivAt).comp r hlog
  have hf2 : HasDerivAt (fun s : ℝ ↦ deriv f3 (Real.log s / L))
      (deriv (deriv f3) (Real.log r / L) * (r⁻¹ / L)) r :=
    ((contDiff_deriv_f3.differentiable one_ne_zero _).hasDerivAt).comp r hlog
  have hlin := (hf1.const_mul (-1 / 2 : ℝ)).add (hf2.const_mul L⁻¹)
  have hpow : r ^ (-3 / 2 : ℝ) * r⁻¹ = r ^ (-5 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one r, ← Real.rpow_add hr]; norm_num
  have hd := (h1.fun_mul hlin).congr_of_eventuallyEq hev
  rw [hd.deriv]
  calc (-3 / 2 : ℝ) * r ^ (-5 / 2 : ℝ) *
          (-1 / 2 * f3 (Real.log r / L) + L⁻¹ * deriv f3 (Real.log r / L)) +
        r ^ (-3 / 2 : ℝ) * ((-1 / 2 : ℝ) * (deriv f3 (Real.log r / L) * (r⁻¹ / L)) +
          L⁻¹ * (deriv (deriv f3) (Real.log r / L) * (r⁻¹ / L)))
      = r ^ (-5 / 2 : ℝ) * (3 / 4 * f3 (Real.log r / L) - 3 / 2 * L⁻¹ * deriv f3 (Real.log r / L)) +
          (r ^ (-3 / 2 : ℝ) * r⁻¹) * (-1 / 2 * L⁻¹ * deriv f3 (Real.log r / L) +
            L⁻¹ ^ 2 * deriv (deriv f3) (Real.log r / L)) := by ring
    _ = _ := by rw [hpow]; ring

private lemma contDiff_phi3 {L : ℝ} (hL : 0 < L) : ContDiff ℝ ∞ (phi3 L) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge ‖x‖ 1 with hx | hx
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    simp [phi3, h3_zero_of_le_one hL hy.le]
  · have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contDiffAt.mul
      ((contDiff_h3 hL).contDiffAt.comp x (contDiffAt_norm ℝ hx0))

private lemma phi3_props {L : ℝ} (hL : 0 < L) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (phi3 L) ∧
      HasCompactSupport (phi3 L) ∧
      tsupport (phi3 L) ⊆ {x : E3 | 0 < ‖x‖} := by
  have hsub : tsupport (phi3 L) ⊆ {x : E3 | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ Real.exp L} := by
    refine closure_minimal (fun x hx ↦ ?_) ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    by_contra hnot
    rw [Set.mem_ofPred_eq, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · exact hx (by simp [phi3, h3_zero_of_le_one hL h1.le])
    · exact hx (by simp [phi3, h3_zero_of_exp_le hL h2.le])
  refine ⟨contMDiff_iff_contDiff.mpr (contDiff_phi3 hL),
    (isCompact_closedBall (0 : E3) (Real.exp L)).of_isClosed_subset (isClosed_tsupport _)
      (hsub.trans fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.2),
    hsub.trans fun _ hx ↦ zero_lt_one.trans_le hx.1⟩

private noncomputable def e3e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma inner_e3e0 (v : E3) : inner ℝ e3e0 v = v 0 := by
  simp [e3e0, EuclideanSpace.inner_single_left]

private lemma norm_e3e0 : ‖e3e0‖ = 1 := by
  simp [e3e0]

private lemma hasGradientAt_coord0_e3 (x : E3) :
    HasGradientAt (fun y : E3 ↦ y 0) e3e0 x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, inner_e3e0]

private lemma gradient_coord0_e3 (x : E3) :
    gradient (fun y : E3 ↦ y 0) x = e3e0 :=
  (hasGradientAt_coord0_e3 x).gradient

private lemma laplacian_coord0_e3 (x : E3) :
    Δ (fun y : E3 ↦ y 0) x = 0 := by
  have hf : fderiv ℝ (fun y : E3 ↦ y 0) =
      fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ) :=
    funext fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.fderiv
  rw [TauCeti.laplacian_eq_traceL, hf]
  simp

private lemma norm_gradient_phi3_sq_div {L : ℝ} (hL : 0 < L) {x : E3} (hx : x ≠ 0) :
    let r : ℝ := ‖x‖
    ‖gradient (phi3 L) x‖ ^ 2 / r ^ 2 =
      h3 L r ^ 2 / r ^ 2 +
        x 0 ^ 2 * (2 * h3 L r * deriv (h3 L) r / r ^ 3 + deriv (h3 L) r ^ 2 / r ^ 2) := by
  intro r
  have hrp : 0 < r := norm_pos_iff.mpr hx
  have hnorm : HasGradientAt (fun y : E3 ↦ ‖y‖) (r⁻¹ • x) x := by
    have h := ((contDiffAt_norm (n := 1) ℝ hx).differentiableAt one_ne_zero).hasGradientAt
    rwa [gradient_norm_e3 hx] at h
  have hh3 : HasDerivAt (h3 L) (deriv (h3 L) r) r :=
    ((contDiff_h3 hL).differentiable (by simp) r).hasDerivAt
  have hrad : HasGradientAt (fun y : E3 ↦ h3 L ‖y‖) ((deriv (h3 L) r / r) • x) x := by
    simpa [Function.comp_def, smul_smul, div_eq_mul_inv] using hh3.comp_hasGradientAt hnorm
  have hprod : HasGradientAt (phi3 L) (h3 L r • e3e0 + (x 0 * deriv (h3 L) r / r) • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hmul := (hasGradientAt_coord0_e3 x).hasFDerivAt.mul hrad.hasFDerivAt
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      inner_add_left, real_inner_smul_left]
    ring
  rw [hprod.gradient, norm_add_sq_real, norm_smul, norm_smul, norm_e3e0, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, real_inner_smul_left, real_inner_smul_right, inner_e3e0,
    sq_abs, mul_pow, sq_abs]
  change (h3 L r ^ 2 + 2 * (h3 L r * (x 0 * deriv (h3 L) r / r * x 0)) +
    (x 0 * deriv (h3 L) r / r) ^ 2 * r ^ 2) / r ^ 2 = _
  field_simp [hrp.ne']
  ring

private lemma laplacian_phi3_eq {L : ℝ} (hL : 0 < L) {x : E3} (hx : x ≠ 0) :
    let r : ℝ := ‖x‖
    Δ (phi3 L) x = x 0 * (deriv (deriv (h3 L)) r + 4 * deriv (h3 L) r / r) := by
  intro r
  have hc1 : ContDiffAt ℝ 2 (fun y : E3 ↦ y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contDiffAt
  have hc2 : ContDiffAt ℝ 2 (fun y : E3 ↦ h3 L ‖y‖) x :=
    ((contDiff_h3 hL).contDiffAt.of_le (m := 2) (by simp)).comp x
      (contDiffAt_norm ℝ hx)
  have hmul := hc1.laplacian_fun_mul hc2
  rw [show phi3 L = fun y : E3 ↦ y 0 * h3 L ‖y‖ from rfl, hmul, laplacian_coord0_e3, mul_zero,
    add_zero, gradient_coord0_e3,
    gradient_radial_e3 hx ((contDiff_h3 hL).differentiable (by simp) _).hasDerivAt,
    laplacian_radial_e3 hx ((contDiff_h3 hL).contDiffAt.of_le (m := 2) (by simp)),
    real_inner_smul_right, inner_e3e0]
  change x 0 * (deriv (deriv (h3 L)) r + 2 * deriv (h3 L) r / r) +
    2 * (deriv (h3 L) r / r * x 0) = _
  ring

private noncomputable def g3GradA (L r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else h3 L r ^ 2 / r ^ 2

private noncomputable def g3GradB (L r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else 2 * h3 L r * deriv (h3 L) r / r ^ 3 + deriv (h3 L) r ^ 2 / r ^ 2

private noncomputable def g3LapB (L r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else (deriv (deriv (h3 L)) r + 4 * deriv (h3 L) r / r) ^ 2

private lemma continuous_g3GradA {L : ℝ} (hL : 0 < L) : Continuous (g3GradA L) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_or_ge r 1 with hr | hr
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) r).congr ?_
    filter_upwards [Iio_mem_nhds hr] with s hs
    by_cases hs0 : s ≤ 0 <;> simp [g3GradA, hs0, h3_zero_of_le_one hL hs.le]
  · have hrp : 0 < r := zero_lt_one.trans_le hr
    have hcont : ContinuousAt (fun s : ℝ ↦ h3 L s ^ 2 / s ^ 2) r :=
      ((contDiff_h3 hL).continuous.pow 2).continuousAt.div
        ((continuous_pow 2).continuousAt) (pow_ne_zero 2 hrp.ne')
    refine hcont.congr ?_
    filter_upwards [Ioi_mem_nhds hrp] with s hs
    simp [g3GradA, hs.not_ge]

private lemma continuous_g3GradB {L : ℝ} (hL : 0 < L) : Continuous (g3GradB L) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_or_ge r 1 with hr | hr
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) r).congr ?_
    filter_upwards [Iio_mem_nhds hr] with s hs
    by_cases hs0 : s ≤ 0
    · simp [g3GradB, hs0]
    · simp [g3GradB, hs0, h3_zero_of_le_one hL hs.le, deriv_h3_zero_of_le_one hL hs.le]
  · have hrp : 0 < r := zero_lt_one.trans_le hr
    have hd1 := continuous_deriv_h3 hL
    have hcont : ContinuousAt (fun s : ℝ ↦
        2 * h3 L s * deriv (h3 L) s / s ^ 3 + deriv (h3 L) s ^ 2 / s ^ 2) r :=
      ((((continuous_const.mul (contDiff_h3 hL).continuous).mul hd1).continuousAt).div
        (continuous_pow 3).continuousAt (pow_ne_zero 3 hrp.ne')).add
        ((hd1.pow 2).continuousAt.div (continuous_pow 2).continuousAt (pow_ne_zero 2 hrp.ne'))
    refine hcont.congr ?_
    filter_upwards [Ioi_mem_nhds hrp] with s hs
    simp [g3GradB, hs.not_ge]

private lemma continuous_g3LapB {L : ℝ} (hL : 0 < L) : Continuous (g3LapB L) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_or_ge r 1 with hr | hr
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) r).congr ?_
    filter_upwards [Iio_mem_nhds hr] with s hs
    by_cases hs0 : s ≤ 0
    · simp [g3LapB, hs0]
    · simp [g3LapB, hs0, deriv_h3_zero_of_le_one hL hs.le,
        deriv_deriv_h3_zero_of_le_one hL hs.le]
  · have hrp : 0 < r := zero_lt_one.trans_le hr
    have hcont : ContinuousAt
        (fun s : ℝ ↦ (deriv (deriv (h3 L)) s + 4 * deriv (h3 L) s / s) ^ 2) r :=
      ((continuous_deriv_deriv_h3 hL).continuousAt.add
        (((continuous_const.mul (continuous_deriv_h3 hL)).continuousAt).div
          continuousAt_id hrp.ne')).pow 2
    refine hcont.congr ?_
    filter_upwards [Ioi_mem_nhds hrp] with s hs
    simp [g3LapB, hs.not_ge]

private lemma g3_zero_of_le_one {L r : ℝ} (hL : 0 < L) (hr : r ≤ 1) :
    g3GradA L r = 0 ∧ g3GradB L r = 0 ∧ g3LapB L r = 0 := by
  by_cases hr0 : r ≤ 0
  · simp [g3GradA, g3GradB, g3LapB, hr0]
  · simp [g3GradA, g3GradB, g3LapB, hr0, h3_zero_of_le_one hL hr,
      deriv_h3_zero_of_le_one hL hr, deriv_deriv_h3_zero_of_le_one hL hr]

private lemma g3_zero_of_exp_le {L r : ℝ} (hL : 0 < L) (hr : Real.exp L ≤ r) :
    g3GradA L r = 0 ∧ g3GradB L r = 0 ∧ g3LapB L r = 0 := by
  have hrp : 0 < r := (Real.exp_pos L).trans_le hr
  simp [g3GradA, g3GradB, g3LapB, hrp.not_ge, h3_zero_of_exp_le hL hr,
    deriv_h3_zero_of_exp_le hL hr, deriv_deriv_h3_zero_of_exp_le hL hr]

private lemma affineGrad_phi3_norm_sq_div_eq {L : ℝ} (hL : 0 < L) (x : E3) :
    ‖affineGrad 𝓘(ℝ, E3) 0 0 (fun _ ↦ 0) (phi3 L) x‖ ^ 2 / ‖x‖ ^ 2 =
      g3GradA L ‖x‖ + x 0 ^ 2 * g3GradB L ‖x‖ := by
  rw [affineGrad_e3_norm_sq]
  norm_num only [sub_self, mul_zero, zero_mul, Real.exp_zero, one_mul]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [g3GradA, g3GradB]
  · have hrp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_gradient_phi3_sq_div hL hx]
    simp [g3GradA, g3GradB, hrp.not_ge]

private lemma affineLaplacian_phi3_sq_eq {L : ℝ} (hL : 0 < L) (x : E3) :
    affineLaplacian 𝓘(ℝ, E3) 0 0 (fun _ ↦ 0) (phi3 L) x ^ 2 = x 0 ^ 2 * g3LapB L ‖x‖ := by
  have hdiff : DifferentiableAt ℝ (gradient (phi3 L)) x :=
    (((contDiff_phi3 hL).of_le (by simp)).contDiffAt.gradient_right
      (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [affineLaplacian_e3_eq 0 0 hdiff]
  norm_num only [sub_self, mul_zero, zero_mul, Real.exp_zero, one_mul, add_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · have hφ0 : phi3 L =ᶠ[𝓝 (0 : E3)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E3) one_pos] with y hy
      simp [phi3, h3_zero_of_le_one hL (mem_ball_zero_iff.mp hy).le]
    have hg0 : fderiv ℝ (phi3 L) =ᶠ[𝓝 (0 : E3)] fun _ ↦ (0 : E3 →L[ℝ] ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E3) one_pos] with y hy
      have hy0 : phi3 L =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          (mem_ball_zero_iff.mp hy)] with z hz
        simp [phi3, h3_zero_of_le_one hL hz.le]
      simp [hy0.fderiv_eq]
    have hlap0 : Δ (phi3 L) 0 = 0 := by
      rw [TauCeti.laplacian_eq_traceL, hg0.fderiv_eq]; simp
    simp [hlap0, g3LapB]
  · have hrp : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [laplacian_phi3_eq hL hx, mul_pow]
    simp [g3LapB, hrp.not_ge]

private lemma integral_exp_mul_one_to_exp (L : ℝ) (hL : 0 < L) (F : ℝ → ℝ)
    (hF : Continuous F) :
    ∫ r in (1 : ℝ)..(Real.exp L), r⁻¹ * F (Real.log r / L) = L * ∫ t in (0 : ℝ)..1, F t := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (L * s)
  let f' : ℝ → ℝ := fun s ↦ L * Real.exp (L * s)
  let g : ℝ → ℝ := fun r ↦ r⁻¹ * F (Real.log r / L)
  have hf : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t _ ↦ by
    simpa [f, f', mul_comm L] using ((hasDerivAt_id t).const_mul L).exp
  have hf'_cont : ContinuousOn f' (uIcc (0 : ℝ) 1) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn
  have hg_cont : ContinuousOn g (f '' uIcc (0 : ℝ) 1) := by
    intro r hr
    rcases hr with ⟨s, _, rfl⟩
    exact ((continuousAt_id.inv₀ (Real.exp_pos _).ne').mul (hF.continuousAt.comp
      ((Real.continuousAt_log (Real.exp_pos _).ne').div_const L))).continuousWithinAt
  have hsub := intervalIntegral.integral_comp_mul_deriv' hf hf'_cont hg_cont
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = Real.exp L := by simp [f]
  rw [hf0, hf1] at hsub
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp [g, f, f']
  rw [Real.log_exp]
  field_simp [(Real.exp_pos _).ne', hL.ne']

private lemma erratum3_normalized_limits :
    let μ := TauCeti.riemannianVolume 𝓘(ℝ, E3) E3
    let A0 : ℝ := ∫ t in (0 : ℝ)..1, f3 t ^ 2
    0 < A0 ∧
      Filter.Tendsto (fun L : ℝ ↦ (L⁻¹ * e3VolConst⁻¹) *
        ∫ x : E3, ‖affineGrad 𝓘(ℝ, E3) 0 0 (fun _ ↦ 0) (phi3 L) x‖ ^ 2 / ‖x‖ ^ 2 ∂μ)
        Filter.atTop (𝓝 ((3 / 4 : ℝ) * A0)) ∧
      Filter.Tendsto (fun L : ℝ ↦ (L⁻¹ * e3VolConst⁻¹) *
        ∫ x : E3, affineLaplacian 𝓘(ℝ, E3) 0 0 (fun _ ↦ 0) (phi3 L) x ^ 2 ∂μ)
        Filter.atTop (𝓝 ((25 / 48 : ℝ) * A0)) := by
  intro μ A0
  have hA0_pos : 0 < A0 := by
    have hfi : IntervalIntegrable (fun t : ℝ ↦ f3 t ^ 2) volume 0 1 :=
      (contDiff_f3.continuous.pow 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hfi]
    refine ⟨zero_lt_one, ?_⟩
    have hsub : Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Function.support (fun t : ℝ ↦ f3 t ^ 2) ∩ Ioc 0 1 := by
      intro t ht
      refine ⟨?_, by constructor <;> linarith [ht.1, ht.2]⟩
      rw [Function.mem_support, f3_eq_one_of_mem ht.1.le ht.2.le]
      norm_num
    exact ((Measure.measure_Ioo_pos _).mpr (by norm_num)).trans_le (measure_mono hsub)
  let f0 := f3
  let f1 := deriv f3
  let f2 := deriv (deriv f3)
  let A1 : ℝ := ∫ t in (0 : ℝ)..1, f0 t * f1 t
  let A2 : ℝ := ∫ t in (0 : ℝ)..1, f1 t ^ 2
  let C1 : ℝ := ∫ t in (0 : ℝ)..1, (-(5 / 3 : ℝ) * f0 t * f1 t)
  let C2 : ℝ := ∫ t in (0 : ℝ)..1, ((4 / 3 : ℝ) * f1 t ^ 2 - (5 / 6 : ℝ) * f0 t * f2 t)
  let C3 : ℝ := ∫ t in (0 : ℝ)..1, ((4 / 3 : ℝ) * f1 t * f2 t)
  let C4 : ℝ := ∫ t in (0 : ℝ)..1, ((1 / 3 : ℝ) * f2 t ^ 2)
  have hf0 : Continuous f0 := contDiff_f3.continuous
  have hf1 : Continuous f1 := continuous_deriv_f3
  have hf2 : Continuous f2 := continuous_deriv_deriv_f3
  have hgrad_formula (L : ℝ) (hL : 0 < L) :
      (L⁻¹ * e3VolConst⁻¹) *
          ∫ x : E3, ‖affineGrad 𝓘(ℝ, E3) 0 0 (fun _ ↦ 0) (phi3 L) x‖ ^ 2 / ‖x‖ ^ 2 ∂μ =
        (3 / 4 : ℝ) * A0 + (1 / 3 : ℝ) * L⁻¹ * A1 + (1 / 3 : ℝ) * L⁻¹ ^ 2 * A2 := by
    have hμ : μ = volume := riemannianVolume_e3_eq_volume
    rw [hμ]
    have hcongr : ∫ x : E3, ‖affineGrad 𝓘(ℝ, E3) 0 0 (fun _ ↦ 0) (phi3 L) x‖ ^ 2 / ‖x‖ ^ 2
        ∂volume =
        ∫ x : E3, (g3GradA L ‖x‖ + x 0 ^ 2 * g3GradB L ‖x‖) ∂volume :=
      integral_congr_ae (Filter.Eventually.of_forall (affineGrad_phi3_norm_sq_div_eq hL))
    have hcsA : HasCompactSupport (fun x : E3 ↦ g3GradA L ‖x‖) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) (Real.exp L)) fun x hx ↦ ?_
      have hgt : Real.exp L < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      exact (g3_zero_of_exp_le hL hgt.le).1
    have hcsB : HasCompactSupport (fun x : E3 ↦ x 0 ^ 2 * g3GradB L ‖x‖) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) (Real.exp L)) fun x hx ↦ ?_
      have hgt : Real.exp L < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
      simp [(g3_zero_of_exp_le hL hgt.le).2.1]
    have hintA : Integrable (fun x : E3 ↦ g3GradA L ‖x‖) volume :=
      ((continuous_g3GradA hL).comp continuous_norm).integrable_of_hasCompactSupport hcsA
    have hintB : Integrable (fun x : E3 ↦ x 0 ^ 2 * g3GradB L ‖x‖) volume :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous.pow 2).mul
        ((continuous_g3GradB hL).comp continuous_norm)).integrable_of_hasCompactSupport hcsB
    have hR : (0 : ℝ) ≤ Real.exp L + 1 := by positivity
    have hradA : ∫ x : E3, g3GradA L ‖x‖ ∂volume =
        e3VolConst * ∫ r in (0 : ℝ)..(Real.exp L + 1), r ^ 2 * g3GradA L r :=
      integral_radial_e3 hR fun r hr ↦ (g3_zero_of_exp_le hL (by linarith)).1
    have hradB : ∫ x : E3, x 0 ^ 2 * g3GradB L ‖x‖ ∂volume =
        (1 / 3 : ℝ) * (e3VolConst *
          ∫ r in (0 : ℝ)..(Real.exp L + 1), r ^ 2 * (r ^ 2 * g3GradB L r)) := by
      rw [integral_coord0_sq_mul_radial (R := Real.exp L + 1) (continuous_g3GradB hL)
          fun r hr ↦ (g3_zero_of_exp_le hL (by linarith)).2.1,
        integral_radial_e3 (g := fun r ↦ r ^ 2 * g3GradB L r) hR
          fun r hr ↦ by simp [(g3_zero_of_exp_le hL (by linarith)).2.1]]
    have hiA : IntervalIntegrable (fun r : ℝ ↦ r ^ 2 * g3GradA L r) volume 0 (Real.exp L + 1) :=
      ((continuous_pow 2).mul (continuous_g3GradA hL)).intervalIntegrable _ _
    have hiB : IntervalIntegrable (fun r : ℝ ↦ (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * g3GradB L r)))
        volume 0 (Real.exp L + 1) :=
      (continuous_const.mul ((continuous_pow 2).mul
        ((continuous_pow 2).mul (continuous_g3GradB hL)))).intervalIntegrable _ _
    have hiA1 : IntervalIntegrable (fun r : ℝ ↦ r ^ 2 * g3GradA L r) volume 0 1 :=
      ((continuous_pow 2).mul (continuous_g3GradA hL)).intervalIntegrable _ _
    have hiA2 : IntervalIntegrable (fun r : ℝ ↦ r ^ 2 * g3GradA L r) volume 1 (Real.exp L) :=
      ((continuous_pow 2).mul (continuous_g3GradA hL)).intervalIntegrable _ _
    have hiA3 : IntervalIntegrable (fun r : ℝ ↦ r ^ 2 * g3GradA L r)
        volume (Real.exp L) (Real.exp L + 1) :=
      ((continuous_pow 2).mul (continuous_g3GradA hL)).intervalIntegrable _ _
    have hiB1 : IntervalIntegrable (fun r : ℝ ↦ (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * g3GradB L r)))
        volume 0 1 :=
      (continuous_const.mul ((continuous_pow 2).mul
        ((continuous_pow 2).mul (continuous_g3GradB hL)))).intervalIntegrable _ _
    have hiB2 : IntervalIntegrable (fun r : ℝ ↦ (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * g3GradB L r)))
        volume 1 (Real.exp L) :=
      (continuous_const.mul ((continuous_pow 2).mul
        ((continuous_pow 2).mul (continuous_g3GradB hL)))).intervalIntegrable _ _
    have hiB3 : IntervalIntegrable (fun r : ℝ ↦ (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * g3GradB L r)))
        volume (Real.exp L) (Real.exp L + 1) :=
      (continuous_const.mul ((continuous_pow 2).mul
        ((continuous_pow 2).mul (continuous_g3GradB hL)))).intervalIntegrable _ _
    have hzA1 : ∫ r in (0 : ℝ)..1, r ^ 2 * g3GradA L r = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
        simp [(g3_zero_of_le_one hL hr.2).1]
    have hzA3 : ∫ r in (Real.exp L)..(Real.exp L + 1), r ^ 2 * g3GradA L r = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
        simp [(g3_zero_of_exp_le hL hr.1.le).1]
    have hzB1 : ∫ r in (0 : ℝ)..1, (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * g3GradB L r)) = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
        simp [(g3_zero_of_le_one hL hr.2).2.1]
    have hzB3 : ∫ r in (Real.exp L)..(Real.exp L + 1),
        (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * g3GradB L r)) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
        simp [(g3_zero_of_exp_le hL hr.1.le).2.1]
    have hcombine : (∫ r in (1 : ℝ)..(Real.exp L), r ^ 2 * g3GradA L r) +
          ∫ r in (1 : ℝ)..(Real.exp L), (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * g3GradB L r)) =
        ∫ r in (1 : ℝ)..(Real.exp L), r⁻¹ * ((3 / 4 : ℝ) * f0 (Real.log r / L) ^ 2 +
          (1 / 3 : ℝ) * L⁻¹ * (f0 (Real.log r / L) * f1 (Real.log r / L)) +
          (1 / 3 : ℝ) * L⁻¹ ^ 2 * f1 (Real.log r / L) ^ 2) := by
      rw [← intervalIntegral.integral_add hiA2 hiB2]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (Real.one_le_exp hL.le)] at hr
      have hrp : 0 < r := zero_lt_one.trans_le hr.1
      have hp1 : (r ^ (-1 / 2 : ℝ)) ^ 2 = r⁻¹ := by
        rw [← Real.rpow_two, ← Real.rpow_mul hrp.le,
          show (-1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]
      have hp2 : r * r ^ (-1 / 2 : ℝ) * r ^ (-3 / 2 : ℝ) = r⁻¹ := by
        calc r * r ^ (-1 / 2 : ℝ) * r ^ (-3 / 2 : ℝ)
            = r ^ (1 : ℝ) * (r ^ (-1 / 2 : ℝ) * r ^ (-3 / 2 : ℝ)) := by
                rw [Real.rpow_one, mul_assoc]
          _ = r ^ ((1 : ℝ) + (-1 / 2 + -3 / 2)) := by
                rw [← Real.rpow_add hrp, ← Real.rpow_add hrp]
          _ = r⁻¹ := by
                rw [show (1 : ℝ) + (-1 / 2 + -3 / 2) = -1 by norm_num, Real.rpow_neg_one]
      have hp3 : r ^ 2 * (r ^ (-3 / 2 : ℝ)) ^ 2 = r⁻¹ := by
        rw [← Real.rpow_two (r ^ (-3 / 2 : ℝ)), ← Real.rpow_mul hrp.le,
          ← Real.rpow_natCast r 2, ← Real.rpow_add hrp,
          show ((2 : ℕ) : ℝ) + (-3 / 2 * 2) = -1 by norm_num, Real.rpow_neg_one]
      have hd1 := deriv_h3_eq hL hrp
      simp only [g3GradA, g3GradB, hrp.not_ge, ↓reduceIte, h3, hd1]
      let a : ℝ := f0 (Real.log r / L)
      let b : ℝ := L⁻¹ * f1 (Real.log r / L)
      calc r ^ 2 * ((r ^ (-1 / 2 : ℝ) * a) ^ 2 / r ^ 2) +
            (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 *
              (2 * (r ^ (-1 / 2 : ℝ) * a) * (r ^ (-3 / 2 : ℝ) * (-1 / 2 * a + b)) / r ^ 3 +
                (r ^ (-3 / 2 : ℝ) * (-1 / 2 * a + b)) ^ 2 / r ^ 2)))
          = (r ^ (-1 / 2 : ℝ)) ^ 2 * a ^ 2 +
              (2 / 3 : ℝ) * (r * r ^ (-1 / 2 : ℝ) * r ^ (-3 / 2 : ℝ)) *
                (a * (-1 / 2 * a + b)) +
              (1 / 3 : ℝ) * (r ^ 2 * (r ^ (-3 / 2 : ℝ)) ^ 2) * (-1 / 2 * a + b) ^ 2 := by
              have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hrp.ne'
              have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hrp.ne'
              field_simp [hr2, hr3]
              ring
        _ = _ := by rw [hp1, hp2, hp3]; dsimp [a, b]; ring
    have hsplitA : ∫ r in (0 : ℝ)..(Real.exp L + 1), r ^ 2 * g3GradA L r =
        ∫ r in (1 : ℝ)..(Real.exp L), r ^ 2 * g3GradA L r := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hiA1.trans hiA2) hiA3,
        ← intervalIntegral.integral_add_adjacent_intervals hiA1 hiA2,
        hzA1, hzA3, zero_add, add_zero]
    have hsplitB : (1 / 3 : ℝ) *
          ∫ r in (0 : ℝ)..(Real.exp L + 1), r ^ 2 * (r ^ 2 * g3GradB L r) =
        ∫ r in (1 : ℝ)..(Real.exp L), (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * g3GradB L r)) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add_adjacent_intervals (hiB1.trans hiB2) hiB3,
        ← intervalIntegral.integral_add_adjacent_intervals hiB1 hiB2,
        hzB1, hzB3, zero_add, add_zero]
    have h1d : ∫ r in (1 : ℝ)..(Real.exp L), r⁻¹ * ((3 / 4 : ℝ) * f0 (Real.log r / L) ^ 2 +
          (1 / 3 : ℝ) * L⁻¹ * (f0 (Real.log r / L) * f1 (Real.log r / L)) +
          (1 / 3 : ℝ) * L⁻¹ ^ 2 * f1 (Real.log r / L) ^ 2) =
        L * ((3 / 4 : ℝ) * A0 + (1 / 3 : ℝ) * L⁻¹ * A1 + (1 / 3 : ℝ) * L⁻¹ ^ 2 * A2) := by
      let F : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) * f0 t ^ 2 +
        (1 / 3 : ℝ) * L⁻¹ * (f0 t * f1 t) + (1 / 3 : ℝ) * L⁻¹ ^ 2 * f1 t ^ 2
      have hFc : Continuous F :=
        ((continuous_const.mul (hf0.pow 2)).add (continuous_const.mul (hf0.mul hf1))).add
          (continuous_const.mul (hf1.pow 2))
      have hev := integral_exp_mul_one_to_exp L hL F hFc
      dsimp only [F] at hev
      rw [hev]
      have h0i : IntervalIntegrable (fun t ↦ (3 / 4 : ℝ) * f0 t ^ 2) volume 0 1 :=
        (continuous_const.mul (hf0.pow 2)).intervalIntegrable _ _
      have h1i : IntervalIntegrable (fun t ↦ (1 / 3 : ℝ) * L⁻¹ * (f0 t * f1 t)) volume 0 1 :=
        (continuous_const.mul (hf0.mul hf1)).intervalIntegrable _ _
      have h2i : IntervalIntegrable (fun t ↦ (1 / 3 : ℝ) * L⁻¹ ^ 2 * f1 t ^ 2) volume 0 1 :=
        (continuous_const.mul (hf1.pow 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (h0i.add h1i) h2i,
        intervalIntegral.integral_add h0i h1i,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [hcongr, integral_add hintA hintB, hradA, hradB, ← mul_assoc (1 / 3 : ℝ) e3VolConst,
      mul_comm (1 / 3 : ℝ) e3VolConst, mul_assoc e3VolConst (1 / 3 : ℝ), ← mul_add,
      hsplitA, hsplitB, hcombine, h1d]
    have hLne : L ≠ 0 := hL.ne'
    have hEne : e3VolConst ≠ 0 := e3VolConst_pos.ne'
    field_simp
  have hlap_formula (L : ℝ) (hL : 0 < L) :
      (L⁻¹ * e3VolConst⁻¹) *
          ∫ x : E3, affineLaplacian 𝓘(ℝ, E3) 0 0 (fun _ ↦ 0) (phi3 L) x ^ 2 ∂μ =
        (25 / 48 : ℝ) * A0 + L⁻¹ * C1 + L⁻¹ ^ 2 * C2 + L⁻¹ ^ 3 * C3 + L⁻¹ ^ 4 * C4 := by
    have hμ : μ = volume := riemannianVolume_e3_eq_volume
    rw [hμ]
    have hcongr : ∫ x : E3, affineLaplacian 𝓘(ℝ, E3) 0 0 (fun _ ↦ 0) (phi3 L) x ^ 2 ∂volume =
        ∫ x : E3, x 0 ^ 2 * g3LapB L ‖x‖ ∂volume :=
      integral_congr_ae (Filter.Eventually.of_forall (affineLaplacian_phi3_sq_eq hL))
    have hR : (0 : ℝ) ≤ Real.exp L + 1 := by positivity
    have hrad : ∫ x : E3, x 0 ^ 2 * g3LapB L ‖x‖ ∂volume =
        (1 / 3 : ℝ) * (e3VolConst *
          ∫ r in (0 : ℝ)..(Real.exp L + 1), r ^ 2 * (r ^ 2 * g3LapB L r)) := by
      rw [integral_coord0_sq_mul_radial (R := Real.exp L + 1) (continuous_g3LapB hL)
          fun r hr ↦ (g3_zero_of_exp_le hL (by linarith)).2.2,
        integral_radial_e3 (g := fun r ↦ r ^ 2 * g3LapB L r) hR
          fun r hr ↦ by simp [(g3_zero_of_exp_le hL (by linarith)).2.2]]
    have hi1 : IntervalIntegrable (fun r : ℝ ↦ (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * g3LapB L r)))
        volume 0 1 :=
      (continuous_const.mul ((continuous_pow 2).mul
        ((continuous_pow 2).mul (continuous_g3LapB hL)))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun r : ℝ ↦ (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * g3LapB L r)))
        volume 1 (Real.exp L) :=
      (continuous_const.mul ((continuous_pow 2).mul
        ((continuous_pow 2).mul (continuous_g3LapB hL)))).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun r : ℝ ↦ (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * g3LapB L r)))
        volume (Real.exp L) (Real.exp L + 1) :=
      (continuous_const.mul ((continuous_pow 2).mul
        ((continuous_pow 2).mul (continuous_g3LapB hL)))).intervalIntegrable _ _
    have hz1 : ∫ r in (0 : ℝ)..1, (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * g3LapB L r)) = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
        simp [(g3_zero_of_le_one hL hr.2).2.2]
    have hz3 : ∫ r in (Real.exp L)..(Real.exp L + 1),
        (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * g3LapB L r)) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
        simp [(g3_zero_of_exp_le hL hr.1.le).2.2]
    have hsplit : (1 / 3 : ℝ) *
          ∫ r in (0 : ℝ)..(Real.exp L + 1), r ^ 2 * (r ^ 2 * g3LapB L r) =
        ∫ r in (1 : ℝ)..(Real.exp L), (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * g3LapB L r)) := by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
        ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hz1, hz3, zero_add, add_zero]
    let Q (t : ℝ) : ℝ :=
      (25 / 48 : ℝ) * f0 t ^ 2 +
        L⁻¹ * (-(5 / 3 : ℝ) * f0 t * f1 t) +
        L⁻¹ ^ 2 * ((4 / 3 : ℝ) * f1 t ^ 2 - (5 / 6 : ℝ) * f0 t * f2 t) +
        L⁻¹ ^ 3 * ((4 / 3 : ℝ) * f1 t * f2 t) +
        L⁻¹ ^ 4 * ((1 / 3 : ℝ) * f2 t ^ 2)
    have hcombine : ∫ r in (1 : ℝ)..(Real.exp L), (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * g3LapB L r)) =
        ∫ r in (1 : ℝ)..(Real.exp L), r⁻¹ * Q (Real.log r / L) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le (Real.one_le_exp hL.le)] at hr
      have hrp : 0 < r := zero_lt_one.trans_le hr.1
      have hrinv : r⁻¹ * r ^ (-3 / 2 : ℝ) = r ^ (-5 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one r, ← Real.rpow_add hrp]; norm_num
      have hp4 : r ^ 4 * (r ^ (-5 / 2 : ℝ)) ^ 2 = r⁻¹ := by
        rw [← Real.rpow_two (r ^ (-5 / 2 : ℝ)), ← Real.rpow_mul hrp.le,
          ← Real.rpow_natCast r 4, ← Real.rpow_add hrp,
          show ((4 : ℕ) : ℝ) + (-5 / 2 * 2) = -1 by norm_num, Real.rpow_neg_one]
      have hd1 := deriv_h3_eq hL hrp
      have hd2 := deriv_deriv_h3_eq hL hrp
      have hlin : deriv (deriv (h3 L)) r + 4 * deriv (h3 L) r / r =
          r ^ (-5 / 2 : ℝ) * (-5 / 4 * f0 (Real.log r / L) +
            2 * L⁻¹ * f1 (Real.log r / L) + L⁻¹ ^ 2 * f2 (Real.log r / L)) := by
        rw [hd1, hd2,
          show 4 * (r ^ (-3 / 2 : ℝ) * (-1 / 2 * f0 (Real.log r / L) +
              L⁻¹ * f1 (Real.log r / L))) / r =
            (r⁻¹ * r ^ (-3 / 2 : ℝ)) * (4 * (-1 / 2 * f0 (Real.log r / L) +
              L⁻¹ * f1 (Real.log r / L))) by ring,
          hrinv]
        change r ^ (-5 / 2 : ℝ) * (3 / 4 * f0 (Real.log r / L) - 2 * L⁻¹ * f1 (Real.log r / L) +
            L⁻¹ ^ 2 * f2 (Real.log r / L)) + _ = _
        ring
      simp only [g3LapB, hrp.not_ge, ↓reduceIte, Q]
      calc (1 / 3 : ℝ) * (r ^ 2 * (r ^ 2 * (deriv (deriv (h3 L)) r + 4 * deriv (h3 L) r / r) ^ 2))
          = (1 / 3 : ℝ) * r ^ 4 * (deriv (deriv (h3 L)) r + 4 * deriv (h3 L) r / r) ^ 2 := by ring
        _ = (1 / 3 : ℝ) * r ^ 4 * ((r ^ (-5 / 2 : ℝ)) ^ 2 * (-5 / 4 * f0 (Real.log r / L) +
              2 * L⁻¹ * f1 (Real.log r / L) + L⁻¹ ^ 2 * f2 (Real.log r / L)) ^ 2) := by
              rw [hlin, mul_pow]
        _ = (r ^ 4 * (r ^ (-5 / 2 : ℝ)) ^ 2) * ((1 / 3 : ℝ) * (-5 / 4 * f0 (Real.log r / L) +
              2 * L⁻¹ * f1 (Real.log r / L) + L⁻¹ ^ 2 * f2 (Real.log r / L)) ^ 2) := by ring
        _ = _ := by rw [hp4]; ring
    have hQc : Continuous Q :=
      ((((continuous_const.mul (hf0.pow 2)).add
        (continuous_const.mul ((continuous_const.mul hf0).mul hf1))).add
        (continuous_const.mul
          ((continuous_const.mul (hf1.pow 2)).sub ((continuous_const.mul hf0).mul hf2)))).add
        (continuous_const.mul ((continuous_const.mul hf1).mul hf2))).add
        (continuous_const.mul (continuous_const.mul (hf2.pow 2)))
    have h1d := integral_exp_mul_one_to_exp L hL Q hQc
    have jq0 : IntervalIntegrable (fun t ↦ (25 / 48 : ℝ) * f0 t ^ 2) volume 0 1 :=
      (continuous_const.mul (hf0.pow 2)).intervalIntegrable _ _
    have jq1 : IntervalIntegrable (fun t ↦ L⁻¹ * (-(5 / 3 : ℝ) * f0 t * f1 t)) volume 0 1 :=
      (continuous_const.mul ((continuous_const.mul hf0).mul hf1)).intervalIntegrable _ _
    have jq2 : IntervalIntegrable
        (fun t ↦ L⁻¹ ^ 2 * ((4 / 3 : ℝ) * f1 t ^ 2 - (5 / 6 : ℝ) * f0 t * f2 t)) volume 0 1 :=
      (continuous_const.mul
        ((continuous_const.mul (hf1.pow 2)).sub
          ((continuous_const.mul hf0).mul hf2))).intervalIntegrable _ _
    have jq3 : IntervalIntegrable (fun t ↦ L⁻¹ ^ 3 * ((4 / 3 : ℝ) * f1 t * f2 t)) volume 0 1 :=
      (continuous_const.mul ((continuous_const.mul hf1).mul hf2)).intervalIntegrable _ _
    have jq4 : IntervalIntegrable (fun t ↦ L⁻¹ ^ 4 * ((1 / 3 : ℝ) * f2 t ^ 2)) volume 0 1 :=
      (continuous_const.mul (continuous_const.mul (hf2.pow 2))).intervalIntegrable _ _
    have hQint : ∫ t in (0 : ℝ)..1, Q t =
        (25 / 48 : ℝ) * A0 + L⁻¹ * C1 + L⁻¹ ^ 2 * C2 + L⁻¹ ^ 3 * C3 + L⁻¹ ^ 4 * C4 := by
      dsimp only [Q]
      rw [intervalIntegral.integral_add (((jq0.add jq1).add jq2).add jq3) jq4,
        intervalIntegral.integral_add ((jq0.add jq1).add jq2) jq3,
        intervalIntegral.integral_add (jq0.add jq1) jq2,
        intervalIntegral.integral_add jq0 jq1,
        intervalIntegral.integral_const_mul (25 / 48 : ℝ),
        intervalIntegral.integral_const_mul L⁻¹,
        intervalIntegral.integral_const_mul (L⁻¹ ^ 2),
        intervalIntegral.integral_const_mul (L⁻¹ ^ 3),
        intervalIntegral.integral_const_mul (L⁻¹ ^ 4)]
    rw [hcongr, hrad, ← mul_assoc (1 / 3 : ℝ) e3VolConst, mul_comm (1 / 3 : ℝ) e3VolConst,
      mul_assoc e3VolConst (1 / 3 : ℝ), hsplit, hcombine, h1d, hQint]
    have hLne : L ≠ 0 := hL.ne'
    have hEne : e3VolConst ≠ 0 := e3VolConst_pos.ne'
    field_simp
  refine ⟨hA0_pos, ?_, ?_⟩
  · have htend : Filter.Tendsto
        (fun L : ℝ ↦ (3 / 4 : ℝ) * A0 + (1 / 3 : ℝ) * L⁻¹ * A1 + (1 / 3 : ℝ) * L⁻¹ ^ 2 * A2)
        Filter.atTop
        (𝓝 ((3 / 4 : ℝ) * A0 + (1 / 3 : ℝ) * 0 * A1 + (1 / 3 : ℝ) * 0 ^ 2 * A2)) :=
      (tendsto_const_nhds.add ((tendsto_const_nhds.mul tendsto_inv_atTop_zero).mul
        tendsto_const_nhds)).add
        ((tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow 2)).mul tendsto_const_nhds)
    rw [show (3 / 4 : ℝ) * A0 + (1 / 3 : ℝ) * 0 * A1 + (1 / 3 : ℝ) * 0 ^ 2 * A2 =
        (3 / 4 : ℝ) * A0 by norm_num] at htend
    refine htend.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
    exact (hgrad_formula L hL).symm
  · have htend : Filter.Tendsto
        (fun L : ℝ ↦ (25 / 48 : ℝ) * A0 + L⁻¹ * C1 + L⁻¹ ^ 2 * C2 + L⁻¹ ^ 3 * C3 + L⁻¹ ^ 4 * C4)
        Filter.atTop
        (𝓝 ((25 / 48 : ℝ) * A0 + 0 * C1 + 0 ^ 2 * C2 + 0 ^ 3 * C3 + 0 ^ 4 * C4)) :=
      (((tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul tendsto_const_nhds)).add
        ((tendsto_inv_atTop_zero.pow 2).mul tendsto_const_nhds)).add
        ((tendsto_inv_atTop_zero.pow 3).mul tendsto_const_nhds)).add
        ((tendsto_inv_atTop_zero.pow 4).mul tendsto_const_nhds)
    rw [show (25 / 48 : ℝ) * A0 + 0 * C1 + 0 ^ 2 * C2 + 0 ^ 3 * C3 + 0 ^ 4 * C4 =
        (25 / 48 : ℝ) * A0 by norm_num] at htend
    refine htend.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with L hL
    exact (hlap_formula L hL).symm

/-- **Erratum 3 counterexample (`07Sec2thm10` in proof of `thm10(2)`, `main.tex:1364-1368`)**:
for `lam = 0`, `mu = 0`, `u = 0`, `ρ = ‖·‖`, `C = 2` on `E3 = ℝ³` with `Ω = {x : E3 | 0 < ‖x‖}`,
all standing hypotheses and `1 < C` hold (`|∇^D ρ| = 1`, `Δ^D ρ ≥ (C/ρ) V^{λ-μ}`), yet there
exists a smooth compactly supported test function `φ ∈ C^∞_c(Ω)` for which the intermediate
Rellich-type inequality `07Sec2thm10` fails strictly. -/
theorem eq_07Sec2thm10_counterexample_on_euclidean3 :
    let I := 𝓘(ℝ, E3)
    let Ω : Set E3 := {x : E3 | 0 < ‖x‖}
    let u : E3 → ℝ := fun _ ↦ 0
    let ρ : E3 → ℝ := fun x ↦ ‖x‖
    let lam : ℝ := 0
    let mu : ℝ := 0
    let C : ℝ := 2
    (1 < C ∧ 0 < C) ∧
      ContMDiff I 𝓘(ℝ) ∞ u ∧ ContMDiffOn I 𝓘(ℝ) ∞ ρ Ω ∧
      (∀ x, 0 ≤ ρ x) ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
      (∀ x ∈ Ω, ‖affineGrad I lam mu u ρ x‖ = 1) ∧
      IsWeakAffineLaplacianGe I lam mu u ρ
        (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω ∧
      ∃ φ : E3 → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
        ∫ x, affineLaplacian I lam mu u φ x ^ 2 *
            Real.exp ((affineTau E3 lam mu + mu - lam) * u x)
            ∂TauCeti.riemannianVolume I E3 <
          ((C + 1) ^ 2 / 4) *
            ∫ x, ‖affineGrad I lam mu u φ x‖ ^ 2 / ρ x ^ 2 *
              Real.exp ((affineTau E3 lam mu + lam - mu) * u x)
              ∂TauCeti.riemannianVolume I E3 := by
  intro I Ω u ρ lam mu C
  obtain ⟨hu, hρ, hρnn, hρpos, hgrad1, _, _, hΔ⟩ := rho_scale_witness 0 0 0
  have hρ_eq : (fun x : E3 ↦ Real.exp ((0 - 0) * 0) * ‖x‖) = ρ := by ext x; simp [ρ]
  rw [hρ_eq] at hρ hρnn hρpos hgrad1 hΔ
  refine ⟨⟨by norm_num, by norm_num⟩, hu, hρ, hρnn, hρpos, hgrad1, hΔ, ?_⟩
  obtain ⟨hA0_pos, hG_lim, hL_lim⟩ := erratum3_normalized_limits
  have hgap : (25 / 48 : ℝ) * (∫ t in (0 : ℝ)..1, f3 t ^ 2) <
      (9 / 4 : ℝ) * ((3 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, f3 t ^ 2) := by
    linarith
  have hdiff := ((hG_lim.const_mul (9 / 4 : ℝ)).sub hL_lim).eventually
    (lt_mem_nhds (sub_pos.mpr hgap))
  obtain ⟨L, hstrict, hL_pos⟩ :=
    (hdiff.and (Filter.eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨hφ, hφc, hφsupp⟩ := phi3_props hL_pos
  refine ⟨phi3 L, hφ, hφc, hφsupp, ?_⟩
  have hpos_scale : 0 < L⁻¹ * e3VolConst⁻¹ :=
    mul_pos (inv_pos.mpr hL_pos) (inv_pos.mpr e3VolConst_pos)
  have hstrict' : 0 < (L⁻¹ * e3VolConst⁻¹) *
      ((9 / 4 : ℝ) * ∫ x : E3, ‖affineGrad I 0 0 (fun _ ↦ 0) (phi3 L) x‖ ^ 2 / ‖x‖ ^ 2
          ∂TauCeti.riemannianVolume I E3 -
        ∫ x : E3, affineLaplacian I 0 0 (fun _ ↦ 0) (phi3 L) x ^ 2
          ∂TauCeti.riemannianVolume I E3) := by
    linarith
  have hpos_diff := pos_of_mul_pos_right hstrict' hpos_scale.le
  have hconst : ((2 : ℝ) + 1) ^ 2 / 4 = 9 / 4 := by norm_num
  dsimp only [u, ρ, lam, mu, C]
  rw [hconst]
  simpa only [mul_zero, Real.exp_zero, mul_one] using sub_pos.mp hpos_diff

/-- The unrestricted `C > 1` statement of the intermediate step `07Sec2thm10`
(`main.tex:1364-1368`) in the proof of `thm10(2)` is false. -/
theorem eq_07Sec2thm10_unrestricted_C_false :
    ¬ (∀ (lam mu C : ℝ) {Ω : Set E3}, IsOpen Ω →
      ∀ {u ρ φ : E3 → ℝ}, 1 < C →
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ u → ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ) ∞ ρ Ω →
      (∀ x, 0 ≤ ρ x) → (∀ x ∈ Ω, 0 < ρ x) →
      (∀ x ∈ Ω, ‖affineGrad 𝓘(ℝ, E3) lam mu u ρ x‖ = 1) →
      IsWeakAffineLaplacianGe 𝓘(ℝ, E3) lam mu u ρ
        (fun x ↦ C / ρ x * Real.exp ((lam - mu) * u x)) Ω →
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ((C + 1) ^ 2 / 4) *
          ∫ x, ‖affineGrad 𝓘(ℝ, E3) lam mu u φ x‖ ^ 2 / ρ x ^ 2 *
            Real.exp ((affineTau E3 lam mu + lam - mu) * u x)
            ∂TauCeti.riemannianVolume 𝓘(ℝ, E3) E3 ≤
        ∫ x, affineLaplacian 𝓘(ℝ, E3) lam mu u φ x ^ 2 *
            Real.exp ((affineTau E3 lam mu + mu - lam) * u x)
            ∂TauCeti.riemannianVolume 𝓘(ℝ, E3) E3) := by
  intro hall
  obtain ⟨⟨hC, _⟩, hu, hρ, hρnn, hρpos, hgrad1, hΔ, φ, hφ, hφc, hφsupp, hlt⟩ :=
    eq_07Sec2thm10_counterexample_on_euclidean3
  exact (not_le_of_gt hlt)
    (hall 0 0 2 isOpen_omega3 (φ := φ) hC hu hρ hρnn hρpos hgrad1 hΔ hφ hφc hφsupp)

end Papers.arxiv_2402_01101

end
