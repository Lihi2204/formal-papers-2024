module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Angelani, Alessandro De Gregorio,
   Roberto Garra, "Generalized time-fractional kinetic-type equations with multiple parameters",
   arXiv:2410.10608 (v1), https://arxiv.org/abs/2410.10608. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10608.Defs
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine

import Papers.arxiv_2410_10608.KineticEquation
import Papers.arxiv_2410_10608.LaplaceFourier
import PaperLib.Analysis.Asymptotics.RegularVariation
import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood
import PaperLib.Analysis.FoxWright.Subordination
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Special Cases: Generalized Telegraph MSD, Higher-Order Diffusion, and Fractional Integrals

Formalizes Section 4 of Angelani, De Gregorio, and Garra (`arXiv:2410.10608v1`) under standard
Lean axioms:

- **Section 4.1 (Generalized telegraph equation and mean-square displacement)**:
  strict inclusion $(0, 1)^2 \subsetneq \mathrm{cbfRegion}$, exact Laplace-domain mean-square
  displacement $\tilde{r^2}(s) = -\partial_k^2 \hat{\tilde{P}}(0, s) =
  \frac{2v^2}{s^{\eta+1}(s^\epsilon + \alpha)}$ (`r2s`), exact time-domain Laplace transform
  $\mathcal{L}[2v^2 t^{\eta+\epsilon} E_{\epsilon, 1+\eta+\epsilon}(-\alpha t^\epsilon)](s) =
  \tilde{r^2}(s)$ for all $s > 0$ (`r2t`), long-time regime
  $r^2(t) \sim \frac{2v^2}{\alpha \Gamma(\eta + 1)} t^\eta$ as $t \to \infty$ (subdiffusion for
  $0 < \eta < 1$, superdiffusion for $1 < \eta < 2$), and short-time regime
  $r^2(t) \sim \frac{2v^2}{\Gamma(1 + \eta + \epsilon)} t^{\eta + \epsilon}$ as $t \to 0^+$.
- **Section 4.2 (Diffusive equations involving higher-order time derivatives)**:
  specialization $\alpha = 0, \eta + \epsilon = 3$ yielding $\hat{\tilde{P}}(k, s) =
  \frac{s^2}{s^3 + v^2 k^2}$ (`3pks`), inverse Fourier transform
  $\tilde{P}(x, s) = \frac{s^{1/2}}{2v}\exp(-|x| s^{3/2}/v)$ and failure of complete monotonicity,
  exact partial fraction decomposition $\hat{\tilde{P}} = \frac{1}{3}(\hat{\tilde{P}}_1 +
  \hat{\tilde{P}}_2)$, ODE identities for $\hat{P}_1(k, t) = \exp(-|vk|^{2/3} t)$, and third-order
  heat equation elimination from the generalized Cattaneo law (`ca`).
- **Section 4.3 (Fractional integral equation $\eta < 0$)**:
  setting $\eta = -\beta$ ($0 < \beta < \epsilon$), Caputo–Riemann–Liouville identity
  $I^{1+\beta} \partial_t P = I^\beta P - P(0) \frac{t^\beta}{\Gamma(1+\beta)}$, Laplace–Fourier
  equivalence (`gfi` $\leftrightarrow$ `Pksn`), spatial Fourier duality (`Pxsn` $\leftrightarrow$
  `Pksn`), non-monotonicity of $\tilde{P}(x, s)$ for $x \ne 0$, and long-time return
  $\lim_{s \to 0^+} s \hat{\tilde{P}}(k, s) = 1$ ($\delta(x)$ limit).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_10608

open Asymptotics Complex Filter MeasureTheory Set Topology
open scoped FourierTransform Real

/-! ### Section 4.1: Generalized Telegraph Equation and Mean-Square Displacement -/

/-- The unit parameter square $(0, 1)^2$ is strictly contained in `cbfRegion`. -/
theorem unit_square_ssubset_cbfRegion :
    (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ⊂ cbfRegion := by
  refine ⟨fun p hp ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_prod, mem_Ioo, mem_Ioo] at hp
    rw [mem_cbfRegion]
    refine ⟨hp.1.1, by linarith [hp.1.2], hp.2.1, ?_⟩
    rw [lt_min_iff]
    exact ⟨hp.2.2, by linarith [hp.1.2, hp.2.2]⟩
  · have hmem : ((3 : ℝ) / 2, (1 : ℝ) / 4) ∈ cbfRegion := by
      rw [mem_cbfRegion]
      norm_num
    have hnot := hsub hmem
    rw [mem_prod, mem_Ioo] at hnot
    linarith [hnot.1.2]

/-- **Mean-square displacement in the Laplace domain (`r2s`)**: for all $\alpha \ge 0$ and $s > 0$,
$$-\left.\frac{\partial^2 \hat{\tilde{P}}}{\partial k^2}(k, s)\right|_{k=0} =
\frac{2 v^2}{s^{\eta + 1}(s^\epsilon + \alpha)} =
\mathrm{msdLaplace}(v, \alpha, \eta, \epsilon, s).$$ -/
theorem neg_iteratedDeriv_two_pHatTilde_zero {v α η ε s : ℝ} (hα : 0 ≤ α) (hs : 0 < s) :
    -(iteratedDeriv 2 (fun k ↦ pHatTilde v α η ε k s) 0) = msdLaplace v α η ε s := by
  let A : ℝ := s ^ (η - 1) * (s ^ ε + α)
  let B : ℝ := s ^ η * (s ^ ε + α)
  have _hs_pos : ∀ r : ℝ, 0 < s ^ r := fun r ↦ Real.rpow_pos_of_pos hs r
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hden_ne : ∀ k : ℝ, B + v ^ 2 * k ^ 2 ≠ 0 := fun k ↦ by positivity
  have h1 : deriv (fun k : ℝ ↦ A / (B + v ^ 2 * k ^ 2)) =
      fun k : ℝ ↦ -(2 * A * v ^ 2 * k) / (B + v ^ 2 * k ^ 2) ^ 2 := by
    ext k
    have hd_den : HasDerivAt (fun x : ℝ ↦ B + v ^ 2 * x ^ 2) (2 * v ^ 2 * k) k := by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * k) k := by
        simpa using hasDerivAt_pow 2 k
      exact (hasDerivAt_const k B).add (hsq.const_mul (v ^ 2)) |>.congr_deriv (by ring)
    have hd := (hasDerivAt_const k A).div hd_den (hden_ne k)
    refine hd.deriv.trans ?_
    ring
  have hd2_at0 : HasDerivAt (fun k : ℝ ↦ -(2 * A * v ^ 2 * k) / (B + v ^ 2 * k ^ 2) ^ 2)
      (-(2 * A * v ^ 2) / B ^ 2) 0 := by
    have hnum : HasDerivAt (fun k : ℝ ↦ -(2 * A * v ^ 2 * k)) (-(2 * A * v ^ 2)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-(2 * A * v ^ 2)))
    have hden_sq : HasDerivAt (fun k : ℝ ↦ (B + v ^ 2 * k ^ 2) ^ 2) 0 0 := by
      have hd_den : HasDerivAt (fun x : ℝ ↦ B + v ^ 2 * x ^ 2) 0 0 := by
        have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) 0 0 := by
          simpa using hasDerivAt_pow 2 (0 : ℝ)
        exact (hasDerivAt_const (0 : ℝ) B).add (hsq.const_mul (v ^ 2)) |>.congr_deriv (by ring)
      have hpow := hd_den.fun_pow 2
      simpa using hpow
    have hd := hnum.fun_div hden_sq (by positivity : (B + v ^ 2 * (0 : ℝ) ^ 2) ^ 2 ≠ 0)
    refine hd.congr_deriv ?_
    rw [show -(2 * A * v ^ 2) * (B + v ^ 2 * (0 : ℝ) ^ 2) ^ 2 -
        -(2 * A * v ^ 2 * (0 : ℝ)) * 0 = -(2 * A * v ^ 2) * B ^ 2 by ring,
      show ((B + v ^ 2 * (0 : ℝ) ^ 2) ^ 2) ^ 2 = B ^ 2 * B ^ 2 by ring]
    field_simp [hB_pos.ne']
  have hiter : iteratedDeriv 2 (fun k ↦ pHatTilde v α η ε k s) 0 = -(2 * A * v ^ 2) / B ^ 2 := by
    have hfun : (fun k ↦ pHatTilde v α η ε k s) = fun k ↦ A / (B + v ^ 2 * k ^ 2) := rfl
    rw [hfun, iteratedDeriv_succ', iteratedDeriv_one, h1, hd2_at0.deriv]
  rw [hiter]
  change -(-(2 * A * v ^ 2) / B ^ 2) = (2 * v ^ 2) / (s ^ (η + 1) * (s ^ ε + α))
  have hpow : s ^ (η + 1) = s * s ^ η := by
    rw [add_comm, Real.rpow_add hs, Real.rpow_one]
  have hpow2 : s ^ η = s * s ^ (η - 1) := by
    conv_lhs => rw [show η = 1 + (η - 1) by ring, Real.rpow_add hs, Real.rpow_one]
  have hAB : A * s = B := by
    dsimp [A, B]
    rw [hpow2]
    ring
  rw [hpow]
  have hden1 : B ^ 2 ≠ 0 := pow_ne_zero 2 hB_pos.ne'
  have hden2 : s * s ^ η * (s ^ ε + α) ≠ 0 := by positivity
  rw [neg_div, neg_neg, div_eq_div_iff hden1 hden2]
  calc 2 * A * v ^ 2 * (s * s ^ η * (s ^ ε + α))
      = 2 * v ^ 2 * (A * s) * B := by dsimp [B]; ring
    _ = 2 * v ^ 2 * B ^ 2 := by rw [hAB]; ring

private lemma msdTime_nonneg {v α η ε t : ℝ} (hα : 0 ≤ α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hη : -1 < η) (ht : 0 ≤ t) :
    0 ≤ msdTime v α η ε t := by
  change 0 ≤ 2 * v ^ 2 * t ^ (η + ε) * Real.mittagLeffler ε (1 + η + ε) (-α * t ^ ε)
  have hml : 0 ≤ Real.mittagLeffler ε (1 + η + ε) (-α * t ^ ε) := by
    rw [show -α * t ^ ε = -(α * t ^ ε) by ring]
    exact Real.mittagLeffler_neg_nonneg_of_le hε0 hε1 (by linarith)
      (mul_nonneg hα (Real.rpow_nonneg ht ε))
  exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht (η + ε))) hml

private lemma msdTime_le_bound {v α η ε t : ℝ} (hα : 0 ≤ α) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hη : -1 < η) (ht : 0 ≤ t) :
    msdTime v α η ε t ≤ (2 * v ^ 2 / Real.Gamma (1 + η + ε)) * t ^ (η + ε) := by
  change 2 * v ^ 2 * t ^ (η + ε) * Real.mittagLeffler ε (1 + η + ε) (-α * t ^ ε) ≤ _
  have hcm := Real.isCompletelyMonotone_mittagLeffler_neg (α := ε) (β := 1 + η + ε)
    hε0 hε1 (by linarith)
  have hle0 : Real.mittagLeffler ε (1 + η + ε) (-α * t ^ ε) ≤ (Real.Gamma (1 + η + ε))⁻¹ := by
    rw [show -α * t ^ ε = -(α * t ^ ε) by ring, ← Real.mittagLeffler_zero ε (1 + η + ε),
      ← neg_zero]
    exact hcm.antitoneOn (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr (mul_nonneg hα (Real.rpow_nonneg ht ε)))
      (mul_nonneg hα (Real.rpow_nonneg ht ε))
  calc 2 * v ^ 2 * t ^ (η + ε) * Real.mittagLeffler ε (1 + η + ε) (-α * t ^ ε)
      ≤ 2 * v ^ 2 * t ^ (η + ε) * (Real.Gamma (1 + η + ε))⁻¹ :=
        mul_le_mul_of_nonneg_left hle0 (mul_nonneg (by positivity) (Real.rpow_nonneg ht (η + ε)))
    _ = (2 * v ^ 2 / Real.Gamma (1 + η + ε)) * t ^ (η + ε) := by ring

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {p b : ℝ} (hp : -1 < p) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-(b * t))) (Ioi 0) volume := by
  have hg0 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((p + 1) - 1)) (Ioi 0) volume :=
    Real.GammaIntegral_convergent (by linarith)
  have hg1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ p) (Ioi 0) volume := by
    simpa only [add_sub_cancel_right] using hg0
  have hg_ind : Integrable
      ((Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ Real.exp (-x) * x ^ p)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hg1
  have hg_sc : IntegrableOn
      (fun u : ℝ ↦ (Ioi (0 : ℝ)).indicator
        (fun x : ℝ ↦ Real.exp (-x) * x ^ p) (b * u)) (Ioi 0) :=
    (hg_ind.comp_mul_left' hb.ne').integrableOn
  have hsc' : IntegrableOn
      (fun u : ℝ ↦ (b ^ p)⁻¹ * ((Ioi (0 : ℝ)).indicator
        (fun x : ℝ ↦ Real.exp (-x) * x ^ p) (b * u))) (Ioi 0) :=
    hg_sc.const_mul _
  refine hsc'.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
  have hbu : b * u ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (mul_pos hb (mem_Ioi.mp hu))
  simp only [indicator_of_mem hbu, Real.mul_rpow hb.le (mem_Ioi.mp hu).le]
  rw [← mul_assoc, mul_comm (b ^ p)⁻¹ (Real.exp (-(b * u))), mul_assoc,
    ← mul_assoc (b ^ p)⁻¹ (b ^ p), inv_mul_cancel₀ (Real.rpow_pos_of_pos hb p).ne',
    one_mul, mul_comm]

private lemma continuousOn_msdTime_Ioi (v α η ε : ℝ) (hε0 : 0 < ε) :
    ContinuousOn (msdTime v α η ε) (Ioi 0) := by
  change ContinuousOn (fun t : ℝ ↦
      2 * v ^ 2 * t ^ (η + ε) * Real.mittagLeffler ε (1 + η + ε) (-α * t ^ ε)) (Ioi 0)
  have hpow1 : ContinuousOn (fun t : ℝ ↦ t ^ (η + ε)) (Ioi 0) :=
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'
  have hpow2 : Continuous (fun t : ℝ ↦ -α * t ^ ε) :=
    continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hε0.le)
  exact (continuousOn_const.mul hpow1).mul
    ((Real.contDiff_mittagLeffler hε0 (1 + η + ε)).continuous.comp hpow2).continuousOn

private lemma integrableOn_exp_neg_mul_msdTime {v α η ε u : ℝ} (hα : 0 ≤ α) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hη : -1 < η) (hu : 0 < u) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-u * t) * msdTime v α η ε t) (Ioi 0) volume := by
  let C : ℝ := 2 * v ^ 2 / Real.Gamma (1 + η + ε)
  have hdom : IntegrableOn (fun t : ℝ ↦ C * (t ^ (η + ε) * Real.exp (-(u * t))))
      (Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : -1 < η + ε) hu).const_mul C
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-u * t) * msdTime v α η ε t)
      (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_msdTime_Ioi v α η ε hε0)).aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (msdTime_nonneg hα hε0 hε1 hη ht.le))]
  calc Real.exp (-u * t) * msdTime v α η ε t
      ≤ Real.exp (-u * t) * (C * t ^ (η + ε)) :=
        mul_le_mul_of_nonneg_left (msdTime_le_bound hα hε0 hε1 hη ht.le) (Real.exp_nonneg _)
    _ = C * (t ^ (η + ε) * Real.exp (-(u * t))) := by ring

/-- **Exact Laplace transform of the time-domain mean-square displacement (`r2t` $\mapsto$ `r2s`)**:
for $0 < \epsilon \le 1$, $\eta > -1$, $\alpha \ge 0$, and **all** $s > 0$,
$$\int_0^\infty e^{-s t} r^2(t)\,\mathrm{d}t = \frac{2 v^2}{s^{\eta + 1}(s^\epsilon + \alpha)} =
\mathrm{msdLaplace}(v, \alpha, \eta, \epsilon, s).$$ -/
theorem realLaplaceTransform_msdTime {v α η ε s : ℝ} (hα : 0 ≤ α)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : -1 < η) (hs : 0 < s) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * msdTime v α η ε t) = msdLaplace v α η ε s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let C : ℝ := 2 * v ^ 2 / Real.Gamma (1 + η + ε)
  have _hC : 0 ≤ C := div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le
  let F : ℂ → ℂ := fun z ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * (msdTime v α η ε t : ℂ)
  let G : ℂ → ℂ := fun z ↦
    ((2 * v ^ 2 : ℝ) : ℂ) / (z ^ ((η + 1 : ℝ) : ℂ) * (z ^ (ε : ℂ) + (α : ℂ)))
  have hF_analytic : AnalyticOnNhd ℂ F U := by
    refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ ↦ ?_) hU_open
    have hz₀_re : 0 < z₀.re := hz₀
    let r : ℝ := z₀.re / 2
    have hr : 0 < r := by dsimp [r]; linarith
    let bound : ℝ → ℝ := fun t ↦ C * (t ^ (η + ε + 1) * Real.exp (-(r * t)))
    have hbound_int : IntegrableOn bound (Ioi 0) volume :=
      (integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : -1 < η + ε + 1) hr).const_mul C
    have hmeas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable
        (fun t : ℝ ↦ Complex.exp (-z * t) * (msdTime v α η ε t : ℂ))
        (volume.restrict (Ioi 0)) := by
      refine Eventually.of_forall fun z ↦ ?_
      have hcont : ContinuousOn
          (fun t : ℝ ↦ Complex.exp (-z * t) * (msdTime v α η ε t : ℂ)) (Ioi 0) :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_msdTime_Ioi v α η ε hε0))
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hint_z₀ : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-z₀ * t) * (msdTime v α η ε t : ℂ)) (Ioi 0) volume := by
      have hdom0 : IntegrableOn (fun t : ℝ ↦ C * (t ^ (η + ε) * Real.exp (-(z₀.re * t))))
          (Ioi 0) volume :=
        (integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : -1 < η + ε) hz₀_re).const_mul C
      refine hdom0.mono' (hmeas.self_of_nhds) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (msdTime_nonneg hα hε0 hε1 hη ht.le)]
      have hre : (-z₀ * (t : ℂ)).re = -(z₀.re * t) := by simp
      rw [hre]
      calc Real.exp (-(z₀.re * t)) * msdTime v α η ε t
          ≤ Real.exp (-(z₀.re * t)) * (C * t ^ (η + ε)) :=
            mul_le_mul_of_nonneg_left (msdTime_le_bound hα hε0 hε1 hη ht.le) (Real.exp_nonneg _)
        _ = C * (t ^ (η + ε) * Real.exp (-(z₀.re * t))) := by ring
    have hderiv_le : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r,
        ‖-((t : ℝ) : ℂ) * Complex.exp (-z * ((t : ℝ) : ℂ)) * (msdTime v α η ε t : ℂ)‖ ≤
          bound t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with (t : ℝ) (ht : 0 < t) z hz
      rw [Metric.mem_ball, Complex.dist_eq] at hz
      have hre_ge : r ≤ z.re := by
        have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
        have h2 := (abs_lt.mp (h1.trans_lt hz)).1
        dsimp [r] at *
        linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (msdTime_nonneg hα hε0 hε1 hη ht.le),
        Complex.norm_exp]
      have hre : (-z * ((t : ℝ) : ℂ)).re = -(z.re * t) := by simp
      rw [hre]
      have hexp_le : Real.exp (-(z.re * t)) ≤ Real.exp (-(r * t)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hpow_eq : t * t ^ (η + ε) = t ^ (η + ε + 1) := by
        conv_lhs => arg 1; rw [← Real.rpow_one t]
        rw [← Real.rpow_add ht]
        congr 1; ring
      calc t * Real.exp (-(z.re * t)) * msdTime v α η ε t
          ≤ t * Real.exp (-(r * t)) * (C * t ^ (η + ε)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp_le ht.le)
              (msdTime_le_bound hα hε0 hε1 hη ht.le)
              (msdTime_nonneg hα hε0 hε1 hη ht.le)
              (mul_nonneg ht.le (Real.exp_nonneg _))
        _ = C * (t * t ^ (η + ε) * Real.exp (-(r * t))) := by ring
        _ = bound t := by dsimp [bound]; rw [hpow_eq]
    have hF'_meas : AEStronglyMeasurable
        (fun t : ℝ ↦ -((t : ℝ) : ℂ) * Complex.exp (-z₀ * ((t : ℝ) : ℂ)) *
          (msdTime v α η ε t : ℂ)) (volume.restrict (Ioi 0)) :=
      (((Complex.continuous_ofReal.neg.mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).continuousOn).mul
        (Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_msdTime_Ioi v α η ε hε0))).aestronglyMeasurable measurableSet_Ioi
    have hdiff_pt : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r,
        HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * ((t : ℝ) : ℂ)) * (msdTime v α η ε t : ℂ))
          (-((t : ℝ) : ℂ) * Complex.exp (-z * ((t : ℝ) : ℂ)) * (msdTime v α η ε t : ℂ)) z := by
      filter_upwards with (t : ℝ) z _
      have hd : HasDerivAt (fun w : ℂ ↦ -w * ((t : ℝ) : ℂ)) (-((t : ℝ) : ℂ)) z := by
        simpa using ((hasDerivAt_id z).neg.mul_const ((t : ℝ) : ℂ))
      exact (hd.cexp.mul_const _).congr_deriv (by ring)
    have hhas := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
      hmeas hint_z₀ hF'_meas hderiv_le hbound_int hdiff_pt
    exact hhas.2.differentiableAt.differentiableWithinAt
  have hG_analytic : AnalyticOnNhd ℂ G U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU_open
    have hz_re : 0 < z.re := hz
    have hz_slit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz_re)
    have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz_slit
    have hz_arg_abs : |z.arg| < Real.pi / 2 :=
      (Complex.abs_arg_lt_pi_div_two_iff).mpr (Or.inl hz_re)
    have hzε_re_pos : 0 < (z ^ (ε : ℂ)).re := by
      have harg_le : |ε * z.arg| < Real.pi / 2 := by
        rw [abs_mul, abs_of_pos hε0]
        nlinarith [Real.pi_pos]
      have heq_polar : z ^ (ε : ℂ) =
          ((‖z‖ ^ ε : ℝ) : ℂ) * Complex.exp ((ε * z.arg : ℝ) * Complex.I) := by
        rw [Complex.cpow_def_of_ne_zero hz_ne, ← Complex.re_add_im (Complex.log z),
          Complex.log_re, Complex.log_im]
        have h1 : ((Real.log ‖z‖ : ℂ) + (z.arg : ℂ) * Complex.I) * (ε : ℂ) =
            ((Real.log ‖z‖ * ε : ℝ) : ℂ) + ((ε * z.arg : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, Complex.exp_add, ← Complex.ofReal_exp,
          ← Real.rpow_def_of_pos (norm_pos_iff.mpr hz_ne)]
      rw [heq_polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      refine mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz_ne) ε) ?_
      rw [abs_lt] at harg_le
      exact Real.cos_pos_of_mem_Ioo ⟨harg_le.1, harg_le.2⟩
    have hden2_ne : z ^ (ε : ℂ) + (α : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    have hden1_ne : z ^ ((η + 1 : ℝ) : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hz_ne)
    have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ ((η + 1 : ℝ) : ℂ)) z :=
      differentiableAt_id.cpow_const hz_slit
    have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ w ^ (ε : ℂ) + (α : ℂ)) z :=
      (differentiableAt_id.cpow_const hz_slit).add (differentiableAt_const _)
    exact ((differentiableAt_const _).div (hd1.mul hd2)
      (mul_ne_zero hden1_ne hden2_ne)).differentiableWithinAt
  let R : ℝ := max 1 (α ^ ε⁻¹ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hFG_large : ∀ u : ℝ, R < u → F (u : ℂ) = G (u : ℂ) := by
    intro u hu
    have hu_pos : 0 < u := lt_trans hR_pos hu
    have hu_gt_a : α ^ ε⁻¹ < u := by
      have h1 : α ^ ε⁻¹ + 1 ≤ R := le_max_right _ _
      linarith
    have hw_lt : |-α| < u ^ ε := by
      rw [abs_neg, abs_of_nonneg hα]
      have h1 : α = (α ^ ε⁻¹) ^ ε := by
        rw [← Real.rpow_mul hα, inv_mul_cancel₀ hε0.ne', Real.rpow_one]
      rw [h1]
      exact Real.rpow_lt_rpow (Real.rpow_nonneg hα _) hu_gt_a hε0
    have hF_real : F (u : ℂ) =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * msdTime v α η ε t : ℝ) : ℂ) := by
      dsimp only [F]
      have hcongr : (fun t : ℝ ↦ Complex.exp (-(u : ℂ) * t) * (msdTime v α η ε t : ℂ)) =
          fun t : ℝ ↦ ((Real.exp (-u * t) * msdTime v α η ε t : ℝ) : ℂ) := by
        ext t
        rw [Complex.ofReal_mul, Complex.ofReal_exp]
        push_cast
        ring
      rw [hcongr]
      simpa only [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.integral_comp_comm
          (integrableOn_exp_neg_mul_msdTime (v := v) hα hε0 hε1 hη hu_pos)
    have hml := Real.integral_exp_neg_mul_rpow_mul_mittagLeffler (α := ε) (β := 1 + η + ε)
      (w := -α) (s := u) hε0 (by linarith) hu_pos hw_lt
    have h_int_val : (∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * msdTime v α η ε t) =
        msdLaplace v α η ε u := by
      have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * msdTime v α η ε t) =
          (2 * v ^ 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) *
            (t ^ ((1 + η + ε) - 1) * Real.mittagLeffler ε (1 + η + ε) (-α * t ^ ε)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        change Real.exp (-u * t) *
            (2 * v ^ 2 * t ^ (η + ε) * Real.mittagLeffler ε (1 + η + ε) (-α * t ^ ε)) = _
        rw [show (1 + η + ε) - 1 = η + ε by ring]
        ring
      have hmsdLap : msdLaplace v α η ε u = (2 * v ^ 2) / (u ^ (η + 1) * (u ^ ε + α)) := rfl
      rw [hcongr, hml, hmsdLap, show ε - (1 + η + ε) = -(η + 1) by ring,
        Real.rpow_neg hu_pos.le, sub_neg_eq_add]
      field_simp [(Real.rpow_pos_of_pos hu_pos (η + 1)).ne']
    have hmsdLap : msdLaplace v α η ε u = (2 * v ^ 2) / (u ^ (η + 1) * (u ^ ε + α)) := rfl
    rw [hF_real, h_int_val, hmsdLap]
    dsimp only [G]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_cpow hu_pos.le]
  let z₀ : ℂ := ((R + 1 : ℝ) : ℂ)
  have hz₀_mem : z₀ ∈ U := by change 0 < R + 1; linarith
  let seq : ℕ → ℂ := fun n ↦ ((R + 1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
  have hseq_lim : Tendsto seq atTop (𝓝 z₀) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hreal : Tendsto (fun n : ℕ ↦ R + 1 + ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (R + 1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at hreal
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hseq_ne : ∀ n : ℕ, seq n ≠ z₀ := by
    intro n h
    have hre := congrArg Complex.re h
    simp only [seq, z₀, Complex.ofReal_re] at hre
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
    linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, F z = G z := by
    have hwithin : Tendsto seq atTop (𝓝[≠] z₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
        (Eventually.of_forall hseq_ne)
    refine hwithin.frequently (Eventually.of_forall fun n ↦ ?_).frequently
    exact hFG_large (R + 1 + ((n + 1 : ℕ) : ℝ)⁻¹) (by
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith)
  have heq_all : F (s : ℂ) = G (s : ℂ) :=
    hF_analytic.eqOn_of_preconnected_of_frequently_eq hG_analytic hU_conn hz₀_mem hfreq
      (show (s : ℂ) ∈ U by change 0 < s; exact hs)
  have hF_s : F (s : ℂ) =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * msdTime v α η ε t : ℝ) : ℂ) := by
    dsimp only [F]
    have hcongr : (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * t) * (msdTime v α η ε t : ℂ)) =
        fun t : ℝ ↦ ((Real.exp (-s * t) * msdTime v α η ε t : ℝ) : ℂ) := by
      ext t
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      push_cast
      ring
    rw [hcongr]
    simpa only [Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integral_comp_comm
        (integrableOn_exp_neg_mul_msdTime (v := v) hα hε0 hε1 hη hs)
  have hG_s : G (s : ℂ) = (msdLaplace v α η ε s : ℂ) := by
    dsimp only [G]
    have hmsdLap : msdLaplace v α η ε s = (2 * v ^ 2) / (s ^ (η + 1) * (s ^ ε + α)) := rfl
    rw [hmsdLap]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_cpow hs.le]
  rw [hF_s, hG_s] at heq_all
  exact Complex.ofReal_injective heq_all

/-- **Long-time Laplace asymptotic of the mean-square displacement (`s → 0+`)**: for $\alpha > 0$,
$\epsilon > 0$, and $v \ne 0$,
$$\tilde{r^2}(s) \sim \frac{2 v^2}{\alpha s^{\eta + 1}} \qquad (s \to 0^+).$$ -/
theorem tendsto_msdLaplace_nhdsGT_zero {v α η ε : ℝ} (hv : v ≠ 0) (hα : 0 < α) (hε : 0 < ε) :
    Tendsto (fun s : ℝ ↦ msdLaplace v α η ε s / ((2 * v ^ 2) / (α * s ^ (η + 1))))
      (𝓝[>] 0) (𝓝 1) := by
  have hlim : Tendsto (fun s : ℝ ↦ α / (s ^ ε + α)) (𝓝[>] 0) (𝓝 (α / (0 + α))) := by
    have hpow : Tendsto (fun s : ℝ ↦ s ^ ε) (𝓝[>] 0) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const hε.le).continuousWithinAt (x := 0) (s := Ioi 0)
      simpa [Real.zero_rpow hε.ne'] using hc.tendsto
    exact tendsto_const_nhds.div (hpow.add tendsto_const_nhds) (by linarith)
  rw [zero_add, div_self hα.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hmsdLap : msdLaplace v α η ε s = (2 * v ^ 2) / (s ^ (η + 1) * (s ^ ε + α)) := rfl
  rw [hmsdLap]
  have hs1 : s ^ (η + 1) ≠ 0 := (Real.rpow_pos_of_pos hs (η + 1)).ne'
  have hs2 : s ^ ε + α ≠ 0 := by positivity
  have hv2 : 2 * v ^ 2 ≠ 0 := by positivity
  field_simp [hs1, hs2, hv2, hα.ne']

/-- **Long-time asymptotic of the mean-square displacement (`t → ∞`)** via Karamata's Tauberian
theorem: for $0 < \epsilon \le 1$, $\eta > 0$ (covering subdiffusion $0 < \eta < 1$ and
superdiffusion $1 < \eta < 2$), $\alpha > 0$, and $v \ne 0$,
$$r^2(t) \sim \frac{2 v^2}{\alpha \Gamma(\eta + 1)} t^\eta \qquad (t \to \infty).$$ -/
theorem tendsto_msdTime_atTop {v α η ε : ℝ} (hv : v ≠ 0) (hα : 0 < α)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) :
    Tendsto (fun T : ℝ ↦ msdTime v α η ε T / ((2 * v ^ 2 / (α * Real.Gamma (η + 1))) * T ^ η))
      atTop (𝓝 1) := by
  let f : ℝ → ℝ := fun t ↦ 2 * v ^ 2 * t ^ (η + ε - 1) * Real.mittagLeffler ε (η + ε) (-α * t ^ ε)
  let C₀ : ℝ := 2 * v ^ 2 / Real.Gamma (η + ε)
  have _hC₀ : 0 < C₀ := div_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith))
  have hf0 : ∀ t > 0, 0 ≤ f t := fun t ht ↦ by
    dsimp only [f]
    have hml : 0 ≤ Real.mittagLeffler ε (η + ε) (-α * t ^ ε) := by
      rw [show -α * t ^ ε = -(α * t ^ ε) by ring]
      exact Real.mittagLeffler_neg_nonneg_of_le hε0 hε1 (by linarith)
        (mul_nonneg hα.le (Real.rpow_nonneg ht.le ε))
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht.le _)) hml
  have hf_le : ∀ t > 0, f t ≤ C₀ * t ^ (η + ε - 1) := fun t ht ↦ by
    dsimp only [f, C₀]
    have hcm := Real.isCompletelyMonotone_mittagLeffler_neg (α := ε) (β := η + ε)
      hε0 hε1 (by linarith)
    have hle0 : Real.mittagLeffler ε (η + ε) (-α * t ^ ε) ≤ (Real.Gamma (η + ε))⁻¹ := by
      rw [show -α * t ^ ε = -(α * t ^ ε) by ring, ← Real.mittagLeffler_zero ε (η + ε), ← neg_zero]
      exact hcm.antitoneOn (mem_Ici.mpr le_rfl)
        (mem_Ici.mpr (mul_nonneg hα.le (Real.rpow_nonneg ht.le ε)))
        (mul_nonneg hα.le (Real.rpow_nonneg ht.le ε))
    calc 2 * v ^ 2 * t ^ (η + ε - 1) * Real.mittagLeffler ε (η + ε) (-α * t ^ ε)
        ≤ 2 * v ^ 2 * t ^ (η + ε - 1) * (Real.Gamma (η + ε))⁻¹ :=
          mul_le_mul_of_nonneg_left hle0 (mul_nonneg (by positivity) (Real.rpow_nonneg ht.le _))
      _ = (2 * v ^ 2 / Real.Gamma (η + ε)) * t ^ (η + ε - 1) := by ring
  have hf_meas : Measurable f := by
    unfold f
    have h1 : Measurable (fun t : ℝ ↦ t ^ (η + ε - 1)) := measurable_id.pow_const _
    have h2 : Measurable (fun t : ℝ ↦ -α * t ^ ε) :=
      measurable_const.mul (measurable_id.pow_const _)
    exact (measurable_const.mul h1).mul
      ((Real.contDiff_mittagLeffler hε0 (η + ε)).continuous.measurable.comp h2)
  have hloc : LocallyIntegrableOn f (Ici 0) volume := by
    refine (MeasureTheory.locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed).mpr
      fun K hK hK_comp ↦ ?_
    obtain ⟨B, hB⟩ := hK_comp.bddAbove
    let M : ℝ := max 1 B
    have _hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hsub : K ⊆ Icc 0 M := fun x hx ↦ ⟨hK hx, (hB hx).trans (le_max_right _ _)⟩
    have hint_Ioc : IntegrableOn f (Ioc 0 M) volume := by
      have hdom : IntegrableOn (fun t : ℝ ↦ C₀ * t ^ (η + ε - 1)) (Ioc 0 M) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -(1 : ℝ) < η + ε - 1)).1.const_mul
          C₀
      refine hdom.mono' (hf_meas.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (hf0 t ht.1)]
      exact hf_le t ht.1
    have hint_Icc : IntegrableOn f (Icc 0 M) volume := by
      rwa [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hint_Icc.mono_set hsub
  have hint : ∀ s > 0, IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * f t) (Ioi 0) volume := by
    intro s hs
    have hdom : IntegrableOn (fun t : ℝ ↦ C₀ * (t ^ (η + ε - 1) * Real.exp (-(s * t))))
        (Ioi 0) volume :=
      (integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : -1 < η + ε - 1) hs).const_mul C₀
    refine hdom.mono'
      ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
        hf_meas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hf0 t ht))]
    calc Real.exp (-s * t) * f t ≤ Real.exp (-s * t) * (C₀ * t ^ (η + ε - 1)) :=
          mul_le_mul_of_nonneg_left (hf_le t ht) (Real.exp_nonneg _)
      _ = C₀ * (t ^ (η + ε - 1) * Real.exp (-(s * t))) := by ring
  have hlim_lap : Tendsto
      (fun s : ℝ ↦ (∫ t in Ioi 0, Real.exp (-s * t) * f t) / (s ^ (-η) * (1 : ℝ)))
      (𝓝[>] 0) (𝓝 (2 * v ^ 2 / α)) := by
    have hpow : Tendsto (fun s : ℝ ↦ (2 * v ^ 2) / (s ^ ε + α)) (𝓝[>] 0)
        (𝓝 ((2 * v ^ 2) / (0 + α))) := by
      have h0 : Tendsto (fun s : ℝ ↦ s ^ ε) (𝓝[>] 0) (𝓝 0) := by
        have hc := (Real.continuous_rpow_const hε0.le).continuousWithinAt (x := 0) (s := Ioi 0)
        simpa [Real.zero_rpow hε0.ne'] using hc.tendsto
      exact tendsto_const_nhds.div (h0.add tendsto_const_nhds) (by linarith)
    rw [zero_add] at hpow
    refine hpow.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have h_eq_msd : f = msdTime v α (η - 1) ε := by
      ext t
      change 2 * v ^ 2 * t ^ (η + ε - 1) * Real.mittagLeffler ε (η + ε) (-α * t ^ ε) =
        2 * v ^ 2 * t ^ ((η - 1) + ε) * Real.mittagLeffler ε (1 + (η - 1) + ε) (-α * t ^ ε)
      rw [show (η - 1) + ε = η + ε - 1 by ring, show 1 + (η - 1) + ε = η + ε by ring]
    have hmsdLap : msdLaplace v α (η - 1) ε s =
        (2 * v ^ 2) / (s ^ ((η - 1) + 1) * (s ^ ε + α)) := rfl
    rw [h_eq_msd, realLaplaceTransform_msdTime hα.le hε0 hε1 (by linarith : -1 < η - 1) hs,
      hmsdLap, show (η - 1) + 1 = η by ring, mul_one]
    have hs_eta : s ^ η ≠ 0 := (Real.rpow_pos_of_pos hs η).ne'
    have hs_neg : s ^ (-η) = (s ^ η)⁻¹ := Real.rpow_neg hs.le η
    rw [hs_neg]
    field_simp [hs_eta]
  have hkaramata :=
    (Asymptotics.isSlowlyVarying_const zero_lt_one).tendsto_integral_div_of_tendsto_laplace
      hη.le hloc hint hf0 hlim_lap
  have h_ftc : ∀ T > (0 : ℝ), ∫ t in (0 : ℝ)..T, f t = msdTime v α η ε T := by
    intro T hT
    have hcont : ContinuousOn (msdTime v α η ε) (Icc 0 T) := by
      change ContinuousOn (fun t ↦
          2 * v ^ 2 * t ^ (η + ε) * Real.mittagLeffler ε (1 + η + ε) (-α * t ^ ε)) (Icc 0 T)
      have hpow1 : ContinuousOn (fun t : ℝ ↦ t ^ (η + ε)) (Icc 0 T) :=
        continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)
      have hpow2 : Continuous (fun t : ℝ ↦ -α * t ^ ε) :=
        continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hε0.le)
      exact (continuousOn_const.mul hpow1).mul
        ((Real.contDiff_mittagLeffler hε0 (1 + η + ε)).continuous.comp hpow2).continuousOn
    have hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt (msdTime v α η ε) (f t) t := by
      intro t ht
      have hpr := Real.hasDerivAt_rpow_mul_prabhakar (α := ε) (β := 1 + η + ε) (γ := 1)
        (w := -α) hε0 ht.1
      simp only [Real.prabhakar_one_gamma, show 1 + η + ε - 1 = η + ε by ring,
        show 1 + η + ε - 2 = η + ε - 1 by ring] at hpr
      have hfun : (fun y : ℝ ↦ 2 * v ^ 2 * (y ^ (η + ε) *
          Real.mittagLeffler ε (1 + η + ε) (-α * y ^ ε))) = msdTime v α η ε := by
        ext y
        change _ = 2 * v ^ 2 * y ^ (η + ε) * Real.mittagLeffler ε (1 + η + ε) (-α * y ^ ε)
        ring
      refine (hfun ▸ (hpr.const_mul (2 * v ^ 2))).congr_deriv ?_
      dsimp only [f]
      ring
    have hint_f : IntervalIntegrable f volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
        (hloc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hcont hderiv hint_f]
    have h0 : msdTime v α η ε 0 = 0 := by
      change 2 * v ^ 2 * (0 : ℝ) ^ (η + ε) *
          Real.mittagLeffler ε (1 + η + ε) (-α * (0 : ℝ) ^ ε) = 0
      rw [Real.zero_rpow (by linarith)]
      ring
    rw [h0, sub_zero]
  let c : ℝ := 2 * v ^ 2 / (α * Real.Gamma (η + 1))
  have _hc : 0 < c := div_pos (by positivity) (mul_pos hα (Real.Gamma_pos_of_pos (by linarith)))
  have hdiv : Tendsto (fun T : ℝ ↦ ((∫ t in (0 : ℝ)..T, f t) / (T ^ η * 1)) / c) atTop
      (𝓝 (((2 * v ^ 2 / α) / Real.Gamma (η + 1)) / c)) :=
    hkaramata.div_const c
  have hc_eq : ((2 * v ^ 2 / α) / Real.Gamma (η + 1)) / c = 1 := by
    dsimp only [c]
    have hG : Real.Gamma (η + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hv2 : 2 * v ^ 2 ≠ 0 := by positivity
    field_simp [hα.ne', hG, hv2]
  rw [hc_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T (hT : 0 < T)
  rw [h_ftc T hT, mul_one]
  dsimp only [c]
  ring

/-- **Subdiffusion regime (`0 < η < 1`)**: when $0 < \epsilon \le 1$, $\alpha > 0$, $v \ne 0$, and
$0 < \eta < 1$, the mean-square displacement grows strictly sublinearly,
$\lim_{t \to \infty} r^2(t) / t = 0$. -/
theorem tendsto_msdTime_div_id_atTop_of_subdiffusion {v α η ε : ℝ} (hv : v ≠ 0) (hα : 0 < α)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη0 : 0 < η) (hη1 : η < 1) :
    Tendsto (fun T : ℝ ↦ msdTime v α η ε T / T) atTop (𝓝 0) := by
  let c : ℝ := 2 * v ^ 2 / (α * Real.Gamma (η + 1))
  have h1 := tendsto_msdTime_atTop hv hα hε0 hε1 hη0
  have h2 : Tendsto (fun T : ℝ ↦ c * T ^ (-(1 - η))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hη1)).const_mul c
  have hprod := h1.mul h2
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T (hT : 0 < T)
  have hc : c ≠ 0 := div_ne_zero (by positivity)
    (mul_ne_zero hα.ne' (Real.Gamma_pos_of_pos (by linarith)).ne')
  have hTη : T ^ η ≠ 0 := (Real.rpow_pos_of_pos hT η).ne'
  have hpow : T ^ (-(1 - η)) = T ^ η * T⁻¹ := by
    rw [show -(1 - η) = η + (-1 : ℝ) by ring, Real.rpow_add hT, Real.rpow_neg_one]
  rw [hpow]
  dsimp only [c]
  field_simp [hc, hTη, hT.ne']

/-- **Superdiffusion regime (`1 < η`)**: when $0 < \epsilon \le 1$, $\alpha > 0$, $v \ne 0$, and
$1 < \eta$, the mean-square displacement grows strictly superlinearly,
$\lim_{t \to \infty} r^2(t) / t = \infty$. -/
theorem tendsto_msdTime_div_id_atTop_of_superdiffusion {v α η ε : ℝ} (hv : v ≠ 0) (hα : 0 < α)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη1 : 1 < η) :
    Tendsto (fun T : ℝ ↦ msdTime v α η ε T / T) atTop atTop := by
  let c : ℝ := 2 * v ^ 2 / (α * Real.Gamma (η + 1))
  have hc : 0 < c := div_pos (by positivity) (mul_pos hα (Real.Gamma_pos_of_pos (by linarith)))
  have h1 := tendsto_msdTime_atTop (η := η) hv hα hε0 hε1 (by linarith)
  have h2 : Tendsto (fun T : ℝ ↦ c * T ^ (η - 1)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hη1)).const_mul_atTop hc
  have hprod := h1.pos_mul_atTop zero_lt_one h2
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T (hT : 0 < T)
  have hTη : T ^ η ≠ 0 := (Real.rpow_pos_of_pos hT η).ne'
  have hpow : T ^ (η - 1) = T ^ η * T⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hT, Real.rpow_neg_one]
  rw [hpow]
  dsimp only [c]
  field_simp [hc.ne', hTη, hT.ne']

/-- **Short-time Laplace asymptotic of the mean-square displacement (`s → ∞`)**: for $\epsilon > 0$
and $v \ne 0$,
$$\tilde{r^2}(s) \sim \frac{2 v^2}{s^{1 + \eta + \epsilon}} \qquad (s \to \infty).$$ -/
theorem tendsto_msdLaplace_atTop {v α η ε : ℝ} (hv : v ≠ 0) (hε : 0 < ε) :
    Tendsto (fun s : ℝ ↦ msdLaplace v α η ε s / ((2 * v ^ 2) / s ^ (1 + η + ε)))
      atTop (𝓝 1) := by
  have hlim : Tendsto (fun s : ℝ ↦ (1 + α * s ^ (-ε))⁻¹) atTop (𝓝 ((1 + α * 0)⁻¹)) := by
    have h0 : Tendsto (fun s : ℝ ↦ s ^ (-ε)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hε
    exact (tendsto_const_nhds.add (tendsto_const_nhds.mul h0)).inv₀ (by norm_num)
  rw [mul_zero, add_zero, inv_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s (hs : 0 < s)
  have hmsdLap : msdLaplace v α η ε s = (2 * v ^ 2) / (s ^ (η + 1) * (s ^ ε + α)) := rfl
  rw [hmsdLap]
  have hs1 : s ^ (η + 1) ≠ 0 := (Real.rpow_pos_of_pos hs (η + 1)).ne'
  have hs3 : s ^ ε ≠ 0 := (Real.rpow_pos_of_pos hs ε).ne'
  have hv2 : 2 * v ^ 2 ≠ 0 := by positivity
  have hpow_split : s ^ (1 + η + ε) = s ^ (η + 1) * s ^ ε := by
    rw [show 1 + η + ε = (η + 1) + ε by ring, Real.rpow_add hs]
  have hpow_neg : s ^ (-ε) = (s ^ ε)⁻¹ := Real.rpow_neg hs.le ε
  rw [hpow_split, hpow_neg]
  by_cases hden : s ^ ε + α = 0
  · have h1 : (1 + α * (s ^ ε)⁻¹) = 0 := by
      calc 1 + α * (s ^ ε)⁻¹ = (s ^ ε + α) * (s ^ ε)⁻¹ := by field_simp [hs3]
        _ = 0 := by rw [hden, zero_mul]
    rw [hden, h1, mul_zero, div_zero, zero_div, inv_zero]
  · field_simp [hs1, hs3, hv2, hden]

/-- **Short-time asymptotic of the mean-square displacement (`t → 0+`)**: for $\epsilon > 0$,
$\eta + \epsilon > -1$, and $v \ne 0$,
$$r^2(t) \sim \frac{2 v^2}{\Gamma(1 + \eta + \epsilon)} t^{\eta + \epsilon} \qquad (t \to 0^+).$$ -/
theorem tendsto_msdTime_nhdsGT_zero {v α η ε : ℝ} (hv : v ≠ 0) (hε : 0 < ε) (hsum : -1 < η + ε) :
    Tendsto
      (fun t : ℝ ↦ msdTime v α η ε t / ((2 * v ^ 2 / Real.Gamma (1 + η + ε)) * t ^ (η + ε)))
      (𝓝[>] 0) (𝓝 1) := by
  have hG_pos : 0 < Real.Gamma (1 + η + ε) := Real.Gamma_pos_of_pos (by linarith)
  have hml_cont : Continuous (fun t : ℝ ↦ Real.mittagLeffler ε (1 + η + ε) (-α * t ^ ε)) :=
    (Real.contDiff_mittagLeffler hε (1 + η + ε)).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hε.le))
  have hlim : Tendsto
      (fun t : ℝ ↦ Real.Gamma (1 + η + ε) * Real.mittagLeffler ε (1 + η + ε) (-α * t ^ ε))
      (𝓝[>] 0)
      (𝓝 (Real.Gamma (1 + η + ε) * Real.mittagLeffler ε (1 + η + ε) (-α * (0 : ℝ) ^ ε))) :=
    (tendsto_const_nhds.mul hml_cont.continuousWithinAt)
  rw [Real.zero_rpow hε.ne', mul_zero, Real.mittagLeffler_zero, mul_inv_cancel₀ hG_pos.ne']
    at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hmsd : msdTime v α η ε t =
      2 * v ^ 2 * t ^ (η + ε) * Real.mittagLeffler ε (1 + η + ε) (-α * t ^ ε) := rfl
  rw [hmsd]
  have ht_pow : t ^ (η + ε) ≠ 0 := (Real.rpow_pos_of_pos ht (η + ε)).ne'
  have hv2 : 2 * v ^ 2 ≠ 0 := by positivity
  field_simp [hG_pos.ne', ht_pow, hv2]

/-! ### Section 4.2: Diffusive Equations Involving Higher-Order Time Derivatives -/

private lemma antitoneOn_of_isCompletelyMonotoneOnIoi {f : ℝ → ℝ}
    (hf : TauCeti.IsCompletelyMonotoneOnIoi f) : AntitoneOn f (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ)) hf.contDiffOn.continuousOn ?_ ?_
  · exact (hf.contDiffOn.differentiableOn (by simp)).mono interior_subset
  · intro x hx
    rw [interior_Ioi] at hx
    exact hf.deriv_nonpos hx

/-- When $\alpha = 0$ and $\eta + \epsilon = 3$, the Laplace–Fourier Green function reduces to
$\hat{\tilde{P}}(k, s) = \frac{s^2}{s^3 + v^2 k^2}$ (`3pks`). -/
theorem pHatTilde_thirdOrder_eq {v η ε k s : ℝ} (hsum : η + ε = 3) (hs : 0 < s) :
    pHatTilde v 0 η ε k s = thirdOrderPHatTilde v k s := by
  have h2 : η - 1 + ε = ((2 : ℕ) : ℝ) := by norm_num; linarith
  have h3 : η + ε = ((3 : ℕ) : ℝ) := by norm_num; linarith
  change (s ^ (η - 1) * (s ^ ε + 0)) / (s ^ η * (s ^ ε + 0) + v ^ 2 * k ^ 2) =
    s ^ 2 / (s ^ 3 + v ^ 2 * k ^ 2)
  rw [add_zero, ← Real.rpow_add hs, ← Real.rpow_add hs, h2, h3, Real.rpow_natCast,
    Real.rpow_natCast]

/-- Laplace–Fourier algebraic form of the third-order equation $\partial_t^3 P = v^2 \partial_x^2 P$
(`3p`) with initial data $P(x, 0) = \delta(x)$, $\partial_t P|_{t=0} = \partial_t^2 P|_{t=0} =
0$. -/
theorem thirdOrderPHatTilde_laplace_ode (v k : ℝ) {s : ℝ} (hs : 0 < s) :
    s ^ 3 * thirdOrderPHatTilde v k s - s ^ 2 = -(v ^ 2 * k ^ 2) * thirdOrderPHatTilde v k s := by
  change s ^ 3 * (s ^ 2 / (s ^ 3 + v ^ 2 * k ^ 2)) - s ^ 2 =
    -(v ^ 2 * k ^ 2) * (s ^ 2 / (s ^ 3 + v ^ 2 * k ^ 2))
  have hden : 0 < s ^ 3 + v ^ 2 * k ^ 2 := by positivity
  have hmul : (s ^ 3 + v ^ 2 * k ^ 2) * (s ^ 2 / (s ^ 3 + v ^ 2 * k ^ 2)) = s ^ 2 :=
    mul_div_cancel₀ _ hden.ne'
  linear_combination hmul

private lemma pTilde_thirdOrder_eq {v x s : ℝ} (hv : 0 < v) (hs : 0 < s) :
    pTilde v 0 2 1 x s = thirdOrderPTilde v x s := by
  change (Real.sqrt (s ^ (2 : ℝ) * (s ^ (1 : ℝ) + 0)) / (2 * v * s)) *
      Real.exp (-(Real.sqrt (s ^ (2 : ℝ) * (s ^ (1 : ℝ) + 0)) * |x| / v)) =
    (s ^ ((1 : ℝ) / 2) / (2 * v)) * Real.exp (-((|x| / v) * s ^ ((3 : ℝ) / 2)))
  rw [add_zero, ← Real.rpow_add hs, show (2 : ℝ) + 1 = 3 by norm_num, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hs.le, show 3 * ((1 : ℝ) / 2) = (3 : ℝ) / 2 by norm_num]
  have hdiv : s ^ ((3 : ℝ) / 2) / (2 * v * s) = s ^ ((1 : ℝ) / 2) / (2 * v) := by
    have hp : s ^ ((3 : ℝ) / 2) = s ^ ((1 : ℝ) / 2) * s := by
      conv_lhs => rw [show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num, Real.rpow_add hs,
        Real.rpow_one]
    rw [hp]
    field_simp [hv.ne', hs.ne']
  rw [hdiv]
  congr 2
  ring

/-- Exact forward spatial Fourier transform from $\tilde{P}(x, s) = \frac{s^{1/2}}{2v}
\exp(-|x| s^{3/2}/v)$ to $\hat{\tilde{P}}(k, s) = \frac{s^2}{s^3 + v^2 k^2}$ for $v > 0, s > 0$. -/
theorem fourier_thirdOrderPTilde_eq {v k s : ℝ} (hv : 0 < v) (hs : 0 < s) :
    (∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * (thirdOrderPTilde v x s : ℂ)) =
      (thirdOrderPHatTilde v k s : ℂ) := by
  have h1 : (∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * (thirdOrderPTilde v x s : ℂ)) =
      ∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * (pTilde v 0 2 1 x s : ℂ) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [pTilde_thirdOrder_eq hv hs]
  rw [h1, fourier_pTilde_eq_pHatTilde hv le_rfl hs, pHatTilde_thirdOrder_eq (by norm_num) hs]

/-- Exact inverse spatial Fourier transform from $\hat{\tilde{P}}(k, s) = \frac{s^2}{s^3 + v^2 k^2}$
to $\tilde{P}(x, s) = \frac{s^{1/2}}{2v}\exp(-|x| s^{3/2}/v)$ for $v > 0, s > 0$. -/
theorem inv_fourier_thirdOrderPHatTilde_eq {v x s : ℝ} (hv : 0 < v) (hs : 0 < s) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ k : ℝ, Complex.exp (-(k : ℂ) * x * Complex.I) * (thirdOrderPHatTilde v k s : ℂ)) =
      (thirdOrderPTilde v x s : ℂ) := by
  have h1 : (∫ k : ℝ, Complex.exp (-(k : ℂ) * x * Complex.I) * (thirdOrderPHatTilde v k s : ℂ)) =
      ∫ k : ℝ, Complex.exp (-(k : ℂ) * x * Complex.I) * (pHatTilde v 0 2 1 k s : ℂ) := by
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    dsimp only
    rw [pHatTilde_thirdOrder_eq (by norm_num : (2 : ℝ) + 1 = 3) hs]
  rw [h1, inv_fourier_pHatTilde_eq_pTilde hv le_rfl hs, pTilde_thirdOrder_eq hv hs]

/-- **Non-monotonicity of the third-order spatial Laplace solution**: for every $v > 0$ and every
$x \in \mathbb{R}$, the function $s \mapsto \tilde{P}(x, s) = \frac{s^{1/2}}{2v}
\exp(-|x| s^{3/2}/v)$ is not antitone on $(0, \infty)$ and hence is not completely monotone on
$(0, \infty)$, so $P(x, t)$ is not a probability density. -/
theorem not_isCompletelyMonotoneOnIoi_thirdOrderPTilde {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ¬ TauCeti.IsCompletelyMonotoneOnIoi (thirdOrderPTilde v x) := by
  intro hcm
  have hanti : AntitoneOn (thirdOrderPTilde v x) (Ioi 0) :=
    antitoneOn_of_isCompletelyMonotoneOnIoi hcm
  by_cases hx : x = 0
  · subst hx
    have hle := hanti (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 4))
      (by norm_num : (1 : ℝ) ≤ 4)
    change ((4 : ℝ) ^ ((1 : ℝ) / 2) / (2 * v)) *
        Real.exp (-((|0| / v) * (4 : ℝ) ^ ((3 : ℝ) / 2))) ≤
      ((1 : ℝ) ^ ((1 : ℝ) / 2) / (2 * v)) *
        Real.exp (-((|0| / v) * (1 : ℝ) ^ ((3 : ℝ) / 2))) at hle
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    simp only [abs_zero, zero_div, zero_mul, neg_zero, Real.exp_zero, mul_one,
      Real.one_rpow, h4] at hle
    have h1 : (1 : ℝ) / (2 * v) < 2 / (2 * v) :=
      div_lt_div_of_pos_right (by norm_num) (by positivity)
    linarith
  · have hpos1 : 0 < thirdOrderPTilde v x 1 := by
      change 0 < ((1 : ℝ) ^ ((1 : ℝ) / 2) / (2 * v)) *
        Real.exp (-((|x| / v) * (1 : ℝ) ^ ((3 : ℝ) / 2)))
      positivity
    have hlim0 : Tendsto (thirdOrderPTilde v x) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun s : ℝ ↦ s ^ ((1 : ℝ) / 2) / (2 * v)) (𝓝[>] 0) (𝓝 0) := by
        have hp : Tendsto (fun s : ℝ ↦ s ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 0) := by
          simpa [Real.zero_rpow (by norm_num : (1 : ℝ) / 2 ≠ 0)] using
            ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt
              (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using hp.div_const (2 * v)
      refine squeeze_zero' ?_ ?_ h0
      · filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
        change 0 ≤ (s ^ ((1 : ℝ) / 2) / (2 * v)) * Real.exp (-((|x| / v) * s ^ ((3 : ℝ) / 2)))
        positivity
      · filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
        change (s ^ ((1 : ℝ) / 2) / (2 * v)) * Real.exp (-((|x| / v) * s ^ ((3 : ℝ) / 2))) ≤
          s ^ ((1 : ℝ) / 2) / (2 * v)
        have hexp_le : Real.exp (-((|x| / v) * s ^ ((3 : ℝ) / 2))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ (|x| / v) * s ^ ((3 : ℝ) / 2) :=
              mul_nonneg (div_nonneg (abs_nonneg x) hv.le) (Real.rpow_nonneg hs.le _)
            linarith)
        exact mul_le_of_le_one_right (by positivity) hexp_le
    obtain ⟨s₀, ⟨hs₀_gt, hs₀_lt1⟩, hs₀_val⟩ :=
      ((eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))).and
        (hlim0.eventually (gt_mem_nhds hpos1))).exists
    have hle := hanti (mem_Ioi.mpr hs₀_gt) (mem_Ioi.mpr zero_lt_one) hs₀_lt1.le
    linarith

/-- **Exact partial-fraction decomposition (`3pks`)**: for all $v, k \in \mathbb{R}$ and $s > 0$,
$$\frac{s^2}{s^3 + v^2 k^2} = \frac{1}{3} \left(\hat{\tilde{P}}_1(k, s) +
\hat{\tilde{P}}_2(k, s)\right).$$ -/
theorem thirdOrderPHatTilde_eq_partial_fraction (v k : ℝ) {s : ℝ} (hs : 0 < s) :
    thirdOrderPHatTilde v k s = (1 / 3 : ℝ) * (p1HatTilde v k s + p2HatTilde v k s) := by
  let a : ℝ := (v ^ 2 * k ^ 2) ^ ((1 : ℝ) / 3)
  have ha_nn : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have ha2 : (v ^ 2 * k ^ 2) ^ ((2 : ℝ) / 3) = a ^ 2 := by
    dsimp only [a]
    rw [← Real.rpow_natCast ((v ^ 2 * k ^ 2) ^ ((1 : ℝ) / 3)) 2,
      ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  have ha3 : a ^ 3 = v ^ 2 * k ^ 2 := by
    dsimp only [a]
    rw [← Real.rpow_natCast ((v ^ 2 * k ^ 2) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hd1 : s + a ≠ 0 := by linarith
  have hd2 : s ^ 2 + a ^ 2 - s * a ≠ 0 := by
    have _hsq : s ^ 2 + a ^ 2 - s * a = (3 / 4 : ℝ) * s ^ 2 + (a - s / 2) ^ 2 := by ring
    nlinarith [sq_pos_of_pos hs, sq_nonneg (a - s / 2)]
  change s ^ 2 / (s ^ 3 + v ^ 2 * k ^ 2) =
    (1 / 3 : ℝ) * (1 / (s + a) + (2 * s - a) / (s ^ 2 + (v ^ 2 * k ^ 2) ^ ((2 : ℝ) / 3) - s * a))
  rw [ha2, ← ha3]
  have hd3 : s ^ 3 + a ^ 3 ≠ 0 := by positivity
  field_simp [hd1, hd2, hd3]
  ring

/-- Laplace transform of $\hat{P}_1(k, t) = \exp(-|vk|^{2/3} t)$ equals $\hat{\tilde{P}}_1(k, s) =
\frac{1}{s + (v^2 k^2)^{1/3}}$ for all $s > 0$. -/
theorem realLaplaceTransform_pHat1Time_eq_p1HatTilde (v k : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * pHat1Time v k t) = p1HatTilde v k s := by
  let c : ℝ := s + |v * k| ^ ((2 : ℝ) / 3)
  have hc : 0 < c := by dsimp [c]; positivity
  have hpow_eq : |v * k| ^ ((2 : ℝ) / 3) = (v ^ 2 * k ^ 2) ^ ((1 : ℝ) / 3) := by
    have hsq : v ^ 2 * k ^ 2 = |v * k| ^ ((2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, sq_abs]
      ring
    rw [hsq, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; norm_num
  have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * pHat1Time v k t) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-c * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    change Real.exp (-s * t) * Real.exp (-((|v * k| ^ ((2 : ℝ) / 3)) * t)) = Real.exp (-c * t)
    rw [← Real.exp_add]
    congr 1
    dsimp only [c]
    ring
  have hp1 : p1HatTilde v k s = 1 / (s + (v ^ 2 * k ^ 2) ^ ((1 : ℝ) / 3)) := rfl
  rw [hcongr, integral_exp_mul_Ioi (by linarith : -c < 0) 0, mul_zero, Real.exp_zero,
    hp1, ← hpow_eq]
  dsimp only [c]
  field_simp [hc.ne']

/-- The Fourier component $\hat{P}_1(k, t) = \exp(-|vk|^{2/3} t)$ satisfies the third-order ODE
$\partial_t^3 \hat{P}_1(k, t) = -v^2 k^2 \hat{P}_1(k, t)$. -/
theorem iteratedDeriv_three_pHat1Time (v k t : ℝ) :
    iteratedDeriv 3 (pHat1Time v k) t = -(v ^ 2 * k ^ 2) * pHat1Time v k t := by
  let ω : ℝ := |v * k| ^ ((2 : ℝ) / 3)
  have heq : pHat1Time v k = fun u ↦ Real.exp (-ω * u) := by
    ext u
    change Real.exp (-((|v * k| ^ ((2 : ℝ) / 3)) * u)) = Real.exp (-ω * u)
    congr 1; dsimp [ω]; ring
  have hp_diff : Differentiable ℝ (pHat1Time v k) := by
    rw [heq]
    exact Real.differentiable_exp.comp (differentiable_const (-ω) |>.mul differentiable_id)
  have hd : deriv (pHat1Time v k) = fun u ↦ -ω * pHat1Time v k u := by
    ext u
    rw [heq]
    have hlin : HasDerivAt (fun x : ℝ ↦ -ω * x) (-ω) u := by
      simpa using (hasDerivAt_id u).const_mul (-ω)
    exact (hlin.exp.congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 (pHat1Time v k) = fun u ↦ ω ^ 2 * pHat1Time v k u := by
    ext u
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd, deriv_const_mul (-ω) (hp_diff u),
      congrFun hd u]
    ring
  rw [iteratedDeriv_succ, hd2, deriv_const_mul (ω ^ 2) (hp_diff t), congrFun hd t]
  have hω3 : ω ^ 3 = v ^ 2 * k ^ 2 := by
    dsimp only [ω]
    rw [← Real.rpow_natCast (|v * k| ^ ((2 : ℝ) / 3)) 3,
      ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sq_abs]
    ring
  calc ω ^ 2 * (-ω * pHat1Time v k t) = -(ω ^ 3) * pHat1Time v k t := by ring
    _ = -(v ^ 2 * k ^ 2) * pHat1Time v k t := by rw [hω3]

/-- **Third-order heat equation elimination from the repaired generalized Cattaneo law (`ca`)**:
if $(1 + \tau_q \partial_t + \frac{1}{2}\tau_q^2 \partial_t^2) q =
-k(1 + \tau_T \partial_t)\partial_x T$ and $\rho c \partial_t T = -\partial_x q$ for $C^3$ fields
$T, q$, then $T$ solves the third-order time-derivative diffusive heat equation
$$\rho c \left(\partial_t T + \tau_q \partial_t^2 T + \tfrac{1}{2}\tau_q^2 \partial_t^3 T\right) =
k \left(\partial_x^2 T + \tau_T \partial_t \partial_x^2 T\right).$$ -/
theorem thirdOrderHeat_of_generalizedCattaneo_and_energy
    {T q : ℝ → ℝ → ℝ} {ρ c k τ_q τ_T : ℝ}
    (hT : ContDiff ℝ 3 (Function.uncurry T))
    (hq : ContDiff ℝ 3 (Function.uncurry q))
    (hcat : ∀ x t, q x t + τ_q * deriv (q x) t + (1 / 2) * τ_q ^ 2 * iteratedDeriv 2 (q x) t =
      -k * (deriv (fun y ↦ T y t) x + τ_T * deriv (fun s ↦ deriv (fun y ↦ T y s) x) t))
    (henergy : ∀ x t, ρ * c * deriv (T x) t = -deriv (fun y ↦ q y t) x) (x t : ℝ) :
    ρ * c * (deriv (T x) t + τ_q * iteratedDeriv 2 (T x) t +
      (1 / 2) * τ_q ^ 2 * iteratedDeriv 3 (T x) t) =
    k * (iteratedDeriv 2 (fun y ↦ T y t) x +
      τ_T * deriv (fun s ↦ iteratedDeriv 2 (fun y ↦ T y s) x) t) := by
  have _hT2 : ContDiff ℝ 2 (Function.uncurry T) := hT.of_le (by norm_num)
  have hq2 : ContDiff ℝ 2 (Function.uncurry q) := hq.of_le (by norm_num)
  have hT_t_cont : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (T p.1) p.2) := by
    have hfd : (fun p : ℝ × ℝ ↦ deriv (T p.1) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry T) p (0, 1) := by
      ext ⟨y, s⟩
      have hd : HasDerivAt (T y) (fderiv ℝ (Function.uncurry T) (y, s) (0, 1)) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ (y, u)) (0, 1) s :=
          (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
        exact (hT.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt s hp
      exact hd.deriv
    rw [hfd]
    exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp
      (hT.fderiv_right (m := 2) (by norm_num))
  have hq_t_cont : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (q p.1) p.2) := by
    have hfd : (fun p : ℝ × ℝ ↦ deriv (q p.1) p.2) =
        fun p ↦ fderiv ℝ (Function.uncurry q) p (0, 1) := by
      ext ⟨y, s⟩
      have hd : HasDerivAt (q y) (fderiv ℝ (Function.uncurry q) (y, s) (0, 1)) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ (y, u)) (0, 1) s :=
          (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
        exact (hq.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt s hp
      exact hd.deriv
    rw [hfd]
    exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp
      (hq.fderiv_right (m := 2) (by norm_num))
  have hswap : ∀ {F : ℝ × ℝ → ℝ}, ContDiff ℝ 2 F → ∀ x₀ t₀ : ℝ,
      deriv (fun s ↦ deriv (fun y ↦ F (y, s)) x₀) t₀ =
        deriv (fun y ↦ deriv (fun s ↦ F (y, s)) t₀) x₀ := by
    intro F hF x₀ t₀
    have h1 : ∀ s : ℝ, deriv (fun y ↦ F (y, s)) x₀ = fderiv ℝ F (x₀, s) (1, 0) := fun s ↦ by
      have hd : HasDerivAt (fun y ↦ F (y, s)) (fderiv ℝ F (x₀, s) (1, 0)) x₀ := by
        have hp : HasDerivAt (fun y : ℝ ↦ (y, s)) (1, 0) x₀ :=
          (hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ s)
        exact (hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt x₀ hp
      exact hd.deriv
    have h2 : ∀ y : ℝ, deriv (fun s ↦ F (y, s)) t₀ = fderiv ℝ F (y, t₀) (0, 1) := fun y ↦ by
      have hd : HasDerivAt (fun s ↦ F (y, s)) (fderiv ℝ F (y, t₀) (0, 1)) t₀ := by
        have hp : HasDerivAt (fun s : ℝ ↦ (y, s)) (0, 1) t₀ :=
          (hasDerivAt_const t₀ y).prodMk (hasDerivAt_id t₀)
        exact (hF.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t₀ hp
      exact hd.deriv
    simp_rw [h1, h2]
    have hf2 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (m := 1) (by norm_num)
    have hd_t : HasDerivAt (fun s ↦ fderiv ℝ F (x₀, s) (1, 0))
        ((fderiv ℝ (fderiv ℝ F) (x₀, t₀) (0, 1)) (1, 0)) t₀ := by
      have hp : HasDerivAt (fun s : ℝ ↦ (x₀, s)) (0, 1) t₀ :=
        (hasDerivAt_const t₀ x₀).prodMk (hasDerivAt_id t₀)
      have hcomp :=
        (hf2.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t₀ hp
      exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp_hasDerivAt t₀ hcomp
    have hd_x : HasDerivAt (fun y ↦ fderiv ℝ F (y, t₀) (0, 1))
        ((fderiv ℝ (fderiv ℝ F) (x₀, t₀) (1, 0)) (0, 1)) x₀ := by
      have hp : HasDerivAt (fun y : ℝ ↦ (y, t₀)) (1, 0) x₀ :=
        (hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ t₀)
      have hcomp :=
        (hf2.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt x₀ hp
      exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp_hasDerivAt x₀ hcomp
    rw [hd_t.deriv, hd_x.deriv]
    exact ((hF.contDiffAt (x := (x₀, t₀))).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hT_x_cont : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (fun y ↦ T y p.2) p.1) := by
    have hfd : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ T y p.2) p.1) =
        fun p ↦ fderiv ℝ (Function.uncurry T) p (1, 0) := by
      ext ⟨y, s⟩
      have hd : HasDerivAt (fun z ↦ T z s) (fderiv ℝ (Function.uncurry T) (y, s) (1, 0)) y := by
        have hp : HasDerivAt (fun z : ℝ ↦ (z, s)) (1, 0) y :=
          (hasDerivAt_id y).prodMk (hasDerivAt_const y s)
        exact (hT.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt y hp
      exact hd.deriv
    rw [hfd]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).contDiff.comp
      (hT.fderiv_right (m := 2) (by norm_num))
  have h_dx_cat := congrArg (fun g : ℝ → ℝ ↦ deriv g x) (funext fun y ↦ hcat y t)
  have hq_diff0 : Differentiable ℝ (fun y ↦ q y t) :=
    (hq2.differentiable (by norm_num)).comp (differentiable_id.prodMk (differentiable_const t))
  have hq_diff1 : Differentiable ℝ (fun y ↦ deriv (q y) t) :=
    (hq_t_cont.differentiable (by norm_num)).comp
      (differentiable_id.prodMk (differentiable_const t))
  have hq_diff2 : Differentiable ℝ (fun y ↦ iteratedDeriv 2 (q y) t) := by
    have heq : (fun y ↦ iteratedDeriv 2 (q y) t) = fun y ↦ deriv (fun s ↦ deriv (q y) s) t := by
      ext y; rw [iteratedDeriv_succ', iteratedDeriv_one]
    rw [heq]
    have hfd : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ deriv (q p.1) s) p.2) =
        fun p ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ deriv (q r.1) r.2) p (0, 1) := by
      ext ⟨y, s⟩
      have hd : HasDerivAt (fun u ↦ deriv (q y) u)
          (fderiv ℝ (fun r : ℝ × ℝ ↦ deriv (q r.1) r.2) (y, s) (0, 1)) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ (y, u)) (0, 1) s :=
          (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
        exact (hq_t_cont.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt
          s hp
      exact hd.deriv
    have hc1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ deriv (q p.1) s) p.2) := by
      rw [hfd]
      exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp
        (hq_t_cont.fderiv_right (m := 1) (by norm_num))
    exact (hc1.differentiable (by norm_num)).comp
      (differentiable_id.prodMk (differentiable_const t))
  have hTx_diff0 : Differentiable ℝ (fun y ↦ deriv (fun z ↦ T z t) y) :=
    (hT_x_cont.differentiable (by norm_num)).comp
      (differentiable_id.prodMk (differentiable_const t))
  have hTx_diff1 : Differentiable ℝ (fun y ↦ deriv (fun s ↦ deriv (fun z ↦ T z s) y) t) := by
    have hfd : (fun p : ℝ × ℝ ↦ deriv (fun s ↦ deriv (fun z ↦ T z s) p.1) p.2) =
        fun p ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ deriv (fun z ↦ T z r.2) r.1) p (0, 1) := by
      ext ⟨y, s⟩
      have hd : HasDerivAt (fun u ↦ deriv (fun z ↦ T z u) y)
          (fderiv ℝ (fun r : ℝ × ℝ ↦ deriv (fun z ↦ T z r.2) r.1) (y, s) (0, 1)) s := by
        have hp : HasDerivAt (fun u : ℝ ↦ (y, u)) (0, 1) s :=
          (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
        exact (hT_x_cont.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt
          s hp
      exact hd.deriv
    have hc1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun s ↦ deriv (fun z ↦ T z s) p.1) p.2) := by
      rw [hfd]
      exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp
        (hT_x_cont.fderiv_right (m := 1) (by norm_num))
    exact (hc1.differentiable (by norm_num)).comp
      (differentiable_id.prodMk (differentiable_const t))
  have h_lhs : deriv (fun y ↦ q y t + τ_q * deriv (q y) t +
        (1 / 2) * τ_q ^ 2 * iteratedDeriv 2 (q y) t) x =
      deriv (fun y ↦ q y t) x + τ_q * deriv (fun y ↦ deriv (q y) t) x +
        (1 / 2) * τ_q ^ 2 * deriv (fun y ↦ iteratedDeriv 2 (q y) t) x := by
    have hd := (((hq_diff0 x).hasDerivAt.add ((hq_diff1 x).hasDerivAt.const_mul τ_q)).add
      ((hq_diff2 x).hasDerivAt.const_mul ((1 / 2) * τ_q ^ 2)))
    change HasDerivAt (fun y ↦ q y t + τ_q * deriv (q y) t +
      (1 / 2) * τ_q ^ 2 * iteratedDeriv 2 (q y) t) _ x at hd
    rw [hd.deriv]
  have h_rhs : deriv (fun y ↦ -k * (deriv (fun z ↦ T z t) y +
        τ_T * deriv (fun s ↦ deriv (fun z ↦ T z s) y) t)) x =
      -k * (iteratedDeriv 2 (fun y ↦ T y t) x +
        τ_T * deriv (fun s ↦ iteratedDeriv 2 (fun y ↦ T y s) x) t) := by
    have hd := ((hTx_diff0 x).hasDerivAt.add ((hTx_diff1 x).hasDerivAt.const_mul τ_T)).const_mul
      (-k)
    change HasDerivAt (fun y ↦ -k * (deriv (fun z ↦ T z t) y +
      τ_T * deriv (fun s ↦ deriv (fun z ↦ T z s) y) t)) _ x at hd
    rw [hd.deriv, ← iteratedDeriv_one (f := fun z ↦ T z t), ← iteratedDeriv_succ]
    have hswap2 : deriv (fun y ↦ deriv (fun s ↦ deriv (fun z ↦ T z s) y) t) x =
        deriv (fun s ↦ iteratedDeriv 2 (fun y ↦ T y s) x) t := by
      have heq : (fun s ↦ iteratedDeriv 2 (fun y ↦ T y s) x) =
          fun s ↦ deriv (fun y ↦ deriv (fun z ↦ T z s) y) x := by
        ext s; rw [iteratedDeriv_succ', iteratedDeriv_one]
      rw [heq]
      exact (hswap hT_x_cont x t).symm
    rw [hswap2]
  rw [h_lhs, h_rhs] at h_dx_cat
  have hswap_q1 : deriv (fun y ↦ deriv (q y) t) x = deriv (fun s ↦ deriv (fun y ↦ q y s) x) t :=
    (hswap hq2 x t).symm
  have hswap_q2 : deriv (fun y ↦ iteratedDeriv 2 (q y) t) x =
      iteratedDeriv 2 (fun s ↦ deriv (fun y ↦ q y s) x) t := by
    have heq : (fun y ↦ iteratedDeriv 2 (q y) t) = fun y ↦ deriv (fun s ↦ deriv (q y) s) t := by
      ext y; rw [iteratedDeriv_succ', iteratedDeriv_one]
    rw [heq, ← hswap hq_t_cont x t, iteratedDeriv_succ', iteratedDeriv_one]
    congr 1; ext s
    exact (hswap hq2 x s).symm
  have he1 : deriv (fun s ↦ deriv (fun y ↦ q y s) x) t = -(ρ * c) * iteratedDeriv 2 (T x) t := by
    have hcongr := congrArg (fun g : ℝ → ℝ ↦ deriv g t)
      (funext fun s ↦ show deriv (fun y ↦ q y s) x = -(ρ * c) * deriv (T x) s by
        linarith [henergy x s])
    have hdT : Differentiable ℝ (deriv (T x)) :=
      ((hT_t_cont.differentiable (by norm_num)).comp
        ((differentiable_const x).prodMk differentiable_id))
    rw [hcongr, deriv_const_mul (-(ρ * c)) hdT.differentiableAt,
      iteratedDeriv_succ', iteratedDeriv_one]
  have he2 : iteratedDeriv 2 (fun s ↦ deriv (fun y ↦ q y s) x) t =
      -(ρ * c) * iteratedDeriv 3 (T x) t := by
    have hcongr := congrArg (fun g : ℝ → ℝ ↦ iteratedDeriv 2 g t)
      (funext fun s ↦ show deriv (fun y ↦ q y s) x = -(ρ * c) * deriv (T x) s by
        linarith [henergy x s])
    have h3 : iteratedDeriv 3 (T x) t = iteratedDeriv 2 (deriv (T x)) t := by
      rw [iteratedDeriv_succ']
    rw [hcongr, iteratedDeriv_const_mul_field, h3]
  have he0 : deriv (fun y ↦ q y t) x = -(ρ * c) * deriv (T x) t := by
    linarith [henergy x t]
  rw [hswap_q1, hswap_q2, he0, he1, he2] at h_dx_cat
  linear_combination -h_dx_cat

/-! ### Section 4.3: Fractional Integral Equation ($\eta < 0$) -/

/-- **Fractional integral of a derivative identity (Section 4.3)**: for $\beta > 0$, $t \ge 0$, and
$f \in C^1([0, \infty))$,
$$(I_{0^+}^{1 + \beta} f')(t) = (I_{0^+}^\beta f)(t) - f(0)\frac{t^\beta}{\Gamma(1 + \beta)}.$$ -/
theorem riemannLiouvilleIntegral_one_add_deriv {β t : ℝ} {f : ℝ → ℝ}
    (hβ : 0 < β) (ht : 0 ≤ t) (hf : ContDiffOn ℝ 1 f (Ici 0)) :
    MeasureTheory.riemannLiouvilleIntegral (1 + β) 0 (deriv f) t =
      MeasureTheory.riemannLiouvilleIntegral β 0 f t - f 0 * (t ^ β / Real.Gamma (1 + β)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [MeasureTheory.riemannLiouvilleIntegral_same, Real.zero_rpow hβ.ne']
  let g : ℝ → ℝ := derivWithin f (Ici 0)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono Icc_subset_Ici_self
  have hg_eq : EqOn g (deriv f) (Ioo 0 t) := fun τ hτ ↦
    derivWithin_of_mem_nhds (Ici_mem_nhds hτ.1)
  have h1_int : ∀ τ ∈ Icc 0 t, MeasureTheory.riemannLiouvilleIntegral 1 0 g τ = f τ - f 0 := by
    intro τ hτ
    rcases hτ.1.eq_or_lt with rfl | hτ_pos
    · simp [MeasureTheory.riemannLiouvilleIntegral_same]
    · rw [MeasureTheory.riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hτ_pos.le]
      have hderiv : ∀ u ∈ Ioo 0 τ, HasDerivAt f (g u) u := fun u hu ↦ by
        rw [hg_eq ⟨hu.1, hu.2.trans_le hτ.2⟩]
        exact ((hf.differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds hu.1)).hasDerivAt
      have hint_g : IntervalIntegrable g volume 0 τ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hτ_pos.le).mpr
          (hg_cont.mono (Icc_subset_Icc_right hτ.2)).integrableOn_Icc
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ_pos.le
        (hf.continuousOn.mono (Icc_subset_Ici_self.trans' (Icc_subset_Icc_right hτ.2)))
        hderiv hint_g
  have hsemi := MeasureTheory.riemannLiouvilleIntegral_riemannLiouvilleIntegral
    (α := β) (β := 1) (a := 0) (b := t) (x := t) hβ zero_lt_one hg_cont
    ⟨ht_pos.le, le_rfl⟩
  rw [add_comm β 1] at hsemi
  have hcongr1 : MeasureTheory.riemannLiouvilleIntegral (1 + β) 0 g t =
      MeasureTheory.riemannLiouvilleIntegral (1 + β) 0 (deriv f) t :=
    MeasureTheory.riemannLiouvilleIntegral_congr hg_eq
  have hcongr2 : MeasureTheory.riemannLiouvilleIntegral β 0
      (MeasureTheory.riemannLiouvilleIntegral 1 0 g) t =
      MeasureTheory.riemannLiouvilleIntegral β 0 (f - fun _ : ℝ ↦ f 0) t :=
    MeasureTheory.riemannLiouvilleIntegral_congr fun τ hτ ↦ h1_int τ ⟨hτ.1.le, hτ.2.le⟩
  have hf_int : MeasureTheory.RiemannLiouvilleIntegrable β 0 f t :=
    (hf.continuousOn.mono Icc_subset_Ici_self).riemannLiouvilleIntegrable hβ
  have hc_int : MeasureTheory.RiemannLiouvilleIntegrable β 0 (fun _ : ℝ ↦ f 0) t :=
    continuousOn_const.riemannLiouvilleIntegrable hβ
  rw [← hcongr1, ← hsemi, hcongr2, MeasureTheory.riemannLiouvilleIntegral_sub hf_int hc_int,
    MeasureTheory.riemannLiouvilleIntegral_const hβ ht_pos.le (f 0), sub_zero, smul_eq_mul,
    mul_comm, add_comm β 1]

/-- Specialization of `pHatTilde` at $\eta = -\beta$ gives `pHatTildeNeg` (`Pksn`). -/
theorem pHatTilde_neg_eta_eq_pHatTildeNeg (v α β ε k : ℝ) {s : ℝ} (hs : 0 < s) :
    pHatTilde v α (-β) ε k s = pHatTildeNeg v α β ε k s := by
  change (s ^ (-β - 1) * (s ^ ε + α)) / (s ^ (-β) * (s ^ ε + α) + v ^ 2 * k ^ 2) =
    (1 / s) * ((s ^ ε + α) / (s ^ ε + α + s ^ β * v ^ 2 * k ^ 2))
  have hsβ : 0 < s ^ β := Real.rpow_pos_of_pos hs β
  have h1 : s ^ (-β - 1) = (1 / s) * (s ^ β)⁻¹ := by
    rw [show -β - 1 = -1 + -β by ring, Real.rpow_add hs, Real.rpow_neg_one,
      Real.rpow_neg hs.le, one_div]
  have h2 : s ^ (-β) = (s ^ β)⁻¹ := Real.rpow_neg hs.le β
  rw [h1, h2]
  field_simp [hs.ne', hsβ.ne']

/-- Specialization of `pTilde` at $\eta = -\beta$ gives `pTildeNeg` (`Pxsn`) for $s > 0$. -/
theorem pTilde_neg_eta_eq_pTildeNeg {v α β ε x s : ℝ} (hs : 0 < s) :
    pTilde v α (-β) ε x s = pTildeNeg v α β ε x s := by
  change (Real.sqrt (s ^ (-β) * (s ^ ε + α)) / (2 * v * s)) *
      Real.exp (-(Real.sqrt (s ^ (-β) * (s ^ ε + α)) * |x| / v)) =
    (1 / (2 * v * s)) * Real.sqrt ((s ^ ε + α) / s ^ β) *
      Real.exp (-((|x| / v) * Real.sqrt ((s ^ ε + α) / s ^ β)))
  have hquot : s ^ (-β) * (s ^ ε + α) = (s ^ ε + α) / s ^ β := by
    rw [Real.rpow_neg hs.le, div_eq_mul_inv, mul_comm]
  rw [hquot]
  ring

/-- **Laplace–Fourier solution of the fractional integral equation (`gfi` $\leftrightarrow$
`Pksn`)**: for $\eta = -\beta$ with $0 < \beta < \epsilon$, $\alpha \ge 0$, and $s > 0$,
$$s^{\epsilon - \beta} \hat{\tilde{P}} - s^{\epsilon - \beta - 1} +
\alpha \left(s^{-\beta}\hat{\tilde{P}} - s^{-1 - \beta}\right) = -v^2 k^2 \hat{\tilde{P}}
\iff \hat{\tilde{P}} = \mathrm{pHatTildeNeg}(v, \alpha, \beta, \epsilon, k, s).$$ -/
theorem pHatTildeNeg_iff_gfi_laplace {v α β ε k s : ℝ} (hα : 0 ≤ α) (hs : 0 < s) (Phat : ℂ) :
    ((s ^ (ε - β) : ℝ) : ℂ) * Phat - ((s ^ (ε - β - 1) : ℝ) : ℂ) +
        (α : ℂ) * (((s ^ (-β) : ℝ) : ℂ) * Phat - ((s ^ (-1 - β) : ℝ) : ℂ)) =
      -((v ^ 2 * k ^ 2 : ℝ) : ℂ) * Phat ↔
      Phat = (pHatTildeNeg v α β ε k s : ℂ) := by
  have h1 : ε - β = (-β) + ε := by ring
  have h2 : (-1 - β : ℝ) = (-β) - 1 := by ring
  rw [h1, h2, ← pHatTilde_neg_eta_eq_pHatTildeNeg v α β ε k hs]
  have heq := pHatTilde_iff_telegraph_laplace_regimes (v := v) (α := α) (η := -β) (ε := ε)
    (k := k) (s := s) hα hs 1 le_rfl (fun _ ↦ 1) rfl
    (fun j hj ↦ by simp at hj) Phat
  have hpoly : caputoInitPoly 1 (-β + ε) s (fun _ ↦ 1) = ((s ^ (-β + ε - 1) : ℝ) : ℂ) := by
    change ∑ j ∈ Finset.range 1, ((s ^ ((-β + ε) - 1 - (j : ℝ)) : ℝ) : ℂ) * (1 : ℂ) = _
    rw [Finset.sum_range_one, Nat.cast_zero, sub_zero, mul_one]
  rw [hpoly] at heq
  simpa only [mul_sub, mul_assoc, mul_one, Complex.ofReal_mul] using heq

/-- Forward spatial Fourier transform of `pTildeNeg` equals `pHatTildeNeg` for $v > 0, \alpha \ge 0,
s > 0$. -/
theorem fourier_pTildeNeg_eq {v α β ε k s : ℝ} (hv : 0 < v) (hα : 0 ≤ α) (hs : 0 < s) :
    (∫ x : ℝ, Complex.exp ((k : ℂ) * x * Complex.I) * (pTildeNeg v α β ε x s : ℂ)) =
      (pHatTildeNeg v α β ε k s : ℂ) := by
  have h1 : (fun x : ℝ ↦ Complex.exp ((k : ℂ) * x * Complex.I) * (pTildeNeg v α β ε x s : ℂ)) =
      fun x : ℝ ↦ Complex.exp ((k : ℂ) * x * Complex.I) * (pTilde v α (-β) ε x s : ℂ) := by
    ext x; rw [pTilde_neg_eta_eq_pTildeNeg hs]
  rw [h1, fourier_pTilde_eq_pHatTilde hv hα hs, pHatTilde_neg_eta_eq_pHatTildeNeg v α β ε k hs]

/-- Inverse spatial Fourier transform of `pHatTildeNeg` equals `pTildeNeg` for $v > 0, \alpha \ge 0,
s > 0$. -/
theorem inv_fourier_pHatTildeNeg_eq {v α β ε x s : ℝ} (hv : 0 < v) (hα : 0 ≤ α) (hs : 0 < s) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ k : ℝ, Complex.exp (-(k : ℂ) * x * Complex.I) * (pHatTildeNeg v α β ε k s : ℂ)) =
      (pTildeNeg v α β ε x s : ℂ) := by
  have h1 : (∫ k : ℝ, Complex.exp (-(k : ℂ) * x * Complex.I) *
        (pHatTildeNeg v α β ε k s : ℂ)) =
      ∫ k : ℝ, Complex.exp (-(k : ℂ) * x * Complex.I) * (pHatTilde v α (-β) ε k s : ℂ) := by
    refine integral_congr_ae (.of_forall fun k ↦ ?_)
    dsimp only
    rw [pHatTilde_neg_eta_eq_pHatTildeNeg v α β ε k hs]
  rw [h1, inv_fourier_pHatTilde_eq_pTilde hv hα hs, pTilde_neg_eta_eq_pTildeNeg hs]

/-- Small-$s$ limit $\lim_{s \to 0^+} \tilde{P}(x, s) = 0$ for $x \ne 0$, $\alpha > 0$, and
$0 < \beta < \epsilon$. -/
theorem tendsto_pTildeNeg_nhdsGT_zero {v α β ε x : ℝ} (hv : 0 < v) (hα : 0 < α)
    (hβ : 0 < β) (hx : x ≠ 0) :
    Tendsto (pTildeNeg v α β ε x) (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := (|x| / v) * Real.sqrt α
  have hc : 0 < c := mul_pos (div_pos (abs_pos.mpr hx) hv) (Real.sqrt_pos.mpr hα)
  let u : ℝ → ℝ := fun s ↦ (|x| / v) * Real.sqrt ((s ^ ε + α) / s ^ β)
  have hu_ge : ∀ s ∈ Ioc (0 : ℝ) 1, c * s ^ (-(β / 2)) ≤ u s := by
    intro s hs
    dsimp only [u, c]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg x) hv.le)
    have h1 : α * s ^ (-β) ≤ (s ^ ε + α) / s ^ β := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hs.1.le, mul_comm α (s ^ (-β)),
        mul_comm (s ^ ε + α) (s ^ (-β))]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.rpow_pos_of_pos hs.1 ε])
        (Real.rpow_nonneg hs.1.le _)
    have h2 : Real.sqrt α * s ^ (-(β / 2)) = Real.sqrt (α * s ^ (-β)) := by
      rw [Real.sqrt_mul hα.le, Real.sqrt_eq_rpow (s ^ (-β)), ← Real.rpow_mul hs.1.le]
      congr 2; ring
    rw [h2]
    exact Real.sqrt_le_sqrt h1
  have hu_top : Tendsto u (𝓝[>] 0) atTop := by
    have hpow0 : Tendsto (fun s : ℝ ↦ s ^ (β / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa [Real.zero_rpow (by positivity : β / 2 ≠ 0)] using
          ((Real.continuous_rpow_const (by positivity : 0 ≤ β / 2)).continuousAt
            (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
        exact Real.rpow_pos_of_pos hs _
    have hinv : Tendsto (fun s : ℝ ↦ c * s ^ (-(β / 2))) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun s : ℝ ↦ c * (s ^ (β / 2))⁻¹) (𝓝[>] 0) atTop :=
        (tendsto_inv_nhdsGT_zero.comp hpow0).const_mul_atTop hc
      refine h1.congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
      rw [Real.rpow_neg hs.le]
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hinv
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with s hs0 hs1
    exact hu_ge s ⟨hs0, hs1.le⟩
  let n : ℕ := Nat.ceil (2 / β) + 1
  have hn_ge : 1 ≤ (n : ℝ) * (β / 2) := by
    have hceil : 2 / β ≤ (n : ℝ) := by
      dsimp only [n]
      exact (Nat.le_ceil (2 / β)).trans (by norm_cast; omega)
    have h1 : (2 / β) * (β / 2) ≤ (n : ℝ) * (β / 2) :=
      mul_le_mul_of_nonneg_right hceil (by positivity)
    have h2 : (2 / β) * (β / 2) = 1 := by field_simp [hβ.ne']
    linarith
  have hdom_lim : Tendsto (fun s : ℝ ↦ (1 / (2 * |x| * c ^ n)) * (u s ^ (n + 1) * Real.exp (-u s)))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)).comp hu_top
    simpa using h1.const_mul (1 / (2 * |x| * c ^ n))
  refine squeeze_zero' ?_ ?_ hdom_lim
  · filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
    have _hsβ : 0 < s ^ β := Real.rpow_pos_of_pos hs β
    have _hsε : 0 < s ^ ε := Real.rpow_pos_of_pos hs ε
    change 0 ≤ (1 / (2 * v * s)) * Real.sqrt ((s ^ ε + α) / s ^ β) *
      Real.exp (-((|x| / v) * Real.sqrt ((s ^ ε + α) / s ^ β)))
    positivity
  · filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with s hs0 hs1
    have hsβ : 0 < s ^ β := Real.rpow_pos_of_pos hs0 β
    have hsε : 0 < s ^ ε := Real.rpow_pos_of_pos hs0 ε
    have _hu_pos : 0 < u s := by
      dsimp only [u]
      positivity
    have hs_inv_le : s⁻¹ ≤ (u s / c) ^ n := by
      have h1 : s⁻¹ ≤ s ^ (-((n : ℝ) * (β / 2))) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1.le (by linarith)
      have h2 : s ^ (-((n : ℝ) * (β / 2))) = (s ^ (-(β / 2))) ^ n := by
        rw [← Real.rpow_natCast (s ^ (-(β / 2))) n, ← Real.rpow_mul hs0.le]
        congr 1; ring
      have h3 : s ^ (-(β / 2)) ≤ u s / c := (le_div_iff₀' hc).mpr (hu_ge s ⟨hs0, hs1.le⟩)
      exact h1.trans (h2 ▸ pow_le_pow_left₀ (Real.rpow_nonneg hs0.le _) h3 n)
    change (1 / (2 * v * s)) * Real.sqrt ((s ^ ε + α) / s ^ β) *
        Real.exp (-((|x| / v) * Real.sqrt ((s ^ ε + α) / s ^ β))) ≤ _
    have hrewrite : (1 / (2 * v * s)) * Real.sqrt ((s ^ ε + α) / s ^ β) *
        Real.exp (-((|x| / v) * Real.sqrt ((s ^ ε + α) / s ^ β))) =
        (1 / (2 * |x|)) * s⁻¹ * (u s * Real.exp (-u s)) := by
      dsimp only [u]
      have hx_ne : |x| ≠ 0 := (abs_pos.mpr hx).ne'
      field_simp [hv.ne', hs0.ne', hx_ne]
    rw [hrewrite]
    calc (1 / (2 * |x|)) * s⁻¹ * (u s * Real.exp (-u s))
        ≤ (1 / (2 * |x|)) * ((u s / c) ^ n) * (u s * Real.exp (-u s)) := by
          gcongr
      _ = (1 / (2 * |x| * c ^ n)) * (u s ^ (n + 1) * Real.exp (-u s)) := by
          have hpow : u s ^ n * u s = u s ^ (n + 1) := (pow_succ (u s) n).symm
          rw [div_pow]
          calc (1 / (2 * |x|)) * (u s ^ n / c ^ n) * (u s * Real.exp (-u s))
              = (1 / (2 * |x| * c ^ n)) * ((u s ^ n * u s) * Real.exp (-u s)) := by ring
            _ = (1 / (2 * |x| * c ^ n)) * (u s ^ (n + 1) * Real.exp (-u s)) := by rw [hpow]

/-- Large-$s$ limit $\lim_{s \to \infty} \tilde{P}(x, s) = 0$ when $\epsilon - \beta < 2$. -/
theorem tendsto_pTildeNeg_atTop {v α β ε x : ℝ} (hv : 0 < v) (hα : 0 ≤ α)
    (hε : 0 < ε) (hlt : ε < β + 2) :
    Tendsto (pTildeNeg v α β ε x) atTop (𝓝 0) := by
  let δ : ℝ := (2 - (ε - β)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let C : ℝ := Real.sqrt (1 + α) / (2 * v)
  have hdom : Tendsto (fun s : ℝ ↦ C * s ^ (-δ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hδ).const_mul C
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s (hs : 0 < s)
    have _hsβ : 0 < s ^ β := Real.rpow_pos_of_pos hs β
    have _hsε : 0 < s ^ ε := Real.rpow_pos_of_pos hs ε
    change 0 ≤ (1 / (2 * v * s)) * Real.sqrt ((s ^ ε + α) / s ^ β) *
      Real.exp (-((|x| / v) * Real.sqrt ((s ^ ε + α) / s ^ β)))
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s (hs1 : 1 ≤ s)
    have hs : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    change (1 / (2 * v * s)) * Real.sqrt ((s ^ ε + α) / s ^ β) *
      Real.exp (-((|x| / v) * Real.sqrt ((s ^ ε + α) / s ^ β))) ≤ C * s ^ (-δ)
    have hexp_le : Real.exp (-((|x| / v) * Real.sqrt ((s ^ ε + α) / s ^ β))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ (|x| / v) * Real.sqrt ((s ^ ε + α) / s ^ β) :=
          mul_nonneg (div_nonneg (abs_nonneg x) hv.le) (Real.sqrt_nonneg _)
        linarith)
    have h1_le : (1 : ℝ) ≤ s ^ ε := Real.one_le_rpow hs1 hε.le
    have hquot_le : (s ^ ε + α) / s ^ β ≤ (1 + α) * s ^ (ε - β) := by
      rw [Real.rpow_sub hs, div_eq_mul_inv, div_eq_mul_inv]
      have hnum : s ^ ε + α ≤ (1 + α) * s ^ ε := by nlinarith
      calc (s ^ ε + α) * (s ^ β)⁻¹ ≤ ((1 + α) * s ^ ε) * (s ^ β)⁻¹ :=
            mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr (Real.rpow_nonneg hs.le β))
        _ = (1 + α) * (s ^ ε * (s ^ β)⁻¹) := by ring
    have hsqrt_le : Real.sqrt ((s ^ ε + α) / s ^ β) ≤ Real.sqrt (1 + α) * s ^ ((ε - β) / 2) := by
      have hp : Real.sqrt (1 + α) * s ^ ((ε - β) / 2) = Real.sqrt ((1 + α) * s ^ (ε - β)) := by
        rw [Real.sqrt_mul (by linarith), Real.sqrt_eq_rpow (s ^ (ε - β)), ← Real.rpow_mul hs.le]
        congr 2; ring
      rw [hp]
      exact Real.sqrt_le_sqrt hquot_le
    calc (1 / (2 * v * s)) * Real.sqrt ((s ^ ε + α) / s ^ β) *
          Real.exp (-((|x| / v) * Real.sqrt ((s ^ ε + α) / s ^ β)))
        ≤ (1 / (2 * v * s)) * (Real.sqrt (1 + α) * s ^ ((ε - β) / 2)) * 1 := by
          gcongr
      _ = C * (s ^ ((ε - β) / 2) * s ^ (-1 : ℝ)) := by
          dsimp only [C]
          rw [Real.rpow_neg_one]
          field_simp [hv.ne', hs.ne']
      _ = C * s ^ (-δ) := by
          rw [← Real.rpow_add hs]
          dsimp only [δ]
          congr 2; ring

/-- **Non-monotonicity of the negative-$\eta$ spatial Laplace solution**: for $\alpha > 0$,
$0 < \beta < \epsilon < \beta + 2$, $v > 0$, and every $x \ne 0$, $s \mapsto \tilde{P}(x, s)$ is
positive on $(0, \infty)$ yet tends to $0$ as $s \to 0^+$ (and $s \to \infty$), so it is not
completely monotone on $(0, \infty)$. -/
theorem not_isCompletelyMonotoneOnIoi_pTildeNeg {v α β ε x : ℝ} (hv : 0 < v) (hα : 0 < α)
    (hβ : 0 < β) (hx : x ≠ 0) :
    ¬ TauCeti.IsCompletelyMonotoneOnIoi (pTildeNeg v α β ε x) := by
  intro hcm
  have hanti : AntitoneOn (pTildeNeg v α β ε x) (Ioi 0) :=
    antitoneOn_of_isCompletelyMonotoneOnIoi hcm
  have hpos1 : 0 < pTildeNeg v α β ε x 1 := by
    change 0 < (1 / (2 * v * 1)) * Real.sqrt (((1 : ℝ) ^ ε + α) / (1 : ℝ) ^ β) *
      Real.exp (-((|x| / v) * Real.sqrt (((1 : ℝ) ^ ε + α) / (1 : ℝ) ^ β)))
    rw [Real.one_rpow, Real.one_rpow]
    positivity
  have hlim0 := tendsto_pTildeNeg_nhdsGT_zero (v := v) (ε := ε) hv hα hβ hx
  obtain ⟨s₀, ⟨hs₀_gt, hs₀_lt1⟩, hs₀_val⟩ :=
    ((eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))).and
      (hlim0.eventually (gt_mem_nhds hpos1))).exists
  have hle := hanti (mem_Ioi.mpr hs₀_gt) (mem_Ioi.mpr zero_lt_one) hs₀_lt1.le
  linarith

/-- **Long-time asymptotic return to $\delta(x)$ (`t → ∞`, `s → 0+`)**: for $\alpha > 0$,
$\beta > 0$, $\epsilon > 0$, and every $k \in \mathbb{R}$,
$$\lim_{s \to 0^+} s \, \hat{\tilde{P}}(k, s) =
\lim_{s \to 0^+} \frac{s^\epsilon + \alpha}{s^\epsilon + \alpha + s^\beta v^2 k^2} = 1.$$ -/
theorem tendsto_mul_pHatTildeNeg_nhdsGT_zero {v α β ε k : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hε : 0 < ε) :
    Tendsto (fun s : ℝ ↦ s * pHatTildeNeg v α β ε k s) (𝓝[>] 0) (𝓝 1) := by
  have hε0 : Tendsto (fun s : ℝ ↦ s ^ ε) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hε.ne'] using
      ((Real.continuous_rpow_const hε.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
  have hβ0 : Tendsto (fun s : ℝ ↦ s ^ β) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hβ.ne'] using
      ((Real.continuous_rpow_const hβ.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun s : ℝ ↦ (s ^ ε + α) / (s ^ ε + α + s ^ β * v ^ 2 * k ^ 2))
      (𝓝[>] 0) (𝓝 ((0 + α) / (0 + α + 0 * v ^ 2 * k ^ 2))) :=
    (hε0.add tendsto_const_nhds).div
      ((hε0.add tendsto_const_nhds).add ((hβ0.mul_const (v ^ 2)).mul_const (k ^ 2)))
      (by linarith)
  rw [zero_add, zero_mul, zero_mul, add_zero, div_self hα.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with s (hs : 0 < s)
  change (s ^ ε + α) / (s ^ ε + α + s ^ β * v ^ 2 * k ^ 2) =
    s * ((1 / s) * ((s ^ ε + α) / (s ^ ε + α + s ^ β * v ^ 2 * k ^ 2)))
  field_simp [hs.ne']

end Papers.arxiv_2410_10608
