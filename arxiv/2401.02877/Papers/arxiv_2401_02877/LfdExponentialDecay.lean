module

public import Papers.arxiv_2401_02877.Defs
public import Papers.arxiv_2401_02877.KernelCalculus
public import Papers.arxiv_2401_02877.DecayLemma
public import Papers.arxiv_2401_02877.LandauEstimate
public import Papers.arxiv_2401_02877.LfdKernelBounds
public import Papers.arxiv_2401_02877.LfdEstimate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Exponential Convergence for the Landau--Fermi--Dirac Equation

This file formalizes the functional and asymptotic part of Section 4 (`\label{sec4}`, equations
`\eqref{bel}`--`\eqref{bel4}`) of Laurent Desvillettes, *Some remarks about the Link between the
Fisher information and Landau or Landau-Fermi-Dirac entropy dissipation* (`arXiv:2401.02877`):

1. **Weighted $L^2_6(\mathbb{R}^3)$ LFD Fisher Bound (Remark 3, `\eqref{bel}`)**:
   - `lfdWeightedCoeffA` ($A_f$) and `lfdWeightedCoeffB` ($B_f$).
   - `lfdFisherFunctional_le_of_weightedLp_two_six`: under $A_f D_{\gamma,\mathrm{LFD}}(f) \le 1$,
     bounds the quantum Fisher functional by $B_f D_{\gamma,\mathrm{LFD}}(f)$.
2. **Shifted Quantum Fisher Identity & Coercivity (`\eqref{bel2}`, `\eqref{bel3}`)**:
   - `lfdFisherFunctional_shifted_eq` (`\eqref{bel2}`): exact cross-term integration-by-parts
     identity shifting $K$ to $-2b_\varepsilon$.
   - `fermiDiracEquilibrium`, `fermiDiracEntropy`, and `relEntropyFermiDirac` (`\eqref{aaa}`).
   - `lfd_coercivity_step_bel3` (`\eqref{bel3}`): coercivity bound with remainder
     $12 (\varepsilon^2 / \kappa_0^4) M_\infty^2 \|f - \mathcal{M}_\varepsilon\|_{L^1}^2$.
3. **Section 4 Entropy--Entropy Dissipation & Exponential Decay (`\eqref{bel4}`)**:
   - `lfd_relEntropy_le_dissipation_bel4` (`\eqref{bel4}`): combining `\eqref{bel3}` with the
     Fermi--Dirac Csiszár--Kullback and logarithmic Sobolev inequalities.
   - `lfd_exponential_decay_of_threshold`: explicit exponential convergence to Fermi--Dirac
     equilibrium for sufficiently small $\varepsilon > 0$ via Lemma 1.
-/

@[expose] public section

namespace Papers.arxiv_2401_02877

open MeasureTheory Set
open scoped Gradient InnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma grad_coord_eq_fderiv (g : E3 → ℝ) (v : E3) (i : Fin 3) :
    ∇ g v i = fderiv ℝ g v (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

private lemma aem_coord_grad (g : E3 → ℝ) (i : Fin 3) :
    AEStronglyMeasurable (fun v : E3 ↦ ∇ g v i) volume :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
    (TauCeti.measurable_gradient g)).aestronglyMeasurable

/-! ### 1. Remark 3 Weighted LFD Fisher Functional Bound (`\eqref{bel}`) -/

section LfdExponentialDecay

/-- Weighted threshold coefficient $A_f$ in Remark 3 (`\eqref{bel}`), controlling the
Proposition 2 smallness condition via $\|f\|_{L^2_6(\mathbb{R}^3)} \le C_w$. -/
noncomputable def lfdWeightedCoeffA (κ₀ C_w : ℝ) : ℝ :=
  (32 / 27 : ℝ) * (28 * C_w ^ 2) * (1 + 2 * √Real.pi * C_w) * κ₀⁻¹

/-- Weighted coercivity constant $B_f$ in Remark 3 (`\eqref{bel}`), bounding the LFD Fisher
functional in terms of $\|f\|_{L^2_6(\mathbb{R}^3)} \le C_w$ and $\kappa_0$. -/
noncomputable def lfdWeightedCoeffB (κ₀ C_w : ℝ) : ℝ :=
  ((32 / 3 : ℝ) * κ₀⁻¹ * (28 * C_w ^ 2) * (1 + 2 * √Real.pi * C_w) +
    216 * (1 + 2 * √Real.pi * C_w) + 24 * (3 + 2 * √Real.pi * C_w)) * κ₀ ^ (-(2 : ℝ))

/-- Positivity of `lfdWeightedCoeffA` for `κ₀ > 0` and `C_w > 0`. -/
theorem lfdWeightedCoeffA_pos {κ₀ C_w : ℝ} (hκ₀ : 0 < κ₀) (hCw : 0 < C_w) :
    0 < lfdWeightedCoeffA κ₀ C_w := by
  dsimp only [lfdWeightedCoeffA]
  have hpi : 0 ≤ √Real.pi := Real.sqrt_nonneg Real.pi
  positivity

/-- Positivity of `lfdWeightedCoeffB` for `κ₀ > 0` and `C_w > 0`. -/
theorem lfdWeightedCoeffB_pos {κ₀ C_w : ℝ} (hκ₀ : 0 < κ₀) (hCw : 0 < C_w) :
    0 < lfdWeightedCoeffB κ₀ C_w := by
  dsimp only [lfdWeightedCoeffB]
  have hpi : 0 ≤ √Real.pi := Real.sqrt_nonneg Real.pi
  positivity

/-- **Remark 3 Weighted Estimate (`\eqref{bel}`)**: for $\gamma \in [0, 1]$, $\varepsilon > 0$,
$\kappa_0 > 0$, and $C_w > 0$, if $f > 0$ is normalized, $1 - \varepsilon f(v) \ge \kappa_0$,
$\|f\|_{L^2_6(\mathbb{R}^3)} \le C_w$, and $A_f D_{\gamma,\mathrm{LFD}}(f) \le 1$, then
$$\int_{\mathbb{R}^3} \left|\frac{\nabla f(v)}{f(v)(1 - \varepsilon f(v))} - K v\right|^2 f(v)\,dv
  \le B_f\,D_{\gamma,\mathrm{LFD}}(f).$$ -/
theorem lfdFisherFunctional_le_of_weightedLp_two_six {γ ε κ₀ C_w : ℝ}
    (hγ : γ ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hκ₀ : 0 < κ₀) (hCw : 0 < C_w)
    {f : E3 → ℝ} (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v)
    (hf_cd : ContDiff ℝ 1 f) (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume)
    (hf_w : MemWeightedLp 2 6 f) (hw_le : weightedLpNorm 2 6 f ≤ C_w)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hfisher : Integrable
      (fun v ↦ ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v - lfdLogIntegral ε f • v‖ ^ 2 * f v) volume)
    (hdiss_int : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    (hsmall_A : lfdWeightedCoeffA κ₀ C_w * lfdDissipation γ ε f ≤ 1) :
    lfdFisherFunctional ε f ≤ lfdWeightedCoeffB κ₀ C_w * lfdDissipation γ ε f := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hD_nn := lfdDissipation_nonneg (γ := γ) (ε := ε) hf0 (fun v ↦ le_trans hκ₀.le (hkap v))
  have hw_nn := weightedLpNorm_nonneg 2 6 f
  have hw_sq : weightedLpNorm 2 6 f ^ 2 ≤ C_w ^ 2 := pow_le_pow_left₀ hw_nn hw_le 2
  have hpi_lt : Real.pi < 4 := by linarith [Real.pi_lt_d4]
  have hsqrt_pi_le2 : √Real.pi ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hpi_sq_le16 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
  have hlp2_le : (eLpNorm f 2 volume).toReal ≤ C_w :=
    (toReal_eLpNorm_two_le_weightedLpNorm_two_six hf_w).trans hw_le
  have hlp2_sq_le : (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal ≤ C_w :=
    (toReal_eLpNorm_norm_sq_mul_le_weightedLpNorm_two_six hf_w).trans hw_le
  have hterm1 : (∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) ≤
      (28 * C_w ^ 2) * (1 + 2 * √Real.pi * C_w) := by
    have h4_prod := fourth_moment_mul_one_add_le_weightedLp_two_six hf hf0 hf_w
    have hc : 2 * Real.pi * √Real.pi + Real.pi ^ 2 / 4 ≤ 28 := by
      nlinarith [Real.sqrt_nonneg Real.pi]
    have h28 : (2 * Real.pi * √Real.pi + Real.pi ^ 2 / 4) * weightedLpNorm 2 6 f ^ 2 ≤
        28 * C_w ^ 2 := mul_le_mul hc hw_sq (sq_nonneg _) (by positivity)
    have h1_le : (1 : ℝ) ≤ 1 + 2 * √Real.pi * C_w := by nlinarith [Real.sqrt_nonneg Real.pi]
    calc (∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal)
        ≤ 28 * C_w ^ 2 := h4_prod.trans h28
      _ = (28 * C_w ^ 2) * 1 := (mul_one _).symm
      _ ≤ (28 * C_w ^ 2) * (1 + 2 * √Real.pi * C_w) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
  have hsmall : (∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) *
      κ₀⁻¹ * lfdDissipation γ ε f ≤ 27 / 32 := by
    have h1 : (∫ v, ‖v‖ ^ 4 * f v) * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) *
        κ₀⁻¹ * lfdDissipation γ ε f ≤
        (28 * C_w ^ 2) * (1 + 2 * √Real.pi * C_w) * κ₀⁻¹ * lfdDissipation γ ε f := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hterm1 (inv_nonneg.mpr hκ₀.le)) hD_nn
    have h2 : (28 * C_w ^ 2) * (1 + 2 * √Real.pi * C_w) * κ₀⁻¹ * lfdDissipation γ ε f =
        (27 / 32 : ℝ) * (lfdWeightedCoeffA κ₀ C_w * lfdDissipation γ ε f) := by
      dsimp only [lfdWeightedCoeffA]; ring
    linarith
  have hprop := lfdFisherFunctional_le_lfdDissipation hγ hε hκ₀ hf hf_pos hf_cd hkap hf4
    (memLp_two_of_memWeightedLp_two_six hf_w) (memLp_norm_sq_mul_of_memWeightedLp_two_six hf_w)
    hd hv3d hfisher hdiss_int hsmall
  have hcoeff_le :
      ((32 / 3 : ℝ) * κ₀⁻¹ * ((∫ v, ‖v‖ ^ 4 * f v) *
          (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal)) +
        216 * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) +
        24 * (3 + 2 * √Real.pi * (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal)) *
        κ₀ ^ (-(2 : ℝ)) ≤ lfdWeightedCoeffB κ₀ C_w := by
    dsimp only [lfdWeightedCoeffB]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hκ₀.le _)
    have ha : (32 / 3 : ℝ) * κ₀⁻¹ * ((∫ v, ‖v‖ ^ 4 * f v) *
        (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal)) ≤
        (32 / 3 : ℝ) * κ₀⁻¹ * ((28 * C_w ^ 2) * (1 + 2 * √Real.pi * C_w)) := by
      gcongr
    have hb : 216 * (1 + 2 * √Real.pi * (eLpNorm f 2 volume).toReal) ≤
        216 * (1 + 2 * √Real.pi * C_w) := by gcongr
    have hc : 24 * (3 + 2 * √Real.pi * (eLpNorm (fun v ↦ ‖v‖ ^ 2 * f v) 2 volume).toReal) ≤
        24 * (3 + 2 * √Real.pi * C_w) := by gcongr
    linarith
  exact hprop.trans (mul_le_mul_of_nonneg_right hcoeff_le hD_nn)

/-! ### 2. Shifted Quantum Fisher Identity & Coercivity (`\eqref{bel2}`, `\eqref{bel3}`) -/

/-- **Shifted LFD Fisher Identity (`\eqref{bel2}`)**: for any normalized $C^1$ density $f > 0$
with $1 - \varepsilon f(v) \ge \kappa_0 > 0$ and any $b \in \mathbb{R}$,
$$\int_{\mathbb{R}^3} \left|\frac{\nabla f(v)}{f(v)(1 - \varepsilon f(v))} + 2b v\right|^2 f(v)\,dv
  - 3\,(K + 2b)^2
  = \int_{\mathbb{R}^3}
    \left|\frac{\nabla f(v)}{f(v)(1 - \varepsilon f(v))} - K v\right|^2 f(v)\,dv.$$ -/
theorem lfdFisherFunctional_shifted_eq {ε κ₀ : ℝ} (hε : 0 < ε) (hκ₀ : 0 < κ₀)
    {f : E3 → ℝ} (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v)
    (hf_cd : ContDiff ℝ 1 f) (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hlog_int : Integrable (fun v ↦ Real.log (1 - ε * f v)) volume)
    (hvd : Integrable (fun v ↦ ‖v‖ * ‖∇ f v‖) volume)
    (hfisher : Integrable
      (fun v ↦ ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v - lfdLogIntegral ε f • v‖ ^ 2 * f v) volume)
    (b : ℝ) :
    (∫ v, ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v + (2 * b) • v‖ ^ 2 * f v) -
      3 * (lfdLogIntegral ε f + 2 * b) ^ 2 = lfdFisherFunctional ε f := by
  have hf0 : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have h1_pos : ∀ v, 0 < 1 - ε * f v := fun v ↦ lt_of_lt_of_le hκ₀ (hkap v)
  let K : ℝ := lfdLogIntegral ε f
  let c : ℝ := K + 2 * b
  let X : E3 → E3 := fun v ↦ (f v * (1 - ε * f v))⁻¹ • ∇ f v - K • v
  have hsplit_vec : ∀ v : E3,
      (f v * (1 - ε * f v))⁻¹ • ∇ f v + (2 * b) • v = X v + c • v := fun v ↦ by
    dsimp only [X, c]
    rw [add_smul]
    abel
  have hcoord_ibp : ∀ i : Fin 3,
      ∫ v : E3, (1 - ε * f v)⁻¹ * ∇ f v i * v i = K := by
    intro i
    let g : E3 → ℝ := negInvLogOneSub ε f
    have hg_cd : ContDiff ℝ 1 g := contDiff_negInvLogOneSub hκ₀ hf_cd hkap
    have hgrad_g : ∀ v : E3, ∇ g v i = (1 - ε * f v)⁻¹ * ∇ f v i := fun v ↦ by
      rw [grad_negInvLogOneSub hε hκ₀ hf_cd hkap]
      ring
    have hg_int : Integrable (fun v ↦ g v * v i) volume := by
      have h_abs : ∀ v : E3, |Real.log (1 - ε * f v)| ≤ ε * f v / κ₀ := fun v ↦ by
        have hk := hkap v
        have h1 : 1 - ε * f v ≤ 1 := by linarith [mul_pos hε (hf_pos v)]
        rw [abs_of_nonpos (Real.log_nonpos (h1_pos v).le h1)]
        have hinv := Real.log_inv (1 - ε * f v)
        have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr (h1_pos v))
        have hsub : (1 - ε * f v)⁻¹ - 1 = ε * f v / (1 - ε * f v) := by
          field_simp [(h1_pos v).ne']; ring
        have hdiv : ε * f v / (1 - ε * f v) ≤ ε * f v / κ₀ :=
          div_le_div_of_nonneg_left (mul_nonneg hε.le (hf0 v)) hκ₀ hk
        linarith
      have hnorm_f : Integrable (fun v : E3 ↦ ‖v‖ * f v) volume := by
        refine (hf.integrable.add hf.integrable_norm_sq).mono'
          (continuous_norm.aestronglyMeasurable.mul hf.integrable.aestronglyMeasurable)
          (ae_of_all _ fun v ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg v) (hf0 v)), Pi.add_apply]
        have hv1 : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [norm_nonneg v, sq_nonneg (‖v‖ - 1)]
        nlinarith [hf0 v]
      have hdom : Integrable (fun v : E3 ↦ (κ₀⁻¹) * (‖v‖ * f v)) volume :=
        hnorm_f.const_mul _
      refine hdom.mono' ((hg_cd.continuous.aestronglyMeasurable).mul
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable) (ae_of_all _ fun v ↦ ?_)
      dsimp only [g]
      rw [negInvLogOneSub_def, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_pos (inv_pos.mpr hε)]
      have hvi_le : |v i| ≤ ‖v‖ := by
        rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
      calc ε⁻¹ * |Real.log (1 - ε * f v)| * |v i|
          ≤ ε⁻¹ * (ε * f v / κ₀) * ‖v‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (h_abs v) (inv_nonneg.mpr hε.le)) hvi_le
              (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr hε.le)
                (div_nonneg (mul_nonneg hε.le (hf0 v)) hκ₀.le))
        _ = κ₀⁻¹ * (‖v‖ * f v) := by field_simp [hε.ne']
    have hgrad_g_int : Integrable (fun v ↦ ∇ g v i * v i) volume := by
      simp_rw [hgrad_g]
      refine (hvd.const_mul κ₀⁻¹).mono' ?_ (ae_of_all _ fun v ↦ ?_)
      · exact ((continuous_const.sub (continuous_const.mul hf_cd.continuous)).inv₀
          (fun v ↦ (h1_pos v).ne') |>.aestronglyMeasurable.mul
          (aem_coord_grad f i)).mul
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (h1_pos v))]
        have h1 : (1 - ε * f v)⁻¹ ≤ κ₀⁻¹ := inv_anti₀ hκ₀ (hkap v)
        have h2 : |∇ f v i| ≤ ‖∇ f v‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (∇ f v) i
        have h3 : |v i| ≤ ‖v‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
        calc (1 - ε * f v)⁻¹ * |∇ f v i| * |v i|
            ≤ κ₀⁻¹ * ‖∇ f v‖ * ‖v‖ :=
              mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (inv_nonneg.mpr hκ₀.le)) h3
                (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr hκ₀.le) (norm_nonneg _))
          _ = κ₀⁻¹ * (‖v‖ * ‖∇ f v‖) := by ring
    have hgrad_vi : ∀ v : E3, ∇ (EuclideanSpace.proj (𝕜 := ℝ) i) v i = 1 := fun v ↦ by
      rw [grad_coord_eq_fderiv]; change (fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) i) v)
        (EuclideanSpace.single i 1) = 1
      rw [(EuclideanSpace.proj (𝕜 := ℝ) i).fderiv]; simp
    have hg_dv : Integrable (fun v ↦ g v * ∇ (EuclideanSpace.proj (𝕜 := ℝ) i) v i) volume := by
      simp_rw [hgrad_vi, mul_one]
      exact hlog_int.const_mul (-ε⁻¹)
    have hibp := integral_mul_coord_grad_eq_neg hg_cd
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff i hg_int hgrad_g_int hg_dv
    simp_rw [hgrad_g, hgrad_vi, mul_one] at hibp
    have hibp' : ∫ v : E3, (1 - ε * f v)⁻¹ * ∇ f v i * v i = -∫ v : E3, g v := by
      change ∫ v : E3, (1 - ε * f v)⁻¹ * ∇ f v i * (EuclideanSpace.proj (𝕜 := ℝ) i) v =
        -∫ v : E3, g v
      linarith
    rw [hibp']
    dsimp only [g, K]
    simp_rw [negInvLogOneSub_def]
    rw [lfdLogIntegral_def, integral_const_mul]
    ring
  have hcross_int_fn : (fun v : E3 ↦ ⟪X v, v⟫_ℝ * f v) =
      fun v ↦ ((1 - ε * f v)⁻¹ * ∇ f v 0 * v 0 +
        (1 - ε * f v)⁻¹ * ∇ f v 1 * v 1 +
        (1 - ε * f v)⁻¹ * ∇ f v 2 * v 2) -
        K * (‖v‖ ^ 2 * f v) := by
    funext v
    dsimp only [X]
    rw [inner_sub_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
      starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three]
    field_simp [(hf_pos v).ne', (h1_pos v).ne']
  have hterm_int : ∀ i : Fin 3, Integrable (fun v : E3 ↦ (1 - ε * f v)⁻¹ * ∇ f v i * v i) volume :=
    fun i ↦ by
      refine (hvd.const_mul κ₀⁻¹).mono' ?_ (ae_of_all _ fun v ↦ ?_)
      · exact ((continuous_const.sub (continuous_const.mul hf_cd.continuous)).inv₀
          (fun v ↦ (h1_pos v).ne') |>.aestronglyMeasurable.mul
          (aem_coord_grad f i)).mul
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (h1_pos v))]
        have h1 : (1 - ε * f v)⁻¹ ≤ κ₀⁻¹ := inv_anti₀ hκ₀ (hkap v)
        have h2 : |∇ f v i| ≤ ‖∇ f v‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (∇ f v) i
        have h3 : |v i| ≤ ‖v‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v i
        calc (1 - ε * f v)⁻¹ * |∇ f v i| * |v i|
            ≤ κ₀⁻¹ * ‖∇ f v‖ * ‖v‖ :=
              mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (inv_nonneg.mpr hκ₀.le)) h3
                (abs_nonneg _) (mul_nonneg (inv_nonneg.mpr hκ₀.le) (norm_nonneg _))
          _ = κ₀⁻¹ * (‖v‖ * ‖∇ f v‖) := by ring
  have hcross_integrable : Integrable (fun v : E3 ↦ ⟪X v, v⟫_ℝ * f v) volume := by
    rw [hcross_int_fn]
    exact (((hterm_int 0).add (hterm_int 1)).add (hterm_int 2)).sub
      (hf.integrable_norm_sq.const_mul K)
  have hcross_zero : ∫ v : E3, ⟪X v, v⟫_ℝ * f v = 0 := by
    rw [hcross_int_fn,
      integral_sub
        (f := fun v : E3 ↦ (1 - ε * f v)⁻¹ * ∇ f v 0 * v 0 +
          (1 - ε * f v)⁻¹ * ∇ f v 1 * v 1 + (1 - ε * f v)⁻¹ * ∇ f v 2 * v 2)
        (g := fun v : E3 ↦ K * (‖v‖ ^ 2 * f v))
        (((hterm_int 0).add (hterm_int 1)).add (hterm_int 2))
        (hf.integrable_norm_sq.const_mul K),
      integral_add
        (f := fun v : E3 ↦ (1 - ε * f v)⁻¹ * ∇ f v 0 * v 0 + (1 - ε * f v)⁻¹ * ∇ f v 1 * v 1)
        (g := fun v : E3 ↦ (1 - ε * f v)⁻¹ * ∇ f v 2 * v 2)
        ((hterm_int 0).add (hterm_int 1)) (hterm_int 2),
      integral_add
        (f := fun v : E3 ↦ (1 - ε * f v)⁻¹ * ∇ f v 0 * v 0)
        (g := fun v : E3 ↦ (1 - ε * f v)⁻¹ * ∇ f v 1 * v 1)
        (hterm_int 0) (hterm_int 1),
      hcoord_ibp 0, hcoord_ibp 1, hcoord_ibp 2, integral_const_mul, hf.2.2]
    ring
  have hnorm_exp : (fun v : E3 ↦ ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v + (2 * b) • v‖ ^ 2 * f v) =
      fun v ↦ (‖X v‖ ^ 2 * f v + (2 * c) * (⟪X v, v⟫_ℝ * f v)) +
        c ^ 2 * (‖v‖ ^ 2 * f v) := by
    funext v
    rw [hsplit_vec v, norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow,
      sq_abs]
    ring
  rw [hnorm_exp,
    integral_add
      (f := fun v : E3 ↦ ‖X v‖ ^ 2 * f v + (2 * c) * (⟪X v, v⟫_ℝ * f v))
      (g := fun v : E3 ↦ c ^ 2 * (‖v‖ ^ 2 * f v))
      (hfisher.add (hcross_integrable.const_mul (2 * c)))
      (hf.integrable_norm_sq.const_mul (c ^ 2)),
    integral_add
      (f := fun v : E3 ↦ ‖X v‖ ^ 2 * f v)
      (g := fun v : E3 ↦ (2 * c) * (⟪X v, v⟫_ℝ * f v))
      hfisher (hcross_integrable.const_mul (2 * c)),
    integral_const_mul, integral_const_mul, hcross_zero, hf.2.2, lfdFisherFunctional_def]
  dsimp only [X, K, c]
  ring

/-- Fermi--Dirac equilibrium distribution:
$\mathcal{M}_\varepsilon(v) = \frac{a_\varepsilon e^{-b_\varepsilon |v|^2}}{1 +
  \varepsilon a_\varepsilon e^{-b_\varepsilon |v|^2}}$. -/
noncomputable def fermiDiracEquilibrium (ε a b : ℝ) (v : E3) : ℝ :=
  a * Real.exp (-b * ‖v‖ ^ 2) / (1 + ε * a * Real.exp (-b * ‖v‖ ^ 2))

/-- Unfolding lemma for `fermiDiracEquilibrium`. -/
theorem fermiDiracEquilibrium_def (ε a b : ℝ) (v : E3) :
    fermiDiracEquilibrium ε a b v =
      a * Real.exp (-b * ‖v‖ ^ 2) / (1 + ε * a * Real.exp (-b * ‖v‖ ^ 2)) := rfl

/-- Fermi--Dirac entropy functional (`\eqref{aaa}`):
$S_\varepsilon(f) := -\frac{1}{\varepsilon} \int_{\mathbb{R}^3} [\varepsilon f \log(\varepsilon f) +
  (1 - \varepsilon f)\log(1 - \varepsilon f)]\,dv$. -/
noncomputable def fermiDiracEntropy (ε : ℝ) (f : E3 → ℝ) : ℝ :=
  -ε⁻¹ * ∫ v, ((ε * f v) * Real.log (ε * f v) + (1 - ε * f v) * Real.log (1 - ε * f v))

/-- Unfolding lemma for `fermiDiracEntropy`. -/
theorem fermiDiracEntropy_def (ε : ℝ) (f : E3 → ℝ) :
    fermiDiracEntropy ε f =
      -ε⁻¹ * ∫ v, ((ε * f v) * Real.log (ε * f v) + (1 - ε * f v) * Real.log (1 - ε * f v)) := rfl

/-- Fermi--Dirac relative entropy
$H(f|\mathcal{M}_\varepsilon) := S_\varepsilon(\mathcal{M}_\varepsilon) - S_\varepsilon(f)$
(`\eqref{aaa}`). -/
noncomputable def relEntropyFermiDirac (ε : ℝ) (f M_eq : E3 → ℝ) : ℝ :=
  fermiDiracEntropy ε M_eq - fermiDiracEntropy ε f

/-- Unfolding lemma for `relEntropyFermiDirac`. -/
theorem relEntropyFermiDirac_def (ε : ℝ) (f M_eq : E3 → ℝ) :
    relEntropyFermiDirac ε f M_eq = fermiDiracEntropy ε M_eq - fermiDiracEntropy ε f := rfl

/-- **Coercivity Step (`\eqref{bel3}`)**: combining `\eqref{bel2}`, Remark 3 (`\eqref{bel}`), and
the `\cite{ABDL}` Lemma 3.1 bound
$|K + 2b_\varepsilon| \le \frac{2\varepsilon}{\kappa_0^2} M_\infty
  \|f - \mathcal{M}_\varepsilon\|_{L^1(\mathbb{R}^3)}$
gives
$$\int_{\mathbb{R}^3} \left|\frac{\nabla f}{f(1 - \varepsilon f)} + 2b_\varepsilon v\right|^2 f\,dv
  - 12\,\frac{\varepsilon^2}{\kappa_0^4} M_\infty^2
    \|f - \mathcal{M}_\varepsilon\|_{L^1(\mathbb{R}^3)}^2
  \le B_f\,D_{\gamma,\mathrm{LFD}}(f).$$ -/
theorem lfd_coercivity_step_bel3 {γ ε κ₀ C_w b M_inf l1_diff : ℝ}
    (hγ : γ ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hκ₀ : 0 < κ₀) (hCw : 0 < C_w)
    (hM_nn : 0 ≤ M_inf) (hl1_nn : 0 ≤ l1_diff)
    {f : E3 → ℝ} (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v)
    (hf_cd : ContDiff ℝ 1 f) (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hlog_int : Integrable (fun v ↦ Real.log (1 - ε * f v)) volume)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume)
    (hf_w : MemWeightedLp 2 6 f) (hw_le : weightedLpNorm 2 6 f ≤ C_w)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hfisher : Integrable
      (fun v ↦ ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v - lfdLogIntegral ε f • v‖ ^ 2 * f v) volume)
    (hdiss_int : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    (hsmall_A : lfdWeightedCoeffA κ₀ C_w * lfdDissipation γ ε f ≤ 1)
    (hK_bound : |lfdLogIntegral ε f + 2 * b| ≤ (2 * ε / κ₀ ^ 2) * M_inf * l1_diff) :
    (∫ v, ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v + (2 * b) • v‖ ^ 2 * f v) -
      12 * (ε ^ 2 / κ₀ ^ 4) * M_inf ^ 2 * l1_diff ^ 2 ≤
      lfdWeightedCoeffB κ₀ C_w * lfdDissipation γ ε f := by
  have _ := hM_nn
  have _ := hl1_nn
  have hbel := lfdFisherFunctional_le_of_weightedLp_two_six hγ hε hκ₀ hCw hf hf_pos hf_cd hkap hf4
    hf_w hw_le hd hv3d hfisher hdiss_int hsmall_A
  have hvd : Integrable (fun v : E3 ↦ ‖v‖ * ‖∇ f v‖) volume := by
    refine (hd.add hv3d).mono'
      (continuous_norm.aestronglyMeasurable.mul hd.aestronglyMeasurable)
      (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
    have hv1 : ‖v‖ ≤ 1 + ‖v‖ ^ 3 := by
      rcases le_or_gt ‖v‖ 1 with h1 | h1
      · linarith [pow_nonneg (norm_nonneg v) 3]
      · nlinarith [sq_nonneg ‖v‖]
    exact (mul_le_mul_of_nonneg_right hv1 (norm_nonneg _)).trans_eq (by ring)
  have hbel2 := lfdFisherFunctional_shifted_eq hε hκ₀ hf hf_pos hf_cd hkap hlog_int hvd hfisher b
  have hsq : (lfdLogIntegral ε f + 2 * b) ^ 2 ≤
      4 * (ε ^ 2 / κ₀ ^ 4) * M_inf ^ 2 * l1_diff ^ 2 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hK_bound 2).trans_eq ?_
    ring
  linarith

/-! ### 3. Section 4 Entropy--Entropy Dissipation & Exponential Decay (`\eqref{bel4}`) -/

/-- **Section 4 Functional Entropy-Entropy Dissipation Inequality (`\eqref{bel4}`)**:
combining `\eqref{bel3}` with the Fermi--Dirac Csiszár--Kullback inequality (`\cite{Lu}`) and
logarithmic Sobolev inequality (`\cite{cari}`) yields
$$\left[2b_\varepsilon - 24\,\frac{\varepsilon^2}{\kappa_0^4} M_\infty^2\right]
  H(f|\mathcal{M}_\varepsilon) \le B_f\,D_{\gamma,\mathrm{LFD}}(f).$$ -/
theorem lfd_relEntropy_le_dissipation_bel4 {γ ε κ₀ C_w b M_inf l1_diff : ℝ}
    (hγ : γ ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hκ₀ : 0 < κ₀) (hCw : 0 < C_w)
    (hM_nn : 0 ≤ M_inf) (hl1_nn : 0 ≤ l1_diff)
    {f M_eq : E3 → ℝ} (hf : IsNormalizedDensity f) (hf_pos : ∀ v, 0 < f v)
    (hf_cd : ContDiff ℝ 1 f) (hkap : ∀ v, κ₀ ≤ 1 - ε * f v)
    (hlog_int : Integrable (fun v ↦ Real.log (1 - ε * f v)) volume)
    (hf4 : Integrable (fun v ↦ ‖v‖ ^ 4 * f v) volume)
    (hf_w : MemWeightedLp 2 6 f) (hw_le : weightedLpNorm 2 6 f ≤ C_w)
    (hd : Integrable (fun v ↦ ‖∇ f v‖) volume)
    (hv3d : Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ f v‖) volume)
    (hfisher : Integrable
      (fun v ↦ ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v - lfdLogIntegral ε f • v‖ ^ 2 * f v) volume)
    (hdiss_int : Integrable (lfdDissipationIntegrand γ ε f) (volume.prod volume))
    (hsmall_A : lfdWeightedCoeffA κ₀ C_w * lfdDissipation γ ε f ≤ 1)
    (hK_bound : |lfdLogIntegral ε f + 2 * b| ≤ (2 * ε / κ₀ ^ 2) * M_inf * l1_diff)
    (hck : l1_diff ^ 2 ≤ 2 * relEntropyFermiDirac ε f M_eq)
    (hlsi : 2 * b * relEntropyFermiDirac ε f M_eq ≤
      ∫ v, ‖(f v * (1 - ε * f v))⁻¹ • ∇ f v + (2 * b) • v‖ ^ 2 * f v) :
    (2 * b - 24 * (ε ^ 2 / κ₀ ^ 4) * M_inf ^ 2) * relEntropyFermiDirac ε f M_eq ≤
      lfdWeightedCoeffB κ₀ C_w * lfdDissipation γ ε f := by
  have hbel3 := lfd_coercivity_step_bel3 hγ hε hκ₀ hCw hM_nn hl1_nn hf hf_pos hf_cd hkap hlog_int
    hf4 hf_w hw_le hd hv3d hfisher hdiss_int hsmall_A hK_bound
  have hcoeff_nn : 0 ≤ 12 * (ε ^ 2 / κ₀ ^ 4) * M_inf ^ 2 := by positivity
  have hck_mul : 12 * (ε ^ 2 / κ₀ ^ 4) * M_inf ^ 2 * l1_diff ^ 2 ≤
      24 * (ε ^ 2 / κ₀ ^ 4) * M_inf ^ 2 * relEntropyFermiDirac ε f M_eq := by
    calc 12 * (ε ^ 2 / κ₀ ^ 4) * M_inf ^ 2 * l1_diff ^ 2
        ≤ 12 * (ε ^ 2 / κ₀ ^ 4) * M_inf ^ 2 * (2 * relEntropyFermiDirac ε f M_eq) :=
          mul_le_mul_of_nonneg_left hck hcoeff_nn
      _ = 24 * (ε ^ 2 / κ₀ ^ 4) * M_inf ^ 2 * relEntropyFermiDirac ε f M_eq := by ring
  linarith

/-- **Section 4 Exponential Convergence for the Landau--Fermi--Dirac Equation**:
for $\gamma \in [0, 1]$, $\varepsilon > 0$ sufficiently small that
$\mu_\varepsilon := 2b_\varepsilon - 24\frac{\varepsilon^2}{\kappa_0^4} C_\infty^2 > 0$, and a
normalized solution $f(t,\cdot) > 0$ on $[t_0, \infty)$ satisfying
$-\frac{d}{dt} H(f(t,\cdot)|\mathcal{M}_\varepsilon) = D_{\gamma,\mathrm{LFD}}(f(t,\cdot))$ and
$\|f(t,\cdot)\|_{L^2_6} \le C_w$, $\|f(t,\cdot)\|_\infty \le C_\infty$,
$1 - \varepsilon f(t,v) \ge \kappa_0 > 0$, setting $q := A_f^{-1}$ and
$c_0 := \mu_\varepsilon B_f^{-1}$ yields exponential decay of
$H(f(t,\cdot)|\mathcal{M}_\varepsilon)$ for
$t \ge t_0 + H(f(t_0,\cdot)|\mathcal{M}_\varepsilon)/q$. -/
theorem lfd_exponential_decay_of_threshold {γ ε κ₀ C_w C_inf b t₀ : ℝ}
    (hγ : γ ∈ Icc (0 : ℝ) 1) (hε : 0 < ε) (hκ₀ : 0 < κ₀) (hCw : 0 < C_w) (hCinf : 0 < C_inf)
    (hmu : 0 < 2 * b - 24 * (ε ^ 2 / κ₀ ^ 4) * C_inf ^ 2)
    {f : ℝ → E3 → ℝ} {M_eq : E3 → ℝ} {l1_diff : ℝ → ℝ}
    (hH_c1 : ContDiffOn ℝ 1 (fun t ↦ relEntropyFermiDirac ε (f t) M_eq) (Ici t₀))
    (hD_cont : ContinuousOn (fun t ↦ lfdDissipation γ ε (f t)) (Ici t₀))
    (hH_nn : ∀ t ∈ Ici t₀, 0 ≤ relEntropyFermiDirac ε (f t) M_eq)
    (hode : ∀ t ∈ Ici t₀,
      -derivWithin (fun s ↦ relEntropyFermiDirac ε (f s) M_eq) (Ici t₀) t =
        lfdDissipation γ ε (f t))
    (hf_norm : ∀ t ∈ Ici t₀, IsNormalizedDensity (f t))
    (hf_pos : ∀ t ∈ Ici t₀, ∀ v, 0 < f t v)
    (hf_cd : ∀ t ∈ Ici t₀, ContDiff ℝ 1 (f t))
    (hkap : ∀ t ∈ Ici t₀, ∀ v, κ₀ ≤ 1 - ε * f t v)
    (hlog_int : ∀ t ∈ Ici t₀, Integrable (fun v ↦ Real.log (1 - ε * f t v)) volume)
    (hf4 : ∀ t ∈ Ici t₀, Integrable (fun v ↦ ‖v‖ ^ 4 * f t v) volume)
    (hf_w : ∀ t ∈ Ici t₀, MemWeightedLp 2 6 (f t))
    (hw_le : ∀ t ∈ Ici t₀, weightedLpNorm 2 6 (f t) ≤ C_w)
    (hd : ∀ t ∈ Ici t₀, Integrable (fun v ↦ ‖∇ (f t) v‖) volume)
    (hv3d : ∀ t ∈ Ici t₀, Integrable (fun v ↦ ‖v‖ ^ 3 * ‖∇ (f t) v‖) volume)
    (hfisher : ∀ t ∈ Ici t₀, Integrable
      (fun v ↦ ‖(f t v * (1 - ε * f t v))⁻¹ • ∇ (f t) v - lfdLogIntegral ε (f t) • v‖ ^ 2 * f t v)
      volume)
    (hdiss_int : ∀ t ∈ Ici t₀, Integrable (lfdDissipationIntegrand γ ε (f t)) (volume.prod volume))
    (hl1_nn : ∀ t ∈ Ici t₀, 0 ≤ l1_diff t)
    (hK_bound : ∀ t ∈ Ici t₀,
      |lfdLogIntegral ε (f t) + 2 * b| ≤ (2 * ε / κ₀ ^ 2) * C_inf * l1_diff t)
    (hck : ∀ t ∈ Ici t₀, l1_diff t ^ 2 ≤ 2 * relEntropyFermiDirac ε (f t) M_eq)
    (hlsi : ∀ t ∈ Ici t₀, 2 * b * relEntropyFermiDirac ε (f t) M_eq ≤
      ∫ v, ‖(f t v * (1 - ε * f t v))⁻¹ • ∇ (f t) v + (2 * b) • v‖ ^ 2 * f t v) :
    let q : ℝ := (lfdWeightedCoeffA κ₀ C_w)⁻¹
    let c₀ : ℝ := (2 * b - 24 * (ε ^ 2 / κ₀ ^ 4) * C_inf ^ 2) *
      (lfdWeightedCoeffB κ₀ C_w)⁻¹
    0 < q ∧ 0 < c₀ ∧
      (∀ t ∈ Ici t₀, lfdDissipation γ ε (f t) ≤ q →
        c₀ * relEntropyFermiDirac ε (f t) M_eq ≤ lfdDissipation γ ε (f t)) ∧
      ∀ t : ℝ, t₀ + relEntropyFermiDirac ε (f t₀) M_eq / q ≤ t →
        relEntropyFermiDirac ε (f t) M_eq ≤
          relEntropyFermiDirac ε (f t₀) M_eq *
            Real.exp (c₀ * relEntropyFermiDirac ε (f t₀) M_eq / q) *
            Real.exp (-c₀ * (t - t₀)) := by
  intro q c₀
  have hA_pos := lfdWeightedCoeffA_pos hκ₀ hCw
  have hB_pos := lfdWeightedCoeffB_pos hκ₀ hCw
  have hq : 0 < q := inv_pos.mpr hA_pos
  have hc₀ : 0 < c₀ := mul_pos hmu (inv_pos.mpr hB_pos)
  have hthresh : ∀ t ∈ Ici t₀,
      lfdDissipation γ ε (f t) ≤ q →
        c₀ * relEntropyFermiDirac ε (f t) M_eq ≤ lfdDissipation γ ε (f t) := by
    intro t ht hDt
    have hsmall_A : lfdWeightedCoeffA κ₀ C_w * lfdDissipation γ ε (f t) ≤ 1 := by
      calc lfdWeightedCoeffA κ₀ C_w * lfdDissipation γ ε (f t)
          ≤ lfdWeightedCoeffA κ₀ C_w * q := mul_le_mul_of_nonneg_left hDt hA_pos.le
        _ = 1 := mul_inv_cancel₀ hA_pos.ne'
    have hbel4 := lfd_relEntropy_le_dissipation_bel4 hγ hε hκ₀ hCw hCinf.le (hl1_nn t ht)
      (hf_norm t ht) (hf_pos t ht) (hf_cd t ht) (hkap t ht) (hlog_int t ht) (hf4 t ht)
      (hf_w t ht) (hw_le t ht) (hd t ht) (hv3d t ht) (hfisher t ht) (hdiss_int t ht)
      hsmall_A (hK_bound t ht) (hck t ht) (hlsi t ht)
    have hmul := mul_le_mul_of_nonneg_right hbel4 (inv_nonneg.mpr hB_pos.le)
    have hlhs : (2 * b - 24 * (ε ^ 2 / κ₀ ^ 4) * C_inf ^ 2) * relEntropyFermiDirac ε (f t) M_eq *
        (lfdWeightedCoeffB κ₀ C_w)⁻¹ = c₀ * relEntropyFermiDirac ε (f t) M_eq := by
      dsimp only [c₀]; ring
    have hrhs : lfdWeightedCoeffB κ₀ C_w * lfdDissipation γ ε (f t) *
        (lfdWeightedCoeffB κ₀ C_w)⁻¹ = lfdDissipation γ ε (f t) := by
      field_simp [hB_pos.ne']
    linarith
  refine ⟨hq, hc₀, hthresh, fun t ht ↦ ?_⟩
  exact exp_decay_of_threshold_dissipation_shift hH_c1 hD_cont hH_nn
    (fun s hs ↦ lfdDissipation_nonneg (fun v ↦ (hf_pos s hs v).le)
      (fun v ↦ le_trans hκ₀.le (hkap s hs v)))
    hode hq hc₀ hthresh ht

end LfdExponentialDecay

end Papers.arxiv_2401_02877
