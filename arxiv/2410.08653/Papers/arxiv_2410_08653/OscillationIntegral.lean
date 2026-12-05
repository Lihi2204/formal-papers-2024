module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adan Moran-MacDonald, Manfredi Maggiore,
   Xingbo Wang, "From gymnastics to virtual nonholonomic constraints: energy injection,
   dissipation, and regulation for the acrobot", arXiv:2410.08653 (v1),
   https://arxiv.org/abs/2410.08653, DOI: https://doi.org/10.1109/TCST.2023.3294065. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2410_08653.Defs
public import Papers.arxiv_2410_08653.ConstrainedDynamics

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Oscillation Division Kernel, Drift Integral Positivity, and Rotation Drift Asymptotics

Analytic estimates for the oscillation and rotation Poincaré drift integrals in Moran-MacDonald,
Maggiore, and Wang, *From gymnastics to virtual nonholonomic constraints: energy injection,
dissipation, and regulation for the acrobot* (`arXiv:2410.08653v1`, Sections 4.1 and 7.2):

## Main declarations

* `oscSinc`, `oscPhi`, `contDiff_oscPhi`, `one_sub_sq_mul_oscPhi`, `oscPhi_one`,
  `oscPhi_neg_one`, `oscPhi_neg`, `oscPhi_pos`: smooth division kernel
  $\Phi(r, u) = \frac{r^2}{2} \mathrm{sinc}\!\left(\frac{r(1+u)}{2}\right)
  \mathrm{sinc}\!\left(\frac{r(1-u)}{2}\right)$ resolving the removable $u = \pm 1$
  ($\sin\theta = 0$) singularity of $(\cos(r u) - \cos r) / (1 - u^2)$, together with partial
  derivatives and Jacobian identities for the oscillation diffeomorphism.
* `oscConstantL`, `aIntegrand`, `aIntegrandSmooth`, `integral_aIntegrand_eq_smooth`,
  `oscillationDriftIntegral_pos`: exact algebraic and fundamental-theorem-of-calculus proof that
  $\int_0^{2\pi} a(r, \theta)\, d\theta > 0$ for all $r \in (0, \pi)$ (replacing visual
  inspection of Figure 2 in Section 7.2).
* `tendsto_sq_mul_SIntegral_atTop`, `exists_rotation_band_SIntegral_ge_pos`: exact asymptotic
  limit $\lim_{r \to +\infty} r^2 S(r) = 15 \pi \bar{q}_a m^4 g^2 l^6$ and unconditional
  existence of supercritical energy bands $E_{[R_1, R_2]}$ with $\bar{R} < R_1 < R_2$ on which
  $S(r) \ge \varepsilon > 0$ for every physical `Acrobot` and $\bar{q}_a > 0$.

## Source correspondence

* `main.tex`:
  - `\label{eqn:theta-dot-nom-osc}`, `\label{eqn:theta-dot-limit}`: `oscPhi`, `oscPhi_one`,
    `oscPhi_neg_one`, `tendsto_nomOscAngVel_zero`, `tendsto_nomOscAngVel_pi`.
  - Section 7.2 (`L`, `a(r, \theta)`): `oscConstantL`, `aIntegrand`, `aIntegrandSmooth`,
    `integral_aIntegrand_eq_smooth`, `oscillationDriftIntegral_pos`.
  - Section 4.1 (`S(r)`): `tendsto_sq_mul_SIntegral_atTop`,
    `exists_rotation_band_SIntegral_ge_pos`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_08653

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Smooth Sinc Kernel and Oscillation Division Kernel `oscPhi` -/

/-- Smooth unnormalized sinc kernel $\mathrm{sinc}(z) = \sin z / z$ (with value $1$ at $0$). -/
noncomputable def oscSinc (z : ℝ) : ℝ :=
  Real.sinc z

theorem oscSinc_def : oscSinc = Real.sinc := by
  rfl

theorem oscSinc_apply (z : ℝ) : oscSinc z = Real.sinc z := by
  rfl

@[simp]
theorem oscSinc_zero : oscSinc 0 = 1 :=
  Real.sinc_zero

theorem oscSinc_of_ne_zero {z : ℝ} (hz : z ≠ 0) : oscSinc z = Real.sin z / z :=
  Real.sinc_of_ne_zero hz

@[simp]
theorem mul_oscSinc (z : ℝ) : z * oscSinc z = Real.sin z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [oscSinc_of_ne_zero hz, mul_div_cancel₀ _ hz]

@[simp]
theorem oscSinc_mul (z : ℝ) : oscSinc z * z = Real.sin z := by
  rw [mul_comm, mul_oscSinc]

@[simp]
theorem oscSinc_neg (z : ℝ) : oscSinc (-z) = oscSinc z :=
  Real.sinc_neg z

theorem oscSinc_pos {z : ℝ} (hz : |z| < Real.pi) : 0 < oscSinc z :=
  Real.sinc_pos hz

/-- Integral Hadamard representation $\mathrm{oscSinc}(z) = \int_0^1 \cos(t z)\, dt$. -/
theorem oscSinc_eq_integral_cos (z : ℝ) :
    oscSinc z = ∫ t in (0 : ℝ)..1, Real.cos (t * z) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.sin (s * z) / z) (Real.cos (t * z)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ s * z) z t := by
        simpa using (hasDerivAt_id t).mul_const z
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (s * z) / z)
          (Real.cos (t * z) * z / z) t := (h1.sin).div_const z
      exact h2.congr_deriv (mul_div_cancel_right₀ _ hz)
    have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (t * z)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, one_mul, zero_mul,
      Real.sin_zero, zero_div, sub_zero, oscSinc_of_ne_zero hz]

@[fun_prop]
theorem contDiff_oscSinc : ContDiff ℝ ∞ oscSinc :=
  PaperLib.Real.contDiff_sinc.of_le le_top

@[continuity, fun_prop]
theorem continuous_oscSinc : Continuous oscSinc :=
  Real.continuous_sinc

@[fun_prop]
theorem differentiable_oscSinc : Differentiable ℝ oscSinc :=
  contDiff_oscSinc.differentiable (by simp)

/-- Smooth division kernel
$\Phi(r, u) = \frac{r^2}{2} \mathrm{sinc}\!\left(\frac{r(1+u)}{2}\right)
\mathrm{sinc}\!\left(\frac{r(1-u)}{2}\right)$ satisfying
$(1 - u^2) \Phi(r, u) = \cos(r u) - \cos r$ for all $(r, u) \in \mathbb{R}^2$. -/
noncomputable def oscPhi (r u : ℝ) : ℝ :=
  (r ^ 2 / 2) * oscSinc (r * (1 + u) / 2) * oscSinc (r * (1 - u) / 2)

theorem oscPhi_def :
    oscPhi = fun r u ↦ (r ^ 2 / 2) * oscSinc (r * (1 + u) / 2) * oscSinc (r * (1 - u) / 2) := by
  rfl

theorem oscPhi_apply (r u : ℝ) :
    oscPhi r u = (r ^ 2 / 2) * oscSinc (r * (1 + u) / 2) * oscSinc (r * (1 - u) / 2) := by
  rfl

/-- Fundamental algebraic identity $(1 - u^2) \Phi(r, u) = \cos(r u) - \cos r$ on all of
$\mathbb{R}^2$. -/
theorem one_sub_sq_mul_oscPhi (r u : ℝ) :
    (1 - u ^ 2) * oscPhi r u = Real.cos (r * u) - Real.cos r := by
  have hring : (1 - u ^ 2) * oscPhi r u =
      2 * ((r * (1 + u) / 2) * oscSinc (r * (1 + u) / 2)) *
        ((r * (1 - u) / 2) * oscSinc (r * (1 - u) / 2)) := by
    rw [oscPhi_apply]; ring
  rw [hring, mul_oscSinc, mul_oscSinc]
  have hsub : r * (1 + u) / 2 - r * (1 - u) / 2 = r * u := by ring
  have hadd : r * (1 + u) / 2 + r * (1 - u) / 2 = r := by ring
  have hc1 := Real.cos_sub (r * (1 + u) / 2) (r * (1 - u) / 2)
  have hc2 := Real.cos_add (r * (1 + u) / 2) (r * (1 - u) / 2)
  rw [hsub] at hc1
  rw [hadd] at hc2
  linarith

theorem oscPhi_mul_one_sub_sq (r u : ℝ) :
    oscPhi r u * (1 - u ^ 2) = Real.cos (r * u) - Real.cos r := by
  rw [mul_comm, one_sub_sq_mul_oscPhi]

/-- Angular specialization $\sin^2\theta \, \Phi(r, \cos\theta) = \cos(r \cos\theta) - \cos r$. -/
theorem sin_sq_mul_oscPhi_cos (r θ : ℝ) :
    Real.sin θ ^ 2 * oscPhi r (Real.cos θ) = Real.cos (r * Real.cos θ) - Real.cos r := by
  rw [Real.sin_sq, one_sub_sq_mul_oscPhi]

/-- Quotient specialization $(1 - (q / r)^2) \Phi(r, q / r) = \cos q - \cos r$ for $r \ne 0$. -/
theorem sub_sq_mul_oscPhi_div {r : ℝ} (hr : r ≠ 0) (q : ℝ) :
    (1 - (q / r) ^ 2) * oscPhi r (q / r) = Real.cos q - Real.cos r := by
  rw [one_sub_sq_mul_oscPhi, mul_div_cancel₀ _ hr]

theorem oscPhi_eq_div {r u : ℝ} (hu : 1 - u ^ 2 ≠ 0) :
    oscPhi r u = (Real.cos (r * u) - Real.cos r) / (1 - u ^ 2) := by
  rw [eq_div_iff hu, oscPhi_mul_one_sub_sq]

theorem oscPhi_cos_eq_div {r θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    oscPhi r (Real.cos θ) = (Real.cos (r * Real.cos θ) - Real.cos r) / Real.sin θ ^ 2 := by
  have hsq : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ
  rw [eq_div_iff hsq, mul_comm, sin_sq_mul_oscPhi_cos]

@[simp]
theorem oscPhi_zero_left (u : ℝ) : oscPhi 0 u = 0 := by
  simp [oscPhi_apply]

theorem oscPhi_zero_right (r : ℝ) : oscPhi r 0 = 1 - Real.cos r := by
  have h := one_sub_sq_mul_oscPhi r 0
  simpa using h

@[simp]
theorem oscPhi_one (r : ℝ) : oscPhi r 1 = r * Real.sin r / 2 := by
  rw [oscPhi_apply]
  have h1 : r * (1 + (1 : ℝ)) / 2 = r := by ring
  have h2 : r * (1 - (1 : ℝ)) / 2 = 0 := by ring
  rw [h1, h2, oscSinc_zero, mul_one]
  calc
    r ^ 2 / 2 * oscSinc r = (r / 2) * (r * oscSinc r) := by ring
    _ = r * Real.sin r / 2 := by rw [mul_oscSinc]; ring

@[simp]
theorem oscPhi_neg (r u : ℝ) : oscPhi r (-u) = oscPhi r u := by
  rw [oscPhi_apply, oscPhi_apply]
  have h1 : r * (1 + -u) / 2 = r * (1 - u) / 2 := by ring
  have h2 : r * (1 - -u) / 2 = r * (1 + u) / 2 := by ring
  rw [h1, h2]
  ring

theorem oscPhi_neg_one (r : ℝ) : oscPhi r (-1) = r * Real.sin r / 2 := by
  rw [oscPhi_neg, oscPhi_one]

@[simp]
theorem oscPhi_neg_left (r u : ℝ) : oscPhi (-r) u = oscPhi r u := by
  rw [oscPhi_apply, oscPhi_apply]
  have h1 : -r * (1 + u) / 2 = -(r * (1 + u) / 2) := by ring
  have h2 : -r * (1 - u) / 2 = -(r * (1 - u) / 2) := by ring
  rw [neg_sq, h1, h2, oscSinc_neg, oscSinc_neg]

/-- Strict positivity of `oscPhi` on $(0, \pi) \times [-1, 1]$ (including the endpoints
$u = \pm 1$). -/
theorem oscPhi_pos {r u : ℝ} (hr : r ∈ Ioo 0 Real.pi) (hu : u ∈ Icc (-1) 1) :
    0 < oscPhi r u := by
  rcases hr with ⟨hr0, hrpi⟩
  rcases hu with ⟨hu1, hu2⟩
  rw [oscPhi_apply]
  have hp1 : 0 < r ^ 2 / 2 := by positivity
  have ha_nonneg : 0 ≤ r * (1 + u) / 2 := by nlinarith
  have ha_lt : r * (1 + u) / 2 < Real.pi := by nlinarith
  have hb_nonneg : 0 ≤ r * (1 - u) / 2 := by nlinarith
  have hb_lt : r * (1 - u) / 2 < Real.pi := by nlinarith
  have hs1 : 0 < oscSinc (r * (1 + u) / 2) :=
    oscSinc_pos (by rw [abs_of_nonneg ha_nonneg]; exact ha_lt)
  have hs2 : 0 < oscSinc (r * (1 - u) / 2) :=
    oscSinc_pos (by rw [abs_of_nonneg hb_nonneg]; exact hb_lt)
  positivity

theorem oscPhi_cos_pos {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) (θ : ℝ) :
    0 < oscPhi r (Real.cos θ) :=
  oscPhi_pos hr ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩

theorem cos_sub_cos_pos_of_sin_ne_zero {r θ : ℝ} (hr : r ∈ Ioo 0 Real.pi)
    (hθ : Real.sin θ ≠ 0) : 0 < Real.cos (r * Real.cos θ) - Real.cos r := by
  rw [← sin_sq_mul_oscPhi_cos]
  exact mul_pos (sq_pos_of_ne_zero hθ) (oscPhi_cos_pos hr θ)

/-- Joint $C^\infty$-smoothness of `oscPhi` on all of $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem contDiff_oscPhi : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ oscPhi p.1 p.2) := by
  have hr : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
  have hu : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 * (1 + p.2) / 2) :=
    (hr.mul (contDiff_const.add hu)).div_const 2
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 * (1 - p.2) / 2) :=
    (hr.mul (contDiff_const.sub hu)).div_const 2
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
    (p.1 ^ 2 / 2) * oscSinc (p.1 * (1 + p.2) / 2) * oscSinc (p.1 * (1 - p.2) / 2))
  exact (((hr.pow 2).div_const 2).mul (contDiff_oscSinc.comp h1)).mul (contDiff_oscSinc.comp h2)

@[fun_prop]
theorem contDiff_oscPhi_left (u : ℝ) : ContDiff ℝ ∞ (fun r ↦ oscPhi r u) :=
  contDiff_oscPhi.comp (contDiff_id.prodMk contDiff_const)

@[fun_prop]
theorem contDiff_oscPhi_right (r : ℝ) : ContDiff ℝ ∞ (oscPhi r) :=
  contDiff_oscPhi.comp (contDiff_const.prodMk contDiff_id)

@[continuity, fun_prop]
theorem continuous_oscPhi : Continuous (fun p : ℝ × ℝ ↦ oscPhi p.1 p.2) :=
  contDiff_oscPhi.continuous

/-- Smoothness of $(r, u) \mapsto \sqrt{\Phi(r, u)}$ at every point of $(0, \pi) \times [-1, 1]$,
including the boundary lines $u = \pm 1$. -/
theorem contDiffAt_sqrt_oscPhi {p : ℝ × ℝ} (hr : p.1 ∈ Ioo 0 Real.pi)
    (hu : p.2 ∈ Icc (-1) 1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ Real.sqrt (oscPhi q.1 q.2)) p :=
  (Real.contDiffAt_sqrt (oscPhi_pos hr hu).ne').comp p contDiff_oscPhi.contDiffAt

/-- Smoothness of $(r, \theta) \mapsto \sqrt{\Phi(r, \cos\theta)}$ at every point with
$r \in (0, \pi)$. -/
theorem contDiffAt_sqrt_oscPhi_cos {p : ℝ × ℝ} (hr : p.1 ∈ Ioo 0 Real.pi) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ Real.sqrt (oscPhi q.1 (Real.cos q.2))) p := by
  have harg : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ oscPhi q.1 (Real.cos q.2)) :=
    contDiff_oscPhi.comp (contDiff_fst.prodMk contDiff_snd.cos)
  exact (Real.contDiffAt_sqrt (oscPhi_cos_pos hr p.2).ne').comp p harg.contDiffAt

theorem contDiff_sqrt_oscPhi_cos_right {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    ContDiff ℝ ∞ (fun θ : ℝ ↦ Real.sqrt (oscPhi r (Real.cos θ))) := by
  refine contDiff_iff_contDiffAt.mpr fun θ ↦ ?_
  have h := contDiffAt_sqrt_oscPhi_cos (p := (r, θ)) hr
  exact h.comp θ (contDiff_const.prodMk contDiff_id).contDiffAt

theorem hasDerivAt_oscPhi_left (r u : ℝ) :
    HasDerivAt (fun r' ↦ oscPhi r' u) (deriv (fun r' ↦ oscPhi r' u) r) r :=
  ((contDiff_oscPhi_left u).differentiable (by simp)).differentiableAt.hasDerivAt

theorem hasDerivAt_oscPhi_right (r u : ℝ) :
    HasDerivAt (oscPhi r) (deriv (oscPhi r) u) u :=
  ((contDiff_oscPhi_right r).differentiable (by simp)).differentiableAt.hasDerivAt

/-- Exact $r$-partial derivative relation $(1 - u^2) \partial_r \Phi(r, u) = \sin r - u \sin(r u)$
valid on all of $\mathbb{R}^2$. -/
theorem one_sub_sq_mul_deriv_oscPhi_left (r u : ℝ) :
    (1 - u ^ 2) * deriv (fun r' ↦ oscPhi r' u) r = Real.sin r - u * Real.sin (r * u) := by
  have hLHS : HasDerivAt (fun r' ↦ (1 - u ^ 2) * oscPhi r' u)
      ((1 - u ^ 2) * deriv (fun r' ↦ oscPhi r' u) r) r :=
    (hasDerivAt_oscPhi_left r u).const_mul (1 - u ^ 2)
  have hRHS : HasDerivAt (fun r' ↦ Real.cos (r' * u) - Real.cos r')
      (Real.sin r - u * Real.sin (r * u)) r := by
    have h1 : HasDerivAt (fun r' : ℝ ↦ r' * u) u r := by
      simpa using (hasDerivAt_id r).mul_const u
    refine (h1.cos.sub (Real.hasDerivAt_cos r)).congr_deriv ?_
    ring
  have heq : (fun r' ↦ (1 - u ^ 2) * oscPhi r' u) =
      fun r' ↦ Real.cos (r' * u) - Real.cos r' := by
    funext r'; exact one_sub_sq_mul_oscPhi r' u
  rw [heq] at hLHS
  exact hLHS.unique hRHS

/-- Exact $u$-partial derivative relation
$(1 - u^2) \partial_u \Phi(r, u) = 2 u \Phi(r, u) - r \sin(r u)$ valid on all of
$\mathbb{R}^2$. -/
theorem one_sub_sq_mul_deriv_oscPhi_right (r u : ℝ) :
    (1 - u ^ 2) * deriv (oscPhi r) u = 2 * u * oscPhi r u - r * Real.sin (r * u) := by
  have h1sub : HasDerivAt (fun u' : ℝ ↦ 1 - u' ^ 2) (-2 * u) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).pow 2)).congr_deriv (by ring)
  have hLHS : HasDerivAt (fun u' ↦ (1 - u' ^ 2) * oscPhi r u')
      ((-2 * u) * oscPhi r u + (1 - u ^ 2) * deriv (oscPhi r) u) u :=
    h1sub.mul (hasDerivAt_oscPhi_right r u)
  have hRHS : HasDerivAt (fun u' ↦ Real.cos (r * u') - Real.cos r)
      (-r * Real.sin (r * u)) u := by
    have hmul : HasDerivAt (fun u' : ℝ ↦ r * u') r u :=
      ((hasDerivAt_id' u).const_mul r).congr_deriv (by ring)
    refine (hmul.cos.sub (hasDerivAt_const u (Real.cos r))).congr_deriv ?_
    ring
  have heq : (fun u' ↦ (1 - u' ^ 2) * oscPhi r u') =
      fun u' ↦ Real.cos (r * u') - Real.cos r := by
    funext u'; exact one_sub_sq_mul_oscPhi r u'
  rw [heq] at hLHS
  linarith [hLHS.unique hRHS]

theorem deriv_oscPhi_left_one (r : ℝ) :
    deriv (fun r' ↦ oscPhi r' 1) r = (Real.sin r + r * Real.cos r) / 2 := by
  have heq : (fun r' ↦ oscPhi r' 1) = fun r' ↦ r' * Real.sin r' / 2 := by
    funext r'; exact oscPhi_one r'
  rw [heq]
  have hd : HasDerivAt (fun r' : ℝ ↦ r' * Real.sin r' / 2)
      ((Real.sin r + r * Real.cos r) / 2) r :=
    (((hasDerivAt_id' r).mul (Real.hasDerivAt_sin r)).div_const 2).congr_deriv (by ring)
  exact hd.deriv

theorem deriv_oscPhi_left_neg_one (r : ℝ) :
    deriv (fun r' ↦ oscPhi r' (-1)) r = (Real.sin r + r * Real.cos r) / 2 := by
  have heq : (fun r' ↦ oscPhi r' (-1)) = fun r' ↦ oscPhi r' 1 := by
    funext r'; rw [oscPhi_neg_one, oscPhi_one]
  rw [heq, deriv_oscPhi_left_one]

theorem deriv_oscPhi_right_one (r : ℝ) :
    deriv (oscPhi r) 1 = (r ^ 2 * Real.cos r - r * Real.sin r) / 4 := by
  have hg' : ContDiff ℝ ∞ (deriv (oscPhi r)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_oscPhi_right r)).2
  have hd_g' : HasDerivAt (deriv (oscPhi r)) (deriv (deriv (oscPhi r)) 1) 1 :=
    (hg'.differentiable (by simp)).differentiableAt.hasDerivAt
  have h1sub : HasDerivAt (fun u' : ℝ ↦ 1 - u' ^ 2) (-2) 1 :=
    ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id' (1 : ℝ)).pow 2)).congr_deriv
      (by ring)
  have hLHS : HasDerivAt (fun u' ↦ (1 - u' ^ 2) * deriv (oscPhi r) u')
      ((-2) * deriv (oscPhi r) 1 + (1 - 1 ^ 2) * deriv (deriv (oscPhi r)) 1) 1 :=
    h1sub.mul hd_g'
  have hRHS : HasDerivAt (fun u' ↦ 2 * u' * oscPhi r u' - r * Real.sin (r * u'))
      (2 * oscPhi r 1 + 2 * 1 * deriv (oscPhi r) 1 - r ^ 2 * Real.cos (r * 1)) 1 := by
    have h2u : HasDerivAt (fun u' : ℝ ↦ 2 * u') 2 1 :=
      ((hasDerivAt_id' (1 : ℝ)).const_mul 2).congr_deriv (by ring)
    have hru : HasDerivAt (fun u' : ℝ ↦ r * u') r 1 :=
      ((hasDerivAt_id' (1 : ℝ)).const_mul r).congr_deriv (by ring)
    refine ((h2u.mul (hasDerivAt_oscPhi_right r 1)).sub
      (hru.sin.const_mul r)).congr_deriv ?_
    ring
  have heq : (fun u' ↦ (1 - u' ^ 2) * deriv (oscPhi r) u') =
      fun u' ↦ 2 * u' * oscPhi r u' - r * Real.sin (r * u') := by
    funext u'; exact one_sub_sq_mul_deriv_oscPhi_right r u'
  rw [heq] at hLHS
  have huniq := hLHS.unique hRHS
  simp only [oscPhi_one, mul_one, one_pow, sub_self, zero_mul, add_zero] at huniq
  linarith

theorem deriv_oscPhi_right_neg_one (r : ℝ) :
    deriv (oscPhi r) (-1) = -(r ^ 2 * Real.cos r - r * Real.sin r) / 4 := by
  have hd : HasDerivAt (fun u' ↦ oscPhi r (-u')) (-deriv (oscPhi r) 1) (-1) := by
    have hneg : HasDerivAt (fun u' : ℝ ↦ -u') (-1) (-1) :=
      ((hasDerivAt_id' (-1 : ℝ)).neg).congr_deriv (by ring)
    have h1 := (hasDerivAt_oscPhi_right r (-(-1 : ℝ))).comp (-1 : ℝ) hneg
    have h2 : deriv (oscPhi r) (-(-1 : ℝ)) * (-1) = -deriv (oscPhi r) 1 := by norm_num
    exact h1.congr_deriv h2
  have heq : (fun u' ↦ oscPhi r (-u')) = oscPhi r := by
    funext u'; exact oscPhi_neg r u'
  rw [heq] at hd
  rw [hd.deriv, deriv_oscPhi_right_one]
  ring

/-- Exact $\theta$-derivative of $\sin\theta \sqrt{\Phi(r, \cos\theta)}$, valid for all
$r \in (0, \pi)$ and all $\theta \in \mathbb{R}$ (including $\theta \in \mathbb{Z}\pi$). -/
theorem hasDerivAt_sin_mul_sqrt_oscPhi_cos {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) (θ : ℝ) :
    HasDerivAt (fun θ' ↦ Real.sin θ' * Real.sqrt (oscPhi r (Real.cos θ')))
      (r * Real.sin (r * Real.cos θ) / (2 * Real.sqrt (oscPhi r (Real.cos θ)))) θ := by
  have hpos : 0 < oscPhi r (Real.cos θ) := oscPhi_cos_pos hr θ
  have hsqrt_pos : 0 < Real.sqrt (oscPhi r (Real.cos θ)) := Real.sqrt_pos.mpr hpos
  have h2sqrt_ne : 2 * Real.sqrt (oscPhi r (Real.cos θ)) ≠ 0 :=
    mul_ne_zero two_ne_zero hsqrt_pos.ne'
  have hphi_θ : HasDerivAt (fun θ' ↦ oscPhi r (Real.cos θ'))
      (deriv (oscPhi r) (Real.cos θ) * (-Real.sin θ)) θ :=
    (hasDerivAt_oscPhi_right r (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
  have hsqrt_θ : HasDerivAt (fun θ' ↦ Real.sqrt (oscPhi r (Real.cos θ')))
      (1 / (2 * Real.sqrt (oscPhi r (Real.cos θ))) *
        (deriv (oscPhi r) (Real.cos θ) * (-Real.sin θ))) θ :=
    (Real.hasDerivAt_sqrt hpos.ne').comp θ hphi_θ
  refine ((Real.hasDerivAt_sin θ).mul hsqrt_θ).congr_deriv ?_
  have hsq : Real.sqrt (oscPhi r (Real.cos θ)) ^ 2 = oscPhi r (Real.cos θ) :=
    Real.sq_sqrt hpos.le
  have hrel : Real.sin θ ^ 2 * deriv (oscPhi r) (Real.cos θ) =
      2 * Real.cos θ * oscPhi r (Real.cos θ) - r * Real.sin (r * Real.cos θ) := by
    rw [Real.sin_sq]
    exact one_sub_sq_mul_deriv_oscPhi_right r (Real.cos θ)
  rw [eq_div_iff h2sqrt_ne]
  calc
    (Real.cos θ * Real.sqrt (oscPhi r (Real.cos θ)) +
          Real.sin θ * (1 / (2 * Real.sqrt (oscPhi r (Real.cos θ))) *
            (deriv (oscPhi r) (Real.cos θ) * -Real.sin θ))) *
        (2 * Real.sqrt (oscPhi r (Real.cos θ)))
      = 2 * Real.cos θ * Real.sqrt (oscPhi r (Real.cos θ)) ^ 2 -
          Real.sin θ ^ 2 * deriv (oscPhi r) (Real.cos θ) *
            (1 / (2 * Real.sqrt (oscPhi r (Real.cos θ))) *
              (2 * Real.sqrt (oscPhi r (Real.cos θ)))) := by ring
    _ = 2 * Real.cos θ * oscPhi r (Real.cos θ) -
          Real.sin θ ^ 2 * deriv (oscPhi r) (Real.cos θ) := by
      rw [hsq, one_div_mul_cancel h2sqrt_ne, mul_one]
    _ = r * Real.sin (r * Real.cos θ) := by rw [hrel]; ring

/-- Exact $r$-derivative of $\sin\theta \sqrt{\Phi(r, \cos\theta)}$ for $r \in (0, \pi)$. -/
theorem hasDerivAt_sin_mul_sqrt_oscPhi_cos_left {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) (θ : ℝ) :
    HasDerivAt (fun r' ↦ Real.sin θ * Real.sqrt (oscPhi r' (Real.cos θ)))
      (Real.sin θ * deriv (fun r' ↦ oscPhi r' (Real.cos θ)) r /
        (2 * Real.sqrt (oscPhi r (Real.cos θ)))) r := by
  have hpos : 0 < oscPhi r (Real.cos θ) := oscPhi_cos_pos hr θ
  have hsqrt_r : HasDerivAt (fun r' ↦ Real.sqrt (oscPhi r' (Real.cos θ)))
      (1 / (2 * Real.sqrt (oscPhi r (Real.cos θ))) *
        deriv (fun r' ↦ oscPhi r' (Real.cos θ)) r) r :=
    (Real.hasDerivAt_sqrt hpos.ne').comp r (hasDerivAt_oscPhi_left r (Real.cos θ))
  refine (hsqrt_r.const_mul (Real.sin θ)).congr_deriv ?_
  ring

/-- Exact Jacobian cancellation identity for
$h(r, \theta) = \sin\theta \sqrt{\Phi(r, \cos\theta)}$:
$\cos\theta \, \partial_\theta h + r \sin\theta \, \partial_r h =
\frac{r \sin r}{2 \sqrt{\Phi(r, \cos\theta)}}$. -/
theorem oscPhi_jacobian_identity (r θ : ℝ) :
    Real.cos θ * (r * Real.sin (r * Real.cos θ) / (2 * Real.sqrt (oscPhi r (Real.cos θ)))) +
      r * Real.sin θ *
        (Real.sin θ * deriv (fun r' ↦ oscPhi r' (Real.cos θ)) r /
          (2 * Real.sqrt (oscPhi r (Real.cos θ)))) =
      r * Real.sin r / (2 * Real.sqrt (oscPhi r (Real.cos θ))) := by
  have hrel : Real.sin θ ^ 2 * deriv (fun r' ↦ oscPhi r' (Real.cos θ)) r =
      Real.sin r - Real.cos θ * Real.sin (r * Real.cos θ) := by
    rw [Real.sin_sq]
    exact one_sub_sq_mul_deriv_oscPhi_left r (Real.cos θ)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  calc
    Real.cos θ * (r * Real.sin (r * Real.cos θ)) +
        r * Real.sin θ * (Real.sin θ * deriv (fun r' ↦ oscPhi r' (Real.cos θ)) r)
      = r * (Real.cos θ * Real.sin (r * Real.cos θ) +
          Real.sin θ ^ 2 * deriv (fun r' ↦ oscPhi r' (Real.cos θ)) r) := by ring
    _ = r * Real.sin r := by rw [hrel]; ring

/-- Removable singularity limit at $\theta \to 0$ for the nominal oscillation angular velocity
(`eqn:theta-dot-nom-osc`, `eqn:theta-dot-limit`). -/
theorem tendsto_nomOscAngVel_zero (P : Acrobot) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    Tendsto (fun θ : ℝ ↦
        Real.sqrt (6 * P.g / (5 * P.l)) *
          Real.sqrt ((Real.cos (r * Real.cos θ) - Real.cos r) / (r ^ 2 * Real.sin θ ^ 2)))
      (𝓝[{θ : ℝ | Real.sin θ ≠ 0}] 0)
      (𝓝 (Real.sqrt (6 * P.g * Real.sin r / (10 * P.l * r)))) := by
  have hg := P.hg; have hl := P.hl; have hr0 := hr.1
  have hsinr : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hcont : Continuous (fun θ : ℝ ↦
      Real.sqrt (6 * P.g / (5 * P.l)) * Real.sqrt (oscPhi r (Real.cos θ)) / r) :=
    ((continuous_const.mul (contDiff_sqrt_oscPhi_cos_right hr).continuous).div_const r)
  have hval : Real.sqrt (6 * P.g / (5 * P.l)) * Real.sqrt (oscPhi r (Real.cos 0)) / r =
      Real.sqrt (6 * P.g * Real.sin r / (10 * P.l * r)) := by
    rw [Real.cos_zero, oscPhi_one]
    have h1 : 0 ≤ 6 * P.g / (5 * P.l) := by positivity
    have h2 : 0 ≤ r * Real.sin r / 2 := by positivity
    have h3 : 0 ≤ 6 * P.g * Real.sin r / (10 * P.l * r) := by positivity
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h3]
    field_simp [hl.ne', hr0.ne']
    ring
  rw [← hval]
  refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ_ne : Real.sin θ ≠ 0 := hθ
  have hdiv : (Real.cos (r * Real.cos θ) - Real.cos r) / (r ^ 2 * Real.sin θ ^ 2) =
      oscPhi r (Real.cos θ) / r ^ 2 := by
    rw [← sin_sq_mul_oscPhi_cos]
    field_simp [hr0.ne', hθ_ne]
  rw [hdiv, Real.sqrt_div (oscPhi_cos_pos hr θ).le, Real.sqrt_sq hr0.le, mul_div_assoc]

/-- Removable singularity limit at $\theta \to \pi$ for the nominal oscillation angular velocity
(`eqn:theta-dot-nom-osc`, `eqn:theta-dot-limit`). -/
theorem tendsto_nomOscAngVel_pi (P : Acrobot) {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    Tendsto (fun θ : ℝ ↦
        Real.sqrt (6 * P.g / (5 * P.l)) *
          Real.sqrt ((Real.cos (r * Real.cos θ) - Real.cos r) / (r ^ 2 * Real.sin θ ^ 2)))
      (𝓝[{θ : ℝ | Real.sin θ ≠ 0}] Real.pi)
      (𝓝 (Real.sqrt (6 * P.g * Real.sin r / (10 * P.l * r)))) := by
  have hg := P.hg; have hl := P.hl; have hr0 := hr.1
  have hsinr : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hcont : Continuous (fun θ : ℝ ↦
      Real.sqrt (6 * P.g / (5 * P.l)) * Real.sqrt (oscPhi r (Real.cos θ)) / r) :=
    ((continuous_const.mul (contDiff_sqrt_oscPhi_cos_right hr).continuous).div_const r)
  have hval : Real.sqrt (6 * P.g / (5 * P.l)) * Real.sqrt (oscPhi r (Real.cos Real.pi)) / r =
      Real.sqrt (6 * P.g * Real.sin r / (10 * P.l * r)) := by
    rw [Real.cos_pi, oscPhi_neg_one]
    have h1 : 0 ≤ 6 * P.g / (5 * P.l) := by positivity
    have h2 : 0 ≤ r * Real.sin r / 2 := by positivity
    have h3 : 0 ≤ 6 * P.g * Real.sin r / (10 * P.l * r) := by positivity
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sq_sqrt h3]
    field_simp [hl.ne', hr0.ne']
    ring
  rw [← hval]
  refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ_ne : Real.sin θ ≠ 0 := hθ
  have hdiv : (Real.cos (r * Real.cos θ) - Real.cos r) / (r ^ 2 * Real.sin θ ^ 2) =
      oscPhi r (Real.cos θ) / r ^ 2 := by
    rw [← sin_sq_mul_oscPhi_cos]
    field_simp [hr0.ne', hθ_ne]
  rw [hdiv, Real.sqrt_div (oscPhi_cos_pos hr θ).le, Real.sqrt_sq hr0.le, mul_div_assoc]

/-! ### 2. Exact Positivity of the Oscillation Drift Integral (`main.tex:1566-1592`) -/

/-- Dimensional constant $L = \frac{\bar{q}_a \sqrt{30 m^2 g l^3}}{15}$ in the first-order
oscillation drift expansion $\partial_I g(r, \theta, 0) = L \, a(r, \theta)$ (`main.tex:1567`). -/
noncomputable def oscConstantL (P : Acrobot) (qBar : ℝ) : ℝ :=
  qBar * Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) / 15

theorem oscConstantL_def :
    oscConstantL = fun P qBar ↦ qBar * Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) / 15 := by
  rfl

@[simp]
theorem oscConstantL_apply (P : Acrobot) (qBar : ℝ) :
    oscConstantL P qBar = qBar * Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3) / 15 := by
  rfl

theorem oscConstantL_pos (P : Acrobot) {qBar : ℝ} (hqBar : 0 < qBar) :
    0 < oscConstantL P qBar := by
  have hm := P.hm; have hl := P.hl; have hg := P.hg
  rw [oscConstantL_apply]
  positivity

/-- Adimensional oscillation drift integrand $a(r, \theta)$ (`main.tex:1569-1575`). -/
noncomputable def aIntegrand (r θ : ℝ) : ℝ :=
  (r * |Real.sin θ| *
      (5 * Real.cos r * Real.cos (r * Real.cos θ) - 8 * Real.cos (r * Real.cos θ) ^ 2 + 3)) /
    (Real.sin r * Real.sqrt (Real.cos (r * Real.cos θ) - Real.cos r))

theorem aIntegrand_def :
    aIntegrand = fun r θ ↦
      (r * |Real.sin θ| *
          (5 * Real.cos r * Real.cos (r * Real.cos θ) -
            8 * Real.cos (r * Real.cos θ) ^ 2 + 3)) /
        (Real.sin r * Real.sqrt (Real.cos (r * Real.cos θ) - Real.cos r)) := by
  rfl

@[simp]
theorem aIntegrand_apply (r θ : ℝ) :
    aIntegrand r θ =
      (r * |Real.sin θ| *
          (5 * Real.cos r * Real.cos (r * Real.cos θ) -
            8 * Real.cos (r * Real.cos θ) ^ 2 + 3)) /
        (Real.sin r * Real.sqrt (Real.cos (r * Real.cos θ) - Real.cos r)) := by
  rfl

/-- Smooth everywhere-defined extension of `aIntegrand` obtained by replacing
$(\cos(r \cos\theta) - \cos r) / \sin^2\theta$ with `oscPhi r (Real.cos θ)`. -/
noncomputable def aIntegrandSmooth (r θ : ℝ) : ℝ :=
  (r * (5 * Real.cos r * Real.cos (r * Real.cos θ) - 8 * Real.cos (r * Real.cos θ) ^ 2 + 3)) /
    (Real.sin r * Real.sqrt (oscPhi r (Real.cos θ)))

theorem aIntegrandSmooth_def :
    aIntegrandSmooth = fun r θ ↦
      (r * (5 * Real.cos r * Real.cos (r * Real.cos θ) -
          8 * Real.cos (r * Real.cos θ) ^ 2 + 3)) /
        (Real.sin r * Real.sqrt (oscPhi r (Real.cos θ))) := by
  rfl

@[simp]
theorem aIntegrandSmooth_apply (r θ : ℝ) :
    aIntegrandSmooth r θ =
      (r * (5 * Real.cos r * Real.cos (r * Real.cos θ) -
          8 * Real.cos (r * Real.cos θ) ^ 2 + 3)) /
        (Real.sin r * Real.sqrt (oscPhi r (Real.cos θ))) := by
  rfl

theorem contDiff_aIntegrandSmooth_right {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    ContDiff ℝ ∞ (aIntegrandSmooth r) := by
  have hsinr : Real.sin r ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2).ne'
  have hcq : ContDiff ℝ ∞ (fun θ : ℝ ↦ Real.cos (r * Real.cos θ)) :=
    (contDiff_const.mul contDiff_id.cos).cos
  have hnum : ContDiff ℝ ∞ (fun θ : ℝ ↦
      r * (5 * Real.cos r * Real.cos (r * Real.cos θ) -
        8 * Real.cos (r * Real.cos θ) ^ 2 + 3)) :=
    contDiff_const.mul (((contDiff_const.mul hcq).sub (contDiff_const.mul (hcq.pow 2))).add
      contDiff_const)
  have hden : ContDiff ℝ ∞ (fun θ : ℝ ↦ Real.sin r * Real.sqrt (oscPhi r (Real.cos θ))) :=
    contDiff_const.mul (contDiff_sqrt_oscPhi_cos_right hr)
  refine hnum.div hden fun θ ↦ mul_ne_zero hsinr ?_
  exact (Real.sqrt_pos.mpr (oscPhi_cos_pos hr θ)).ne'

theorem continuous_aIntegrandSmooth_right {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    Continuous (aIntegrandSmooth r) :=
  (contDiff_aIntegrandSmooth_right hr).continuous

/-- Away from $\sin\theta = 0$, `aIntegrand` and `aIntegrandSmooth` agree pointwise for every
$r \in (0, \pi)$. -/
theorem aIntegrand_eq_smooth_of_sin_ne_zero {r θ : ℝ} (hr : r ∈ Ioo 0 Real.pi)
    (hθ : Real.sin θ ≠ 0) : aIntegrand r θ = aIntegrandSmooth r θ := by
  rw [aIntegrand_apply, aIntegrandSmooth_apply, ← sin_sq_mul_oscPhi_cos,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have habs : |Real.sin θ| ≠ 0 := abs_ne_zero.mpr hθ
  have hsinr : Real.sin r ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2).ne'
  have hsqrt : Real.sqrt (oscPhi r (Real.cos θ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (oscPhi_cos_pos hr θ)).ne'
  field_simp [habs, hsinr, hsqrt]

private lemma ae_sin_ne_zero_on_uIoc_two_pi :
    ∀ᵐ θ : ℝ ∂volume, θ ∈ uIoc 0 (2 * Real.pi) → Real.sin θ ≠ 0 := by
  have hnull : volume ({Real.pi, 2 * Real.pi} : Set ℝ) = 0 :=
    (Set.toFinite ({Real.pi, 2 * Real.pi} : Set ℝ)).measure_zero volume
  have hae : ∀ᵐ θ : ℝ ∂volume, θ ∉ ({Real.pi, 2 * Real.pi} : Set ℝ) :=
    compl_mem_ae_iff.mpr hnull
  filter_upwards [hae] with θ hθ hmem hsin
  rw [uIoc_of_le Real.two_pi_pos.le] at hmem
  rcases hmem with ⟨h0, h2pi⟩
  rcases lt_trichotomy θ Real.pi with hlt | rfl | hgt
  · exact (Real.sin_pos_of_pos_of_lt_pi h0 hlt).ne' hsin
  · exact hθ (by simp)
  · rcases eq_or_lt_of_le h2pi with rfl | hlt2
    · exact hθ (by simp)
    · have hsub : Real.sin (θ - Real.pi) = -Real.sin θ := Real.sin_sub_pi θ
      have hpos : 0 < Real.sin (θ - Real.pi) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      linarith

/-- The interval integral of `aIntegrand r` on $[0, 2\pi]$ equals that of `aIntegrandSmooth r`. -/
theorem integral_aIntegrand_eq_smooth {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), aIntegrand r θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), aIntegrandSmooth r θ := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_sin_ne_zero_on_uIoc_two_pi] with θ hθ hmem
  exact aIntegrand_eq_smooth_of_sin_ne_zero hr (hθ hmem)

theorem intervalIntegrable_aIntegrand {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    IntervalIntegrable (aIntegrand r) volume 0 (2 * Real.pi) := by
  have hsmooth : IntervalIntegrable (aIntegrandSmooth r) volume 0 (2 * Real.pi) :=
    (continuous_aIntegrandSmooth_right hr).intervalIntegrable 0 (2 * Real.pi)
  refine hsmooth.congr_ae ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_sin_ne_zero_on_uIoc_two_pi] with θ hθ hmem
  exact (aIntegrand_eq_smooth_of_sin_ne_zero hr (hθ hmem)).symm

/-- Smooth $2\pi$-periodic primitive $\Psi(r, \theta) = \sin(r \cos\theta) \sin\theta
\sqrt{\Phi(r, \cos\theta)}$ used to eliminate the oscillatory harmonic component of
`aIntegrandSmooth`. -/
private noncomputable def oscAuxPsi (r θ : ℝ) : ℝ :=
  Real.sin (r * Real.cos θ) * (Real.sin θ * Real.sqrt (oscPhi r (Real.cos θ)))

private lemma hasDerivAt_oscAuxPsi {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) (θ : ℝ) :
    HasDerivAt (oscAuxPsi r)
      (-(r * (3 * Real.cos (r * Real.cos θ) ^ 2 -
            2 * Real.cos r * Real.cos (r * Real.cos θ) - 1)) /
        (2 * Real.sqrt (oscPhi r (Real.cos θ)))) θ := by
  have hpos : 0 < oscPhi r (Real.cos θ) := oscPhi_cos_pos hr θ
  have hsqrt : Real.sqrt (oscPhi r (Real.cos θ)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h2sqrt : 2 * Real.sqrt (oscPhi r (Real.cos θ)) ≠ 0 := mul_ne_zero two_ne_zero hsqrt
  have hsq : Real.sqrt (oscPhi r (Real.cos θ)) ^ 2 = oscPhi r (Real.cos θ) :=
    Real.sq_sqrt hpos.le
  have h1 : HasDerivAt (fun θ' : ℝ ↦ Real.sin (r * Real.cos θ'))
      (Real.cos (r * Real.cos θ) * (r * (-Real.sin θ))) θ :=
    ((Real.hasDerivAt_cos θ).const_mul r).sin
  have h2 := hasDerivAt_sin_mul_sqrt_oscPhi_cos hr θ
  refine (h1.mul h2).congr_deriv ?_
  have hsin_phi : Real.sin θ ^ 2 * oscPhi r (Real.cos θ) =
      Real.cos (r * Real.cos θ) - Real.cos r := sin_sq_mul_oscPhi_cos r θ
  have hsin_rq : Real.sin (r * Real.cos θ) ^ 2 = 1 - Real.cos (r * Real.cos θ) ^ 2 :=
    Real.sin_sq (r * Real.cos θ)
  rw [eq_div_iff h2sqrt]
  calc
    (Real.cos (r * Real.cos θ) * (r * -Real.sin θ) *
          (Real.sin θ * Real.sqrt (oscPhi r (Real.cos θ))) +
        Real.sin (r * Real.cos θ) *
          (r * Real.sin (r * Real.cos θ) / (2 * Real.sqrt (oscPhi r (Real.cos θ))))) *
        (2 * Real.sqrt (oscPhi r (Real.cos θ)))
      = -2 * r * Real.cos (r * Real.cos θ) * Real.sin θ ^ 2 *
            Real.sqrt (oscPhi r (Real.cos θ)) ^ 2 +
          Real.sin (r * Real.cos θ) *
            (r * Real.sin (r * Real.cos θ) / (2 * Real.sqrt (oscPhi r (Real.cos θ))) *
              (2 * Real.sqrt (oscPhi r (Real.cos θ)))) := by ring
    _ = -2 * r * Real.cos (r * Real.cos θ) * (Real.sin θ ^ 2 * oscPhi r (Real.cos θ)) +
          r * Real.sin (r * Real.cos θ) ^ 2 := by
      rw [hsq, div_mul_cancel₀ _ h2sqrt]; ring
    _ = -(r * (3 * Real.cos (r * Real.cos θ) ^ 2 -
          2 * Real.cos r * Real.cos (r * Real.cos θ) - 1)) := by
      rw [hsin_phi, hsin_rq]; ring

private lemma integral_oscZeroMeanPiece_eq_zero {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (r * (3 * Real.cos (r * Real.cos θ) ^ 2 -
          2 * Real.cos r * Real.cos (r * Real.cos θ) - 1)) /
        (Real.sin r * Real.sqrt (oscPhi r (Real.cos θ)))) = 0 := by
  have hsinr : Real.sin r ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2).ne'
  let F : ℝ → ℝ := fun θ ↦ -(2 / Real.sin r) * oscAuxPsi r θ
  let f : ℝ → ℝ := fun θ ↦
    (r * (3 * Real.cos (r * Real.cos θ) ^ 2 -
        2 * Real.cos r * Real.cos (r * Real.cos θ) - 1)) /
      (Real.sin r * Real.sqrt (oscPhi r (Real.cos θ)))
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (f θ) θ := by
    intro θ _
    have hsqrt : Real.sqrt (oscPhi r (Real.cos θ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (oscPhi_cos_pos hr θ)).ne'
    refine ((hasDerivAt_oscAuxPsi hr θ).const_mul (-(2 / Real.sin r))).congr_deriv ?_
    dsimp only [f]
    field_simp [hsinr, hsqrt]
  have hcont : Continuous f := by
    have hcq : Continuous (fun θ : ℝ ↦ Real.cos (r * Real.cos θ)) :=
      Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)
    have hnum : Continuous (fun θ : ℝ ↦
        r * (3 * Real.cos (r * Real.cos θ) ^ 2 -
          2 * Real.cos r * Real.cos (r * Real.cos θ) - 1)) :=
      continuous_const.mul (((continuous_const.mul (hcq.pow 2)).sub
        (continuous_const.mul hcq)).sub continuous_const)
    have hden : Continuous (fun θ : ℝ ↦ Real.sin r * Real.sqrt (oscPhi r (Real.cos θ))) :=
      continuous_const.mul (contDiff_sqrt_oscPhi_cos_right hr).continuous
    refine hnum.div hden fun θ ↦ mul_ne_zero hsinr ?_
    exact (Real.sqrt_pos.mpr (oscPhi_cos_pos hr θ)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp [F, oscAuxPsi, Real.sin_two_pi]

/-- Exact positive-integrand reduction of
$\int_0^{2\pi} \mathrm{aIntegrandSmooth}(r, \theta)\, d\theta$ after integrating by parts via
`oscAuxPsi`. -/
theorem integral_aIntegrandSmooth_eq_pos_form {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), aIntegrandSmooth r θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r * (1 - Real.cos r * Real.cos (r * Real.cos θ))) /
          (3 * Real.sin r * Real.sqrt (oscPhi r (Real.cos θ))) := by
  let g₁ : ℝ → ℝ := fun θ ↦
    (r * (1 - Real.cos r * Real.cos (r * Real.cos θ))) /
      (3 * Real.sin r * Real.sqrt (oscPhi r (Real.cos θ)))
  let g₂ : ℝ → ℝ := fun θ ↦
    (r * (3 * Real.cos (r * Real.cos θ) ^ 2 -
        2 * Real.cos r * Real.cos (r * Real.cos θ) - 1)) /
      (Real.sin r * Real.sqrt (oscPhi r (Real.cos θ)))
  have hsinr : Real.sin r ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2).ne'
  have hdecomp : aIntegrandSmooth r = fun θ ↦ g₁ θ - (8 / 3 : ℝ) * g₂ θ := by
    funext θ
    have hsqrt : Real.sqrt (oscPhi r (Real.cos θ)) ≠ 0 :=
      (Real.sqrt_pos.mpr (oscPhi_cos_pos hr θ)).ne'
    rw [aIntegrandSmooth_apply]
    dsimp only [g₁, g₂]
    field_simp [hsinr, hsqrt]
    ring
  have hcq : Continuous (fun θ : ℝ ↦ Real.cos (r * Real.cos θ)) :=
    Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)
  have hg₁_cont : Continuous g₁ := by
    refine (continuous_const.mul (continuous_const.sub (continuous_const.mul hcq))).div
      (continuous_const.mul (contDiff_sqrt_oscPhi_cos_right hr).continuous) fun θ ↦ ?_
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsinr)
      (Real.sqrt_pos.mpr (oscPhi_cos_pos hr θ)).ne'
  have hg₂_cont : Continuous g₂ := by
    refine (continuous_const.mul (((continuous_const.mul (hcq.pow 2)).sub
      (continuous_const.mul hcq)).sub continuous_const)).div
      (continuous_const.mul (contDiff_sqrt_oscPhi_cos_right hr).continuous) fun θ ↦ ?_
    exact mul_ne_zero hsinr (Real.sqrt_pos.mpr (oscPhi_cos_pos hr θ)).ne'
  rw [hdecomp, intervalIntegral.integral_sub (hg₁_cont.intervalIntegrable _ _)
      ((hg₂_cont.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_oscZeroMeanPiece_eq_zero hr, mul_zero, sub_zero]

/-- Strict positivity of the smooth oscillation drift integral for all $r \in (0, \pi)$. -/
theorem oscillationDriftIntegralSmooth_pos {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), aIntegrandSmooth r θ := by
  rw [integral_aIntegrandSmooth_eq_pos_form hr]
  have hr0 : 0 < r := hr.1
  have hsinr : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr.1 hr.2
  have hcr_sq : Real.cos r ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq r, sq_pos_of_pos hsinr]
  let g₁ : ℝ → ℝ := fun θ ↦
    (r * (1 - Real.cos r * Real.cos (r * Real.cos θ))) /
      (3 * Real.sin r * Real.sqrt (oscPhi r (Real.cos θ)))
  have hcq : Continuous (fun θ : ℝ ↦ Real.cos (r * Real.cos θ)) :=
    Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)
  have hg₁_cont : Continuous g₁ := by
    refine (continuous_const.mul (continuous_const.sub (continuous_const.mul hcq))).div
      (continuous_const.mul (contDiff_sqrt_oscPhi_cos_right hr).continuous) fun θ ↦ ?_
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsinr.ne')
      (Real.sqrt_pos.mpr (oscPhi_cos_pos hr θ)).ne'
  refine intervalIntegral.intervalIntegral_pos_of_pos (hg₁_cont.intervalIntegrable _ _)
    (fun θ ↦ ?_) Real.two_pi_pos
  have hcq_sq : Real.cos (r * Real.cos θ) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have h1m : 0 < 1 - Real.cos r * Real.cos (r * Real.cos θ) := by
    nlinarith [sq_nonneg (Real.cos r - Real.cos (r * Real.cos θ))]
  have hsqrt : 0 < Real.sqrt (oscPhi r (Real.cos θ)) :=
    Real.sqrt_pos.mpr (oscPhi_cos_pos hr θ)
  positivity

/-- Unconditional strict positivity $\int_0^{2\pi} a(r, \theta)\, d\theta > 0$ for every
$r \in (0, \pi)$ (`main.tex:1590-1592`). -/
theorem oscillationDriftIntegral_pos {r : ℝ} (hr : r ∈ Ioo 0 Real.pi) :
    0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), aIntegrand r θ := by
  rw [integral_aIntegrand_eq_smooth hr]
  exact oscillationDriftIntegralSmooth_pos hr

theorem mul_oscillationDriftIntegral_pos (P : Acrobot) {qBar r : ℝ} (hqBar : 0 < qBar)
    (hr : r ∈ Ioo 0 Real.pi) :
    0 < oscConstantL P qBar * ∫ θ in (0 : ℝ)..(2 * Real.pi), aIntegrand r θ :=
  mul_pos (oscConstantL_pos P hqBar) (oscillationDriftIntegral_pos hr)

/-! ### 3. Asymptotic Limit and Positivity of the Rotation Drift Integral $S(r)$ -/

private lemma integral_cos_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ) = 0 := by
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt Real.sin (Real.cos θ) θ :=
    fun θ _ ↦ Real.hasDerivAt_sin θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Real.continuous_cos.intervalIntegrable _ _)]
  simp [Real.sin_two_pi]

private lemma integral_sin_sq_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2) = Real.pi := by
  let F : ℝ → ℝ := fun θ ↦ θ / 2 - Real.sin (2 * θ) / 4
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (Real.sin θ ^ 2) θ := by
    intro θ _
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 θ :=
      ((hasDerivAt_id' θ).const_mul 2).congr_deriv (by ring)
    refine (((hasDerivAt_id' θ).div_const 2).sub (h2.sin.div_const 4)).congr_deriv ?_
    have hc2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_sin.pow 2).intervalIntegrable _ _)]
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_two_pi]
  dsimp only [F]
  rw [hsin4, mul_zero, Real.sin_zero]
  ring

private lemma integral_cos_sq_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2) = Real.pi := by
  let F : ℝ → ℝ := fun θ ↦ θ / 2 + Real.sin (2 * θ) / 4
  have hd : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (Real.cos θ ^ 2) θ := by
    intro θ _
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 θ :=
      ((hasDerivAt_id' θ).const_mul 2).congr_deriv (by ring)
    refine (((hasDerivAt_id' θ).div_const 2).add (h2.sin.div_const 4)).congr_deriv ?_
    rw [Real.cos_two_mul]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.pow 2).intervalIntegrable _ _)]
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_two_pi]
  dsimp only [F]
  rw [hsin4, mul_zero, Real.sin_zero]
  ring

private lemma inv_sqrt_one_sub_sub_one_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    |1 / Real.sqrt (1 - u) - 1| ≤ 2 * u := by
  have h1u : 1 / 2 ≤ 1 - u := by linarith
  have hs_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hs_ge : 1 / 2 ≤ Real.sqrt (1 - u) := by
    nlinarith [hs_pos, hs_sq]
  have hs_le : Real.sqrt (1 - u) ≤ 1 := by
    nlinarith [hs_pos, hs_sq]
  have hident : 1 / Real.sqrt (1 - u) - 1 =
      u / (Real.sqrt (1 - u) * (1 + Real.sqrt (1 - u))) := by
    have hd1 : Real.sqrt (1 - u) ≠ 0 := hs_pos.ne'
    have hd2 : 1 + Real.sqrt (1 - u) ≠ 0 := by positivity
    field_simp [hd1, hd2]
    nlinarith [hs_sq]
  rw [hident, abs_of_nonneg (by positivity)]
  have hden : 1 / 2 ≤ Real.sqrt (1 - u) * (1 + Real.sqrt (1 - u)) := by
    nlinarith [hs_ge, hs_pos]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma inv_sqrt_one_sub_taylor_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    |1 / Real.sqrt (1 - u) - 1 - u / 2| ≤ 2 * u ^ 2 := by
  have h1u : 1 / 2 ≤ 1 - u := by linarith
  have hs_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
  have hs_ge : 1 / 2 ≤ Real.sqrt (1 - u) := by
    nlinarith [hs_pos, hs_sq]
  have hident : 1 / Real.sqrt (1 - u) - 1 - u / 2 =
      u ^ 2 * (3 + u) /
        (4 * Real.sqrt (1 - u) * (1 + Real.sqrt (1 - u) * (1 + u / 2))) := by
    have hd1 : Real.sqrt (1 - u) ≠ 0 := hs_pos.ne'
    have hd2 : 1 + Real.sqrt (1 - u) * (1 + u / 2) ≠ 0 := by positivity
    have hden_ne : 4 * Real.sqrt (1 - u) * (1 + Real.sqrt (1 - u) * (1 + u / 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hd1) hd2
    rw [eq_div_iff hden_ne]
    calc
      (1 / Real.sqrt (1 - u) - 1 - u / 2) *
          (4 * Real.sqrt (1 - u) * (1 + Real.sqrt (1 - u) * (1 + u / 2)))
        = 4 * ((1 / Real.sqrt (1 - u) * Real.sqrt (1 - u)) -
              Real.sqrt (1 - u) * (1 + u / 2)) *
            (1 + Real.sqrt (1 - u) * (1 + u / 2)) := by ring
      _ = 4 * (1 - Real.sqrt (1 - u) ^ 2 * (1 + u / 2) ^ 2) := by
        rw [one_div_mul_cancel hd1]; ring
      _ = 4 * (1 - (1 - u) * (1 + u / 2) ^ 2) := by rw [hs_sq]
      _ = u ^ 2 * (3 + u) := by ring
  rw [hident, abs_of_nonneg (by positivity)]
  have hden : 2 ≤ 4 * Real.sqrt (1 - u) * (1 + Real.sqrt (1 - u) * (1 + u / 2)) := by
    have hterm : 0 ≤ Real.sqrt (1 - u) * (1 + u / 2) := by positivity
    nlinarith [hs_ge]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg u]

/-- Interval integrability of `bIntegrand P qBar r` on $[0, 2\pi]$ throughout the supercritical
rotation regime $r^2 > 60 m^2 g l^3$. -/
theorem intervalIntegrable_bIntegrand (P : Acrobot) (qBar : ℝ) {r : ℝ}
    (hr : 60 * P.m ^ 2 * P.g * P.l ^ 3 < r ^ 2) :
    IntervalIntegrable (bIntegrand P qBar r) volume 0 (2 * Real.pi) := by
  have hm := P.hm; have hl := P.hl; have hg := P.hg
  have hM : 0 < P.m ^ 2 * P.g * P.l ^ 3 := by positivity
  have hr_ne : |r| ≠ 0 := by
    have hr2 : 0 < r ^ 2 := lt_trans (by positivity) hr
    exact abs_ne_zero.mpr (sq_pos_iff.mp hr2)
  have hcont : Continuous (bIntegrand P qBar r) := by
    simp only [bIntegrand_def]
    have hnum : Continuous (fun θ : ℝ ↦
        5 * (P.m ^ 2 * P.g * P.l ^ 3 * qBar) *
          ((P.m ^ 2 * P.g * P.l ^ 3 * qBar / qBar) *
              (18 * Real.sin θ ^ 2 + 30 * Real.cos θ * (1 - Real.cos θ)) -
            Real.cos θ * r ^ 2)) :=
      continuous_const.mul ((continuous_const.mul
        ((continuous_const.mul (Real.continuous_sin.pow 2)).add
          ((continuous_const.mul Real.continuous_cos).mul
            (continuous_const.sub Real.continuous_cos)))).sub
        (Real.continuous_cos.mul continuous_const))
    have hrad : Continuous (fun θ : ℝ ↦
        r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ)) :=
      continuous_const.sub (continuous_const.mul (continuous_const.sub Real.continuous_cos))
    have hden : Continuous (fun θ : ℝ ↦
        |r| * Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ))) :=
      continuous_const.mul (Real.continuous_sqrt.comp hrad)
    refine hnum.div hden fun θ ↦ mul_ne_zero hr_ne ?_
    have h1c : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
    have hpos : 0 < r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ) := by nlinarith
    exact (Real.sqrt_pos.mpr hpos).ne'
  exact hcont.intervalIntegrable 0 (2 * Real.pi)

/-- Exact high-energy asymptotic limit
$\lim_{r \to +\infty} r^2 S(r) = 15 \pi \bar{q}_a m^4 g^2 l^6$ (`main.tex:870-879`). -/
theorem tendsto_sq_mul_SIntegral_atTop (P : Acrobot) (qBar : ℝ) :
    Tendsto (fun r ↦ r ^ 2 * SIntegral P qBar r) atTop
      (𝓝 (15 * Real.pi * qBar * P.m ^ 4 * P.g ^ 2 * P.l ^ 6)) := by
  by_cases hq : qBar = 0
  · subst hq
    have hzero : (fun r : ℝ ↦ r ^ 2 * SIntegral P 0 r) = fun _ ↦ 0 := by
      funext r
      simp [SIntegral_apply, bIntegrand_apply]
    rw [hzero]
    simp
  · have hm := P.hm; have hl := P.hl; have hg := P.hg
    let M : ℝ := P.m ^ 2 * P.g * P.l ^ 3
    let A : ℝ := 30 * M
    have hM_pos : 0 < M := by positivity
    have hA_pos : 0 < A := by positivity
    let r₀ : ℝ := Real.sqrt (4 * A) + 1
    let K : ℝ := 2 * Real.pi * (5 * M * |qBar|) * (312 * M * A + 8 * A ^ 2)
    have hbound : ∀ r : ℝ, r₀ ≤ r →
        |r ^ 2 * SIntegral P qBar r - 15 * Real.pi * qBar * P.m ^ 4 * P.g ^ 2 * P.l ^ 6| ≤
          K / r ^ 2 := by
      intro r hr
      have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
      have hr_sq_gt : 4 * A < r ^ 2 := by
        have h1 : Real.sqrt (4 * A) < r := lt_of_lt_of_le (by linarith) hr
        have h2 : Real.sqrt (4 * A) ^ 2 < r ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hr_pos]; exact h1)
        rwa [Real.sq_sqrt (by positivity)] at h2
      let u : ℝ → ℝ := fun θ ↦ A * (1 - Real.cos θ) / r ^ 2
      let lead : ℝ → ℝ := fun θ ↦
        5 * M * qBar * (M * (18 * Real.sin θ ^ 2 + 15 * Real.cos θ - 15 * Real.cos θ ^ 2))
      let osc0 : ℝ → ℝ := fun θ ↦ -(5 * M * qBar * r ^ 2) * Real.cos θ
      let rem : ℝ → ℝ := fun θ ↦
        5 * M * qBar *
          (M * (18 * Real.sin θ ^ 2 + 30 * Real.cos θ * (1 - Real.cos θ)) *
              (1 / Real.sqrt (1 - u θ) - 1) -
            r ^ 2 * Real.cos θ * (1 / Real.sqrt (1 - u θ) - 1 - u θ / 2))
      have hu_bounds : ∀ θ : ℝ, 0 ≤ u θ ∧ u θ ≤ 1 / 2 := by
        intro θ
        have hc1 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
        have hc2 : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
        refine ⟨by positivity, ?_⟩
        dsimp only [u]
        rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
        nlinarith
      have hpt : ∀ θ : ℝ, r ^ 2 * bIntegrand P qBar r θ = lead θ + osc0 θ + rem θ := by
        intro θ
        rw [bIntegrand_eq_of_ne_zero P hq r θ, abs_of_pos hr_pos]
        have hu_lt1 : 0 < 1 - u θ := by linarith [(hu_bounds θ).2]
        have hrad : r ^ 2 - A * (1 - Real.cos θ) = r ^ 2 * (1 - u θ) := by
          dsimp only [u]; field_simp [hr_pos.ne']
        have hA_eq : 30 * P.m ^ 2 * P.g * P.l ^ 3 = A := by dsimp only [A, M]; ring
        have hden_eq : r * Real.sqrt (r ^ 2 - 30 * P.m ^ 2 * P.g * P.l ^ 3 * (1 - Real.cos θ)) =
            r ^ 2 * Real.sqrt (1 - u θ) := by
          rw [hA_eq, hrad, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le]
          ring
        rw [hden_eq]
        have hs_ne : Real.sqrt (1 - u θ) ≠ 0 := (Real.sqrt_pos.mpr hu_lt1).ne'
        dsimp only [lead, osc0, rem, u, A, M]
        field_simp [hr_pos.ne', hs_ne]
        ring
      have hlead_cont : Continuous lead := by
        dsimp only [lead]
        exact continuous_const.mul (continuous_const.mul
          (((continuous_const.mul (Real.continuous_sin.pow 2)).add
            (continuous_const.mul Real.continuous_cos)).sub
            (continuous_const.mul (Real.continuous_cos.pow 2))))
      have hosc0_cont : Continuous osc0 := continuous_const.mul Real.continuous_cos
      have hb_int : IntervalIntegrable (fun θ ↦ r ^ 2 * bIntegrand P qBar r θ)
          volume 0 (2 * Real.pi) :=
        (intervalIntegrable_bIntegrand P qBar
          (by dsimp only [A, M] at hr_sq_gt; linarith)).const_mul (r ^ 2)
      have hrem_eq : rem = fun θ ↦ r ^ 2 * bIntegrand P qBar r θ - (lead θ + osc0 θ) := by
        funext θ; linarith [hpt θ]
      have hrem_int : IntervalIntegrable rem volume 0 (2 * Real.pi) := by
        rw [hrem_eq]
        exact hb_int.sub ((hlead_cont.add hosc0_cont).intervalIntegrable _ _)
      have hosc0_int_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), osc0 θ) = 0 := by
        dsimp only [osc0]
        rw [intervalIntegral.integral_const_mul, integral_cos_two_pi, mul_zero]
      have hlead_int_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), lead θ) =
          15 * Real.pi * qBar * P.m ^ 4 * P.g ^ 2 * P.l ^ 6 := by
        have h1 : IntervalIntegrable (fun θ : ℝ ↦ 18 * Real.sin θ ^ 2) volume 0 (2 * Real.pi) :=
          ((Real.continuous_sin.pow 2).const_mul 18).intervalIntegrable _ _
        have h2 : IntervalIntegrable (fun θ : ℝ ↦ 15 * Real.cos θ) volume 0 (2 * Real.pi) :=
          (Real.continuous_cos.const_mul 15).intervalIntegrable _ _
        have h3 : IntervalIntegrable (fun θ : ℝ ↦ 15 * Real.cos θ ^ 2) volume 0 (2 * Real.pi) :=
          ((Real.continuous_cos.pow 2).const_mul 15).intervalIntegrable _ _
        dsimp only [lead]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, integral_sin_sq_two_pi, integral_cos_two_pi,
          integral_cos_sq_two_pi]
        dsimp only [M]
        ring
      have hS_split : r ^ 2 * SIntegral P qBar r =
          15 * Real.pi * qBar * P.m ^ 4 * P.g ^ 2 * P.l ^ 6 +
            ∫ θ in (0 : ℝ)..(2 * Real.pi), rem θ := by
        rw [SIntegral_apply, ← intervalIntegral.integral_const_mul]
        have hfun : (fun θ ↦ r ^ 2 * bIntegrand P qBar r θ) =
            fun θ ↦ (lead θ + osc0 θ) + rem θ := by funext θ; exact hpt θ
        rw [hfun, intervalIntegral.integral_add (f := fun θ ↦ lead θ + osc0 θ) (g := rem)
            ((hlead_cont.add hosc0_cont).intervalIntegrable _ _) hrem_int,
          intervalIntegral.integral_add (f := lead) (g := osc0)
            (hlead_cont.intervalIntegrable _ _) (hosc0_cont.intervalIntegrable _ _),
          hlead_int_eq, hosc0_int_eq, add_zero]
      rw [hS_split, add_sub_cancel_left]
      have hrem_bound : ∀ θ : ℝ, ‖rem θ‖ ≤
          (5 * M * |qBar|) * (312 * M * A + 8 * A ^ 2) / r ^ 2 := by
        intro θ
        have hu0 := (hu_bounds θ).1
        have huhalf := (hu_bounds θ).2
        have hb1 := inv_sqrt_one_sub_sub_one_bounds hu0 huhalf
        have hb2 := inv_sqrt_one_sub_taylor_bounds hu0 huhalf
        have hu_le : u θ ≤ 2 * A / r ^ 2 := by
          dsimp only [u]
          have hc2 : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
          exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg r)
        have htrig_abs : |18 * Real.sin θ ^ 2 + 30 * Real.cos θ * (1 - Real.cos θ)| ≤ 78 := by
          have hs2 : 0 ≤ Real.sin θ ^ 2 ∧ Real.sin θ ^ 2 ≤ 1 :=
            ⟨sq_nonneg _, Real.sin_sq_le_one θ⟩
          have hc_abs : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
          have h1c : 0 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ 2 :=
            ⟨by linarith [Real.cos_le_one θ], by linarith [Real.neg_one_le_cos θ]⟩
          have hprod : |Real.cos θ * (1 - Real.cos θ)| ≤ 2 := by
            rw [abs_mul, abs_of_nonneg h1c.1]
            nlinarith
          have htri := abs_add_le (18 * Real.sin θ ^ 2) (30 * Real.cos θ * (1 - Real.cos θ))
          have ht_a : |18 * Real.sin θ ^ 2| ≤ 18 := by
            rw [abs_of_nonneg (by positivity)]; linarith [hs2.2]
          have ht_b : |30 * Real.cos θ * (1 - Real.cos θ)| ≤ 60 := by
            rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 30)]
            linarith
          linarith
        have ht1 : |M * (18 * Real.sin θ ^ 2 + 30 * Real.cos θ * (1 - Real.cos θ)) *
            (1 / Real.sqrt (1 - u θ) - 1)| ≤ 312 * M * A / r ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos hM_pos]
          have h2u : 2 * u θ ≤ 4 * A / r ^ 2 := by
            calc
              2 * u θ ≤ 2 * (2 * A / r ^ 2) := by linarith
              _ = 4 * A / r ^ 2 := by ring
          have hstep : |1 / Real.sqrt (1 - u θ) - 1| ≤ 4 * A / r ^ 2 := le_trans hb1 h2u
          calc
            M * |18 * Real.sin θ ^ 2 + 30 * Real.cos θ * (1 - Real.cos θ)| *
                |1 / Real.sqrt (1 - u θ) - 1|
              ≤ M * 78 * (4 * A / r ^ 2) := by
                gcongr
            _ = 312 * M * A / r ^ 2 := by ring
        have ht2 : |r ^ 2 * Real.cos θ * (1 / Real.sqrt (1 - u θ) - 1 - u θ / 2)| ≤
            8 * A ^ 2 / r ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hr_pos)]
          have hc_abs : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
          have hu2 : u θ ^ 2 ≤ (2 * A / r ^ 2) ^ 2 :=
            pow_le_pow_left₀ hu0 hu_le 2
          have hstep : |1 / Real.sqrt (1 - u θ) - 1 - u θ / 2| ≤ 2 * (2 * A / r ^ 2) ^ 2 :=
            le_trans hb2 (by linarith)
          calc
            r ^ 2 * |Real.cos θ| * |1 / Real.sqrt (1 - u θ) - 1 - u θ / 2|
              ≤ r ^ 2 * 1 * (2 * (2 * A / r ^ 2) ^ 2) := by gcongr
            _ = 8 * A ^ 2 / r ^ 2 := by field_simp [hr_pos.ne']; ring
        rw [Real.norm_eq_abs]
        dsimp only [rem]
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 5 * M)]
        have hsub_abs := abs_sub
          (M * (18 * Real.sin θ ^ 2 + 30 * Real.cos θ * (1 - Real.cos θ)) *
            (1 / Real.sqrt (1 - u θ) - 1))
          (r ^ 2 * Real.cos θ * (1 / Real.sqrt (1 - u θ) - 1 - u θ / 2))
        have hsum : |M * (18 * Real.sin θ ^ 2 + 30 * Real.cos θ * (1 - Real.cos θ)) *
              (1 / Real.sqrt (1 - u θ) - 1) -
            r ^ 2 * Real.cos θ * (1 / Real.sqrt (1 - u θ) - 1 - u θ / 2)| ≤
            (312 * M * A + 8 * A ^ 2) / r ^ 2 := by
          linarith [hsub_abs, ht1, ht2,
            show 312 * M * A / r ^ 2 + 8 * A ^ 2 / r ^ 2 = (312 * M * A + 8 * A ^ 2) / r ^ 2
              by ring]
        calc
          5 * M * |qBar| * |M * (18 * Real.sin θ ^ 2 + 30 * Real.cos θ * (1 - Real.cos θ)) *
                (1 / Real.sqrt (1 - u θ) - 1) -
              r ^ 2 * Real.cos θ * (1 / Real.sqrt (1 - u θ) - 1 - u θ / 2)|
            ≤ 5 * M * |qBar| * ((312 * M * A + 8 * A ^ 2) / r ^ 2) := by gcongr
          _ = (5 * M * |qBar|) * (312 * M * A + 8 * A ^ 2) / r ^ 2 := by ring
      have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 2 * Real.pi)
        (C := (5 * M * |qBar|) * (312 * M * A + 8 * A ^ 2) / r ^ 2)
        (fun θ _ ↦ hrem_bound θ)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hint_norm
      calc
        |∫ θ in (0 : ℝ)..(2 * Real.pi), rem θ|
          ≤ (5 * M * |qBar|) * (312 * M * A + 8 * A ^ 2) / r ^ 2 * (2 * Real.pi) := hint_norm
        _ = K / r ^ 2 := by dsimp only [K]; ring
    have htend_zero : Tendsto (fun r : ℝ ↦ K / r ^ 2) atTop (𝓝 0) := by
      have hpow : Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
      simpa [div_eq_mul_inv] using hpow.const_mul K
    rw [← tendsto_sub_nhds_zero_iff]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend_zero
    filter_upwards [eventually_ge_atTop r₀] with r hr
    rw [Real.norm_eq_abs]
    exact hbound r hr

/-- High-energy threshold above which every compact supercritical energy band $E_{[R_1, R_2]}$
satisfies the strict positivity hypothesis $S(r) \ge \varepsilon > 0$ of Theorem 5
(`thm:acrobot-rotations`). -/
theorem exists_energy_threshold_SIntegral_ge_pos (P : Acrobot) {qBar : ℝ} (hqBar : 0 < qBar) :
    ∃ R₀ : ℝ, Rbar P < R₀ ∧ ∀ ⦃R₁ R₂ : ℝ⦄, R₀ ≤ R₁ → R₁ < R₂ →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ r ∈ Icc (Real.sqrt (10 * P.m * P.l ^ 2 * R₁)) (Real.sqrt (10 * P.m * P.l ^ 2 * R₂)),
          ε ≤ SIntegral P qBar r := by
  have hm := P.hm; have hl := P.hl; have hg := P.hg
  let Llim : ℝ := 15 * Real.pi * qBar * P.m ^ 4 * P.g ^ 2 * P.l ^ 6
  have hL_pos : 0 < Llim := by positivity
  have htend := tendsto_sq_mul_SIntegral_atTop P qBar
  have hev : ∀ᶠ r : ℝ in atTop, Llim / 2 ≤ r ^ 2 * SIntegral P qBar r :=
    htend.eventually (Ici_mem_nhds (by linarith))
  rw [eventually_atTop] at hev
  rcases hev with ⟨r₀, hr₀⟩
  let R₀ : ℝ := max (Rbar P + 1) (max r₀ 1 ^ 2 / (10 * P.m * P.l ^ 2))
  refine ⟨R₀, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
  intro R₁ R₂ hR₁ hR₂
  have hR₀_pos : 0 < R₀ := lt_trans (Rbar_pos P) (lt_of_lt_of_le (by linarith) (le_max_left _ _))
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hR₀_pos hR₁
  have hR₂_pos : 0 < R₂ := lt_trans hR₁_pos hR₂
  let r₁ : ℝ := Real.sqrt (10 * P.m * P.l ^ 2 * R₁)
  let r₂ : ℝ := Real.sqrt (10 * P.m * P.l ^ 2 * R₂)
  have hr₂_pos : 0 < r₂ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨(Llim / 2) / r₂ ^ 2, by positivity, ?_⟩
  intro r hr_mem
  rcases hr_mem with ⟨hr_lo, hr_hi⟩
  have hr₀_le_r₁ : r₀ ≤ r₁ := by
    have hsq_le : max r₀ 1 ^ 2 ≤ 10 * P.m * P.l ^ 2 * R₁ := by
      have hle_R₁ : max r₀ 1 ^ 2 / (10 * P.m * P.l ^ 2) ≤ R₁ :=
        le_trans (le_max_right _ _) hR₁
      rw [div_le_iff₀ (by positivity)] at hle_R₁
      linarith
    have hmax_le : max r₀ 1 ≤ r₁ := by
      rw [← Real.sqrt_sq (le_trans zero_le_one (le_max_right r₀ 1))]
      exact Real.sqrt_le_sqrt hsq_le
    exact le_trans (le_max_left r₀ 1) hmax_le
  have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hr_lo
  have hSr : Llim / 2 ≤ r ^ 2 * SIntegral P qBar r := hr₀ r (le_trans hr₀_le_r₁ hr_lo)
  have hr_sq_le : r ^ 2 ≤ r₂ ^ 2 :=
    pow_le_pow_left₀ hr_pos.le hr_hi 2
  calc
    (Llim / 2) / r₂ ^ 2 ≤ (Llim / 2) / r ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hr_pos) hr_sq_le
    _ ≤ (r ^ 2 * SIntegral P qBar r) / r ^ 2 :=
      div_le_div_of_nonneg_right hSr (sq_nonneg r)
    _ = SIntegral P qBar r := mul_div_cancel_left₀ _ (sq_pos_of_pos hr_pos).ne'

/-- Non-vacuity of the drift positivity hypothesis of Theorem 5 (`thm:acrobot-rotations`): for
every physical `Acrobot` and every $\bar{q}_a > 0$, there exist supercritical energy levels
$\bar{R} < R_1 < R_2$ and $\varepsilon > 0$ such that $S(r) \ge \varepsilon$ for all
$r \in [\sqrt{10 m l^2 R_1}, \sqrt{10 m l^2 R_2}]$. -/
theorem exists_rotation_band_SIntegral_ge_pos (P : Acrobot) {qBar : ℝ} (hqBar : 0 < qBar) :
    ∃ R₁ R₂ ε : ℝ, Rbar P < R₁ ∧ R₁ < R₂ ∧ 0 < ε ∧
      ∀ r ∈ Icc (Real.sqrt (10 * P.m * P.l ^ 2 * R₁)) (Real.sqrt (10 * P.m * P.l ^ 2 * R₂)),
        ε ≤ SIntegral P qBar r := by
  rcases exists_energy_threshold_SIntegral_ge_pos P hqBar with ⟨R₀, hR₀, hband⟩
  rcases hband (R₁ := R₀) (R₂ := R₀ + 1) le_rfl (by linarith) with ⟨ε, hε, hS⟩
  exact ⟨R₀, R₀ + 1, ε, hR₀, by linarith, hε, hS⟩

end Papers.arxiv_2410_08653
