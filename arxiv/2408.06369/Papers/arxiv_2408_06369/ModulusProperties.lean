module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Juan Luis González-Santander, Giorgio Spada,
Francesco Mainardi, and Alexander Apelblat, "Calculation of the Relaxation Modulus in the Andrade
Model by Using the Laplace Transform", arXiv:2408.06369 (v1, 2024),
https://arxiv.org/abs/2408.06369 (DOI: 10.3390/fractalfract8080439; Fractal and Fractional 8.8
(2024): 439). Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_06369.AsymptoticConsistency
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Basic
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Laplace
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Reciprocal

/-!
# Complete Monotonicity, Volterra Consistency, and Joint Properties of the Relaxation Modulus

Formalizes the structural analytical properties of the Andrade relaxation modulus unifying
Sections 1–5 of González-Santander, Spada, Mainardi, and Apelblat (`arXiv:2408.06369v1`):

1. **Stieltjes and Complete Bernstein structure of $\tilde{G}_\alpha(s)$**: Proves that $s \mapsto
   s^p$ ($0 \le p \le 1$) is a complete Bernstein function via Pick's slit-plane theorem, and
   deduces that $\tilde{G}_\alpha(s) = \frac{\mu\tau}{s\tau + \Gamma(\alpha + 1)(s\tau)^{1-\alpha}
   + 1}$ is a Stieltjes function for $\mu \ge 0$, $\tau > 0$, $\alpha \in (0, 1)$.
2. **Unconditional complete monotonicity, integrability, and full Laplace inversion**: Defines the
   continuous half-line extension `relaxationRationalCont` on $[0, \infty)$ ($G_{m/n}(0) = \mu$)
   and proves unconditionally (removing all root-norm cutoffs `‖r_k‖ < ...` on $s > 0$) that both
   `relaxationRationalCont` and `relaxationOneThirdMR` are `IsCompletelyMonotoneOnIoi`,
   `IsContinuousCompletelyMonotoneOnIoi`, nonincreasing, nonnegative, integrable on $(0, \infty)$
   with total integral $\mu\tau$, and satisfy $\mathcal{L}_{\mathbb{R}}[G](s) = \tilde{G}(s)$ for
   all $s > 0$.
3. **Unconditional Volterra equation satisfaction and joint non-vacuity**: Proves via dominated
   convergence and Lerch's Laplace uniqueness theorem that both `relaxationRationalCont` and
   `relaxationOneThirdMR` solve `SatisfiesAndradeVolterraConv`, `SatisfiesAndradeVolterraEq`, and
   `SatisfiesAndradeVolterraKernel`, discharging jointly all conditional hypotheses of
   `CreepAndVolterra` and `AndradeAsymptotics`, and proves genuine derivative divergence
   $\lim_{t \to 0^+} \frac{dG_\alpha}{dt}(t) = -\infty$ (`\label{Derivative_inf}`, Eq. 85).
4. **Function-level asymptotic refutations (Sections 4.1–4.2, Eqs. 68 and 79)**: Proves directly
   on both `relaxationOneThirdMR` and `relaxationRational` (under standing $\mu \ne 0, \tau > 0$)
   that the printed second-order expansions in `\label{G_a(t)_t->inf_general}` (Eq. 68) and
   `\label{G_a(t)_t->0_general}` (Eq. 79) fail to satisfy the claimed little-$o$ remainders.
5. **Section 5.2 relative errors (Eqs. 89–90)**: Defines $\Delta_{\mathrm{MR}}(t)$ and
   $\Delta_{\mathrm{R}}(t)$ and proves $\Delta_{\mathrm{MR}}(t) = \Delta_{\mathrm{R}}(t)$ on
   $(0, \infty)$.

## Main declarations

- `isCompleteBernsteinFunction_rpow`, `isStieltjesFunction_andradeRelaxationLaplace`: complete
  Bernstein and Stieltjes structure of $\tilde{G}_\alpha(s)$.
- `relaxationRationalCont`, `continuousOn_relaxationRationalCont`,
  `eqOn_relaxationOneThirdMR_re_relaxationRationalCont`: continuous half-line modulus on
  $[0, \infty)$.
- `isCompletelyMonotoneOnIoi_relaxationRationalCont`,
  `isContinuousCompletelyMonotoneOnIoi_relaxationRationalCont`,
  `antitoneOn_relaxationRationalCont`, `relaxationRationalCont_nonneg`,
  `realLaplaceTransform_relaxationRationalCont`, `integrableOn_relaxationRationalCont_Ioi`,
  `integral_relaxationRationalCont_Ioi`, `isCompletelyMonotoneOnIoi_relaxationOneThirdMR_re`,
  `isContinuousCompletelyMonotoneOnIoi_relaxationOneThirdMR_re`,
  `realLaplaceTransform_relaxationOneThirdMR_eq`, `integrableOn_relaxationOneThirdMR_re_Ioi`,
  `integral_relaxationOneThirdMR_re_Ioi`: unconditional CM, $L^1$, and Laplace theorems.
- `continuousOn_halfLineConv_andradeCreepDeriv`,
  `satisfiesAndradeVolterraConv_of_realLaplaceTransform_eq`,
  `satisfiesAndradeVolterraKernel_relaxationRationalCont`,
  `satisfiesAndradeVolterraKernel_relaxationOneThirdMR_re`,
  `tendsto_sub_div_rpow_and_slope_zero_relaxationOneThirdMR_re`,
  `tendsto_slope_zero_atBot_relaxationRationalCont`,
  `differentiableOn_and_tendsto_deriv_atBot_of_cm`,
  `differentiableOn_and_tendsto_deriv_atBot_relaxationRationalCont`,
  `differentiableOn_and_tendsto_deriv_atBot_relaxationOneThirdMR_re`: Volterra equations and
  genuine derivative divergence at $0^+$.
- `not_isLittleO_printed_second_large_time_relaxationOneThirdMR`,
  `not_isLittleO_printed_second_large_time_relaxationRational`,
  `not_isLittleO_printed_second_small_time_relaxationOneThirdMR`,
  `not_isLittleO_printed_second_small_time_relaxationRational`: function-level refutations of the
  printed second-order expansions in Eqs. 68 and 79.
- `relErrorMR`, `relErrorR`, `relErrorMR_eq_relErrorR`, `relErrorMR_le_of_abs_sub_le`,
  `relErrorMR_le_iff_abs_sub_le`: Section 5.2 relative errors.

## Source correspondence

In `ANDRADE_ARXIV.tex`:
- Section 1 (`\label{G_alfa_def}`, `\label{Volterra_eq}`, `\label{Volterra_convolution}`,
  Eqs. 4, 7, 8) and Section 4.2/5.1 (`\label{Volterra_Ga(t)}`, `\label{G(t)_t->0_Volterra}`,
  `\label{Derivative_inf}`, Eqs. 81, 84, 85):
  `isStieltjesFunction_andradeRelaxationLaplace`,
  `satisfiesAndradeVolterraConv_of_realLaplaceTransform_eq`,
  `satisfiesAndradeVolterraKernel_relaxationRationalCont`,
  `satisfiesAndradeVolterraKernel_relaxationOneThirdMR_re`,
  `tendsto_sub_div_rpow_and_slope_zero_relaxationOneThirdMR_re`,
  `tendsto_slope_zero_atBot_relaxationRationalCont`,
  `differentiableOn_and_tendsto_deriv_atBot_of_cm`,
  `differentiableOn_and_tendsto_deriv_atBot_relaxationRationalCont`,
  `differentiableOn_and_tendsto_deriv_atBot_relaxationOneThirdMR_re`.
- Section 2.3 & 3 (`\label{G_tercio_MR}`, `\label{G_m/n(t)_resultado}`,
  `\label{GR_1/3(t)_resultado}`, Eqs. 37, 50, 54): `relaxationRationalCont`,
  `realLaplaceTransform_relaxationRationalCont`, `realLaplaceTransform_relaxationOneThirdMR_eq`,
  and complete-monotonicity properties.
- Sections 4.1 & 4.2 (`\label{G_a(t)_t->inf_general}`, `\label{G_a(t)_t->0_general}`, Eqs. 68,
  79): `not_isLittleO_printed_second_large_time_relaxationOneThirdMR`,
  `not_isLittleO_printed_second_large_time_relaxationRational`,
  `not_isLittleO_printed_second_small_time_relaxationOneThirdMR`,
  `not_isLittleO_printed_second_small_time_relaxationRational`.
- Section 5.2 (`\label{Delta_MR_def}`, `\label{Delta_R_def}`, Eqs. 89–90): `relErrorMR`,
  `relErrorR`, `relErrorMR_eq_relErrorR`, `relErrorMR_le_of_abs_sub_le`,
  `relErrorMR_le_iff_abs_sub_le`.
-/

public section

namespace Papers.arxiv_2408_06369

open Asymptotics Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Complete Bernstein and Stieltjes Structure of $\tilde{G}_\alpha(s)$ -/

/-- For $0 \le p \le 1$, the power map $t \mapsto t^p$ is a complete Bernstein function on
$[0, \infty)$, proved via Pick's slit-plane characterization. -/
theorem isCompleteBernsteinFunction_rpow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    TauCeti.IsCompleteBernsteinFunction (fun t : ℝ ↦ t ^ p) := by
  rcases hp0.eq_or_lt with rfl | hp0'
  · simpa only [Real.rpow_zero] using TauCeti.isCompleteBernsteinFunction_const zero_le_one
  rcases hp1.eq_or_lt with rfl | hp1'
  · exact TauCeti.isCompleteBernsteinFunction_id.congr fun t _ ↦ Real.rpow_one t
  rw [TauCeti.isCompleteBernsteinFunction_iff_continuousWithinAt_nonneg_exists_analyticOnNhd]
  refine ⟨(Real.continuous_rpow_const hp0).continuousAt.continuousWithinAt,
    fun t ht ↦ Real.rpow_nonneg ht.le p, fun z : ℂ ↦ z ^ (p : ℂ), ?_,
    fun t ht ↦ (Complex.ofReal_cpow ht.le p).symm, fun z hz ↦ ?_⟩
  · exact AnalyticOnNhd.cpow analyticOnNhd_id analyticOnNhd_const fun _ hz' ↦ hz'
  · have hz_im : 0 < z.im := hz
    have hz_ne : z ≠ 0 := mt (congrArg Complex.im) hz_im.ne'
    have harg_nn : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hz_im.le
    have harg_ne : z.arg ≠ 0 := fun h0 ↦ hz_im.ne' (Complex.arg_eq_zero_iff.mp h0).2
    have harg_pos : 0 < z.arg := harg_nn.lt_of_ne' harg_ne
    have harg_lt : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hz_im.ne')
    have hprod_pos : 0 < z.arg * p := mul_pos harg_pos hp0'
    have hprod_lt : z.arg * p < Real.pi :=
      lt_trans ((mul_lt_mul_of_pos_left hp1' harg_pos).trans_eq (mul_one z.arg)) harg_lt
    dsimp only
    rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.exp_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, Complex.log_im]
    exact mul_nonneg (Real.exp_pos _).le (Real.sin_pos_of_pos_of_lt_pi hprod_pos hprod_lt).le

/-- The Andrade Laplace-domain relaxation modulus
$\tilde{G}_\alpha(s) = \frac{\mu \tau}{s \tau + \Gamma(\alpha + 1)(s \tau)^{1 - \alpha} + 1}$
is a Stieltjes function for $\mu \ge 0$, $\tau > 0$, and $\alpha \in (0, 1)$. -/
theorem isStieltjesFunction_andradeRelaxationLaplace {μ τ α : ℝ}
    (hμ : 0 ≤ μ) (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1) :
    TauCeti.IsStieltjesFunction (andradeRelaxationLaplace μ τ α) := by
  let denom : ℝ → ℝ := fun s ↦ s * τ + Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1
  have h1 : TauCeti.IsCompleteBernsteinFunction (fun s : ℝ ↦ 1 + τ * s) :=
    TauCeti.isCompleteBernsteinFunction_affine zero_le_one hτ.le
  have hγ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : TauCeti.IsCompleteBernsteinFunction
      ((Real.Gamma (α + 1) * τ ^ (1 - α)) • fun s : ℝ ↦ s ^ (1 - α)) :=
    (isCompleteBernsteinFunction_rpow (by linarith) (by linarith)).smul (by positivity)
  have hdenom : TauCeti.IsCompleteBernsteinFunction denom := by
    refine (h1.add h2).congr fun s hs ↦ ?_
    simp only [denom, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Real.mul_rpow (mem_Ici.mp hs) hτ.le]
    ring
  refine (hdenom.isStieltjesFunction_inv.smul (mul_nonneg hμ hτ.le)).congr fun s _ ↦ ?_
  simp only [andradeRelaxationLaplace_def, denom, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]

/-! ### 2. Continuous Half-Line Extension and Unconditional CM / L¹ / Laplace Theorems -/

/-- Continuous half-line real-valued relaxation modulus $G_{m/n}^{\mathrm{cont}}(t)$ agreeing
with $\mathrm{Re}\,G_{m/n}(t)$ on $(0, \infty)$ and taking the true limit value $\mu$ at
$t = 0$. -/
noncomputable def relaxationRationalCont (μ τ : ℝ) (n m : ℕ) (r : Fin n → ℂ) (t : ℝ) : ℝ :=
  if t = 0 then μ else (relaxationRational μ τ n m r t).re

/-- Definitional unfolding of `relaxationRationalCont`. -/
theorem relaxationRationalCont_def (μ τ : ℝ) (n m : ℕ) (r : Fin n → ℂ) (t : ℝ) :
    relaxationRationalCont μ τ n m r t =
      if t = 0 then μ else (relaxationRational μ τ n m r t).re := by rfl

/-- Value of `relaxationRationalCont` at $t = 0$. -/
@[simp] theorem relaxationRationalCont_zero (μ τ : ℝ) (n m : ℕ) (r : Fin n → ℂ) :
    relaxationRationalCont μ τ n m r 0 = μ := by
  rw [relaxationRationalCont_def, ite_eq_left rfl]

/-- Value of `relaxationRationalCont` at $t > 0$. -/
theorem relaxationRationalCont_of_pos (μ τ : ℝ) (n m : ℕ) (r : Fin n → ℂ) {t : ℝ}
    (ht : 0 < t) :
    relaxationRationalCont μ τ n m r t = (relaxationRational μ τ n m r t).re := by
  rw [relaxationRationalCont_def, ite_eq_right]
  exact fun h ↦ absurd h ht.ne'

/-- Scaling linearity of `relaxationRationalCont` in the shear modulus $\mu$. -/
theorem relaxationRationalCont_eq_const_mul (μ τ : ℝ) (n m : ℕ) (r : Fin n → ℂ) (t : ℝ) :
    relaxationRationalCont μ τ n m r t = μ * relaxationRationalCont 1 τ n m r t := by
  rw [relaxationRationalCont_def, relaxationRationalCont_def]
  split_ifs
  · ring
  · rw [relaxationRational_def, relaxationRational_def, Complex.ofReal_one, one_mul, mul_assoc,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Continuity of `relaxationRationalCont` on the closed half-line $[0, \infty)$ for $\tau > 0$,
$0 < n$, and any root enumeration $r$ of `rabotnovPoly n m`. -/
theorem continuousOn_relaxationRationalCont (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) {n m : ℕ} (hn : 0 < n)
    {r : Fin n → ℂ} (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    ContinuousOn (relaxationRationalCont μ τ n m r) (Ici 0) := by
  let g : ℝ → ℝ := fun t ↦ (relaxationRational μ τ n m r t).re
  have hg_cont : ContinuousOn g (Ioi 0) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_relaxationRational μ hτ hn hr)
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 μ) := by
    have hre := Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_relaxationRational_zero μ hτ hn hr)
    simpa only [Function.comp_def, Complex.ofReal_re] using hre
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
  · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, relaxationRationalCont_zero]
    refine hg_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (relaxationRationalCont_of_pos μ τ n m r hx).symm
  · have hnhds : Ioi (0 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht_pos
    have hcat : ContinuousAt g t := (hg_cont t ht_pos).continuousAt hnhds
    exact (hcat.congr (Filter.eventually_of_mem hnhds fun x hx ↦
      (relaxationRationalCont_of_pos μ τ n m r hx).symm)).continuousWithinAt

/-- Exact closed-half-line agreement between $\mathrm{Re}\,G_{1/3}^{\mathrm{MR}}(t)$ and
`relaxationRationalCont μ τ 3 1 r t` on $[0, \infty)$. -/
theorem eqOn_relaxationOneThirdMR_re_relaxationRationalCont (μ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {r : Fin 3 → ℂ} (hr : IsRootEnumeration (rabotnovPoly 3 1) 3 r) :
    EqOn (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
        (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re)
      (relaxationRationalCont μ τ 3 1 r) (Ici 0) := by
  intro t ht
  dsimp only
  rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
  · have hpb : 0 < paramB τ := paramB_pos hτ
    have hpc : 0 < paramC τ (1 / 3) := paramC_pos hτ (by norm_num)
    rw [relaxationOneThirdMR_zero μ _ _ (cubicRoot_injective hpb hpc),
      Complex.ofReal_re, relaxationRationalCont_zero]
  · rw [relaxationRationalCont_of_pos μ τ 3 1 r ht_pos,
      ← relaxationOneThirdR_eq_relaxationRational,
      eqOn_relaxationOneThirdMR_relaxationOneThirdR μ hτ hr ht_pos]

private lemma tendsto_andradeRelaxationLaplace_atTop (μ : ℝ) {τ α : ℝ}
    (hμ : 0 < μ) (hτ : 0 < τ) (hα : -1 < α) :
    Tendsto (andradeRelaxationLaplace μ τ α) atTop (𝓝 0) := by
  have hγ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hzero : Tendsto (fun s : ℝ ↦ μ / s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
        exact (andradeRelaxationLaplace_pos hμ hτ hα hs).le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  rw [andradeRelaxationLaplace_def]
  have hden : s * τ ≤ s * τ + Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1 := by
    have : 0 ≤ Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1 := by positivity
    linarith
  have hdiv : μ * τ / (s * τ + Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1) ≤ (μ * τ) / (s * τ) :=
    div_le_div_of_nonneg_left (mul_nonneg hμ.le hτ.le) (mul_pos hs hτ) hden
  rwa [mul_div_mul_right _ _ hτ.ne'] at hdiv

private lemma exists_cm_eqOn_relaxationRationalCont {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    ∃ g : ℝ → ℝ, TauCeti.IsCompletelyMonotoneOnIoi g ∧
      (∀ s > 0, IntegrableOn (fun t ↦ Real.exp (-(s * t)) * g t) (Ioi 0)) ∧
      (∀ s > 0, ∫ t in Ioi 0, Real.exp (-(s * t)) * g t =
        andradeRelaxationLaplace μ τ ((m : ℝ) / n) s) ∧
      EqOn (relaxationRationalCont μ τ n m r) g (Ioi 0) := by
  have hn : 0 < n := hm.trans hmn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα0 : 0 < (m : ℝ) / n := div_pos (Nat.cast_pos.mpr hm) hn_pos
  have hα1 : (m : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hmn)
  obtain ⟨b, g, hg_cm, hg_int, hg_rep⟩ :=
    TauCeti.isStieltjesFunction_iff_exists_isCompletelyMonotoneOnIoi.mp
      (isStieltjesFunction_andradeRelaxationLaplace hμ.le hτ hα0 hα1)
  have hb_zero : (b : ℝ) = 0 := by
    have hle : (fun _ : ℝ ↦ (b : ℝ)) ≤ᶠ[atTop] andradeRelaxationLaplace μ τ ((m : ℝ) / n) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have hint_nn : 0 ≤ ∫ t in Ioi 0, Real.exp (-(s * t)) * g t :=
        setIntegral_nonneg measurableSet_Ioi fun t ht ↦
          mul_nonneg (Real.exp_pos _).le (hg_cm.nonneg ht)
      linarith [hg_rep s hs]
    have hb_le0 : (b : ℝ) ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_andradeRelaxationLaplace_atTop μ hμ hτ (by linarith)) hle
    exact le_antisymm hb_le0 b.coe_nonneg
  have hg_rep0 : ∀ s > 0, ∫ t in Ioi 0, Real.exp (-(s * t)) * g t =
      andradeRelaxationLaplace μ τ ((m : ℝ) / n) s := fun s hs ↦ by
    have := hg_rep s hs; linarith [hb_zero]
  let G := relaxationRationalCont μ τ n m r
  let s₀ : ℝ := 1 + (∑ k : Fin n, ‖r k‖ ^ n) / τ
  have hs₀_pos : 0 < s₀ := by
    have hnn : 0 ≤ (∑ k : Fin n, ‖r k‖ ^ n) / τ :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) n) hτ.le
    dsimp only [s₀]; linarith
  have hdom : ∀ s ≥ s₀, ∀ k : Fin n, ‖r k‖ < (s * τ) ^ (1 / (n : ℝ)) := fun s hs k ↦ by
    have hle : ‖r k‖ ^ n ≤ ∑ j : Fin n, ‖r j‖ ^ n :=
      Finset.single_le_sum (fun _ _ ↦ pow_nonneg (norm_nonneg _) n) (Finset.mem_univ k)
    have hpow_lt : ‖r k‖ ^ n < s * τ :=
      lt_of_le_of_lt hle ((div_lt_iff₀ hτ).mp (by dsimp only [s₀] at hs; linarith))
    rw [show ‖r k‖ = (‖r k‖ ^ n) ^ (1 / (n : ℝ)) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        mul_one_div_cancel hn_pos.ne', Real.rpow_one]]
    exact Real.rpow_lt_rpow (pow_nonneg (norm_nonneg _) n) hpow_lt (one_div_pos.mpr hn_pos)
  have hG_cont : ContinuousOn G (Ioi 0) :=
    (continuousOn_relaxationRationalCont μ hτ hn hr).mono Ioi_subset_Ici_self
  have hG_int : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * G t) (Ioi 0) := by
    have h1 := integrableOn_exp_neg_mul_relaxationRational_re μ hτ hs₀_pos hn hr (hdom s₀ le_rfl)
    refine h1.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    dsimp only [G]; rw [relaxationRationalCont_of_pos μ τ n m r ht, neg_mul]
  have hlap : ∀ s ≥ s₀, ∫ t in Ioi 0, Real.exp (-(s * t)) * G t =
      ∫ t in Ioi 0, Real.exp (-(s * t)) * g t := fun s hs ↦ by
    have hs_pos : 0 < s := hs₀_pos.trans_le hs
    have hL := realLaplaceTransform_relaxationRational μ hτ hs_pos hm hmn hr (hdom s hs)
    rw [LaplaceTransform.realLaplaceTransform_def] at hL
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t (ht : 0 < t) ↦ show
        Real.exp (-(s * t)) * G t = Real.exp (-s * t) * (relaxationRational μ τ n m r t).re by
          dsimp only [G]; rw [relaxationRationalCont_of_pos μ τ n m r ht, neg_mul]),
      hL, hg_rep0 s hs_pos]
  exact ⟨g, hg_cm, hg_int, hg_rep0,
    eq_of_laplace_eq_of_continuousOn hG_cont hg_cm.contDiffOn.continuousOn hG_int
      (hg_int s₀ hs₀_pos) hlap⟩

/-- Unconditional complete monotonicity on $(0, \infty)$ of `relaxationRationalCont μ τ n m r`
for $\mu \ge 0$, $\tau > 0$, $0 < m < n$. -/
theorem isCompletelyMonotoneOnIoi_relaxationRationalCont {μ τ : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    TauCeti.IsCompletelyMonotoneOnIoi (relaxationRationalCont μ τ n m r) := by
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · refine (TauCeti.isCompletelyMonotone_const le_rfl).isCompletelyMonotoneOnIoi.congr
      fun t ht ↦ ?_
    rw [relaxationRationalCont_eq_const_mul, zero_mul]
  · obtain ⟨g, hg_cm, _, _, heq⟩ :=
      exists_cm_eqOn_relaxationRationalCont hμ_pos hτ hm hmn hr
    exact hg_cm.congr heq

/-- Closed-half-line continuous complete monotonicity on $[0, \infty)$ of
`relaxationRationalCont μ τ n m r` for $\mu \ge 0$, $\tau > 0$, $0 < m < n$. -/
theorem isContinuousCompletelyMonotoneOnIoi_relaxationRationalCont {μ τ : ℝ} (hμ : 0 ≤ μ)
    (hτ : 0 < τ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (relaxationRationalCont μ τ n m r) :=
  TauCeti.isContinuousCompletelyMonotoneOnIoi_iff.mpr
    ⟨continuousOn_relaxationRationalCont μ hτ (hm.trans hmn) hr,
      isCompletelyMonotoneOnIoi_relaxationRationalCont hμ hτ hm hmn hr⟩

/-- `relaxationRationalCont μ τ n m r` is nonincreasing on $[0, \infty)$ for $\mu \ge 0$,
$\tau > 0$, $0 < m < n$. -/
theorem antitoneOn_relaxationRationalCont {μ τ : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    AntitoneOn (relaxationRationalCont μ τ n m r) (Ici 0) :=
  (isContinuousCompletelyMonotoneOnIoi_relaxationRationalCont hμ hτ hm hmn hr).antitoneOn

/-- `relaxationRationalCont μ τ n m r t ≥ 0` on $[0, \infty)$ for $\mu \ge 0$, $\tau > 0$,
$0 < m < n$. -/
theorem relaxationRationalCont_nonneg {μ τ : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ relaxationRationalCont μ τ n m r t :=
  (isContinuousCompletelyMonotoneOnIoi_relaxationRationalCont hμ hτ hm hmn hr).nonneg ht

/-- Unconditional half-line Laplace integrability of `relaxationRationalCont` for all $s > 0$,
without any cutoff $\|r_k\| < (s \tau)^{1/n}$. -/
theorem integrableOn_exp_neg_mul_relaxationRationalCont (μ : ℝ) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * relaxationRationalCont μ τ n m r t) (Ioi 0) := by
  obtain ⟨g, _, hg_int, _, heq⟩ :=
    exists_cm_eqOn_relaxationRationalCont (μ := 1) zero_lt_one hτ hm hmn hr
  have h1 : IntegrableOn (fun t ↦ Real.exp (-s * t) * relaxationRationalCont 1 τ n m r t)
      (Ioi 0) :=
    (hg_int s hs).congr_fun (fun t ht ↦ by dsimp only; rw [heq ht, neg_mul]) measurableSet_Ioi
  exact IntegrableOn.congr_fun (h1.const_mul μ) (fun t _ ↦ by
    rw [relaxationRationalCont_eq_const_mul μ τ n m r t]; ring) measurableSet_Ioi

/-- Unconditional unilateral real Laplace inversion
$\mathcal{L}_{\mathbb{R}}[G_{m/n}^{\mathrm{cont}}](s) = \tilde{G}_{m/n}(s)$ for all $s > 0$,
removing the root-norm cutoff $\|r_k\| < (s \tau)^{1/n}$. -/
theorem realLaplaceTransform_relaxationRationalCont (μ : ℝ) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    LaplaceTransform.realLaplaceTransform (relaxationRationalCont μ τ n m r) s =
      andradeRelaxationLaplace μ τ ((m : ℝ) / n) s := by
  obtain ⟨g, _, _, hg_lap, heq⟩ :=
    exists_cm_eqOn_relaxationRationalCont (μ := 1) zero_lt_one hτ hm hmn hr
  have h1 : LaplaceTransform.realLaplaceTransform (relaxationRationalCont 1 τ n m r) s =
      andradeRelaxationLaplace 1 τ ((m : ℝ) / n) s := by
    rw [LaplaceTransform.realLaplaceTransform_def, ← hg_lap s hs]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [heq ht, neg_mul]
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * relaxationRationalCont μ τ n m r t) =
      μ * ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * relaxationRationalCont 1 τ n m r t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [relaxationRationalCont_eq_const_mul μ τ n m r t]; ring
  rw [hcongr, ← LaplaceTransform.realLaplaceTransform_def, h1, andradeRelaxationLaplace_def,
    andradeRelaxationLaplace_def, one_mul, mul_div_assoc']

/-- Unconditional unilateral real Laplace inversion for `(relaxationRational μ τ n m r ·).re`
for all $s > 0$. -/
theorem realLaplaceTransform_relaxationRational_eq (μ : ℝ) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ (relaxationRational μ τ n m r t).re) s =
      andradeRelaxationLaplace μ τ ((m : ℝ) / n) s := by
  rw [← realLaplaceTransform_relaxationRationalCont μ hτ hs hm hmn hr,
    LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
    rw [relaxationRationalCont_of_pos μ τ n m r ht]

/-- Unconditional $L^1(0, \infty)$ integrability of `relaxationRationalCont` for all $\mu \in
\mathbb{R}$, $\tau > 0$, $0 < m < n$. -/
theorem integrableOn_relaxationRationalCont_Ioi (μ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    IntegrableOn (relaxationRationalCont μ τ n m r) (Ioi 0) := by
  let G₁ := relaxationRationalCont 1 τ n m r
  have hn : 0 < n := hm.trans hmn
  have hα0 : 0 < (m : ℝ) / n := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
  have hα1 : (m : ℝ) / n < 1 := (div_lt_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_lt.mpr hmn)
  have hG₁_cont : ContinuousOn G₁ (Ioi 0) :=
    (continuousOn_relaxationRationalCont 1 hτ hn hr).mono Ioi_subset_Ici_self
  have hG₁_meas : AEStronglyMeasurable G₁ (volume.restrict (Ioi 0)) :=
    hG₁_cont.aestronglyMeasurable measurableSet_Ioi
  have hG₁_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ G₁ t := fun t ht ↦
    relaxationRationalCont_nonneg zero_le_one hτ hm hmn hr (mem_Ioi.mp ht).le
  let f : ℕ → ℝ → ℝ≥0∞ := fun k t ↦ ENNReal.ofReal (Real.exp (-((k + 1 : ℝ)⁻¹ * t)) * G₁ t)
  have hf_meas : ∀ k : ℕ, AEMeasurable (f k) (volume.restrict (Ioi 0)) := fun k ↦ by
    have hexp_m : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-(((k : ℝ) + 1)⁻¹ * t)))
        (volume.restrict (Ioi 0)) :=
      ((continuous_const.mul continuous_id).neg.rexp).aestronglyMeasurable
    exact (hexp_m.mul hG₁_meas).aemeasurable.ennreal_ofReal
  have hf_mono : ∀ᵐ t ∂(volume.restrict (Ioi 0)), Monotone fun k ↦ f k t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    intro k l hkl
    dsimp only [f]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hG₁_nn t ht))
    refine Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ?_ ht.le))
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact (inv_le_inv₀ (by positivity) hk_pos).mpr (by exact_mod_cast Nat.add_le_add_right hkl 1)
  have hf_tend : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      Tendsto (fun k ↦ f k t) atTop (𝓝 (ENNReal.ofReal (G₁ t))) := by
    filter_upwards with t
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have hdiv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa only [one_div] using hdiv
    have hprod : Tendsto (fun k : ℕ ↦ Real.exp (-((k + 1 : ℝ)⁻¹ * t)) * G₁ t) atTop (𝓝 (G₁ t)) := by
      have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-((k + 1 : ℝ)⁻¹ * t))) atTop (𝓝 1) := by
        simpa only [zero_mul, neg_zero, Real.exp_zero] using ((hinv.mul_const t).neg).rexp
      simpa only [one_mul] using hexp.mul_const (G₁ t)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hprod
  have hlim := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone hf_meas hf_mono hf_tend
  have hbound : ∀ k : ℕ, ∫⁻ t in Ioi (0 : ℝ), f k t ≤ ENNReal.ofReal τ := fun k ↦ by
    let s : ℝ := ((k : ℝ) + 1)⁻¹
    have hs : 0 < s := by dsimp only [s]; positivity
    have hint := integrableOn_exp_neg_mul_relaxationRationalCont 1 hτ hs hm hmn hr
    have hint_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t ↦ Real.exp (-(s * t)) * G₁ t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.exp_pos _).le (hG₁_nn t ht)
    have hfk_eq : ∫⁻ t in Ioi (0 : ℝ), f k t =
        ENNReal.ofReal (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * G₁ t) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (hint.congr_fun (fun t _ ↦ by dsimp only [G₁]; rw [neg_mul]) measurableSet_Ioi)
        hint_nn).symm
    rw [hfk_eq]
    have hL := realLaplaceTransform_relaxationRationalCont 1 hτ hs hm hmn hr
    rw [LaplaceTransform.realLaplaceTransform_def] at hL
    have heq_int : (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * G₁ t) =
        andradeRelaxationLaplace 1 τ ((m : ℝ) / n) s := by
      rw [← hL]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [G₁]; rw [neg_mul]
    rw [heq_int, andradeRelaxationLaplace_def, one_mul]
    have hden : 1 ≤ s * τ + Real.Gamma ((m : ℝ) / n + 1) * (s * τ) ^ (1 - (m : ℝ) / n) + 1 := by
      have hγ : 0 < Real.Gamma ((m : ℝ) / n + 1) := Real.Gamma_pos_of_pos (by linarith)
      have : 0 ≤ s * τ + Real.Gamma ((m : ℝ) / n + 1) * (s * τ) ^ (1 - (m : ℝ) / n) := by
        positivity
      linarith
    exact ENNReal.ofReal_le_ofReal (div_le_self hτ.le hden)
  have hlt : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (G₁ t) < ⊤ :=
    (le_of_tendsto hlim (Eventually.of_forall hbound)).trans_lt ENNReal.ofReal_lt_top
  have hG₁_int : IntegrableOn G₁ (Ioi 0) :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hG₁_meas
      (ae_restrict_mem measurableSet_Ioi |>.mono fun t ht ↦ hG₁_nn t ht)).mp hlt.ne
  refine IntegrableOn.congr_fun (hG₁_int.const_mul μ) (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only [G₁]; rw [← relaxationRationalCont_eq_const_mul μ τ n m r t]

/-- Total half-line integral $\int_0^\infty G_{m/n}^{\mathrm{cont}}(t)\,dt = \mu\tau$ for all
$\mu \in \mathbb{R}$, $\tau > 0$, $0 < m < n$. -/
theorem integral_relaxationRationalCont_Ioi (μ : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    ∫ t in Ioi 0, relaxationRationalCont μ τ n m r t = μ * τ := by
  have hn : 0 < n := hm.trans hmn
  have hα0 : 0 < (m : ℝ) / n := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
  have hα1 : (m : ℝ) / n < 1 := (div_lt_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_lt.mpr hmn)
  have h1 := (isEquivalent_atTop_of_realLaplaceTransform_eq_andradeRelaxationLaplace
    (G := relaxationRationalCont 1 τ n m r) (T₀ := 0) zero_lt_one hτ hα0 hα1
    (integrableOn_relaxationRationalCont_Ioi 1 hτ hm hmn hr)
    (fun t ht ↦ relaxationRationalCont_nonneg zero_le_one hτ hm hmn hr ht.le)
    (antitoneOn_relaxationRationalCont zero_le_one hτ hm hmn hr)
    (fun s hs ↦ realLaplaceTransform_relaxationRationalCont 1 hτ hs hm hmn hr)).1
  have hcongr : (∫ t in Ioi (0 : ℝ), relaxationRationalCont μ τ n m r t) =
      μ * ∫ t in Ioi (0 : ℝ), relaxationRationalCont 1 τ n m r t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    exact relaxationRationalCont_eq_const_mul μ τ n m r t
  rw [hcongr, h1, one_mul]

/-- Unconditional complete monotonicity on $(0, \infty)$ of $\mathrm{Re}\,G_{1/3}^{\mathrm{MR}}(t)$
for $\mu \ge 0$ and $\tau > 0$. -/
theorem isCompletelyMonotoneOnIoi_relaxationOneThirdMR_re {μ τ : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun t ↦ (relaxationOneThirdMR μ (paramB τ)
      (paramC τ (1 / 3)) (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re) := by
  let r := rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have hr := isRootEnumeration_rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  exact (isCompletelyMonotoneOnIoi_relaxationRationalCont hμ hτ zero_lt_one (by decide) hr).congr
    ((eqOn_relaxationOneThirdMR_re_relaxationRationalCont μ hτ hr).mono Ioi_subset_Ici_self)

/-- Closed-half-line continuous complete monotonicity on $[0, \infty)$ of
$\mathrm{Re}\,G_{1/3}^{\mathrm{MR}}(t)$ for $\mu \ge 0$ and $\tau > 0$. -/
theorem isContinuousCompletelyMonotoneOnIoi_relaxationOneThirdMR_re {μ τ : ℝ}
    (hμ : 0 ≤ μ) (hτ : 0 < τ) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun t ↦ (relaxationOneThirdMR μ (paramB τ)
      (paramC τ (1 / 3)) (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re) := by
  let r := rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have hr := isRootEnumeration_rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  exact (isContinuousCompletelyMonotoneOnIoi_relaxationRationalCont hμ hτ zero_lt_one
    (by decide) hr).congr (eqOn_relaxationOneThirdMR_re_relaxationRationalCont μ hτ hr)

/-- Nonincreasing property of $\mathrm{Re}\,G_{1/3}^{\mathrm{MR}}(t)$ on $[0, \infty)$ for
$\mu \ge 0$ and $\tau > 0$. -/
theorem antitoneOn_relaxationOneThirdMR_re {μ τ : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ) :
    AntitoneOn (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
      (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re) (Ici 0) :=
  (isContinuousCompletelyMonotoneOnIoi_relaxationOneThirdMR_re hμ hτ).antitoneOn

/-- Nonnegativity of $\mathrm{Re}\,G_{1/3}^{\mathrm{MR}}(t)$ on $[0, \infty)$ for $\mu \ge 0$ and
$\tau > 0$. -/
theorem relaxationOneThirdMR_re_nonneg {μ τ : ℝ} (hμ : 0 ≤ μ) (hτ : 0 < τ)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
      (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re :=
  (isContinuousCompletelyMonotoneOnIoi_relaxationOneThirdMR_re hμ hτ).nonneg ht

/-- Unconditional half-line Laplace integrability of $\mathrm{Re}\,G_{1/3}^{\mathrm{MR}}(t)$ for
all $\mu \in \mathbb{R}$, $\tau > 0$, and $s > 0$. -/
theorem integrableOn_exp_neg_mul_relaxationOneThirdMR_re_all (μ : ℝ) {τ s : ℝ}
    (hτ : 0 < τ) (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * (relaxationOneThirdMR μ (paramB τ)
      (paramC τ (1 / 3)) (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re) (Ioi 0) := by
  let r := rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have hr := isRootEnumeration_rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  refine (integrableOn_exp_neg_mul_relaxationRationalCont μ hτ hs zero_lt_one
    (by decide) hr).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  have heq := eqOn_relaxationOneThirdMR_re_relaxationRationalCont μ hτ hr (Ioi_subset_Ici_self ht)
  dsimp only at heq ⊢
  rw [heq]

/-- Unconditional real Laplace inversion $\mathcal{L}_{\mathbb{R}}[\mathrm{Re}\,G_{1/3}^
{\mathrm{MR}}](s) = \tilde{G}_{1/3}(s)$ for all $\mu \in \mathbb{R}$, $\tau > 0$, and $s > 0$. -/
theorem realLaplaceTransform_relaxationOneThirdMR_eq (μ : ℝ) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (fun t ↦ (relaxationOneThirdMR μ (paramB τ)
        (paramC τ (1 / 3)) (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re) s =
      andradeRelaxationLaplace μ τ (1 / 3) s := by
  let r := rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have hr := isRootEnumeration_rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  rw [LaplaceTransform.realLaplaceTransform_def]
  have hcongr : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (relaxationOneThirdMR μ (paramB τ)
        (paramC τ (1 / 3)) (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * relaxationRationalCont μ τ 3 1 r t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      have heq := eqOn_relaxationOneThirdMR_re_relaxationRationalCont μ hτ hr
        (Ioi_subset_Ici_self ht)
      dsimp only at heq
      rw [heq]
  rw [hcongr, ← LaplaceTransform.realLaplaceTransform_def,
    realLaplaceTransform_relaxationRationalCont μ hτ hs zero_lt_one (by decide) hr]
  norm_num

/-- Unconditional $L^1(0, \infty)$ integrability of $\mathrm{Re}\,G_{1/3}^{\mathrm{MR}}(t)$ for
all $\mu \in \mathbb{R}$ and $\tau > 0$. -/
theorem integrableOn_relaxationOneThirdMR_re_Ioi (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
      (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re) (Ioi 0) := by
  let r := rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have hr := isRootEnumeration_rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  exact (integrableOn_relaxationRationalCont_Ioi μ hτ zero_lt_one (by decide) hr).congr_fun
    (fun t ht ↦
      (eqOn_relaxationOneThirdMR_re_relaxationRationalCont μ hτ hr (Ioi_subset_Ici_self ht)).symm)
    measurableSet_Ioi

/-- Total integral $\int_0^\infty \mathrm{Re}\,G_{1/3}^{\mathrm{MR}}(t)\,dt = \mu \tau$ for all
$\mu \in \mathbb{R}$ and $\tau > 0$. -/
theorem integral_relaxationOneThirdMR_re_Ioi (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫ t in Ioi 0, (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
      (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re = μ * τ := by
  let r := rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have hr := isRootEnumeration_rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      eqOn_relaxationOneThirdMR_re_relaxationRationalCont μ hτ hr (Ioi_subset_Ici_self ht)]
  exact integral_relaxationRationalCont_Ioi μ hτ zero_lt_one (by decide) hr

/-! ### 3. Volterra Integral Equation Verification and Joint Non-Vacuity -/

private lemma integrableOn_andradeCreepDeriv_Ioc {μ τ α T : ℝ} (hτ : 0 < τ) (hα : 0 < α)
    (hT : 0 ≤ T) :
    IntegrableOn (andradeCreepDeriv μ τ α) (Ioc 0 T) := by
  have hpow : IntervalIntegrable (fun y : ℝ ↦ y ^ (α - 1)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hIoc : IntegrableOn (fun y : ℝ ↦ y ^ (α - 1)) (Ioc 0 T) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hpow
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 T) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine IntegrableOn.congr_fun
    ((h1.add (hIoc.const_mul (α * τ ^ (1 - α)))).const_mul (1 / (μ * τ)))
    (fun y hy ↦ ?_) measurableSet_Ioc
  simp only [Pi.add_apply, andradeCreepDeriv_def]
  rw [Real.div_rpow hy.1.le hτ.le, show 1 - α = -(α - 1) by ring, Real.rpow_neg hτ.le,
    div_eq_mul_inv]
  ring

/-- Continuity on $[0, \infty)$ of the causal convolution $t \mapsto (G * J_\alpha')(t)$ for any
function $G$ continuous on $[0, \infty)$ when $\tau > 0$ and $\alpha > 0$. -/
theorem continuousOn_halfLineConv_andradeCreepDeriv {μ τ α : ℝ} {G : ℝ → ℝ}
    (hτ : 0 < τ) (hα : 0 < α) (hG : ContinuousOn G (Ici 0)) :
    ContinuousOn (fun t ↦ halfLineConv G (andradeCreepDeriv μ τ α) t) (Ici 0) := by
  have hIcc : ∀ T > 0, ContinuousOn (fun t ↦ halfLineConv G (andradeCreepDeriv μ τ α) t)
      (Icc 0 T) := by
    intro T hT
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hG.mono Icc_subset_Ici_self)
    have hM_nn : 0 ≤ M := (norm_nonneg (G 0)).trans (hM 0 ⟨le_rfl, hT.le⟩)
    let G₀ : ℝ → ℝ := (Ici (0 : ℝ)).piecewise G (fun _ ↦ 0)
    have hG₀_meas : Measurable G₀ :=
      hG.measurable_piecewise continuousOn_const measurableSet_Ici
    have hG₀_eq : EqOn G₀ G (Ici 0) := fun x hx ↦ Set.piecewise_eq_of_mem _ _ _ hx
    let F : ℝ → ℝ → ℝ := fun t y ↦
      (Ioc 0 t).indicator (fun y ↦ andradeCreepDeriv μ τ α y * G₀ (t - y)) y
    have hint_J : IntegrableOn (andradeCreepDeriv μ τ α) (Ioc 0 T) :=
      integrableOn_andradeCreepDeriv_Ioc hτ hα hT.le
    have hbound_int : Integrable (fun y ↦ M * ‖andradeCreepDeriv μ τ α y‖)
        (volume.restrict (Ioc 0 T)) :=
      hint_J.norm.const_mul M
    have hconv_eq : ∀ t ∈ Icc (0 : ℝ) T, halfLineConv G (andradeCreepDeriv μ τ α) t =
        ∫ y in Ioc (0 : ℝ) T, F t y := fun t ht ↦ by
      rw [halfLineConv_comm, halfLineConv_eq_intervalIntegral _ _ ht.1,
        intervalIntegral.integral_of_le ht.1]
      have hset : Ioc (0 : ℝ) T ∩ Ioc 0 t = Ioc 0 t :=
        inter_eq_self_of_subset_right (Ioc_subset_Ioc_right ht.2)
      calc (∫ y in Ioc (0 : ℝ) t, andradeCreepDeriv μ τ α y * G (t - y))
          = ∫ y in Ioc (0 : ℝ) t, andradeCreepDeriv μ τ α y * G₀ (t - y) :=
            setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
              rw [hG₀_eq (mem_Ici.mpr (sub_nonneg.mpr hy.2))]
        _ = ∫ y in Ioc (0 : ℝ) T, F t y := by
            dsimp only [F]; rw [setIntegral_indicator measurableSet_Ioc, hset]
    intro t₀ ht₀
    have htend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ M * ‖andradeCreepDeriv μ τ α y‖) (F := F) (l := 𝓝[Icc 0 T] t₀)
      (f := F t₀) (μ := volume.restrict (Ioc 0 T)) ?_ ?_ hbound_int ?_
    · rw [ContinuousWithinAt, hconv_eq t₀ ht₀]
      exact htend.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ (hconv_eq t ht).symm)
    · refine eventually_mem_nhdsWithin.mono fun t _ ↦ ?_
      exact (((measurable_andradeCreepDeriv μ τ α).mul
        (hG₀_meas.comp (measurable_const.sub measurable_id))).indicator
          measurableSet_Ioc).aestronglyMeasurable
    · refine eventually_mem_nhdsWithin.mono fun t ht ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
      dsimp only [F]
      by_cases hy : y ∈ Ioc 0 t
      · rw [indicator_of_mem hy, norm_mul, hG₀_eq (mem_Ici.mpr (sub_nonneg.mpr hy.2))]
        exact (mul_le_mul_of_nonneg_left
          (hM (t - y) ⟨sub_nonneg.mpr hy.2, by linarith [hy.1, ht.2]⟩)
          (norm_nonneg _)).trans_eq (mul_comm _ _)
      · rw [indicator_of_notMem hy, norm_zero]
        exact mul_nonneg hM_nn (norm_nonneg _)
    · have hne : ∀ᵐ y ∂(volume.restrict (Ioc 0 T)), y ≠ t₀ := by
        rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with y hy hy_ne
      rcases lt_or_gt_of_ne hy_ne with hy_lt | hy_gt
      · have hsub_mem : t₀ - y ∈ Ioi (0 : ℝ) := sub_pos.mpr hy_lt
        have hG_cat : ContinuousAt G (t₀ - y) :=
          (hG (t₀ - y) (Ioi_subset_Ici_self hsub_mem)).continuousAt
            (Ici_mem_nhds hsub_mem)
        have hev_lt : ∀ᶠ t in 𝓝[Icc 0 T] t₀, y < t :=
          nhdsWithin_le_nhds (Ioi_mem_nhds hy_lt)
        have hFt₀ : F t₀ y = andradeCreepDeriv μ τ α y * G (t₀ - y) := by
          dsimp only [F]
          have hym : y ∈ Ioc (0 : ℝ) t₀ := ⟨hy.1, hy_lt.le⟩
          rw [indicator_of_mem hym, hG₀_eq (mem_Ici.mpr (sub_nonneg.mpr hy_lt.le))]
        rw [hFt₀]
        have htend_G : Tendsto (fun t ↦ andradeCreepDeriv μ τ α y * G (t - y))
            (𝓝[Icc 0 T] t₀) (𝓝 (andradeCreepDeriv μ τ α y * G (t₀ - y))) :=
          tendsto_const_nhds.mul (hG_cat.tendsto.comp
            ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds))
        refine htend_G.congr' ?_
        filter_upwards [hev_lt] with t hyt
        dsimp only [F]
        have hym : y ∈ Ioc (0 : ℝ) t := ⟨hy.1, hyt.le⟩
        rw [indicator_of_mem hym, hG₀_eq (mem_Ici.mpr (sub_nonneg.mpr hyt.le))]
      · have hFt₀ : F t₀ y = 0 := by
          dsimp only [F]
          have hnym : y ∉ Ioc (0 : ℝ) t₀ := fun h ↦ not_le.mpr hy_gt h.2
          exact indicator_of_notMem hnym _
        rw [hFt₀]
        have hev_lt : ∀ᶠ t in 𝓝[Icc 0 T] t₀, t < y :=
          nhdsWithin_le_nhds (Iio_mem_nhds hy_gt)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev_lt] with t hty
        dsimp only [F]
        have hnym : y ∉ Ioc (0 : ℝ) t := fun h ↦ not_le.mpr hty h.2
        exact (indicator_of_notMem hnym _).symm
  intro t ht
  have hT : 0 < t + 1 := by linarith [mem_Ici.mp ht]
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by linarith)))
      fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  exact ((hIcc (t + 1) hT) t ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

/-- If $G : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, \infty)$ with exponentially
integrable tail and its real Laplace transform agrees with $\tilde{G}_\alpha(s)$ for all
sufficiently large $s \ge s_0$, then $G$ solves the causal convolution Volterra equation
`SatisfiesAndradeVolterraConv μ τ α G`. -/
theorem satisfiesAndradeVolterraConv_of_realLaplaceTransform_eq {μ τ α s₀ : ℝ} {G : ℝ → ℝ}
    (hμ : 0 < μ) (hτ : 0 < τ) (hα0 : 0 < α) (hα1 : α < 1) (hs₀ : 0 < s₀)
    (hG_cont : ContinuousOn G (Ici 0))
    (hG_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * G t) (Ioi 0))
    (hG_lap : ∀ s ≥ s₀, LaplaceTransform.realLaplaceTransform G s =
      andradeRelaxationLaplace μ τ α s) :
    SatisfiesAndradeVolterraConv μ τ α G := by
  let G₀ : ℝ → ℝ := (Ici (0 : ℝ)).piecewise G (fun _ ↦ 0)
  have hG₀_meas : Measurable G₀ :=
    hG_cont.measurable_piecewise continuousOn_const measurableSet_Ici
  have hG₀_eq : EqOn G₀ G (Ici 0) := fun t ht ↦ Set.piecewise_eq_of_mem _ _ _ ht
  let W : ℝ → ℝ := fun t ↦ μ * (1 - halfLineConv G (andradeCreepDeriv μ τ α) t)
  have hW_cont : ContinuousOn W (Ici 0) :=
    continuousOn_const.mul (continuousOn_const.sub
      (continuousOn_halfLineConv_andradeCreepDeriv hτ hα0 hG_cont))
  have hconv_eq : ∀ t ≥ 0, halfLineConv G (andradeCreepDeriv μ τ α) t =
      halfLineConv G₀ (andradeCreepDeriv μ τ α) t := fun t _ ↦ by
    rw [halfLineConv_def, halfLineConv_def]
    exact setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by rw [hG₀_eq hy.1]
  have hG₀_int₀ : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * G₀ t) (Ioi 0) :=
    hG_int.congr_fun (fun t ht ↦ by dsimp only; rw [hG₀_eq (Ioi_subset_Ici_self ht)])
      measurableSet_Ioi
  have hG_int_le : ∀ s ≥ s₀, IntegrableOn (fun t ↦ Real.exp (-(s * t)) * G₀ t) (Ici 0) :=
    fun s hs ↦ (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      ((integrableOn_exp_neg_mul_of_le hs hG₀_int₀).congr_fun
        (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi)
  have hW_int : ∀ s ≥ s₀, IntegrableOn (fun t ↦ Real.exp (-(s * t)) * W t) (Ioi 0) :=
    fun s hs ↦ by
      have hs_pos : 0 < s := hs₀.trans_le hs
      let f : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * G₀ t
      let g : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * andradeCreepDeriv μ τ α t
      have hfm : Measurable f := by dsimp only [f]; fun_prop
      have hgm : Measurable g := by
        have := measurable_andradeCreepDeriv μ τ α; dsimp only [g]; fun_prop
      have hfi : IntegrableOn f (Ici 0) :=
        (hG_int_le s hs).congr_fun (fun t _ ↦ by dsimp only [f]; rw [neg_mul]) measurableSet_Ici
      have hgi : IntegrableOn g (Ici 0) :=
        (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
          (integrableOn_exp_neg_mul_andradeCreepDeriv μ hτ hα0 hs_pos)
      have hexp_Ioi : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t)) (Ioi 0) :=
        integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs_pos) 0
      have hconv_i : IntegrableOn (halfLineConv f g) (Ioi 0) :=
        (integrableOn_halfLineConv_Ici_of_signed hfm hgm hfi hgi).mono_set Ioi_subset_Ici_self
      refine IntegrableOn.congr_fun ((hexp_Ioi.sub hconv_i).const_mul μ) (fun t ht ↦ ?_)
        measurableSet_Ioi
      dsimp only [W, Pi.sub_apply]
      rw [hconv_eq t (mem_Ioi.mp ht).le, ← exp_mul_halfLineConv G₀ (andradeCreepDeriv μ τ α) s t,
        neg_mul]; ring
  have hlap : ∀ s ≥ s₀, ∫ t in Ioi 0, Real.exp (-(s * t)) * W t =
      ∫ t in Ioi 0, Real.exp (-(s * t)) * G t := fun s hs ↦ by
    have hs_pos : 0 < s := hs₀.trans_le hs
    let f : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * G₀ t
    let g : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * andradeCreepDeriv μ τ α t
    have hfm : Measurable f := by dsimp only [f]; fun_prop
    have hgm : Measurable g := by
      have := measurable_andradeCreepDeriv μ τ α; dsimp only [g]; fun_prop
    have hfi : IntegrableOn f (Ici 0) :=
      (hG_int_le s hs).congr_fun (fun t _ ↦ by dsimp only [f]; rw [neg_mul]) measurableSet_Ici
    have hgi : IntegrableOn g (Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
        (integrableOn_exp_neg_mul_andradeCreepDeriv μ hτ hα0 hs_pos)
    have hexp_Ici : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t)) (Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs_pos) 0)
    have hconv_i : IntegrableOn (halfLineConv f g) (Ici 0) :=
      integrableOn_halfLineConv_Ici_of_signed hfm hgm hfi hgi
    have hexp_eval : ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) = 1 / s := by
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs_pos) 0, mul_zero, Real.exp_zero]
      field_simp [hs_pos.ne']
    have hLHS : (∫ t in Ioi 0, Real.exp (-(s * t)) * W t) =
        μ * (1 / s) - μ * ((∫ t in Ici 0, f t) * (∫ t in Ici 0, g t)) := by
      rw [setIntegral_congr_set Ioi_ae_eq_Ici]
      calc (∫ t in Ici 0, Real.exp (-(s * t)) * W t)
          = ∫ t in Ici 0, (μ * Real.exp (-s * t) - μ * halfLineConv f g t) :=
            setIntegral_congr_fun measurableSet_Ici fun t ht ↦ by
              dsimp only [W, f, g]
              rw [hconv_eq t ht, ← exp_mul_halfLineConv G₀ (andradeCreepDeriv μ τ α) s t, neg_mul]
              ring
        _ = μ * (1 / s) - μ * ((∫ t in Ici 0, f t) * (∫ t in Ici 0, g t)) := by
            rw [integral_sub (hexp_Ici.const_mul μ) (hconv_i.const_mul μ),
              integral_const_mul, integral_const_mul,
              setIntegral_Ici_halfLineConv_of_signed hfm hgm hfi hgi,
              ← setIntegral_congr_set Ioi_ae_eq_Ici, hexp_eval]
    have hf_eq : (∫ t in Ici 0, f t) = andradeRelaxationLaplace μ τ α s := by
      rw [← hG_lap s hs, LaplaceTransform.realLaplaceTransform_def,
        setIntegral_congr_set Ioi_ae_eq_Ici]
      exact setIntegral_congr_fun measurableSet_Ici fun t ht ↦ by
        dsimp only [f]; rw [hG₀_eq ht]
    have hg_eq : (∫ t in Ici 0, g t) =
        (1 / (μ * s * τ)) * (1 + Real.Gamma (1 + α) * (s * τ) ^ (1 - α)) := by
      rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
      exact realLaplaceTransform_andradeCreepDeriv μ hτ hα0 hs_pos
    have hRHS : (∫ t in Ioi 0, Real.exp (-(s * t)) * G t) = andradeRelaxationLaplace μ τ α s := by
      rw [← hG_lap s hs, LaplaceTransform.realLaplaceTransform_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]
    rw [hLHS, hf_eq, hg_eq, hRHS, andradeRelaxationLaplace_def]
    have hγ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hden_ne : s * τ + Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1 ≠ 0 :=
      (by positivity : 0 < s * τ + Real.Gamma (α + 1) * (s * τ) ^ (1 - α) + 1).ne'
    rw [add_comm 1 α]
    field_simp [hμ.ne', hs_pos.ne', hτ.ne', hden_ne]
    ring
  have hIoi : ∀ t ∈ Ioi (0 : ℝ), W t = G t :=
    eq_of_laplace_eq_of_continuousOn (hW_cont.mono Ioi_subset_Ici_self)
      (hG_cont.mono Ioi_subset_Ici_self) (hW_int s₀ le_rfl)
      ((hG_int_le s₀ le_rfl |>.mono_set Ioi_subset_Ici_self).congr_fun
        (fun t ht ↦ by dsimp only; rw [hG₀_eq (Ioi_subset_Ici_self ht)]) measurableSet_Ioi) hlap
  have h0 : W 0 = G 0 := by
    have hW0 := (continuousWithinAt_Ioi_iff_Ici.mpr (hW_cont 0 le_rfl)).tendsto
    have hG0 := (continuousWithinAt_Ioi_iff_Ici.mpr (hG_cont 0 le_rfl)).tendsto
    exact tendsto_nhds_unique' (nhdsGT_neBot 0)
      (hW0.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ hIoi t ht)) hG0
  intro t ht
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact h0.symm
  · exact (hIoi t ht_pos).symm

/-- `relaxationRationalCont μ τ n m r` unconditionally satisfies all three equivalent Volterra
integral equations (`Conv`, `Eq`, `Kernel`) for $\mu > 0$, $\tau > 0$, $0 < m < n$. -/
theorem satisfiesAndradeVolterraKernel_relaxationRationalCont {μ τ : ℝ} (hμ : 0 < μ)
    (hτ : 0 < τ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    SatisfiesAndradeVolterraKernel μ τ ((m : ℝ) / n) (relaxationRationalCont μ τ n m r) := by
  have hn : 0 < n := hm.trans hmn
  have hα0 : 0 < (m : ℝ) / n := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
  have hα1 : (m : ℝ) / n < 1 := (div_lt_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_lt.mpr hmn)
  have hconv := satisfiesAndradeVolterraConv_of_realLaplaceTransform_eq hμ hτ hα0 hα1 zero_lt_one
    (continuousOn_relaxationRationalCont μ hτ hn hr)
    (integrableOn_exp_neg_mul_relaxationRationalCont μ hτ zero_lt_one hm hmn hr)
    (fun s hs ↦
      realLaplaceTransform_relaxationRationalCont μ hτ (zero_lt_one.trans_le hs) hm hmn hr)
  exact (satisfiesAndradeVolterraConv_iff_kernel hμ.ne' τ ((m : ℝ) / n) _).mp hconv

/-- `relaxationRationalCont μ τ n m r` unconditionally satisfies `SatisfiesAndradeVolterraConv`
and `SatisfiesAndradeVolterraEq` for $\mu > 0$, $\tau > 0$, $0 < m < n$. -/
theorem satisfiesAndradeVolterraConv_relaxationRationalCont {μ τ : ℝ} (hμ : 0 < μ)
    (hτ : 0 < τ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    SatisfiesAndradeVolterraConv μ τ ((m : ℝ) / n) (relaxationRationalCont μ τ n m r) ∧
      SatisfiesAndradeVolterraEq μ τ ((m : ℝ) / n) (relaxationRationalCont μ τ n m r) := by
  have hker := satisfiesAndradeVolterraKernel_relaxationRationalCont hμ hτ hm hmn hr
  have hconv := (satisfiesAndradeVolterraConv_iff_kernel hμ.ne' τ ((m : ℝ) / n) _).mpr hker
  exact ⟨hconv, (satisfiesAndradeVolterraEq_iff_conv μ τ ((m : ℝ) / n) _).mpr hconv⟩

/-- $\mathrm{Re}\,G_{1/3}^{\mathrm{MR}}(t)$ unconditionally satisfies all three equivalent Andrade
Volterra integral equations (`Kernel`, `Conv`, `Eq`) for $\mu > 0$ and $\tau > 0$. -/
theorem satisfiesAndradeVolterraKernel_relaxationOneThirdMR_re {μ τ : ℝ}
    (hμ : 0 < μ) (hτ : 0 < τ) :
    SatisfiesAndradeVolterraKernel μ τ (1 / 3) (fun t ↦ (relaxationOneThirdMR μ (paramB τ)
      (paramC τ (1 / 3)) (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re) := by
  have hconv := satisfiesAndradeVolterraConv_of_realLaplaceTransform_eq hμ hτ (by norm_num)
    (by norm_num) zero_lt_one
    (isContinuousCompletelyMonotoneOnIoi_relaxationOneThirdMR_re hμ.le hτ).continuousOn
    (integrableOn_exp_neg_mul_relaxationOneThirdMR_re_all μ hτ zero_lt_one)
    (fun s hs ↦ realLaplaceTransform_relaxationOneThirdMR_eq μ hτ (zero_lt_one.trans_le hs))
  exact (satisfiesAndradeVolterraConv_iff_kernel hμ.ne' τ (1 / 3) _).mp hconv

/-- Joint non-vacuity instantiation of Volterra small-time asymptotics
`\label{G(t)_t->0_Volterra}` (Eq. 84) and initial slope divergence `\label{Derivative_inf}`
(Eq. 85) on the actual closed-form modulus `relaxationOneThirdMR`. -/
theorem tendsto_sub_div_rpow_and_slope_zero_relaxationOneThirdMR_re {μ τ : ℝ}
    (hμ : 0 < μ) (hτ : 0 < τ) :
    Tendsto (fun t ↦ ((relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
        (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re - μ) /
        (μ * (t / τ) ^ (1 / 3 : ℝ))) (𝓝[>] 0) (𝓝 (-1)) ∧
      Tendsto (fun t ↦ ((relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
        (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re - μ) / t) (𝓝[>] 0) atBot := by
  let G : ℝ → ℝ := fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
    (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re
  have hvol := satisfiesAndradeVolterraKernel_relaxationOneThirdMR_re hμ hτ
  have hcont : ContinuousOn G (Icc 0 1) :=
    (isContinuousCompletelyMonotoneOnIoi_relaxationOneThirdMR_re hμ.le hτ).continuousOn.mono
      Icc_subset_Ici_self
  have hG0 : G 0 = μ := satisfiesAndradeVolterraKernel_eval_zero hvol
  dsimp only [G] at hG0
  have hslope := tendsto_slope_zero_atBot_of_satisfiesAndradeVolterraKernel
    hμ hτ ⟨by norm_num, by norm_num⟩ zero_lt_one hvol hcont
  rw [hG0] at hslope
  exact ⟨tendsto_sub_div_rpow_of_satisfiesAndradeVolterraKernel hμ hτ ⟨by norm_num, by norm_num⟩
    zero_lt_one hvol hcont, hslope⟩

/-- Joint non-vacuity instantiation of initial slope divergence `\label{Derivative_inf}` (Eq. 85)
on the rational-order relaxation modulus `relaxationRationalCont`. -/
theorem tendsto_slope_zero_atBot_relaxationRationalCont {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ)
    {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    Tendsto (fun t ↦ (relaxationRationalCont μ τ n m r t - μ) / t) (𝓝[>] 0) atBot := by
  have hn : 0 < n := hm.trans hmn
  have hα0 : 0 < (m : ℝ) / n := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
  have hα1 : (m : ℝ) / n < 1 := (div_lt_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_lt.mpr hmn)
  have hvol := satisfiesAndradeVolterraKernel_relaxationRationalCont hμ hτ hm hmn hr
  have hcont : ContinuousOn (relaxationRationalCont μ τ n m r) (Icc 0 1) :=
    (continuousOn_relaxationRationalCont μ hτ hn hr).mono Icc_subset_Ici_self
  have hslope := tendsto_slope_zero_atBot_of_satisfiesAndradeVolterraKernel
    hμ hτ ⟨hα0, hα1⟩ zero_lt_one hvol hcont
  simpa only [relaxationRationalCont_zero] using hslope

/-- Genuine derivative divergence `\label{Derivative_inf}` (Eq. 85) for any completely monotone
function $G$ on $(0, \infty)$ matching $\mu(1 - (t/\tau)^\alpha) + o(t^\alpha)$ as $t \to 0^+$
($\mu, \tau > 0$, $\alpha \in (0, 1)$): $G$ is differentiable on $(0, \infty)$ and
$\lim_{t \to 0^+} \frac{dG}{dt}(t) = -\infty$. -/
theorem differentiableOn_and_tendsto_deriv_atBot_of_cm {μ τ α : ℝ} {G : ℝ → ℝ}
    (hμ : 0 < μ) (hτ : 0 < τ) (hα : α ∈ Ioo 0 1)
    (hcm : TauCeti.IsCompletelyMonotoneOnIoi G)
    (hasymp : (fun t ↦ G t - μ * (1 - (t / τ) ^ α)) =o[𝓝[>] 0] fun t ↦ t ^ α) :
    DifferentiableOn ℝ G (Ioi 0) ∧ Tendsto (deriv G) (𝓝[>] 0) atBot := by
  have hdiff : DifferentiableOn ℝ G (Ioi 0) := hcm.contDiffOn.differentiableOn (by simp)
  have hconv : ConvexOn ℝ (Ioi 0) G := hcm.convexOn
  refine ⟨hdiff, ?_⟩
  have hsub_lim : Tendsto (fun t : ℝ ↦ (G (2 * t) - G t) / t ^ α) (𝓝[>] 0)
      (𝓝 (-μ * (2 ^ α - 1) / τ ^ α)) := by
    have hq : Tendsto (fun t : ℝ ↦ (G t - μ * (1 - (t / τ) ^ α)) / t ^ α) (𝓝[>] 0) (𝓝 0) :=
      (isLittleO_iff_tendsto' (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
        exact absurd h0 (Real.rpow_pos_of_pos ht α).ne')).mp hasymp
    have h2t : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa only [id_eq, mul_zero] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (2 : ℝ)
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact mul_pos two_pos ht
    have hq2 := (hq.comp h2t).const_mul ((2 : ℝ) ^ α)
    rw [mul_zero] at hq2
    have hdiff_lim : Tendsto (fun t : ℝ ↦ 2 ^ α * ((G (2 * t) - μ * (1 - (2 * t / τ) ^ α)) /
        (2 * t) ^ α) - (G t - μ * (1 - (t / τ) ^ α)) / t ^ α) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self] using hq2.sub hq
    have hfull := hdiff_lim.add (tendsto_const_nhds (x := -μ * (2 ^ α - 1) / τ ^ α))
    rw [zero_add] at hfull
    refine hfull.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht_pow : t ^ α ≠ 0 := (Real.rpow_pos_of_pos ht α).ne'
    have hτ_pow : τ ^ α ≠ 0 := (Real.rpow_pos_of_pos hτ α).ne'
    have h2_pow : (2 * t) ^ α = 2 ^ α * t ^ α := Real.mul_rpow two_pos.le ht.le
    have h2tτ : (2 * t / τ) ^ α = 2 ^ α * (t / τ) ^ α := by
      rw [mul_div_assoc, Real.mul_rpow two_pos.le (div_pos ht hτ).le]
    have htτ : (t / τ) ^ α = t ^ α / τ ^ α := Real.div_rpow ht.le hτ.le α
    rw [h2_pow, h2tτ, htτ]
    field_simp [ht_pow, hτ_pow, (Real.rpow_pos_of_pos two_pos α).ne']
    ring
  have hneg : -μ * (2 ^ α - 1) / τ ^ α < 0 := by
    have h2gt : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two hα.1
    have hτ_pos : 0 < τ ^ α := Real.rpow_pos_of_pos hτ α
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hμ) (sub_pos.mpr h2gt))
      hτ_pos
  have ht_inv : Tendsto (fun t : ℝ ↦ t ^ (α - 1)) (𝓝[>] 0) atTop := by
    have hsub1 : (0 : ℝ) < 1 - α := sub_pos.mpr hα.2
    have hlim : Tendsto (fun t : ℝ ↦ (t ^ (1 - α))⁻¹) (𝓝[>] 0) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ?_ (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
               exact Real.rpow_pos_of_pos ht (1 - α)))
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (1 - α)) 0 :=
        Real.continuousAt_rpow_const 0 (1 - α) (Or.inr hsub1.le)
      simpa only [Real.zero_rpow hsub1.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← Real.rpow_neg ht.le, show -(1 - α) = α - 1 by ring]
  have hslope_lim : Tendsto (fun t : ℝ ↦ (G (2 * t) - G t) / t) (𝓝[>] 0) atBot := by
    have hprod := Tendsto.neg_mul_atTop hneg hsub_lim ht_inv
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hpow : t ^ (α - 1) / t ^ α = t⁻¹ := by
      rw [← Real.rpow_sub ht, show α - 1 - α = -1 by ring, Real.rpow_neg_one]
    calc (G (2 * t) - G t) / t ^ α * t ^ (α - 1)
        = (G (2 * t) - G t) * (t ^ (α - 1) / t ^ α) := by ring
      _ = (G (2 * t) - G t) * t⁻¹ := by rw [hpow]
      _ = (G (2 * t) - G t) / t := (div_eq_mul_inv _ _).symm
  rw [tendsto_atBot] at hslope_lim ⊢
  intro M
  filter_upwards [hslope_lim M, self_mem_nhdsWithin] with t hMt (ht : 0 < t)
  have hd_at : DifferentiableAt ℝ G t :=
    (hdiff t ht).differentiableAt (isOpen_Ioi.mem_nhds ht)
  have hle := hconv.deriv_le_slope ht (mul_pos two_pos ht) (by linarith) hd_at
  rw [slope_def_field, show 2 * t - t = t by ring] at hle
  exact hle.trans hMt

/-- Unconditional differentiability on $(0, \infty)$ and genuine initial derivative divergence
$\lim_{t \to 0^+} \frac{d}{dt} G_{m/n}^{\mathrm{cont}}(t) = -\infty$ (`\label{Derivative_inf}`,
Eq. 85) for all $\mu > 0$, $\tau > 0$, $0 < m < n$. -/
theorem differentiableOn_and_tendsto_deriv_atBot_relaxationRationalCont {μ τ : ℝ}
    (hμ : 0 < μ) (hτ : 0 < τ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) {r : Fin n → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    DifferentiableOn ℝ (relaxationRationalCont μ τ n m r) (Ioi 0) ∧
      Tendsto (deriv (relaxationRationalCont μ τ n m r)) (𝓝[>] 0) atBot := by
  have hn : 0 < n := hm.trans hmn
  have hα0 : 0 < (m : ℝ) / n := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
  have hα1 : (m : ℝ) / n < 1 := (div_lt_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_lt.mpr hmn)
  have hvol := satisfiesAndradeVolterraKernel_relaxationRationalCont hμ hτ hm hmn hr
  have hcont : ContinuousOn (relaxationRationalCont μ τ n m r) (Icc 0 1) :=
    (continuousOn_relaxationRationalCont μ hτ hn hr).mono Icc_subset_Ici_self
  have herr := tendsto_volterra_first_order_error hμ hτ ⟨hα0, hα1⟩ zero_lt_one hvol hcont
  have ho_div : (fun t ↦ relaxationRationalCont μ τ n m r t -
      μ * (1 - (t / τ) ^ ((m : ℝ) / n))) =o[𝓝[>] 0] fun t ↦ (t / τ) ^ ((m : ℝ) / n) :=
    (isLittleO_iff_tendsto' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
      exact absurd h0 (Real.rpow_pos_of_pos (div_pos ht hτ) _).ne')).mpr herr
  have ho : (fun t ↦ relaxationRationalCont μ τ n m r t -
      μ * (1 - (t / τ) ^ ((m : ℝ) / n))) =o[𝓝[>] 0] fun t ↦ t ^ ((m : ℝ) / n) := by
    refine ho_div.trans_isBigO (IsBigO.of_bound (τ ^ (-((m : ℝ) / n))) ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Real.div_rpow ht.le hτ.le, Real.rpow_neg hτ.le, div_eq_mul_inv, mul_comm,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hτ.le _))
        (Real.rpow_nonneg ht.le _)),
      Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  exact differentiableOn_and_tendsto_deriv_atBot_of_cm hμ hτ ⟨hα0, hα1⟩
    (isCompletelyMonotoneOnIoi_relaxationRationalCont hμ.le hτ hm hmn hr) ho

/-- Unconditional differentiability on $(0, \infty)$ and genuine initial derivative divergence
$\lim_{t \to 0^+} \frac{d}{dt} \mathrm{Re}\,G_{1/3}^{\mathrm{MR}}(t) = -\infty$
(`\label{Derivative_inf}`, Eq. 85) for all $\mu > 0$ and $\tau > 0$. -/
theorem differentiableOn_and_tendsto_deriv_atBot_relaxationOneThirdMR_re {μ τ : ℝ}
    (hμ : 0 < μ) (hτ : 0 < τ) :
    DifferentiableOn ℝ (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
        (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re) (Ioi 0) ∧
      Tendsto (deriv (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
        (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re)) (𝓝[>] 0) atBot := by
  let G : ℝ → ℝ := fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
    (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re
  let r := rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have hr := isRootEnumeration_rabotnovRoots (n := 3) (m := 1) zero_lt_one (by decide)
  have heq : EqOn G (relaxationRationalCont μ τ 3 1 r) (Ioi 0) :=
    (eqOn_relaxationOneThirdMR_re_relaxationRationalCont μ hτ hr).mono Ioi_subset_Ici_self
  obtain ⟨hdiff, hlim⟩ := differentiableOn_and_tendsto_deriv_atBot_relaxationRationalCont hμ hτ
    zero_lt_one (by decide) hr
  refine ⟨hdiff.congr fun t ht ↦ heq ht, ?_⟩
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hnhds : Ioi (0 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
  exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem hnhds fun x hx ↦ (heq hx).symm)

/-! ### 4. Section 5.2 Numerical Relative Errors (Eqs. 89–90) -/

/-- Relative error $\Delta_{\mathrm{MR}}(t) = \bigl|1 - G_{1/3}^{\mathrm{MR}}(t) /
G_{1/3}^{\mathrm{num}}(t)\bigr|$ (`\label{Delta_MR_def}`, Eq. 89). -/
noncomputable def relErrorMR (μ τ : ℝ) (Gnum : ℝ → ℝ) (t : ℝ) : ℝ :=
  |1 - (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
    (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re / Gnum t|

/-- Definitional unfolding of `relErrorMR`. -/
theorem relErrorMR_def (μ τ : ℝ) (Gnum : ℝ → ℝ) (t : ℝ) :
    relErrorMR μ τ Gnum t = |1 - (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
      (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re / Gnum t| := by rfl

/-- Relative error $\Delta_{\mathrm{R}}(t) = \bigl|1 - G_{1/3}^{\mathrm{R}}(t) /
G_{1/3}^{\mathrm{num}}(t)\bigr|$ (`\label{Delta_R_def}`, Eq. 90). -/
noncomputable def relErrorR (μ τ : ℝ) (r : Fin 3 → ℂ) (Gnum : ℝ → ℝ) (t : ℝ) : ℝ :=
  |1 - (relaxationOneThirdR μ τ r t).re / Gnum t|

/-- Definitional unfolding of `relErrorR`. -/
theorem relErrorR_def (μ τ : ℝ) (r : Fin 3 → ℂ) (Gnum : ℝ → ℝ) (t : ℝ) :
    relErrorR μ τ r Gnum t = |1 - (relaxationOneThirdR μ τ r t).re / Gnum t| := by rfl

/-- Exact equality $\Delta_{\mathrm{MR}}(t) = \Delta_{\mathrm{R}}(t)$ for all $t > 0$, $\tau > 0$,
and any root enumeration $r$ of $p_{3,1}$. -/
theorem relErrorMR_eq_relErrorR (μ : ℝ) {τ : ℝ} (hτ : 0 < τ) {r : Fin 3 → ℂ}
    (hr : IsRootEnumeration (rabotnovPoly 3 1) 3 r) (Gnum : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    relErrorMR μ τ Gnum t = relErrorR μ τ r Gnum t := by
  rw [relErrorMR_def, relErrorR_def,
    congrArg Complex.re (eqOn_relaxationOneThirdMR_relaxationOneThirdR μ hτ hr ht)]

/-- Upper bound on the relative error `relErrorMR` from a weighted error bound on `Gnum`. -/
theorem relErrorMR_le_of_abs_sub_le {μ τ ε : ℝ} {Gnum : ℝ → ℝ} {t : ℝ} (hG : Gnum t ≠ 0)
    (hle : |(relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
      (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re - Gnum t| ≤ ε * |Gnum t|) :
    relErrorMR μ τ Gnum t ≤ ε := by
  rw [relErrorMR_def, show 1 - (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
      (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re / Gnum t =
      -((relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
        (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re - Gnum t) / Gnum t by
      field_simp [hG]; ring,
    abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr hG)]
  exact hle

/-- Equivalence between a weighted error bound on `Gnum` and bounding `relErrorMR`. -/
theorem relErrorMR_le_iff_abs_sub_le {μ τ ε : ℝ} {Gnum : ℝ → ℝ} {t : ℝ} (hG : Gnum t ≠ 0) :
    relErrorMR μ τ Gnum t ≤ ε ↔
      |(relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
        (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re - Gnum t| ≤ ε * |Gnum t| := by
  rw [relErrorMR_def, show 1 - (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
      (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re / Gnum t =
      -((relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
        (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re - Gnum t) / Gnum t by
      field_simp [hG]; ring,
    abs_div, abs_neg, div_le_iff₀ (abs_pos.mpr hG)]

/-! ### 5. Function-Level Asymptotic Refutations of Printed Eqs. 68 and 79 -/

/-- Function-level refutation of printed `\label{G_a(t)_t->inf_general}` (Eq. 68) at
$\alpha = 1/3$ on `relaxationOneThirdMR`: for every $\mu \ne 0$ and $\tau > 0$, subtracting the
printed second-order term $-\frac{2}{3}\mu \frac{\Gamma(4/3)^2}{\Gamma(-1/3)} (t/\tau)^{-7/3}$
fails to be $o\bigl((t/\tau)^{-7/3}\bigr)$ as $t \to +\infty$. -/
theorem not_isLittleO_printed_second_large_time_relaxationOneThirdMR
    {μ τ : ℝ} (hμ : μ ≠ 0) (hτ : 0 < τ) :
    ¬ (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
          (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re -
        ((2 / 9) * μ * (t / τ) ^ (-(5 / 3 : ℝ)) -
          ((2 / 3) * μ * Real.Gamma (4 / 3) ^ 2 / Real.Gamma (-(1 / 3 : ℝ))) *
            (t / τ) ^ (-(7 / 3 : ℝ)))) =o[atTop]
      fun t ↦ (t / τ) ^ (-(7 / 3 : ℝ)) := by
  intro hprt
  let c_true : ℝ := -((4 / 3) * μ * Real.Gamma (4 / 3) ^ 2 / Real.Gamma (-(1 / 3 : ℝ)))
  let c_prt : ℝ := -((2 / 3) * μ * Real.Gamma (4 / 3) ^ 2 / Real.Gamma (-(1 / 3 : ℝ)))
  let Δ : ℝ := c_prt - c_true
  have hneq : c_true ≠ c_prt := by
    have hcoeff := andradeSecondLargeTimeCoeff_ne_printed hμ (α := (1 / 3 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    have h13 : (1 / 3 : ℝ) ≠ 1 / 2 := by norm_num
    have heq := andradeSecondLargeTimeCoeff_eq μ (α := (1 / 3 : ℝ))
      (by norm_num) (by norm_num) h13
    rw [heq] at hcoeff
    have hL : c_true = -2 * μ * (1 - 1 / 3) * Real.Gamma (1 + 1 / 3) ^ 2 /
        Real.Gamma (2 * (1 / 3) - 1) := by
      dsimp only [c_true]
      rw [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num,
        show 2 * ((1 : ℝ) / 3) - 1 = -(1 / 3 : ℝ) by norm_num]
      ring
    have hR : c_prt = -2 * μ * (1 / 3) * Real.Gamma (1 + 1 / 3) ^ 2 /
        Real.Gamma (2 * (1 / 3) - 1) := by
      dsimp only [c_prt]
      rw [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num,
        show 2 * ((1 : ℝ) / 3) - 1 = -(1 / 3 : ℝ) by norm_num]
      ring
    rw [hL, hR]
    exact hcoeff
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hneq.symm
  have htrue : (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
        (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re -
      ((2 / 9) * μ * (t / τ) ^ (-(5 / 3 : ℝ)) +
        c_true * (t / τ) ^ (-(7 / 3 : ℝ)))) =o[atTop]
      fun t ↦ (t / τ) ^ (-(7 / 3 : ℝ)) := by
    have hbig : (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
          (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re -
        ((2 / 9) * μ * (t / τ) ^ (-(5 / 3 : ℝ)) +
          c_true * (t / τ) ^ (-(7 / 3 : ℝ)))) =O[atTop]
        fun t ↦ (t / τ) ^ (-(8 / 3 : ℝ)) := by
      refine (isBigO_relaxationOneThirdMR_sub_second_atTop μ hτ).congr' ?_ EventuallyEq.rfl
      filter_upwards with t
      dsimp only [c_true]
      ring
    refine hbig.trans_isLittleO ?_
    rw [isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h0
      exact absurd h0 (Real.rpow_pos_of_pos (div_pos ht hτ) _).ne')]
    have hlim : Tendsto (fun t : ℝ ↦ (t / τ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        (tendsto_id.atTop_div_const hτ)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_sub (div_pos ht hτ),
      show -(8 / 3 : ℝ) - -(7 / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num]
  have hsub : (fun t : ℝ ↦ Δ * (t / τ) ^ (-(7 / 3 : ℝ))) =o[atTop]
      fun t ↦ (t / τ) ^ (-(7 / 3 : ℝ)) := by
    refine (htrue.sub hprt).congr' ?_ EventuallyEq.rfl
    filter_upwards with t
    dsimp only [Pi.sub_apply, Δ, c_true, c_prt]
    ring
  have htend : Tendsto (fun _ : ℝ ↦ Δ) atTop (𝓝 0) := by
    have h := (isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h0
      exact absurd h0 (Real.rpow_pos_of_pos (div_pos ht hτ) _).ne')).mp hsub
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (div_pos ht hτ) _).ne']
  exact hΔ (tendsto_const_nhds_iff.mp htend)

/-- Function-level refutation of printed `\label{G_a(t)_t->inf_general}` (Eq. 68) on
`relaxationRational`: for every $\mu \ne 0$, $\tau > 0$, and $0 < m < n$ with $2 m \ne n$,
subtracting the printed second-order coefficient
$-2 \mu \frac{m}{n} \frac{\Gamma(1 + m/n)^2}{\Gamma(2m/n - 1)} (t/\tau)^{2m/n - 3}$ fails to be
$o\bigl((t/\tau)^{2m/n - 3}\bigr)$ as $t \to +\infty$. -/
theorem not_isLittleO_printed_second_large_time_relaxationRational
    {μ τ : ℝ} (hμ : μ ≠ 0) (hτ : 0 < τ) {n m : ℕ} (hm : 0 < m) (hmn : m < n) (h2mn : 2 * m ≠ n)
    {r : Fin n → ℂ} (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    ¬ (fun t ↦ (relaxationRational μ τ n m r t).re -
        (μ * ((m : ℝ) / n) * (1 - (m : ℝ) / n) * (t / τ) ^ ((m : ℝ) / n - 2) +
          (-2 * μ * ((m : ℝ) / n) * Real.Gamma (1 + (m : ℝ) / n) ^ 2 /
            Real.Gamma (2 * ((m : ℝ) / n) - 1)) * (t / τ) ^ (2 * ((m : ℝ) / n) - 3))) =o[atTop]
      fun t ↦ (t / τ) ^ (2 * ((m : ℝ) / n) - 3) := by
  intro hprt
  have hn : 0 < n := hm.trans hmn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα0 : 0 < (m : ℝ) / n := div_pos (Nat.cast_pos.mpr hm) hn_pos
  have hα1 : (m : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hmn)
  have hα_half : (m : ℝ) / n ≠ 1 / 2 := fun h ↦ by
    apply h2mn
    have heq : (2 : ℝ) * m = n := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      field_simp [hn_ne] at h; linarith
    exact_mod_cast heq
  let c_true : ℝ := -2 * μ * (1 - (m : ℝ) / n) * Real.Gamma (1 + (m : ℝ) / n) ^ 2 /
    Real.Gamma (2 * ((m : ℝ) / n) - 1)
  let c_prt : ℝ := -2 * μ * ((m : ℝ) / n) * Real.Gamma (1 + (m : ℝ) / n) ^ 2 /
    Real.Gamma (2 * ((m : ℝ) / n) - 1)
  let Δ : ℝ := c_prt - c_true
  have hneq : c_true ≠ c_prt := by
    have hcoeff := andradeSecondLargeTimeCoeff_ne_printed hμ hα0 hα1 hα_half
    rw [andradeSecondLargeTimeCoeff_eq μ hα0 hα1 hα_half] at hcoeff
    exact hcoeff
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hneq.symm
  have htrue : (fun t ↦ (relaxationRational μ τ n m r t).re -
      (μ * ((m : ℝ) / n) * (1 - (m : ℝ) / n) * (t / τ) ^ ((m : ℝ) / n - 2) +
        c_true * (t / τ) ^ (2 * ((m : ℝ) / n) - 3))) =o[atTop]
      fun t ↦ (t / τ) ^ (2 * ((m : ℝ) / n) - 3) := by
    refine (isBigO_relaxationRational_sub_second_atTop μ hτ hm hmn h2mn hr).trans_isLittleO ?_
    rw [isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h0
      exact absurd h0 (Real.rpow_pos_of_pos (div_pos ht hτ) _).ne')]
    have hlim : Tendsto (fun t : ℝ ↦ (t / τ) ^ (-(1 / (n : ℝ)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (one_div_pos.mpr hn_pos)).comp (tendsto_id.atTop_div_const hτ)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.rpow_sub (div_pos ht hτ)]
    congr 1; ring
  have hsub : (fun t : ℝ ↦ Δ * (t / τ) ^ (2 * ((m : ℝ) / n) - 3)) =o[atTop]
      fun t ↦ (t / τ) ^ (2 * ((m : ℝ) / n) - 3) := by
    refine (htrue.sub hprt).congr' ?_ EventuallyEq.rfl
    filter_upwards with t
    dsimp only [Pi.sub_apply, Δ, c_true, c_prt]
    ring
  have htend : Tendsto (fun _ : ℝ ↦ Δ) atTop (𝓝 0) := by
    have h := (isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht h0
      exact absurd h0 (Real.rpow_pos_of_pos (div_pos ht hτ) _).ne')).mp hsub
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (div_pos ht hτ) _).ne']
  exact hΔ (tendsto_const_nhds_iff.mp htend)

/-- Function-level refutation of printed `\label{G_a(t)_t->0_general}` (Eq. 79) at
$\alpha = 1/3$ on `relaxationOneThirdMR`: for every $\mu \ne 0$ and $\tau > 0$, subtracting the
printed second-order term $\mu \frac{\Gamma(4/3)^2}{\Gamma(-1/3)} (t/\tau)^{2/3}$ fails to be
$o\bigl((t/\tau)^{2/3}\bigr)$ as $t \to 0^+$. -/
theorem not_isLittleO_printed_second_small_time_relaxationOneThirdMR
    {μ τ : ℝ} (hμ : μ ≠ 0) (hτ : 0 < τ) :
    ¬ (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
          (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re -
        μ * (1 - (t / τ) ^ (1 / 3 : ℝ) +
          Real.Gamma (4 / 3) ^ 2 / Real.Gamma (-(1 / 3 : ℝ)) * (t / τ) ^ (2 / 3 : ℝ))) =o[𝓝[>] 0]
      fun t ↦ (t / τ) ^ (2 / 3 : ℝ) := by
  intro hprt
  let c_true : ℝ := μ * Real.Gamma (4 / 3) ^ 2 / Real.Gamma (5 / 3)
  let c_prt : ℝ := μ * Real.Gamma (4 / 3) ^ 2 / Real.Gamma (-(1 / 3 : ℝ))
  let Δ : ℝ := c_prt - c_true
  have hneq : c_true ≠ c_prt := by
    have hcoeff := andradeSecondSmallTimeCoeff_one_third_ne_printed hμ
    dsimp only [c_true, c_prt]
    convert hcoeff using 2 <;> norm_num
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hneq.symm
  have htrue : (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
        (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re -
      (μ * (1 - (t / τ) ^ (1 / 3 : ℝ)) + c_true * (t / τ) ^ (2 / 3 : ℝ))) =o[𝓝[>] 0]
      fun t ↦ (t / τ) ^ (2 / 3 : ℝ) := by
    have hbig : (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
          (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re -
        (μ * (1 - (t / τ) ^ (1 / 3 : ℝ)) + c_true * (t / τ) ^ (2 / 3 : ℝ))) =O[𝓝[>] 0]
        fun t ↦ t / τ := by
      refine (isBigO_relaxationOneThirdMR_sub_second_nhdsGT μ hτ).congr' ?_ EventuallyEq.rfl
      filter_upwards with t
      dsimp only [c_true]
      ring
    refine hbig.trans_isLittleO ?_
    rw [isLittleO_iff_tendsto' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
      exact absurd h0 (Real.rpow_pos_of_pos (div_pos ht hτ) _).ne')]
    have hdiv : Tendsto (fun t : ℝ ↦ t / τ) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ ↦ t / τ) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa only [id_eq, zero_div] using (tendsto_id (x := 𝓝 (0 : ℝ))).div_const τ
      exact h.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t : ℝ ↦ (t / τ) ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)] using
        (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto.comp hdiv
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hu_pos : 0 < t / τ := div_pos ht hτ
    rw [show (t / τ) / (t / τ) ^ (2 / 3 : ℝ) = (t / τ) ^ (1 : ℝ) / (t / τ) ^ (2 / 3 : ℝ) by
        rw [Real.rpow_one],
      ← Real.rpow_sub hu_pos, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
  have hsub : (fun t : ℝ ↦ Δ * (t / τ) ^ (2 / 3 : ℝ)) =o[𝓝[>] 0]
      fun t ↦ (t / τ) ^ (2 / 3 : ℝ) := by
    refine (htrue.sub hprt).congr' ?_ EventuallyEq.rfl
    filter_upwards with t
    dsimp only [Pi.sub_apply, Δ, c_true, c_prt]
    ring
  have htend : Tendsto (fun _ : ℝ ↦ Δ) (𝓝[>] 0) (𝓝 0) := by
    have h := (isLittleO_iff_tendsto' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
      exact absurd h0 (Real.rpow_pos_of_pos (div_pos ht hτ) _).ne')).mp hsub
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (div_pos ht hτ) _).ne']
  exact hΔ (tendsto_const_nhds_iff.mp htend)

/-- Function-level refutation of printed `\label{G_a(t)_t->0_general}` (Eq. 79) on
`relaxationRational`: for every $\mu \ne 0$, $\tau > 0$, and $0 < m$ with $2 m < n$, subtracting
the printed $\Gamma(2m/n - 1)$ term fails to be $o\bigl((t/\tau)^{2m/n}\bigr)$ as $t \to 0^+$. -/
theorem not_isLittleO_printed_second_small_time_relaxationRational
    {μ τ : ℝ} (hμ : μ ≠ 0) (hτ : 0 < τ) {n m : ℕ} (hm : 0 < m) (h2mn : 2 * m < n)
    {r : Fin n → ℂ} (hr : IsRootEnumeration (rabotnovPoly n m) n r) :
    ¬ (fun t ↦ (relaxationRational μ τ n m r t).re -
        μ * (1 - (t / τ) ^ ((m : ℝ) / n) +
          Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (2 * ((m : ℝ) / n) - 1) *
            (t / τ) ^ (2 * ((m : ℝ) / n)))) =o[𝓝[>] 0]
      fun t ↦ (t / τ) ^ (2 * ((m : ℝ) / n)) := by
  intro hprt
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα0 : 0 < (m : ℝ) / n := div_pos (Nat.cast_pos.mpr hm) hn_pos
  have h2α_lt1 : 2 * ((m : ℝ) / n) < 1 := by
    rw [show 2 * ((m : ℝ) / n) = ((2 * m : ℕ) : ℝ) / n by push_cast; ring, div_lt_one hn_pos]
    exact_mod_cast h2mn
  have hquad : 4 * ((m : ℝ) / n) ^ 2 - 2 * ((m : ℝ) / n) - 1 ≠ 0 := by
    nlinarith
  let c_true : ℝ := μ * Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (1 + 2 * ((m : ℝ) / n))
  let c_prt : ℝ := μ * Real.Gamma (1 + (m : ℝ) / n) ^ 2 / Real.Gamma (2 * ((m : ℝ) / n) - 1)
  let Δ : ℝ := c_prt - c_true
  have hneq : c_true ≠ c_prt := by
    have hcoeff := andradeSecondSmallTimeCoeff_ne_printed hμ hα0 (by linarith) hquad
    dsimp only [c_true, c_prt]
    rwa [add_comm 1 (2 * ((m : ℝ) / n))]
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hneq.symm
  have htrue : (fun t ↦ (relaxationRational μ τ n m r t).re -
      (μ * (1 - (t / τ) ^ ((m : ℝ) / n)) +
        c_true * (t / τ) ^ (2 * ((m : ℝ) / n)))) =o[𝓝[>] 0]
      fun t ↦ (t / τ) ^ (2 * ((m : ℝ) / n)) := by
    have hbig : (fun t ↦ (relaxationRational μ τ n m r t).re -
        (μ * (1 - (t / τ) ^ ((m : ℝ) / n)) +
          c_true * (t / τ) ^ (2 * ((m : ℝ) / n)))) =O[𝓝[>] 0]
        fun t ↦ (t / τ) ^ (((2 * m + 1 : ℕ) : ℝ) / n) := by
      refine (isBigO_relaxationRational_sub_second_nhdsGT μ hτ hm h2mn hr).congr' ?_
        EventuallyEq.rfl
      filter_upwards with t
      dsimp only [c_true]
      ring
    refine hbig.trans_isLittleO ?_
    rw [isLittleO_iff_tendsto' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
      exact absurd h0 (Real.rpow_pos_of_pos (div_pos ht hτ) _).ne')]
    have hdiv : Tendsto (fun t : ℝ ↦ t / τ) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun t : ℝ ↦ t / τ) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa only [id_eq, zero_div] using (tendsto_id (x := 𝓝 (0 : ℝ))).div_const τ
      exact h.mono_left nhdsWithin_le_nhds
    have h1n_pos : (0 : ℝ) < 1 / n := one_div_pos.mpr hn_pos
    have hlim : Tendsto (fun t : ℝ ↦ (t / τ) ^ (1 / (n : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow h1n_pos.ne'] using
        (Real.continuousAt_rpow_const 0 (1 / (n : ℝ)) (Or.inr h1n_pos.le)).tendsto.comp hdiv
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← Real.rpow_sub (div_pos ht hτ)]
    congr 1; push_cast; ring
  have hsub : (fun t : ℝ ↦ Δ * (t / τ) ^ (2 * ((m : ℝ) / n))) =o[𝓝[>] 0]
      fun t ↦ (t / τ) ^ (2 * ((m : ℝ) / n)) := by
    refine (htrue.sub hprt).congr' ?_ EventuallyEq.rfl
    filter_upwards with t
    dsimp only [Pi.sub_apply, Δ, c_true, c_prt]
    ring
  have htend : Tendsto (fun _ : ℝ ↦ Δ) (𝓝[>] 0) (𝓝 0) := by
    have h := (isLittleO_iff_tendsto' (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) h0
      exact absurd h0 (Real.rpow_pos_of_pos (div_pos ht hτ) _).ne')).mp hsub
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (div_pos ht hτ) _).ne']
  exact hΔ (tendsto_const_nhds_iff.mp htend)

end Papers.arxiv_2408_06369
