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

public import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
public import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
public import Papers.arxiv_2408_06369.MillerRoss
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Miller-Ross Function, $U_\nu(t)$, and Laplace Inversion for $\alpha = 1/3$

Formalizes Sections 2.2 and 2.3 of González-Santander, Spada, Mainardi, and Apelblat
(`arXiv:2408.06369v1`), establishing:
1. The holomorphic regularized lower incomplete Gamma function $P(\nu, z)$, its coincidence with
   `TauCeti.regularizedGamma` on $(0, \infty)$, the Miller-Ross function
   $\mathrm{E}_t(\nu, a) = t^\nu E_{1, \nu + 1}(a t)$, and its Laplace transform
   $\mathcal{L}[\mathrm{E}_t(-\nu, a)](s) = s^\nu / (s - a)$.
2. The fractional time-domain components $U_\nu(t)$ and $U_\nu'(t)$, origin limit $U_\nu(0^+) = 0$,
   and cancellation of the singular $t^{-4/3}$ and $t^{-1/3}$ terms via the partial-fraction
   moment identities $\sum_{k=0}^2 \alpha_k = \sum_{k=0}^2 \alpha_k r_k = 0$.
3. The closed-form time-domain relaxation modulus $G_{1/3}^{\mathrm{MR}}(t)$ for $\alpha = 1/3$,
   its continuity on $[0, \infty)$ with initial value $G_{1/3}^{\mathrm{MR}}(0) = \mu$,
   real-valuedness on $[0, \infty)$, full unilateral Laplace inversion
   $\mathcal{L}[G_{1/3}^{\mathrm{MR}}](s) = \tilde{G}_{1/3}(s)$, and Section 2 errata
   counterexamples.

## Main declarations

- `complexRegularizedGamma`, `regularizedGamma_eq_inv_Gamma_mul_integral`,
  `complexRegularizedGamma_ofReal`: regularized incomplete Gamma function $P(\nu, z)$.
- `millerRoss`, `millerRoss_eq_prabhakarKernel`, `millerRoss_eq_regularizedGamma`,
  `millerRoss_ofReal_eq_lowerIncompleteGamma`, `oneSidedLaplace_millerRoss_neg`,
  `hasDerivAt_millerRoss_neg`: Miller-Ross function $\mathrm{E}_t(\nu, a)$, Laplace transform, and
  derivative.
- `timeU`, `timeUDeriv`, `oneSidedLaplace_timeR`, `oneSidedLaplace_timeRDeriv1`,
  `oneSidedLaplace_timeRDeriv2`, `oneSidedLaplace_timeU`, `oneSidedLaplace_timeUDeriv`,
  `tendsto_timeU_zero`, `hasDerivAt_timeU`, `timeU_eq_sum_shift1`, `timeU_eq_sum_shift2`,
  `timeUDeriv_eq_sum_shift1`:
  $U_\nu(t)$, $U_\nu'(t)$, unilateral Laplace transforms, and singularity cancellations.
- `relaxationOneThirdDecomp`, `relaxationOneThirdP`, `relaxationOneThirdMR`,
  `relaxationOneThirdDecomp_eq_MR`, `relaxationOneThirdP_eq_MR`,
  `continuousOn_relaxationOneThirdMR`, `relaxationOneThirdMR_zero`,
  `relaxationOneThirdMR_im_eq_zero`, `oneSidedLaplace_relaxationOneThirdMR`,
  `realLaplaceTransform_relaxationOneThirdMR`,
  `oneSidedLaplace_relaxationOneThirdMR_paramB_paramC`,
  `realLaplaceTransform_relaxationOneThirdMR_paramB_paramC`: closed forms, continuity, reality,
  and Laplace inversion of $G_{1/3}^{\mathrm{MR}}(t)$.
- `relaxationOneThirdDecompLiteral`, `relaxationOneThirdMRLiteral`,
  `counterexample_g_one_third_decomp_sign`, `counterexample_G_tercio_MR_arg`: Section 2.3 errata
  witnesses at physical Andrade parameters $(b, c) = (1/\tau, \Gamma(4/3)/\tau^{1/3})$.

## Source correspondence

* `ANDRADE_ARXIV.tex` (lines 301–478):
  - `\label{r(t)_def}`, `\label{Q(t)_def}`, `\label{L-1[s*Q(s)]}`, `\label{u_nu(t)_def}`,
    `\label{L-1[s*U]}` (Eqs. 19–23): `oneSidedLaplace_timeR`, `oneSidedLaplace_timeRDeriv1`,
    `oneSidedLaplace_timeRDeriv2`, `oneSidedLaplace_timeU`, `oneSidedLaplace_timeUDeriv`,
    `timeUDeriv`, `hasDerivAt_timeU`.
  - `\label{L-1[s^nu/(s-a)]}`, `\label{P(nu,x)_def}`, `\label{u_nu_resultado}`,
    `\label{lim_P(nu,x)}`, `\label{u_nu(0)=0}`, `\label{Derivative_formula}`,
    `\label{u'_nu(t)_resultado}` (Eqs. 28–34): `oneSidedLaplace_millerRoss_neg`,
    `complexRegularizedGamma`, `complexRegularizedGamma_ofReal`,
    `regularizedGamma_eq_inv_Gamma_mul_integral`, `timeU`, `timeU_eq_sum_regularizedGamma`,
    `cpow_mul_complexRegularizedGamma_neg`, `tendsto_cpow_mul_complexRegularizedGamma_zero`,
    `tendsto_timeU_zero`, `hasDerivAt_millerRoss_neg`, `timeUDeriv`, `hasDerivAt_timeU`,
    `timeUDeriv_eq_sum_regularizedGamma`.
  - `\label{g_1/3_decomposition}`, `\label{g_1/3(t)_resultado}`, `\label{Miller-Ross_def}`,
    `\label{G_tercio_MR}` (Eqs. 24, 35–37): `millerRoss`, `millerRoss_eq_prabhakarKernel`,
    `millerRoss_eq_regularizedGamma`, `millerRoss_ofReal_eq_lowerIncompleteGamma`,
    `relaxationOneThirdDecomp`, `relaxationOneThirdP`, `relaxationOneThirdMR`,
    `relaxationOneThirdDecomp_eq_MR`, `relaxationOneThirdP_eq_MR`,
    `continuousOn_relaxationOneThirdMR`, `relaxationOneThirdMR_zero`,
    `relaxationOneThirdMR_im_eq_zero`, `oneSidedLaplace_relaxationOneThirdMR`,
    `realLaplaceTransform_relaxationOneThirdMR`,
    `oneSidedLaplace_relaxationOneThirdMR_paramB_paramC`,
    `realLaplaceTransform_relaxationOneThirdMR_paramB_paramC`,
    `relaxationOneThirdDecompLiteral`, `relaxationOneThirdDecompLiteral_sub_MR`,
    `relaxationOneThirdMRLiteral`, `counterexample_g_one_third_decomp_sign`,
    `counterexample_G_tercio_MR_arg`.
-/

@[expose] public section

namespace Papers.arxiv_2408_06369

open Filter MeasureTheory Set
open scoped Real Topology

/-! ### Section 2.2: Incomplete Gamma $P(\nu, z)$, Miller-Ross Function, and $U_\nu(t)$ -/

/-- Complex regularized lower incomplete Gamma function
$P(\nu, z) = z^\nu \mathrm{e}^{-z} E_{1, \nu + 1}(z)$. -/
noncomputable def complexRegularizedGamma (ν z : ℂ) : ℂ :=
  z ^ ν * Complex.exp (-z) * Complex.mittagLeffler 1 (ν + 1) z

/-- Definitional unfolding of `complexRegularizedGamma`. -/
lemma complexRegularizedGamma_def (ν z : ℂ) :
    complexRegularizedGamma ν z = z ^ ν * Complex.exp (-z) * Complex.mittagLeffler 1 (ν + 1) z :=
  rfl

/-- Integral representation of `TauCeti.regularizedGamma`: for $x \ge 0$,
$P(\nu, x) = \frac{1}{\Gamma(\nu)} \int_0^x z^{\nu - 1} \mathrm{e}^{-z}\,\mathrm{d}z$. -/
theorem regularizedGamma_eq_inv_Gamma_mul_integral {ν x : ℝ} (hx : 0 ≤ x) :
    TauCeti.regularizedGamma ν x =
      (1 / Real.Gamma ν) * ∫ z in (0 : ℝ)..x, z ^ (ν - 1) * Real.exp (-z) := by
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hx, one_div,
    div_eq_inv_mul]

/-- For real shape parameter $\nu > 0$ and argument $x \ge 0$, `complexRegularizedGamma` agrees
with `TauCeti.regularizedGamma`. -/
theorem complexRegularizedGamma_ofReal {ν x : ℝ} (hν : 0 < ν) (hx : 0 ≤ x) :
    complexRegularizedGamma (ν : ℂ) (x : ℂ) = (TauCeti.regularizedGamma ν x : ℂ) := by
  let f : ℝ → ℝ := fun t ↦ t ^ ν * Real.mittagLeffler 1 (ν + 1) t * Real.exp (-t)
  have hf_coe : (f x : ℂ) = complexRegularizedGamma (ν : ℂ) (x : ℂ) := by
    dsimp only [f]
    rw [complexRegularizedGamma_def, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow hx, Complex.ofReal_mittagLeffler, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_one]; ring
  rw [← hf_coe, Complex.ofReal_inj]
  have hf_deriv : ∀ t > 0,
      HasDerivAt f (t ^ (ν - 1) * Real.exp (-t) / Real.Gamma ν) t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ ν * Real.mittagLeffler 1 (ν + 1) s)
        (t ^ (ν - 1) * Real.mittagLeffler 1 ν t) t := by
      have h0 := Real.hasDerivAt_rpow_mul_prabhakar zero_lt_one (ν + 1) 1 1 ht
      have hfun : (fun s : ℝ ↦ s ^ (ν + 1 - 1) * Real.prabhakar 1 (ν + 1) 1 (1 * s ^ (1 : ℝ))) =
          fun s : ℝ ↦ s ^ ν * Real.mittagLeffler 1 (ν + 1) s := by
        ext s; rw [add_sub_cancel_right, Real.prabhakar_one_gamma, one_mul, Real.rpow_one]
      rw [hfun] at h0
      refine h0.congr_deriv ?_
      rw [Real.prabhakar_one_gamma, one_mul, Real.rpow_one,
        show ν + 1 - 2 = ν - 1 by ring, add_sub_cancel_right]
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    refine (hd1.mul hd2).congr_deriv ?_
    have hshift := Real.mittagLeffler_sub_inv_Gamma zero_lt_one ν t
    have hpow : t ^ ν = t ^ (ν - 1) * t := by rw [← Real.rpow_add_one ht.ne', sub_add_cancel]
    rw [show (1 : ℝ) + ν = ν + 1 by ring] at hshift
    rw [hpow, div_eq_mul_inv]; linear_combination (t ^ (ν - 1) * Real.exp (-t)) * hshift
  let g : ℝ → ℝ := f - TauCeti.regularizedGamma ν
  have hg_diff : DifferentiableOn ℝ g (Ioi 0) := fun t ht ↦
    ((hf_deriv t ht).sub (TauCeti.hasDerivAt_regularizedGamma hν ht)).differentiableAt
      |>.differentiableWithinAt
  have hg_deriv : EqOn (deriv g) 0 (Ioi 0) := fun t ht ↦ by
    simpa [g] using ((hf_deriv t ht).sub (TauCeti.hasDerivAt_regularizedGamma hν ht)).deriv
  obtain ⟨c, hc⟩ :=
    isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hg_diff hg_deriv
  have hg_cont : Continuous g :=
    (((continuous_id.rpow_const fun _ ↦ Or.inr hν.le).mul
      (Real.contDiff_mittagLeffler zero_lt_one (ν + 1)).continuous).mul
      (Real.continuous_exp.comp continuous_neg)).sub (TauCeti.continuous_regularizedGamma ν)
  have hg0 : g 0 = 0 := by
    dsimp only [g, f, Pi.sub_apply]
    rw [Real.zero_rpow hν.ne', zero_mul, zero_mul,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right ν le_rfl, sub_self]
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg_cont.continuousAt.mono_left inf_le_left
    rwa [hg0] at ht
  have heq : g =ᶠ[𝓝[>] 0] fun _ ↦ c := by
    filter_upwards [self_mem_nhdsWithin] with t ht using hc t ht
  have hc0 : c = 0 := tendsto_nhds_unique (Tendsto.congr' heq.symm tendsto_const_nhds) hlim
  rcases hx.eq_or_lt with rfl | hx_pos
  · exact sub_eq_zero.mp hg0
  · exact sub_eq_zero.mp ((hc x hx_pos).trans hc0)

/-- The Miller-Ross function $\mathrm{E}_t(\nu, a) = t^\nu E_{1, \nu + 1}(a t)$. -/
noncomputable def millerRoss (t : ℝ) (ν a : ℂ) : ℂ :=
  (t : ℂ) ^ ν * Complex.mittagLeffler 1 (ν + 1) (a * (t : ℂ))

/-- Definitional unfolding of `millerRoss`. -/
lemma millerRoss_def (t : ℝ) (ν a : ℂ) :
    millerRoss t ν a = (t : ℂ) ^ ν * Complex.mittagLeffler 1 (ν + 1) (a * (t : ℂ)) := rfl

/-- Bridge identifying the Miller-Ross function $\mathrm{E}_t(\nu, a)$ with the causal Prabhakar
kernel $e_{1, \nu + 1}^1(a; t)$. -/
theorem millerRoss_eq_prabhakarKernel (t : ℝ) (ν a : ℂ) :
    millerRoss t ν a = Complex.prabhakarKernel 1 (ν + 1) a 1 t := by
  rw [millerRoss_def, Complex.prabhakarKernel_def, add_sub_cancel_right, Complex.cpow_one,
    Complex.prabhakar_one_gamma]

private lemma mul_ofReal_cpow {a : ℂ} (ha : a ≠ 0) {t : ℝ} (ht : 0 < t) (ν : ℂ) :
    (a * (t : ℂ)) ^ ν = a ^ ν * (t : ℂ) ^ ν := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have harg : a.arg + (t : ℂ).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ht.le, add_zero]; exact Complex.arg_mem_Ioc a
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha ht_ne), Complex.cpow_def_of_ne_zero ha,
    Complex.cpow_def_of_ne_zero ht_ne, Complex.log_mul ha ht_ne harg, add_mul, Complex.exp_add]

/-- Representation of the Miller-Ross function in terms of `complexRegularizedGamma`:
for $a \ne 0$ and $t > 0$, $\mathrm{E}_t(\nu, a) = a^{-\nu} \mathrm{e}^{a t} P(\nu, a t)$. -/
theorem millerRoss_eq_regularizedGamma {t : ℝ} (ν : ℂ) {a : ℂ} (ha : a ≠ 0) (ht : 0 < t) :
    millerRoss t ν a =
      a ^ (-ν) * Complex.exp (a * (t : ℂ)) * complexRegularizedGamma ν (a * (t : ℂ)) := by
  rw [millerRoss_def, complexRegularizedGamma_def, mul_ofReal_cpow ha ht]
  have ha_pow : a ^ (-ν) * a ^ ν = 1 := by
    rw [← Complex.cpow_add _ _ ha, neg_add_cancel, Complex.cpow_zero]
  have hexp : Complex.exp (a * (t : ℂ)) * Complex.exp (-(a * (t : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc (t : ℂ) ^ ν * Complex.mittagLeffler 1 (ν + 1) (a * (t : ℂ))
      = (a ^ (-ν) * a ^ ν) * (Complex.exp (a * (t : ℂ)) * Complex.exp (-(a * (t : ℂ)))) *
          (t : ℂ) ^ ν * Complex.mittagLeffler 1 (ν + 1) (a * (t : ℂ)) := by
        rw [ha_pow, hexp, one_mul, one_mul]
    _ = a ^ (-ν) * Complex.exp (a * (t : ℂ)) *
          (a ^ ν * (t : ℂ) ^ ν * Complex.exp (-(a * (t : ℂ))) *
            Complex.mittagLeffler 1 (ν + 1) (a * (t : ℂ))) := by ring

/-- Positive-real evaluation of the Miller-Ross function in terms of
`TauCeti.lowerIncompleteGamma`: for $\nu, a, t > 0$,
$\mathrm{E}_t(\nu, a) = \frac{a^{-\nu} \mathrm{e}^{a t}}{\Gamma(\nu)} \gamma(\nu, a t)$. -/
theorem millerRoss_ofReal_eq_lowerIncompleteGamma {t ν a : ℝ} (hν : 0 < ν) (ha : 0 < a)
    (ht : 0 < t) :
    millerRoss t (ν : ℂ) (a : ℂ) =
      (((a ^ (-ν) * Real.exp (a * t) / Real.Gamma ν) *
        TauCeti.lowerIncompleteGamma ν (a * t) : ℝ) : ℂ) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [millerRoss_eq_regularizedGamma (ν : ℂ) ha_ne ht, ← Complex.ofReal_mul,
    complexRegularizedGamma_ofReal hν (mul_pos ha ht).le, TauCeti.regularizedGamma_eq_div,
    ← Complex.ofReal_neg, ← Complex.ofReal_cpow ha.le, ← Complex.ofReal_exp]
  push_cast; ring

/-- Complex conjugation symmetry of `Complex.mittagLeffler` for real parameters $\alpha > 0$ and
$\beta \in \mathbb{R}$. -/
theorem conj_mittagLeffler_ofReal {α : ℝ} (hα : 0 < α) (β : ℝ) (z : ℂ) :
    starRingEnd ℂ (Complex.mittagLeffler (α : ℂ) (β : ℂ) z) =
      Complex.mittagLeffler (α : ℂ) (β : ℂ) (starRingEnd ℂ z) := by
  have hsum := Complex.hasSum_mittagLeffler (α := (α : ℂ)) (by simpa using hα) (β : ℂ) z
  have hconj := hsum.map (starRingEnd ℂ) Complex.continuous_conj
  have hconj' : HasSum
      (fun n : ℕ ↦ (starRingEnd ℂ z) ^ n / Complex.Gamma ((α : ℂ) * n + (β : ℂ)))
      (starRingEnd ℂ (Complex.mittagLeffler (α : ℂ) (β : ℂ) z)) := by
    refine hconj.congr_fun fun n ↦ ?_
    have hγ : Complex.Gamma ((α : ℂ) * n + (β : ℂ)) = (Real.Gamma (α * n + β) : ℂ) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    dsimp only [Function.comp_apply]
    rw [map_div₀, map_pow, hγ, Complex.conj_ofReal]
  exact hconj'.unique (Complex.hasSum_mittagLeffler (by simpa using hα) (β : ℂ) (starRingEnd ℂ z))

/-- Complex conjugation symmetry of `millerRoss` for $t \ge 0$ and real order $\nu \in \mathbb{R}$.
-/
theorem conj_millerRoss_ofReal {t : ℝ} (ht : 0 ≤ t) (ν : ℝ) (a : ℂ) :
    starRingEnd ℂ (millerRoss t (ν : ℂ) a) = millerRoss t (ν : ℂ) (starRingEnd ℂ a) := by
  have hml := conj_mittagLeffler_ofReal zero_lt_one (ν + 1) (a * (t : ℂ))
  rw [Complex.ofReal_one] at hml
  rw [millerRoss_def, millerRoss_def, map_mul, ← Complex.ofReal_cpow ht, Complex.conj_ofReal,
    show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl, hml, map_mul, Complex.conj_ofReal]

/-- Cancellation of the fractional power branch in $x^\nu P(-\nu, x)$ for $x \ne 0$:
$x^\nu P(-\nu, x) = \mathrm{e}^{-x} E_{1, 1 - \nu}(x)$. -/
theorem cpow_mul_complexRegularizedGamma_neg (ν : ℂ) {x : ℂ} (hx : x ≠ 0) :
    x ^ ν * complexRegularizedGamma (-ν) x =
      Complex.exp (-x) * Complex.mittagLeffler 1 (1 - ν) x := by
  rw [complexRegularizedGamma_def, show -ν + 1 = 1 - ν by ring, ← mul_assoc, ← mul_assoc,
    ← Complex.cpow_add _ _ hx, add_neg_cancel, Complex.cpow_zero, one_mul]

/-- Origin limit $\lim_{x \to 0} x^\nu P(-\nu, x) = 1 / \Gamma(1 - \nu)$ along $x \ne 0$. -/
theorem tendsto_cpow_mul_complexRegularizedGamma_zero (ν : ℂ) :
    Filter.Tendsto (fun x : ℂ ↦ x ^ ν * complexRegularizedGamma (-ν) x)
      (𝓝[≠] 0) (𝓝 (1 / Complex.Gamma (1 - ν))) := by
  have hcont : Continuous fun x : ℂ ↦ Complex.exp (-x) * Complex.mittagLeffler 1 (1 - ν) x :=
    (Complex.continuous_exp.comp continuous_neg).mul
      (Complex.differentiable_mittagLeffler (by simp) (1 - ν)).continuous
  have hlim : Tendsto (fun x : ℂ ↦ Complex.exp (-x) * Complex.mittagLeffler 1 (1 - ν) x)
      (𝓝[≠] 0) (𝓝 (1 / Complex.Gamma (1 - ν))) := by
    have h0 : Complex.exp (-(0 : ℂ)) * Complex.mittagLeffler 1 (1 - ν) 0 =
        1 / Complex.Gamma (1 - ν) := by
      rw [neg_zero, Complex.exp_zero, one_mul, Complex.mittagLeffler_zero, one_div]
    rw [← h0]; exact hcont.continuousAt.tendsto.mono_left inf_le_left
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  exact (cpow_mul_complexRegularizedGamma_neg ν hx).symm

/-- Unilateral Laplace transform of the Miller-Ross function: for $\mathrm{Re}(\nu) < 1$ and real
$s > \max(0, \|a\|)$, $\mathcal{L}[\mathrm{E}_t(-\nu, a)](s) = \frac{s^\nu}{s - a}$. -/
theorem oneSidedLaplace_millerRoss_neg {ν a : ℂ} (hν : ν.re < 1) {s : ℝ} (hs : 0 < s)
    (ha : ‖a‖ < s) :
    PaleyWiener.oneSidedLaplace (fun t ↦ millerRoss t (-ν) a) (s : ℂ) =
      (s : ℂ) ^ ν / ((s : ℂ) - a) := by
  have hfun : (fun t ↦ millerRoss t (-ν) a) =
      Complex.prabhakarKernel ((1 : ℝ) : ℂ) (-ν + 1) a 1 := by
    ext t; simpa using millerRoss_eq_prabhakarKernel t (-ν) a
  have hμ : 0 < (-ν + 1).re := by
    simp only [Complex.add_re, Complex.neg_re, Complex.one_re]; linarith
  have hdom : ‖a * (s : ℂ) ^ (-((1 : ℝ) : ℂ))‖ < 1 := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.neg_re, Complex.ofReal_re,
      Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_one hs]; exact ha
  rw [hfun, PaleyWiener.oneSidedLaplace_prabhakarKernel_of_pos_real zero_lt_one hμ hs hdom]
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsa_ne : (s : ℂ) - a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have : ‖(s : ℂ)‖ = ‖a‖ := congrArg norm h
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le] at this; linarith
  have hpow : (s : ℂ) ^ (-(-ν + 1)) = (s : ℂ) ^ ν * (s : ℂ)⁻¹ := by
    rw [show -(-ν + 1) = ν + (-1 : ℂ) by ring, Complex.cpow_add _ _ hs_ne, Complex.cpow_neg_one]
  rw [Complex.ofReal_one, Complex.cpow_neg_one, Complex.cpow_neg_one, hpow]
  field_simp [hs_ne, hsa_ne]

/-- Time-domain fractional component $U_\nu(t) = \sum_{k=0}^2 \alpha_k \mathrm{E}_t(-\nu, r_k)$. -/
noncomputable def timeU (r : Fin 3 → ℂ) (ν : ℂ) (t : ℝ) : ℂ :=
  ∑ k : Fin 3, alphaCoeff r k * millerRoss t (-ν) (r k)

/-- Definitional unfolding of `timeU`. -/
lemma timeU_def (r : Fin 3 → ℂ) (ν : ℂ) (t : ℝ) :
    timeU r ν t = ∑ k : Fin 3, alphaCoeff r k * millerRoss t (-ν) (r k) := rfl

/-- Representation of $U_\nu(t)$ in terms of `complexRegularizedGamma` for $t > 0$ and nonzero
roots $r_k \ne 0$: $U_\nu(t) = \sum_{k=0}^2 \alpha_k r_k^\nu \mathrm{e}^{r_k t} P(-\nu, r_k t)$.
-/
theorem timeU_eq_sum_regularizedGamma {r : Fin 3 → ℂ} (hr : ∀ k, r k ≠ 0) (ν : ℂ) {t : ℝ}
    (ht : 0 < t) :
    timeU r ν t =
      ∑ k : Fin 3, alphaCoeff r k * (r k) ^ ν * Complex.exp (r k * (t : ℂ)) *
        complexRegularizedGamma (-ν) (r k * (t : ℂ)) := by
  rw [timeU_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [millerRoss_eq_regularizedGamma (-ν) (hr k) ht, neg_neg]; ring

/-- Unilateral Laplace transform of $U_\nu(t)$ for $b, c > 0$, $\mathrm{Re}(\nu) < 1$, and real
$s > \max_k \|s_k\|$: $\mathcal{L}[U_\nu](s) = \tilde{U}_\nu(s) = \frac{s^\nu}{p(s)}$. -/
theorem oneSidedLaplace_timeU {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {ν : ℂ} (hν : ν.re < 1)
    {s : ℝ} (hs : 0 < s) (hr : ∀ k, ‖cubicRoot b c k‖ < s) :
    PaleyWiener.oneSidedLaplace (timeU (cubicRoot b c) ν) (s : ℂ) =
      laplaceU b c ν (s : ℂ) := by
  let F : Fin 3 → ℝ → ℂ := fun k t ↦
    Complex.exp (-(s : ℂ) * (t : ℂ)) *
      (alphaCoeff (cubicRoot b c) k * millerRoss t (-ν) (cubicRoot b c k))
  have hint : ∀ k : Fin 3, IntegrableOn (F k) (Ioi 0) := fun k ↦ by
    have hfun : F k = fun t : ℝ ↦ alphaCoeff (cubicRoot b c) k *
        (Complex.exp (-(s : ℂ) * (t : ℂ)) *
          Complex.prabhakarKernel 1 (-ν + 1) (cubicRoot b c k) 1 t) := by
      ext t; dsimp only [F]; rw [millerRoss_eq_prabhakarKernel]; ring
    rw [hfun]
    refine (Complex.integrableOn_cexp_neg_mul_prabhakarKernel (by simp) ?_ (by simpa using hs)
      (by simpa using hr k)).const_mul _
    simp only [Complex.add_re, Complex.neg_re, Complex.one_re]; linarith
  have hterm : ∀ k : Fin 3,
      (∫ t in Ioi (0 : ℝ), F k t) = alphaCoeff (cubicRoot b c) k *
        PaleyWiener.oneSidedLaplace (fun t ↦ millerRoss t (-ν) (cubicRoot b c k)) (s : ℂ) :=
    fun k ↦ by
      rw [PaleyWiener.oneSidedLaplace_def, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [F]; ring
  have hsum : PaleyWiener.oneSidedLaplace (timeU (cubicRoot b c) ν) (s : ℂ) =
      ∑ k : Fin 3, alphaCoeff (cubicRoot b c) k *
        PaleyWiener.oneSidedLaplace (fun t ↦ millerRoss t (-ν) (cubicRoot b c k)) (s : ℂ) := by
    rw [PaleyWiener.oneSidedLaplace_def]
    have hcongr : (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
        timeU (cubicRoot b c) ν t) = fun t : ℝ ↦ (F 0 t + F 1 t) + F 2 t := by
      ext t; rw [timeU_def, Fin.sum_univ_three]; dsimp only [F]; ring
    have hint01 : IntegrableOn (fun t ↦ F 0 t + F 1 t) (Ioi 0) := (hint 0).add (hint 1)
    rw [hcongr, integral_add hint01 (hint 2), integral_add (hint 0) (hint 1),
      Fin.sum_univ_three, hterm 0, hterm 1, hterm 2]
  have hs_ne : ∀ k, (s : ℂ) ≠ cubicRoot b c k := fun k hk ↦ by
    have : ‖(s : ℂ)‖ = ‖cubicRoot b c k‖ := congrArg norm hk
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le] at this; linarith [hr k]
  have hlap_k : ∀ k : Fin 3,
      alphaCoeff (cubicRoot b c) k *
        PaleyWiener.oneSidedLaplace (fun t ↦ millerRoss t (-ν) (cubicRoot b c k)) (s : ℂ) =
      (s : ℂ) ^ ν * (alphaCoeff (cubicRoot b c) k / ((s : ℂ) - cubicRoot b c k)) := fun k ↦ by
    rw [oneSidedLaplace_millerRoss_neg hν hs (hr k)]; ring
  rw [hsum]
  simp_rw [hlap_k, ← Finset.mul_sum, ← laplaceR_eq_sum_alphaCoeff hb hc hs_ne, laplaceR_def,
    laplaceU_def, mul_one_div]

private lemma millerRoss_neg_shift1 {ν : ℂ} (hν : ν ≠ 0) (hν1 : 1 - ν ≠ 0) (a : ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    millerRoss t (-ν) a =
      (t : ℂ) ^ (-ν) * (Complex.Gamma (-ν + 1))⁻¹ + a * millerRoss t (1 - ν) a := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [millerRoss_def, neg_ne_zero.mpr hν, hν1]
  · have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hshift := Complex.mittagLeffler_sub_inv_Gamma (α := 1) (by simp) (-ν + 1) (a * (t : ℂ))
    have hml : Complex.mittagLeffler 1 (-ν + 1) (a * (t : ℂ)) =
        (Complex.Gamma (-ν + 1))⁻¹ +
          a * (t : ℂ) * Complex.mittagLeffler 1 (2 - ν) (a * (t : ℂ)) := by
      rw [show (1 : ℂ) + (-ν + 1) = 2 - ν by ring] at hshift; linear_combination hshift
    have hpow : (t : ℂ) ^ (-ν) * (t : ℂ) = (t : ℂ) ^ (1 - ν) := by
      nth_rw 2 [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ ht_ne]; congr 1; ring
    rw [millerRoss_def, millerRoss_def, hml, show (1 - ν) + 1 = 2 - ν by ring]
    linear_combination a * Complex.mittagLeffler 1 (2 - ν) (a * (t : ℂ)) * hpow

private lemma millerRoss_neg_shift2 {ν : ℂ} (hν : ν ≠ 0) (hν1 : 1 - ν ≠ 0) (hν2 : 2 - ν ≠ 0)
    (a : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    millerRoss t (-ν) a =
      (t : ℂ) ^ (-ν) * (Complex.Gamma (-ν + 1))⁻¹ +
        a * (t : ℂ) ^ (1 - ν) * (Complex.Gamma (2 - ν))⁻¹ +
        a ^ 2 * millerRoss t (2 - ν) a := by
  rw [millerRoss_neg_shift1 hν hν1 a ht]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [millerRoss_def, hν1, hν2]
  · have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hshift := Complex.mittagLeffler_sub_inv_Gamma (α := 1) (by simp) (2 - ν) (a * (t : ℂ))
    have hml : Complex.mittagLeffler 1 (2 - ν) (a * (t : ℂ)) =
        (Complex.Gamma (2 - ν))⁻¹ +
          a * (t : ℂ) * Complex.mittagLeffler 1 (3 - ν) (a * (t : ℂ)) := by
      rw [show (1 : ℂ) + (2 - ν) = 3 - ν by ring] at hshift; linear_combination hshift
    have hpow : (t : ℂ) ^ (1 - ν) * (t : ℂ) = (t : ℂ) ^ (2 - ν) := by
      nth_rw 2 [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ ht_ne]; congr 1; ring
    rw [millerRoss_def, millerRoss_def, show (1 - ν) + 1 = 2 - ν by ring,
      show (2 - ν) + 1 = 3 - ν by ring, hml]
    linear_combination a ^ 2 * Complex.mittagLeffler 1 (3 - ν) (a * (t : ℂ)) * hpow

/-- Singularity-cancelled representation of $U_\nu(t)$ for $t \ge 0$ when $\nu \notin \{0, 1\}$:
$U_\nu(t) = \sum_{k=0}^2 \alpha_k r_k \mathrm{E}_t(1 - \nu, r_k)$. -/
theorem timeU_eq_sum_shift1 {r : Fin 3 → ℂ} (hr : Function.Injective r) {ν : ℂ} (hν : ν ≠ 0)
    (hν1 : 1 - ν ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    timeU r ν t = ∑ k : Fin 3, alphaCoeff r k * r k * millerRoss t (1 - ν) (r k) := by
  rw [timeU_def]
  have hterm : ∀ k : Fin 3,
      alphaCoeff r k * millerRoss t (-ν) (r k) =
        alphaCoeff r k * ((t : ℂ) ^ (-ν) * (Complex.Gamma (-ν + 1))⁻¹) +
          alphaCoeff r k * r k * millerRoss t (1 - ν) (r k) := fun k ↦ by
    rw [millerRoss_neg_shift1 hν hν1 (r k) ht]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_alphaCoeff_eq_zero hr, zero_mul,
    zero_add]

/-- Double-shifted singularity-cancelled representation of $U_\nu(t)$ for $t \ge 0$ when
$\nu \notin \{0, 1, 2\}$:
$U_\nu(t) = \sum_{k=0}^2 \alpha_k r_k^2 \mathrm{E}_t(2 - \nu, r_k)$. -/
theorem timeU_eq_sum_shift2 {r : Fin 3 → ℂ} (hr : Function.Injective r) {ν : ℂ} (hν : ν ≠ 0)
    (hν1 : 1 - ν ≠ 0) (hν2 : 2 - ν ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    timeU r ν t = ∑ k : Fin 3, alphaCoeff r k * r k ^ 2 * millerRoss t (2 - ν) (r k) := by
  rw [timeU_def]
  have hterm : ∀ k : Fin 3,
      alphaCoeff r k * millerRoss t (-ν) (r k) =
        alphaCoeff r k * ((t : ℂ) ^ (-ν) * (Complex.Gamma (-ν + 1))⁻¹) +
          alphaCoeff r k * r k * ((t : ℂ) ^ (1 - ν) * (Complex.Gamma (2 - ν))⁻¹) +
          alphaCoeff r k * r k ^ 2 * millerRoss t (2 - ν) (r k) := fun k ↦ by
    rw [millerRoss_neg_shift2 hν hν1 hν2 (r k) ht]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_alphaCoeff_eq_zero hr,
    sum_alphaCoeff_mul_eq_zero hr, zero_mul, zero_add]

/-- For pairwise distinct roots $r$ and $\nu \in (0, 1)$, $\lim_{t \to 0^+} U_\nu(t) = 0$. -/
theorem tendsto_timeU_zero {r : Fin 3 → ℂ} (hr : Function.Injective r) {ν : ℝ}
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (timeU r (ν : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν.2
  have hν_ne : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.1.ne'
  have h1ν_ne : (1 : ℂ) - (ν : ℂ) ≠ 0 := by
    rw [show (1 : ℂ) - (ν : ℂ) = ((1 - ν : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr h1ν.ne'
  let term : Fin 3 → ℝ → ℂ := fun k t ↦ alphaCoeff r k * r k *
    (((t ^ (1 - ν) : ℝ) : ℂ) * Complex.mittagLeffler 1 (2 - (ν : ℂ)) (r k * (t : ℂ)))
  let g : ℝ → ℂ := fun t ↦ ∑ k : Fin 3, term k t
  have hterm_cont : ∀ k : Fin 3, Continuous (term k) := fun k ↦ continuous_const.mul
    ((Complex.continuous_ofReal.comp (continuous_id.rpow_const fun _ ↦ Or.inr h1ν.le)).mul
      ((Complex.differentiable_mittagLeffler (by simp) (2 - (ν : ℂ))).continuous.comp
        (continuous_const.mul Complex.continuous_ofReal)))
  have hg_cont : Continuous g := by
    have hfun : g = (term 0 + term 1) + term 2 := by
      ext t; dsimp only [g]; simp only [Pi.add_apply, Fin.sum_univ_three]
    rw [hfun]; exact ((hterm_cont 0).add (hterm_cont 1)).add (hterm_cont 2)
  have hg0 : g 0 = 0 := by dsimp only [g, term]; simp [Real.zero_rpow h1ν.ne']
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg_cont.continuousAt.mono_left inf_le_left
    rwa [hg0] at ht
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [timeU_eq_sum_shift1 hr hν_ne h1ν_ne ht.le]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [term]
  rw [millerRoss_def, show (1 - (ν : ℂ)) + 1 = 2 - (ν : ℂ) by ring,
    show (1 : ℂ) - (ν : ℂ) = ((1 - ν : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow ht.le]

/-- Time derivative of the Miller-Ross function $\mathrm{E}_t(-\nu, a)$ on $(0, \infty)$:
$\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{E}_t(-\nu, a) =
a \mathrm{E}_t(-\nu, a) + \frac{t^{-\nu - 1}}{\Gamma(-\nu)}$. -/
theorem hasDerivAt_millerRoss_neg (ν a : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ ↦ millerRoss t (-ν) a)
      (a * millerRoss t (-ν) a + (t : ℂ) ^ (-ν - 1) / Complex.Gamma (-ν)) t := by
  have hfun : (fun s : ℝ ↦ millerRoss s (-ν) a) = Complex.prabhakarKernel 1 (-ν + 1) a 1 :=
    funext fun s ↦ millerRoss_eq_prabhakarKernel s (-ν) a
  rw [hfun]
  refine (Complex.hasDerivAt_prabhakarKernel_of_pos (by simp) (-ν + 1) a 1 ht).congr_deriv ?_
  rw [Complex.prabhakarKernel_def, add_sub_cancel_right, Complex.cpow_one,
    Complex.prabhakar_one_gamma, millerRoss_def]
  have hshift := Complex.mittagLeffler_sub_inv_Gamma (α := 1) (by simp) (-ν) (a * (t : ℂ))
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hpow : (t : ℂ) ^ (-ν - 1) * (t : ℂ) = (t : ℂ) ^ (-ν) := by
    nth_rw 2 [← Complex.cpow_one (t : ℂ)]; rw [← Complex.cpow_add _ _ ht_ne, sub_add_cancel]
  rw [show (1 : ℂ) + -ν = -ν + 1 by ring] at hshift
  rw [div_eq_mul_inv]
  linear_combination (t : ℂ) ^ (-ν - 1) * hshift +
    a * Complex.mittagLeffler 1 (-ν + 1) (a * (t : ℂ)) * hpow

/-- Time derivative $U_\nu'(t) = \sum_{k=0}^2 \alpha_k r_k \mathrm{E}_t(-\nu, r_k)$ of $U_\nu(t)$ on
$(0, \infty)$. -/
noncomputable def timeUDeriv (r : Fin 3 → ℂ) (ν : ℂ) (t : ℝ) : ℂ :=
  ∑ k : Fin 3, alphaCoeff r k * r k * millerRoss t (-ν) (r k)

/-- Definitional unfolding of `timeUDeriv`. -/
lemma timeUDeriv_def (r : Fin 3 → ℂ) (ν : ℂ) (t : ℝ) :
    timeUDeriv r ν t = ∑ k : Fin 3, alphaCoeff r k * r k * millerRoss t (-ν) (r k) := rfl

/-- Singularity-cancelled representation of $U_\nu'(t)$ for $t \ge 0$ when $\nu \notin \{0, 1\}$:
$U_\nu'(t) = \sum_{k=0}^2 \alpha_k r_k^2 \mathrm{E}_t(1 - \nu, r_k)$. -/
theorem timeUDeriv_eq_sum_shift1 {r : Fin 3 → ℂ} (hr : Function.Injective r) {ν : ℂ} (hν : ν ≠ 0)
    (hν1 : 1 - ν ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    timeUDeriv r ν t = ∑ k : Fin 3, alphaCoeff r k * r k ^ 2 * millerRoss t (1 - ν) (r k) := by
  rw [timeUDeriv_def]
  have hterm : ∀ k : Fin 3,
      alphaCoeff r k * r k * millerRoss t (-ν) (r k) =
        alphaCoeff r k * r k * ((t : ℂ) ^ (-ν) * (Complex.Gamma (-ν + 1))⁻¹) +
          alphaCoeff r k * r k ^ 2 * millerRoss t (1 - ν) (r k) := fun k ↦ by
    rw [millerRoss_neg_shift1 hν hν1 (r k) ht]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_alphaCoeff_mul_eq_zero hr,
    zero_mul, zero_add]

/-- For pairwise distinct roots $r$ and $t > 0$, the derivative of `timeU r ν` at $t$ is
`timeUDeriv r ν t`. -/
theorem hasDerivAt_timeU {r : Fin 3 → ℂ} (hr : Function.Injective r) (ν : ℂ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (timeU r ν) (timeUDeriv r ν t) t := by
  have hd : HasDerivAt (timeU r ν)
      (∑ k : Fin 3, alphaCoeff r k *
        (r k * millerRoss t (-ν) (r k) + (t : ℂ) ^ (-ν - 1) / Complex.Gamma (-ν))) t :=
    HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_millerRoss_neg ν (r k) ht).const_mul (alphaCoeff r k)
  refine hd.congr_deriv ?_
  rw [timeUDeriv_def]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_alphaCoeff_eq_zero hr, zero_mul,
    add_zero, mul_assoc]

/-- Representation of $U_\nu'(t)$ in terms of `complexRegularizedGamma` for $t > 0$ and nonzero
roots $r_k \ne 0$:
$U_\nu'(t) = \sum_{k=0}^2 \alpha_k r_k^{\nu + 1} \mathrm{e}^{r_k t} P(-\nu, r_k t)$. -/
theorem timeUDeriv_eq_sum_regularizedGamma {r : Fin 3 → ℂ} (hr : ∀ k, r k ≠ 0) (ν : ℂ) {t : ℝ}
    (ht : 0 < t) :
    timeUDeriv r ν t =
      ∑ k : Fin 3, alphaCoeff r k * (r k) ^ (ν + 1) * Complex.exp (r k * (t : ℂ)) *
        complexRegularizedGamma (-ν) (r k * (t : ℂ)) := by
  rw [timeUDeriv_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [millerRoss_eq_regularizedGamma (-ν) (hr k) ht, neg_neg, Complex.cpow_add _ _ (hr k),
    Complex.cpow_one]; ring

/-! ### Section 2.3: Closed-Form $G_{1/3}^{\mathrm{MR}}(t)$, Reality, Laplace Inversion, and Errata
-/

/-- Time-domain relaxation modulus $G_{1/3}(t)$ assembled from the inverse Laplace components
$R(t)$, $R'(t)$, $R''(t)$, $U_{2/3}(t)$, $U_{2/3}'(t)$, and $U_{4/3}(t)$ (with $R(0) = R'(0) =
U_{2/3}(0^+) = 0$ and the $- b c\,U_{2/3}(t)$ sign from `\label{G_1/3_decomposition}`). -/
noncomputable def relaxationOneThirdDecomp (μ b c : ℝ) (r : Fin 3 → ℂ) (t : ℝ) : ℂ :=
  (μ : ℂ) * ((b : ℂ) ^ 2 * timeR r t + 2 * (b : ℂ) * timeRDeriv1 r t + timeRDeriv2 r t -
    (b : ℂ) * (c : ℂ) * timeU r (2 / 3) t - (c : ℂ) * timeUDeriv r (2 / 3) t +
    (c : ℂ) ^ 2 * timeU r (4 / 3) t)

/-- Definitional unfolding of `relaxationOneThirdDecomp`. -/
lemma relaxationOneThirdDecomp_def (μ b c : ℝ) (r : Fin 3 → ℂ) (t : ℝ) :
    relaxationOneThirdDecomp μ b c r t =
      (μ : ℂ) * ((b : ℂ) ^ 2 * timeR r t + 2 * (b : ℂ) * timeRDeriv1 r t + timeRDeriv2 r t -
        (b : ℂ) * (c : ℂ) * timeU r (2 / 3) t - (c : ℂ) * timeUDeriv r (2 / 3) t +
        (c : ℂ) ^ 2 * timeU r (4 / 3) t) := rfl

/-- Time-domain relaxation modulus $G_{1/3}(t)$ expressed in terms of the regularized lower
incomplete Gamma function $P(\nu, z)$ (`\label{g_1/3(t)_resultado}`). -/
noncomputable def relaxationOneThirdP (μ b c : ℝ) (r : Fin 3 → ℂ) (t : ℝ) : ℂ :=
  (μ : ℂ) * ∑ k : Fin 3, alphaCoeff r k * Complex.exp (r k * (t : ℂ)) *
    (((b : ℂ) + r k) * ((b : ℂ) + r k -
      (c : ℂ) * (r k) ^ ((2 : ℂ) / 3) *
        complexRegularizedGamma (-(2 : ℂ) / 3) (r k * (t : ℂ))) +
    (c : ℂ) ^ 2 * (r k) ^ ((4 : ℂ) / 3) *
      complexRegularizedGamma (-(4 : ℂ) / 3) (r k * (t : ℂ)))

/-- Definitional unfolding of `relaxationOneThirdP`. -/
lemma relaxationOneThirdP_def (μ b c : ℝ) (r : Fin 3 → ℂ) (t : ℝ) :
    relaxationOneThirdP μ b c r t =
      (μ : ℂ) * ∑ k : Fin 3, alphaCoeff r k * Complex.exp (r k * (t : ℂ)) *
        (((b : ℂ) + r k) * ((b : ℂ) + r k -
          (c : ℂ) * (r k) ^ ((2 : ℂ) / 3) *
            complexRegularizedGamma (-(2 : ℂ) / 3) (r k * (t : ℂ))) +
        (c : ℂ) ^ 2 * (r k) ^ ((4 : ℂ) / 3) *
          complexRegularizedGamma (-(4 : ℂ) / 3) (r k * (t : ℂ))) := rfl

/-- Time-domain relaxation modulus $G_{1/3}^{\mathrm{MR}}(t)$ expressed in terms of Miller-Ross
functions $\mathrm{E}_t(-2/3, r_k)$ and $\mathrm{E}_t(-4/3, r_k)$ (`\label{G_tercio_MR}`). -/
noncomputable def relaxationOneThirdMR (μ b c : ℝ) (r : Fin 3 → ℂ) (t : ℝ) : ℂ :=
  (μ : ℂ) * ∑ k : Fin 3, alphaCoeff r k *
    (((b : ℂ) + r k) * (((b : ℂ) + r k) * Complex.exp (r k * (t : ℂ)) -
      (c : ℂ) * millerRoss t (-(2 : ℂ) / 3) (r k)) +
    (c : ℂ) ^ 2 * millerRoss t (-(4 : ℂ) / 3) (r k))

/-- Definitional unfolding of `relaxationOneThirdMR`. -/
lemma relaxationOneThirdMR_def (μ b c : ℝ) (r : Fin 3 → ℂ) (t : ℝ) :
    relaxationOneThirdMR μ b c r t =
      (μ : ℂ) * ∑ k : Fin 3, alphaCoeff r k *
        (((b : ℂ) + r k) * (((b : ℂ) + r k) * Complex.exp (r k * (t : ℂ)) -
          (c : ℂ) * millerRoss t (-(2 : ℂ) / 3) (r k)) +
        (c : ℂ) ^ 2 * millerRoss t (-(4 : ℂ) / 3) (r k)) := rfl

/-- Equivalence of `relaxationOneThirdDecomp` and `relaxationOneThirdMR` for all $t \in \mathbb{R}$.
-/
theorem relaxationOneThirdDecomp_eq_MR (μ b c : ℝ) (r : Fin 3 → ℂ) (t : ℝ) :
    relaxationOneThirdDecomp μ b c r t = relaxationOneThirdMR μ b c r t := by
  rw [relaxationOneThirdDecomp_def, relaxationOneThirdMR_def, timeR_def, timeRDeriv1_def,
    timeRDeriv2_def, timeU_def, timeUDeriv_def, timeU_def,
    show -((2 : ℂ) / 3) = -(2 : ℂ) / 3 by ring, show -((4 : ℂ) / 3) = -(4 : ℂ) / 3 by ring]
  simp only [Fin.sum_univ_three]; ring

/-- Equivalence of `relaxationOneThirdP` and `relaxationOneThirdMR` for $t > 0$ and nonzero roots
$r_k \ne 0$. -/
theorem relaxationOneThirdP_eq_MR (μ b c : ℝ) {r : Fin 3 → ℂ} (hr : ∀ k, r k ≠ 0) {t : ℝ}
    (ht : 0 < t) :
    relaxationOneThirdP μ b c r t = relaxationOneThirdMR μ b c r t := by
  rw [relaxationOneThirdP_def, relaxationOneThirdMR_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [millerRoss_eq_regularizedGamma (-(2 : ℂ) / 3) (hr k) ht,
    millerRoss_eq_regularizedGamma (-(4 : ℂ) / 3) (hr k) ht,
    show -(-(2 : ℂ) / 3) = (2 : ℂ) / 3 by ring, show -(-(4 : ℂ) / 3) = (4 : ℂ) / 3 by ring]; ring

/-- Regularized (singularity-cancelled) decomposition of `relaxationOneThirdMR` on $t \ge 0$
with positive-order Miller-Ross terms $\mathrm{E}_t(1/3, r_k)$ and $\mathrm{E}_t(2/3, r_k)$. -/
theorem relaxationOneThirdMR_eq_shifted_sum (μ b c : ℝ) {r : Fin 3 → ℂ}
    (hr : Function.Injective r) {t : ℝ} (ht : 0 ≤ t) :
    relaxationOneThirdMR μ b c r t =
      (μ : ℂ) * ((b : ℂ) ^ 2 * timeR r t + 2 * (b : ℂ) * timeRDeriv1 r t + timeRDeriv2 r t -
        (b : ℂ) * (c : ℂ) * (∑ k : Fin 3, alphaCoeff r k * r k * millerRoss t (1 / 3) (r k)) -
        (c : ℂ) * (∑ k : Fin 3, alphaCoeff r k * r k ^ 2 * millerRoss t (1 / 3) (r k)) +
        (c : ℂ) ^ 2 * (∑ k : Fin 3, alphaCoeff r k * r k ^ 2 * millerRoss t (2 / 3) (r k))) := by
  rw [← relaxationOneThirdDecomp_eq_MR, relaxationOneThirdDecomp_def,
    timeU_eq_sum_shift1 hr (ν := (2 : ℂ) / 3) (by norm_num) (by norm_num) ht,
    timeUDeriv_eq_sum_shift1 hr (ν := (2 : ℂ) / 3) (by norm_num) (by norm_num) ht,
    timeU_eq_sum_shift2 hr (ν := (4 : ℂ) / 3) (by norm_num) (by norm_num) (by norm_num) ht]
  rw [show (1 : ℂ) - 2 / 3 = 1 / 3 by norm_num, show (2 : ℂ) - 4 / 3 = 2 / 3 by norm_num]

/-- Initial value $G_{1/3}^{\mathrm{MR}}(0) = \mu$ for pairwise distinct roots $r$. -/
theorem relaxationOneThirdMR_zero (μ b c : ℝ) {r : Fin 3 → ℂ} (hr : Function.Injective r) :
    relaxationOneThirdMR μ b c r 0 = (μ : ℂ) := by
  rw [relaxationOneThirdMR_eq_shifted_sum μ b c hr le_rfl, timeR_zero hr, timeRDeriv1_zero hr,
    timeRDeriv2_zero hr]
  have h01 : ∀ k : Fin 3, millerRoss 0 ((1 : ℂ) / 3) (r k) = 0 := fun k ↦ by
    rw [millerRoss_def, Complex.ofReal_zero, Complex.zero_cpow (by norm_num), zero_mul]
  have h02 : ∀ k : Fin 3, millerRoss 0 ((2 : ℂ) / 3) (r k) = 0 := fun k ↦ by
    rw [millerRoss_def, Complex.ofReal_zero, Complex.zero_cpow (by norm_num), zero_mul]
  simp_rw [h01, h02]; simp

private lemma continuous_sum_exp3 (r w : Fin 3 → ℂ) :
    Continuous fun t : ℝ ↦ ∑ k : Fin 3, w k * Complex.exp (r k * (t : ℂ)) := by
  have hc : ∀ k, Continuous fun t : ℝ ↦ w k * Complex.exp (r k * (t : ℂ)) := fun k ↦
    continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hfun : (fun t : ℝ ↦ ∑ k : Fin 3, w k * Complex.exp (r k * (t : ℂ))) =
      fun t : ℝ ↦ (w 0 * Complex.exp (r 0 * (t : ℂ)) + w 1 * Complex.exp (r 1 * (t : ℂ))) +
        w 2 * Complex.exp (r 2 * (t : ℂ)) := by
    ext t; exact Fin.sum_univ_three _
  rw [hfun]; exact ((hc 0).add (hc 1)).add (hc 2)

private lemma continuous_sum_mr3 (r w : Fin 3 → ℂ) {ν : ℝ} (hν : 0 ≤ ν) (β : ℂ) :
    Continuous fun t : ℝ ↦ ∑ k : Fin 3,
      w k * (((t ^ ν : ℝ) : ℂ) * Complex.mittagLeffler 1 β (r k * (t : ℂ))) := by
  have hc : ∀ k, Continuous fun t : ℝ ↦
      w k * (((t ^ ν : ℝ) : ℂ) * Complex.mittagLeffler 1 β (r k * (t : ℂ))) := fun k ↦
    continuous_const.mul
      ((Complex.continuous_ofReal.comp (continuous_id.rpow_const fun _ ↦ Or.inr hν)).mul
        ((Complex.differentiable_mittagLeffler (by simp) β).continuous.comp
          (continuous_const.mul Complex.continuous_ofReal)))
  have hfun : (fun t : ℝ ↦ ∑ k : Fin 3,
      w k * (((t ^ ν : ℝ) : ℂ) * Complex.mittagLeffler 1 β (r k * (t : ℂ)))) =
      fun t : ℝ ↦
        (w 0 * (((t ^ ν : ℝ) : ℂ) * Complex.mittagLeffler 1 β (r 0 * (t : ℂ))) +
          w 1 * (((t ^ ν : ℝ) : ℂ) * Complex.mittagLeffler 1 β (r 1 * (t : ℂ)))) +
          w 2 * (((t ^ ν : ℝ) : ℂ) * Complex.mittagLeffler 1 β (r 2 * (t : ℂ))) := by
    ext t; exact Fin.sum_univ_three _
  rw [hfun]; exact ((hc 0).add (hc 1)).add (hc 2)

/-- Continuity of `relaxationOneThirdMR μ b c r` on $[0, \infty)$ for pairwise distinct roots
$r$. -/
theorem continuousOn_relaxationOneThirdMR (μ b c : ℝ) {r : Fin 3 → ℂ}
    (hr : Function.Injective r) :
    ContinuousOn (relaxationOneThirdMR μ b c r) (Ici 0) := by
  have hR_cont : Continuous (timeR r) := by
    rw [show timeR r = fun t : ℝ ↦ ∑ k : Fin 3, alphaCoeff r k * Complex.exp (r k * (t : ℂ)) from
      funext fun _ ↦ timeR_def _ _]
    exact continuous_sum_exp3 r (alphaCoeff r)
  have hR1_cont : Continuous (timeRDeriv1 r) := by
    rw [show timeRDeriv1 r =
        fun t : ℝ ↦ ∑ k : Fin 3, alphaCoeff r k * r k * Complex.exp (r k * (t : ℂ)) from
      funext fun _ ↦ timeRDeriv1_def _ _]
    exact continuous_sum_exp3 r (fun k ↦ alphaCoeff r k * r k)
  have hR2_cont : Continuous (timeRDeriv2 r) := by
    rw [show timeRDeriv2 r =
        fun t : ℝ ↦ ∑ k : Fin 3, alphaCoeff r k * r k ^ 2 * Complex.exp (r k * (t : ℂ)) from
      funext fun _ ↦ timeRDeriv2_def _ _]
    exact continuous_sum_exp3 r (fun k ↦ alphaCoeff r k * r k ^ 2)
  have h13 := continuous_sum_mr3 r (fun k ↦ alphaCoeff r k * r k) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (4 / 3)
  have h13sq := continuous_sum_mr3 r (fun k ↦ alphaCoeff r k * r k ^ 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (4 / 3)
  have h23sq := continuous_sum_mr3 r (fun k ↦ alphaCoeff r k * r k ^ 2)
    (by norm_num : (0 : ℝ) ≤ 2 / 3) (5 / 3)
  have hg_cont : Continuous fun t : ℝ ↦ (μ : ℂ) *
      ((b : ℂ) ^ 2 * timeR r t + 2 * (b : ℂ) * timeRDeriv1 r t + timeRDeriv2 r t -
        (b : ℂ) * (c : ℂ) * (∑ k : Fin 3, alphaCoeff r k * r k *
          (((t ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.mittagLeffler 1 (4 / 3) (r k * (t : ℂ)))) -
        (c : ℂ) * (∑ k : Fin 3, alphaCoeff r k * r k ^ 2 *
          (((t ^ (1 / 3 : ℝ) : ℝ) : ℂ) * Complex.mittagLeffler 1 (4 / 3) (r k * (t : ℂ)))) +
        (c : ℂ) ^ 2 * (∑ k : Fin 3, alphaCoeff r k * r k ^ 2 *
          (((t ^ (2 / 3 : ℝ) : ℝ) : ℂ) * Complex.mittagLeffler 1 (5 / 3) (r k * (t : ℂ))))) :=
    continuous_const.mul
      (((((continuous_const.mul hR_cont).add (continuous_const.mul hR1_cont)).add hR2_cont).sub
        (continuous_const.mul h13)).sub (continuous_const.mul h13sq) |>.add
          (continuous_const.mul h23sq))
  refine hg_cont.continuousOn.congr fun t (ht : 0 ≤ t) ↦ ?_
  rw [relaxationOneThirdMR_eq_shifted_sum μ b c hr ht]
  have hmr1 : ∀ k : Fin 3, millerRoss t (1 / 3 : ℂ) (r k) =
      (((t ^ (1 / 3 : ℝ) : ℝ) : ℂ)) * Complex.mittagLeffler 1 (4 / 3) (r k * (t : ℂ)) := fun k ↦ by
    rw [millerRoss_def, show (1 : ℂ) / 3 + 1 = 4 / 3 by norm_num,
      show (1 : ℂ) / 3 = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow ht]
  have hmr2 : ∀ k : Fin 3, millerRoss t (2 / 3 : ℂ) (r k) =
      (((t ^ (2 / 3 : ℝ) : ℝ) : ℂ)) * Complex.mittagLeffler 1 (5 / 3) (r k * (t : ℂ)) := fun k ↦ by
    rw [millerRoss_def, show (2 : ℂ) / 3 + 1 = 5 / 3 by norm_num,
      show (2 : ℂ) / 3 = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow ht]
  simp_rw [hmr1, hmr2]

/-- Initial limit $\lim_{t \to 0^+} G_{1/3}^{\mathrm{MR}}(t) = \mu$ for pairwise distinct roots. -/
theorem tendsto_relaxationOneThirdMR_zero (μ b c : ℝ) {r : Fin 3 → ℂ}
    (hr : Function.Injective r) :
    Tendsto (relaxationOneThirdMR μ b c r) (𝓝[>] 0) (𝓝 (μ : ℂ)) := by
  rw [← relaxationOneThirdMR_zero μ b c hr]
  exact ((continuousOn_relaxationOneThirdMR μ b c hr).continuousWithinAt le_rfl).mono_left
    (nhdsWithin_mono 0 Ioi_subset_Ici_self)

/-- For $t \ge 0$ and the Cardano roots `cubicRoot b c`, the complex-valued expression
`relaxationOneThirdMR μ b c (cubicRoot b c) t` is real-valued ($\mathrm{Im}\,G_{1/3}^{\mathrm{MR}}
(t) = 0$). -/
theorem relaxationOneThirdMR_im_eq_zero (μ b c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (relaxationOneThirdMR μ b c (cubicRoot b c) t).im = 0 := by
  let term : Fin 3 → ℂ := fun k ↦ alphaCoeff (cubicRoot b c) k *
    (((b : ℂ) + cubicRoot b c k) *
      (((b : ℂ) + cubicRoot b c k) * Complex.exp (cubicRoot b c k * (t : ℂ)) -
        (c : ℂ) * millerRoss t (-(2 : ℂ) / 3) (cubicRoot b c k)) +
      (c : ℂ) ^ 2 * millerRoss t (-(4 : ℂ) / 3) (cubicRoot b c k))
  have hterm_conj : ∀ k : Fin 3, starRingEnd ℂ (term k) =
      starRingEnd ℂ (alphaCoeff (cubicRoot b c) k) *
        (((b : ℂ) + starRingEnd ℂ (cubicRoot b c k)) *
          (((b : ℂ) + starRingEnd ℂ (cubicRoot b c k)) *
            Complex.exp (starRingEnd ℂ (cubicRoot b c k) * (t : ℂ)) -
            (c : ℂ) * millerRoss t (-(2 : ℂ) / 3) (starRingEnd ℂ (cubicRoot b c k))) +
          (c : ℂ) ^ 2 * millerRoss t (-(4 : ℂ) / 3) (starRingEnd ℂ (cubicRoot b c k))) :=
    fun k ↦ by
      dsimp only [term]
      have hmr2 : starRingEnd ℂ (millerRoss t (-(2 : ℂ) / 3) (cubicRoot b c k)) =
          millerRoss t (-(2 : ℂ) / 3) (starRingEnd ℂ (cubicRoot b c k)) := by
        rw [show -(2 : ℂ) / 3 = ((-2 / 3 : ℝ) : ℂ) by push_cast; ring]
        exact conj_millerRoss_ofReal ht (-2 / 3) (cubicRoot b c k)
      have hmr4 : starRingEnd ℂ (millerRoss t (-(4 : ℂ) / 3) (cubicRoot b c k)) =
          millerRoss t (-(4 : ℂ) / 3) (starRingEnd ℂ (cubicRoot b c k)) := by
        rw [show -(4 : ℂ) / 3 = ((-4 / 3 : ℝ) : ℂ) by push_cast; ring]
        exact conj_millerRoss_ofReal ht (-4 / 3) (cubicRoot b c k)
      have hexp : starRingEnd ℂ (Complex.exp (cubicRoot b c k * (t : ℂ))) =
          Complex.exp (starRingEnd ℂ (cubicRoot b c k) * (t : ℂ)) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]
      simp only [map_mul, map_add, map_sub, map_pow, Complex.conj_ofReal, hexp, hmr2, hmr4]
  have h0 : starRingEnd ℂ (term 0) = term 0 := by
    rw [hterm_conj 0, alphaCoeff_zero_conj, cubicRoot_zero_conj]
  have h2 : starRingEnd ℂ (term 1) = term 2 := by
    rw [hterm_conj 1, ← alphaCoeff_two_eq_star_one, ← cubicRoot_two_eq_star_one]
  have hsum : starRingEnd ℂ (∑ k : Fin 3, term k) = ∑ k : Fin 3, term k := by
    rw [Fin.sum_univ_three, map_add, map_add, h0, h2,
      show starRingEnd ℂ (term 2) = term 1 by rw [← h2, Complex.conj_conj]]
    ring
  rw [relaxationOneThirdMR_def]
  change ((μ : ℂ) * ∑ k : Fin 3, term k).im = 0
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero,
    Complex.conj_eq_iff_im.mp hsum, mul_zero]

private lemma integrableOn_cexp_neg_mul_cexp {a : ℂ} {s : ℝ} (hs : 0 < s) (ha : ‖a‖ < s) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * Complex.exp (a * (t : ℂ)))
      (Ioi 0) := by
  have hfun : (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * Complex.exp (a * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * Complex.prabhakarKernel 1 1 a 1 t := by
    ext t
    rw [Complex.prabhakarKernel_def, sub_self, Complex.cpow_zero, one_mul,
      Complex.prabhakar_one_gamma, Complex.cpow_one, Complex.mittagLeffler_one_one]
  rw [hfun]
  exact Complex.integrableOn_cexp_neg_mul_prabhakarKernel (by simp) (by simp)
    (by simpa using hs) (by simpa using ha)

private lemma oneSidedLaplace_cexp {a : ℂ} {s : ℝ} (hs : 0 < s) (ha : ‖a‖ < s) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) (s : ℂ) =
      1 / ((s : ℂ) - a) := by
  have hfun : (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) =
      Complex.prabhakarKernel ((1 : ℝ) : ℂ) 1 a 1 := by
    ext t
    rw [Complex.prabhakarKernel_def, sub_self, Complex.cpow_zero, one_mul,
      Complex.prabhakar_one_gamma, Complex.ofReal_one, Complex.cpow_one,
      Complex.mittagLeffler_one_one]
  have hdom : ‖a * (s : ℂ) ^ (-((1 : ℝ) : ℂ))‖ < 1 := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.neg_re, Complex.ofReal_re,
      Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_one hs]; exact ha
  rw [hfun, PaleyWiener.oneSidedLaplace_prabhakarKernel_of_pos_real zero_lt_one (by simp) hs hdom]
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsa_ne : (s : ℂ) - a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have : ‖(s : ℂ)‖ = ‖a‖ := congrArg norm h
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le] at this; linarith
  rw [Complex.ofReal_one, Complex.cpow_neg_one, Complex.cpow_neg_one]
  field_simp [hs_ne, hsa_ne]

private lemma integrableOn_cexp_neg_mul_sum_exp {r w : Fin 3 → ℂ} {s : ℝ} (hs : 0 < s)
    (hr : ∀ k, ‖r k‖ < s) :
    IntegrableOn (fun t : ℝ ↦
      Complex.exp (-(s : ℂ) * (t : ℂ)) * ∑ k : Fin 3, w k * Complex.exp (r k * (t : ℂ)))
      (Ioi 0) := by
  have hterm : ∀ k : Fin 3, IntegrableOn
      (fun t : ℝ ↦ w k * (Complex.exp (-(s : ℂ) * (t : ℂ)) * Complex.exp (r k * (t : ℂ))))
      (Ioi 0) := fun k ↦ (integrableOn_cexp_neg_mul_cexp hs (hr k)).const_mul _
  refine (((hterm 0).add (hterm 1)).add (hterm 2)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply, Fin.sum_univ_three]; ring

private lemma oneSidedLaplace_sum_exp {r w : Fin 3 → ℂ} {s : ℝ} (hs : 0 < s)
    (hr : ∀ k, ‖r k‖ < s) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ ∑ k : Fin 3, w k * Complex.exp (r k * (t : ℂ)))
      (s : ℂ) = ∑ k : Fin 3, w k / ((s : ℂ) - r k) := by
  let F : Fin 3 → ℝ → ℂ := fun k t ↦
    w k * (Complex.exp (-(s : ℂ) * (t : ℂ)) * Complex.exp (r k * (t : ℂ)))
  have hF : ∀ k, IntegrableOn (F k) (Ioi 0) :=
    fun k ↦ (integrableOn_cexp_neg_mul_cexp hs (hr k)).const_mul _
  have h01 : IntegrableOn (fun t : ℝ ↦ F 0 t + F 1 t) (Ioi 0) := (hF 0).add (hF 1)
  rw [PaleyWiener.oneSidedLaplace_def]
  have hcongr : (fun t : ℝ ↦
      Complex.exp (-(s : ℂ) * (t : ℂ)) * ∑ k : Fin 3, w k * Complex.exp (r k * (t : ℂ))) =
      fun t : ℝ ↦ (F 0 t + F 1 t) + F 2 t := by
    ext t; simp only [F, Fin.sum_univ_three]; ring
  rw [hcongr, integral_add h01 (hF 2), integral_add (hF 0) (hF 1), Fin.sum_univ_three]
  have hterm : ∀ k : Fin 3, (∫ t in Ioi (0 : ℝ), F k t) = w k / ((s : ℂ) - r k) := fun k ↦ by
    dsimp only [F]
    rw [integral_const_mul, ← PaleyWiener.oneSidedLaplace_def, oneSidedLaplace_cexp hs (hr k),
      mul_one_div]
  rw [hterm 0, hterm 1, hterm 2]

private lemma integrableOn_cexp_neg_mul_sum_millerRoss {r w : Fin 3 → ℂ} {ν : ℂ} (hν : ν.re < 1)
    {s : ℝ} (hs : 0 < s) (hr : ∀ k, ‖r k‖ < s) :
    IntegrableOn (fun t : ℝ ↦
      Complex.exp (-(s : ℂ) * (t : ℂ)) * ∑ k : Fin 3, w k * millerRoss t (-ν) (r k))
      (Ioi 0) := by
  have hterm : ∀ k : Fin 3, IntegrableOn
      (fun t : ℝ ↦ w k *
        (Complex.exp (-(s : ℂ) * (t : ℂ)) * Complex.prabhakarKernel 1 (-ν + 1) (r k) 1 t))
      (Ioi 0) := fun k ↦
    (Complex.integrableOn_cexp_neg_mul_prabhakarKernel (by simp)
      (by simp only [Complex.add_re, Complex.neg_re, Complex.one_re]; linarith)
      (by simpa using hs) (by simpa using hr k)).const_mul _
  refine (((hterm 0).add (hterm 1)).add (hterm 2)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [Pi.add_apply, Fin.sum_univ_three, ← millerRoss_eq_prabhakarKernel]; ring

private lemma oneSidedLaplace_sum_millerRoss {r w : Fin 3 → ℂ} {ν : ℂ} (hν : ν.re < 1)
    {s : ℝ} (hs : 0 < s) (hr : ∀ k, ‖r k‖ < s) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ ∑ k : Fin 3, w k * millerRoss t (-ν) (r k)) (s : ℂ) =
      (s : ℂ) ^ ν * ∑ k : Fin 3, w k / ((s : ℂ) - r k) := by
  let F : Fin 3 → ℝ → ℂ := fun k t ↦
    w k * (Complex.exp (-(s : ℂ) * (t : ℂ)) * millerRoss t (-ν) (r k))
  have hF : ∀ k, IntegrableOn (F k) (Ioi 0) := fun k ↦ by
    have hfun : F k = fun t : ℝ ↦ w k * (Complex.exp (-(s : ℂ) * (t : ℂ)) *
        Complex.prabhakarKernel 1 (-ν + 1) (r k) 1 t) := by
      ext t; dsimp only [F]; rw [millerRoss_eq_prabhakarKernel]
    rw [hfun]
    exact (Complex.integrableOn_cexp_neg_mul_prabhakarKernel (by simp)
      (by simp only [Complex.add_re, Complex.neg_re, Complex.one_re]; linarith)
      (by simpa using hs) (by simpa using hr k)).const_mul _
  have h01 : IntegrableOn (fun t : ℝ ↦ F 0 t + F 1 t) (Ioi 0) := (hF 0).add (hF 1)
  rw [PaleyWiener.oneSidedLaplace_def]
  have hcongr : (fun t : ℝ ↦
      Complex.exp (-(s : ℂ) * (t : ℂ)) * ∑ k : Fin 3, w k * millerRoss t (-ν) (r k)) =
      fun t : ℝ ↦ (F 0 t + F 1 t) + F 2 t := by
    ext t; simp only [F, Fin.sum_univ_three]; ring
  rw [hcongr, integral_add h01 (hF 2), integral_add (hF 0) (hF 1), Fin.sum_univ_three]
  have hterm : ∀ k : Fin 3, (∫ t in Ioi (0 : ℝ), F k t) =
      (s : ℂ) ^ ν * (w k / ((s : ℂ) - r k)) := fun k ↦ by
    dsimp only [F]
    rw [integral_const_mul, ← PaleyWiener.oneSidedLaplace_def,
      oneSidedLaplace_millerRoss_neg hν hs (hr k)]
    ring
  rw [hterm 0, hterm 1, hterm 2]; ring

private lemma sum_alphaCoeff_mul_div_eq {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {s : ℂ}
    (hs : ∀ k, s ≠ cubicRoot b c k) :
    (∑ k : Fin 3, alphaCoeff (cubicRoot b c) k * cubicRoot b c k / (s - cubicRoot b c k)) =
      laplaceQ b c s := by
  have hident : ∀ k : Fin 3,
      alphaCoeff (cubicRoot b c) k * cubicRoot b c k / (s - cubicRoot b c k) =
        s * (alphaCoeff (cubicRoot b c) k / (s - cubicRoot b c k)) -
          alphaCoeff (cubicRoot b c) k := fun k ↦ by
    have hk : s - cubicRoot b c k ≠ 0 := sub_ne_zero.mpr (hs k)
    field_simp [hk]; ring
  simp_rw [hident, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_alphaCoeff_eq_zero (cubicRoot_injective hb hc), sub_zero,
    ← laplaceR_eq_sum_alphaCoeff hb hc hs, laplaceQ_def]

private lemma sum_alphaCoeff_mul_sq_div_eq {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {s : ℂ}
    (hs : ∀ k, s ≠ cubicRoot b c k) :
    (∑ k : Fin 3, alphaCoeff (cubicRoot b c) k * cubicRoot b c k ^ 2 / (s - cubicRoot b c k)) =
      s * laplaceQ b c s := by
  have hident : ∀ k : Fin 3,
      alphaCoeff (cubicRoot b c) k * cubicRoot b c k ^ 2 / (s - cubicRoot b c k) =
        s ^ 2 * (alphaCoeff (cubicRoot b c) k / (s - cubicRoot b c k)) -
          s * alphaCoeff (cubicRoot b c) k - alphaCoeff (cubicRoot b c) k * cubicRoot b c k :=
    fun k ↦ by
      have hk : s - cubicRoot b c k ≠ 0 := sub_ne_zero.mpr (hs k)
      field_simp [hk]; ring
  simp_rw [hident, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_alphaCoeff_eq_zero (cubicRoot_injective hb hc),
    sum_alphaCoeff_mul_eq_zero (cubicRoot_injective hb hc), mul_zero, sub_zero,
    ← laplaceR_eq_sum_alphaCoeff hb hc hs, laplaceQ_def]
  ring

/-- Unilateral Laplace transform of $R(t) = \sum_{k=0}^2 \alpha_k \mathrm{e}^{s_k t}$ for
$b, c > 0$ and $s > \max_k \|s_k\|$: $\mathcal{L}[R](s) = \tilde{R}(s) = 1 / p(s)$
(`\label{r(t)_def}`, `\label{r(t)_resultado}`). -/
theorem oneSidedLaplace_timeR {b c s : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (hr : ∀ k, ‖cubicRoot b c k‖ < s) :
    PaleyWiener.oneSidedLaplace (timeR (cubicRoot b c)) (s : ℂ) = laplaceR b c (s : ℂ) := by
  have hs_ne : ∀ k, (s : ℂ) ≠ cubicRoot b c k := fun k hk ↦ by
    have : ‖(s : ℂ)‖ = ‖cubicRoot b c k‖ := congrArg norm hk
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le] at this; linarith [hr k]
  have hfun : timeR (cubicRoot b c) = fun t : ℝ ↦
      ∑ k : Fin 3, alphaCoeff (cubicRoot b c) k * Complex.exp (cubicRoot b c k * (t : ℂ)) := by
    ext t; rw [timeR_def]
  rw [hfun, oneSidedLaplace_sum_exp hs hr, ← laplaceR_eq_sum_alphaCoeff hb hc hs_ne]

/-- Unilateral Laplace transform of $R'(t) = \sum_{k=0}^2 \alpha_k s_k \mathrm{e}^{s_k t}$ for
$b, c > 0$ and $s > \max_k \|s_k\|$: $\mathcal{L}[R'](s) = \tilde{Q}(s) = s / p(s)$
(`\label{Q(t)_def}`, using $R(0) = 0$). -/
theorem oneSidedLaplace_timeRDeriv1 {b c s : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (hr : ∀ k, ‖cubicRoot b c k‖ < s) :
    PaleyWiener.oneSidedLaplace (timeRDeriv1 (cubicRoot b c)) (s : ℂ) = laplaceQ b c (s : ℂ) := by
  have hs_ne : ∀ k, (s : ℂ) ≠ cubicRoot b c k := fun k hk ↦ by
    have : ‖(s : ℂ)‖ = ‖cubicRoot b c k‖ := congrArg norm hk
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le] at this; linarith [hr k]
  have hfun : timeRDeriv1 (cubicRoot b c) = fun t : ℝ ↦
      ∑ k : Fin 3, alphaCoeff (cubicRoot b c) k * cubicRoot b c k *
        Complex.exp (cubicRoot b c k * (t : ℂ)) := by
    ext t; rw [timeRDeriv1_def]
  rw [hfun, oneSidedLaplace_sum_exp hs hr, sum_alphaCoeff_mul_div_eq hb hc hs_ne]

/-- Unilateral Laplace transform of $R''(t) = \sum_{k=0}^2 \alpha_k s_k^2 \mathrm{e}^{s_k t}$ for
$b, c > 0$ and $s > \max_k \|s_k\|$: $\mathcal{L}[R''](s) = s \tilde{Q}(s) = s^2 / p(s)$
(`\label{L-1[s*Q(s)]}`, using $R(0) = R'(0) = 0$). -/
theorem oneSidedLaplace_timeRDeriv2 {b c s : ℝ} (hb : 0 < b) (hc : 0 < c) (hs : 0 < s)
    (hr : ∀ k, ‖cubicRoot b c k‖ < s) :
    PaleyWiener.oneSidedLaplace (timeRDeriv2 (cubicRoot b c)) (s : ℂ) =
      (s : ℂ) * laplaceQ b c (s : ℂ) := by
  have hs_ne : ∀ k, (s : ℂ) ≠ cubicRoot b c k := fun k hk ↦ by
    have : ‖(s : ℂ)‖ = ‖cubicRoot b c k‖ := congrArg norm hk
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le] at this; linarith [hr k]
  have hfun : timeRDeriv2 (cubicRoot b c) = fun t : ℝ ↦
      ∑ k : Fin 3, alphaCoeff (cubicRoot b c) k * cubicRoot b c k ^ 2 *
        Complex.exp (cubicRoot b c k * (t : ℂ)) := by
    ext t; rw [timeRDeriv2_def]
  rw [hfun, oneSidedLaplace_sum_exp hs hr, sum_alphaCoeff_mul_sq_div_eq hb hc hs_ne]

/-- Unilateral Laplace transform of $U_\nu'(t)$ for $b, c > 0$, $\mathrm{Re}(\nu) < 1$, and
$s > \max_k \|s_k\|$: $\mathcal{L}[U_\nu'](s) = s \tilde{U}_\nu(s) = s^{\nu + 1} / p(s)$
(`\label{L-1[s*U]}`). -/
theorem oneSidedLaplace_timeUDeriv {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {ν : ℂ} (hν : ν.re < 1)
    {s : ℝ} (hs : 0 < s) (hr : ∀ k, ‖cubicRoot b c k‖ < s) :
    PaleyWiener.oneSidedLaplace (timeUDeriv (cubicRoot b c) ν) (s : ℂ) =
      (s : ℂ) * laplaceU b c ν (s : ℂ) := by
  have hs_ne : ∀ k, (s : ℂ) ≠ cubicRoot b c k := fun k hk ↦ by
    have : ‖(s : ℂ)‖ = ‖cubicRoot b c k‖ := congrArg norm hk
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le] at this; linarith [hr k]
  have hfun : timeUDeriv (cubicRoot b c) ν = fun t ↦ ∑ k : Fin 3,
      alphaCoeff (cubicRoot b c) k * cubicRoot b c k * millerRoss t (-ν) (cubicRoot b c k) := by
    ext t; rw [timeUDeriv_def]
  rw [hfun, oneSidedLaplace_sum_millerRoss hν hs hr, sum_alphaCoeff_mul_div_eq hb hc hs_ne,
    laplaceQ_def, laplaceR_def, laplaceU_def]
  ring

/-- Half-line Laplace integrability of `relaxationOneThirdMR μ b c (cubicRoot b c)` for
$b, c > 0$ and $s > \max_k \|s_k\|$. -/
theorem integrableOn_cexp_neg_mul_relaxationOneThirdMR (μ : ℝ) {b c s : ℝ} (hb : 0 < b)
    (hc : 0 < c) (hs : 0 < s) (hr : ∀ k, ‖cubicRoot b c k‖ < s) :
    IntegrableOn (fun t : ℝ ↦
      Complex.exp (-(s : ℂ) * (t : ℂ)) * relaxationOneThirdMR μ b c (cubicRoot b c) t)
      (Ioi 0) := by
  let r := cubicRoot b c
  have hinj := cubicRoot_injective hb hc
  have hR := integrableOn_cexp_neg_mul_sum_exp (w := alphaCoeff r) hs hr |>.const_mul ((b : ℂ) ^ 2)
  have hR1 := integrableOn_cexp_neg_mul_sum_exp (w := fun k ↦ alphaCoeff r k * r k) hs hr
    |>.const_mul (2 * (b : ℂ))
  have hR2 := integrableOn_cexp_neg_mul_sum_exp (w := fun k ↦ alphaCoeff r k * r k ^ 2) hs hr
  have hU1 := integrableOn_cexp_neg_mul_sum_millerRoss (w := fun k ↦ alphaCoeff r k * r k)
    (ν := -(1 : ℂ) / 3) (by norm_num) hs hr |>.const_mul ((b : ℂ) * (c : ℂ))
  have hU1sq := integrableOn_cexp_neg_mul_sum_millerRoss (w := fun k ↦ alphaCoeff r k * r k ^ 2)
    (ν := -(1 : ℂ) / 3) (by norm_num) hs hr |>.const_mul (c : ℂ)
  have hU2sq := integrableOn_cexp_neg_mul_sum_millerRoss (w := fun k ↦ alphaCoeff r k * r k ^ 2)
    (ν := -(2 : ℂ) / 3) (by norm_num) hs hr |>.const_mul ((c : ℂ) ^ 2)
  have hcomb : IntegrableOn (fun t : ℝ ↦ (μ : ℂ) *
      ((((((fun t : ℝ ↦ (b : ℂ) ^ 2 * (Complex.exp (-(s : ℂ) * (t : ℂ)) *
            ∑ k : Fin 3, alphaCoeff r k * Complex.exp (r k * (t : ℂ)))) +
          fun t : ℝ ↦ 2 * (b : ℂ) * (Complex.exp (-(s : ℂ) * (t : ℂ)) *
            ∑ k : Fin 3, alphaCoeff r k * r k * Complex.exp (r k * (t : ℂ)))) +
          fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
            ∑ k : Fin 3, alphaCoeff r k * r k ^ 2 * Complex.exp (r k * (t : ℂ))) -
          fun t : ℝ ↦ (b : ℂ) * (c : ℂ) * (Complex.exp (-(s : ℂ) * (t : ℂ)) *
            ∑ k : Fin 3, alphaCoeff r k * r k * millerRoss t (-(-(1 : ℂ) / 3)) (r k))) -
          fun t : ℝ ↦ (c : ℂ) * (Complex.exp (-(s : ℂ) * (t : ℂ)) *
            ∑ k : Fin 3, alphaCoeff r k * r k ^ 2 * millerRoss t (-(-(1 : ℂ) / 3)) (r k))) +
          fun t : ℝ ↦ (c : ℂ) ^ 2 * (Complex.exp (-(s : ℂ) * (t : ℂ)) *
            ∑ k : Fin 3, alphaCoeff r k * r k ^ 2 * millerRoss t (-(-(2 : ℂ) / 3)) (r k))) t)
      (Ioi 0) := (((((hR.add hR1).add hR2).sub hU1).sub hU1sq).add hU2sq).const_mul (μ : ℂ)
  refine hcomb.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  rw [relaxationOneThirdMR_eq_shifted_sum μ b c hinj ht.le, timeR_def, timeRDeriv1_def,
    timeRDeriv2_def]
  simp only [Pi.add_apply, Pi.sub_apply, show -(-(1 : ℂ) / 3) = 1 / 3 by ring,
    show -(-(2 : ℂ) / 3) = 2 / 3 by ring]
  ring

/-- Full unilateral complex Laplace inversion for $\alpha = 1/3$: for $b, c > 0$ and real
$s > \max_k \|s_k\|$,
$\mathcal{L}[G_{1/3}^{\mathrm{MR}}](s) = \tilde{G}_{1/3}(s) = \frac{\mu}{b + s + c s^{2/3}}$. -/
theorem oneSidedLaplace_relaxationOneThirdMR (μ : ℝ) {b c s : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hs : 0 < s) (hr : ∀ k, ‖cubicRoot b c k‖ < s) :
    PaleyWiener.oneSidedLaplace (relaxationOneThirdMR μ b c (cubicRoot b c)) (s : ℂ) =
      millerLaplaceModulusOneThird μ b c (s : ℂ) := by
  by_cases hμ : μ = 0
  · subst hμ
    simp only [millerLaplaceModulusOneThird_def, Complex.ofReal_zero, zero_div]
    rw [PaleyWiener.oneSidedLaplace_def]
    have h0 : (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) *
        relaxationOneThirdMR 0 b c (cubicRoot b c) t) = fun _ ↦ 0 := by
      ext t; simp [relaxationOneThirdMR_def]
    rw [h0, integral_zero]
  let r := cubicRoot b c
  have hinj := cubicRoot_injective hb hc
  have hs_ne_r : ∀ k, (s : ℂ) ≠ r k := fun k hk ↦ by
    have : ‖(s : ℂ)‖ = ‖r k‖ := congrArg norm hk
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le] at this; linarith [hr k]
  let fR : ℝ → ℂ := timeR r
  let fR1 : ℝ → ℂ := timeRDeriv1 r
  let fR2 : ℝ → ℂ := timeRDeriv2 r
  let fU1 : ℝ → ℂ := fun t ↦ ∑ k : Fin 3, alphaCoeff r k * r k * millerRoss t (1 / 3) (r k)
  let fU1sq : ℝ → ℂ := fun t ↦ ∑ k : Fin 3, alphaCoeff r k * r k ^ 2 * millerRoss t (1 / 3) (r k)
  let fU2sq : ℝ → ℂ := fun t ↦ ∑ k : Fin 3, alphaCoeff r k * r k ^ 2 * millerRoss t (2 / 3) (r k)
  have iR : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * fR t) (Ioi 0) :=
    (integrableOn_cexp_neg_mul_sum_exp (w := alphaCoeff r) hs hr).congr_fun
      (fun _ _ ↦ by dsimp only [fR]; rw [timeR_def]) measurableSet_Ioi
  have iR1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * fR1 t) (Ioi 0) :=
    (integrableOn_cexp_neg_mul_sum_exp (w := fun k ↦ alphaCoeff r k * r k) hs hr).congr_fun
      (fun _ _ ↦ by dsimp only [fR1]; rw [timeRDeriv1_def]) measurableSet_Ioi
  have iR2 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * fR2 t) (Ioi 0) :=
    (integrableOn_cexp_neg_mul_sum_exp (w := fun k ↦ alphaCoeff r k * r k ^ 2) hs hr).congr_fun
      (fun _ _ ↦ by dsimp only [fR2]; rw [timeRDeriv2_def]) measurableSet_Ioi
  have iU1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * fU1 t) (Ioi 0) :=
    (integrableOn_cexp_neg_mul_sum_millerRoss (w := fun k ↦ alphaCoeff r k * r k)
      (ν := -(1 : ℂ) / 3) (by norm_num) hs hr).congr_fun
      (fun _ _ ↦ by dsimp only [fU1]; rw [show -(-(1 : ℂ) / 3) = 1 / 3 by ring]) measurableSet_Ioi
  have iU1sq : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * fU1sq t) (Ioi 0) :=
    (integrableOn_cexp_neg_mul_sum_millerRoss (w := fun k ↦ alphaCoeff r k * r k ^ 2)
      (ν := -(1 : ℂ) / 3) (by norm_num) hs hr).congr_fun
      (fun _ _ ↦ by dsimp only [fU1sq]; rw [show -(-(1 : ℂ) / 3) = 1 / 3 by ring]) measurableSet_Ioi
  have iU2sq : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * fU2sq t) (Ioi 0) :=
    (integrableOn_cexp_neg_mul_sum_millerRoss (w := fun k ↦ alphaCoeff r k * r k ^ 2)
      (ν := -(2 : ℂ) / 3) (by norm_num) hs hr).congr_fun
      (fun _ _ ↦ by dsimp only [fU2sq]; rw [show -(-(2 : ℂ) / 3) = 2 / 3 by ring]) measurableSet_Ioi
  have hsplit : PaleyWiener.oneSidedLaplace (relaxationOneThirdMR μ b c r) (s : ℂ) =
      (μ : ℂ) * ((b : ℂ) ^ 2 * PaleyWiener.oneSidedLaplace fR (s : ℂ) +
        2 * (b : ℂ) * PaleyWiener.oneSidedLaplace fR1 (s : ℂ) +
        PaleyWiener.oneSidedLaplace fR2 (s : ℂ) -
        (b : ℂ) * (c : ℂ) * PaleyWiener.oneSidedLaplace fU1 (s : ℂ) -
        (c : ℂ) * PaleyWiener.oneSidedLaplace fU1sq (s : ℂ) +
        (c : ℂ) ^ 2 * PaleyWiener.oneSidedLaplace fU2sq (s : ℂ)) := by
    rw [PaleyWiener.oneSidedLaplace_def]
    let gR : ℝ → ℂ := fun t ↦ (b : ℂ) ^ 2 * (Complex.exp (-(s : ℂ) * (t : ℂ)) * fR t)
    let gR1 : ℝ → ℂ := fun t ↦ 2 * (b : ℂ) * (Complex.exp (-(s : ℂ) * (t : ℂ)) * fR1 t)
    let gR2 : ℝ → ℂ := fun t ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * fR2 t
    let gU1 : ℝ → ℂ := fun t ↦ (b : ℂ) * (c : ℂ) * (Complex.exp (-(s : ℂ) * (t : ℂ)) * fU1 t)
    let gU1sq : ℝ → ℂ := fun t ↦ (c : ℂ) * (Complex.exp (-(s : ℂ) * (t : ℂ)) * fU1sq t)
    let gU2sq : ℝ → ℂ := fun t ↦ (c : ℂ) ^ 2 * (Complex.exp (-(s : ℂ) * (t : ℂ)) * fU2sq t)
    have igR : IntegrableOn gR (Ioi 0) := iR.const_mul _
    have igR1 : IntegrableOn gR1 (Ioi 0) := iR1.const_mul _
    have igU1 : IntegrableOn gU1 (Ioi 0) := iU1.const_mul _
    have igU1sq : IntegrableOn gU1sq (Ioi 0) := iU1sq.const_mul _
    have igU2sq : IntegrableOn gU2sq (Ioi 0) := iU2sq.const_mul _
    have ig01 : IntegrableOn (fun t ↦ gR t + gR1 t) (Ioi 0) := igR.add igR1
    have ig02 : IntegrableOn (fun t ↦ (gR t + gR1 t) + gR2 t) (Ioi 0) := ig01.add iR2
    have ig03 : IntegrableOn (fun t ↦ ((gR t + gR1 t) + gR2 t) - gU1 t) (Ioi 0) := ig02.sub igU1
    have ig04 : IntegrableOn (fun t ↦ (((gR t + gR1 t) + gR2 t) - gU1 t) - gU1sq t) (Ioi 0) :=
      ig03.sub igU1sq
    have hcongr : (fun t : ℝ ↦
        Complex.exp (-(s : ℂ) * (t : ℂ)) * relaxationOneThirdMR μ b c r t) =ᶠ[ae
          (volume.restrict (Ioi 0))]
        fun t : ℝ ↦ (μ : ℂ) * (((((gR t + gR1 t) + gR2 t) - gU1 t) - gU1sq t) + gU2sq t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [relaxationOneThirdMR_eq_shifted_sum μ b c hinj ht.le]
      simp only [gR, gR1, gR2, gU1, gU1sq, gU2sq, fR, fR1, fR2, fU1, fU1sq, fU2sq]
      ring
    rw [integral_congr_ae hcongr, integral_const_mul, integral_add ig04 igU2sq,
      integral_sub ig03 igU1sq, integral_sub ig02 igU1, integral_add ig01 iR2,
      integral_add igR igR1]
    simp only [gR, gR1, gU1, gU1sq, gU2sq, integral_const_mul, ← PaleyWiener.oneSidedLaplace_def]
  have hLR := oneSidedLaplace_timeR hb hc hs hr
  have hLR1 := oneSidedLaplace_timeRDeriv1 hb hc hs hr
  have hLR2 := oneSidedLaplace_timeRDeriv2 hb hc hs hr
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hLU1 : PaleyWiener.oneSidedLaplace fU1 (s : ℂ) = laplaceU b c (2 / 3) (s : ℂ) := by
    have hfun : fU1 = fun t ↦
        ∑ k : Fin 3, alphaCoeff r k * r k * millerRoss t (-(-(1 : ℂ) / 3)) (r k) := by
      ext t; simp only [fU1, show -(-(1 : ℂ) / 3) = 1 / 3 by ring]
    rw [hfun, oneSidedLaplace_sum_millerRoss (by norm_num) hs hr,
      sum_alphaCoeff_mul_div_eq hb hc hs_ne_r, laplaceQ_def, laplaceU_def, laplaceR_def]
    have hspow : (s : ℂ) ^ (-(1 : ℂ) / 3) * (s : ℂ) = (s : ℂ) ^ ((2 : ℂ) / 3) := by
      nth_rw 2 [← Complex.cpow_one (s : ℂ)]
      rw [← Complex.cpow_add _ _ hs_ne]; congr 1; norm_num
    rw [← mul_assoc, hspow, mul_one_div]
  have hLU1sq : PaleyWiener.oneSidedLaplace fU1sq (s : ℂ) =
      (s : ℂ) * laplaceU b c (2 / 3) (s : ℂ) := by
    have hcongr : (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * fU1sq t) =ᶠ[ae
        (volume.restrict (Ioi 0))]
        fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * timeUDeriv r ((2 : ℂ) / 3) t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [timeUDeriv_eq_sum_shift1 hinj (ν := (2 : ℂ) / 3) (by norm_num) (by norm_num) ht.le,
        show (1 : ℂ) - 2 / 3 = 1 / 3 by norm_num]
    have heq := integral_congr_ae hcongr
    rw [← PaleyWiener.oneSidedLaplace_def, ← PaleyWiener.oneSidedLaplace_def] at heq
    exact heq.trans (oneSidedLaplace_timeUDeriv hb hc (ν := (2 : ℂ) / 3) (by norm_num) hs hr)
  have hLU2sq : PaleyWiener.oneSidedLaplace fU2sq (s : ℂ) = laplaceU b c (4 / 3) (s : ℂ) := by
    have hfun : fU2sq = fun t ↦ ∑ k : Fin 3,
        alphaCoeff r k * r k ^ 2 * millerRoss t (-(-(2 : ℂ) / 3)) (r k) := by
      ext t; simp only [fU2sq, show -(-(2 : ℂ) / 3) = 2 / 3 by ring]
    rw [hfun, oneSidedLaplace_sum_millerRoss (by norm_num) hs hr,
      sum_alphaCoeff_mul_sq_div_eq hb hc hs_ne_r, laplaceQ_def, laplaceU_def, laplaceR_def]
    have hspow : (s : ℂ) ^ (-(2 : ℂ) / 3) * (s : ℂ) ^ 2 = (s : ℂ) ^ ((4 : ℂ) / 3) := by
      rw [show (s : ℂ) ^ 2 = (s : ℂ) ^ (2 : ℂ) by simp, ← Complex.cpow_add _ _ hs_ne]
      congr 1; norm_num
    calc (s : ℂ) ^ (-(2 : ℂ) / 3) * ((s : ℂ) * ((s : ℂ) * (1 / cubicPolyP b c (s : ℂ))))
        = ((s : ℂ) ^ (-(2 : ℂ) / 3) * (s : ℂ) ^ 2) * (1 / cubicPolyP b c (s : ℂ)) := by ring
      _ = (s : ℂ) ^ ((4 : ℂ) / 3) / cubicPolyP b c (s : ℂ) := by rw [hspow, mul_one_div]
  have hdecomp := millerLaplaceModulusOneThird_decomposition_of_pos_real hμ hb hc hs
  have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  change PaleyWiener.oneSidedLaplace (relaxationOneThirdMR μ b c r) (s : ℂ) = _
  rw [hsplit]
  change (μ : ℂ) * ((b : ℂ) ^ 2 * PaleyWiener.oneSidedLaplace (timeR r) (s : ℂ) +
      2 * (b : ℂ) * PaleyWiener.oneSidedLaplace (timeRDeriv1 r) (s : ℂ) +
      PaleyWiener.oneSidedLaplace (timeRDeriv2 r) (s : ℂ) -
      (b : ℂ) * (c : ℂ) * PaleyWiener.oneSidedLaplace fU1 (s : ℂ) -
      (c : ℂ) * PaleyWiener.oneSidedLaplace fU1sq (s : ℂ) +
      (c : ℂ) ^ 2 * PaleyWiener.oneSidedLaplace fU2sq (s : ℂ)) = _
  rw [hLR, hLR1, hLR2, hLU1, hLU1sq, hLU2sq, ← hdecomp]
  field_simp [hμ_ne]

/-- Half-line real Laplace integrability of the real part of
`relaxationOneThirdMR μ b c (cubicRoot b c)` for $b, c > 0$ and $s > \max_k \|s_k\|$. -/
theorem integrableOn_exp_neg_mul_relaxationOneThirdMR_re (μ : ℝ) {b c s : ℝ} (hb : 0 < b)
    (hc : 0 < c) (hs : 0 < s) (hr : ∀ k, ‖cubicRoot b c k‖ < s) :
    IntegrableOn (fun t : ℝ ↦
      Real.exp (-s * t) * (relaxationOneThirdMR μ b c (cubicRoot b c) t).re) (Ioi 0) := by
  have hc_int := integrableOn_cexp_neg_mul_relaxationOneThirdMR μ hb hc hs hr
  refine hc_int.re.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  have him : (relaxationOneThirdMR μ b c (cubicRoot b c) t).im = 0 :=
    relaxationOneThirdMR_im_eq_zero μ b c ht.le
  change (Complex.exp (-(s : ℂ) * (t : ℂ)) * relaxationOneThirdMR μ b c (cubicRoot b c) t).re = _
  rw [Complex.mul_re, him, mul_zero, sub_zero, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Unilateral real Laplace transform of `(relaxationOneThirdMR μ b c (cubicRoot b c) ·).re`
for $b, c > 0$ and $s > \max_k \|s_k\|$. -/
theorem realLaplaceTransform_relaxationOneThirdMR (μ : ℝ) {b c s : ℝ} (hb : 0 < b)
    (hc : 0 < c) (hs : 0 < s) (hr : ∀ k, ‖cubicRoot b c k‖ < s) :
    LaplaceTransform.realLaplaceTransform
        (fun t ↦ (relaxationOneThirdMR μ b c (cubicRoot b c) t).re) s =
      millerLaplaceModulus μ b c (1 / 3) s := by
  rw [← Complex.ofReal_inj, ← LaplaceTransform.laplaceTransform_ofReal,
    LaplaceTransform.laplaceTransform_def, ofReal_millerLaplaceModulus_one_third μ b c hs.le,
    ← oneSidedLaplace_relaxationOneThirdMR μ hb hc hs hr, PaleyWiener.oneSidedLaplace_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have him := relaxationOneThirdMR_im_eq_zero μ b c ht.le
  congr 1
  exact Complex.ext rfl him.symm

/-- End-to-end complex Laplace inversion for the Andrade parameters $b = 1/\tau$ and
$c = \Gamma(4/3)/\tau^{1/3}$: $\mathcal{L}[G_{1/3}^{\mathrm{MR}}](s) = \tilde{G}_{1/3}(s)$. -/
theorem oneSidedLaplace_relaxationOneThirdMR_paramB_paramC (μ : ℝ) {τ s : ℝ} (hτ : 0 < τ)
    (hs : 0 < s) (hr : ∀ k, ‖cubicRoot (paramB τ) (paramC τ (1 / 3)) k‖ < s) :
    PaleyWiener.oneSidedLaplace
        (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
          (cubicRoot (paramB τ) (paramC τ (1 / 3)))) (s : ℂ) =
      complexAndradeRelaxationLaplace μ τ (1 / 3) (s : ℂ) := by
  rw [oneSidedLaplace_relaxationOneThirdMR μ (paramB_pos hτ)
      (paramC_pos hτ (by norm_num)) hs hr,
    millerLaplaceModulusOneThird_paramB_paramC_eq μ hτ]

/-- End-to-end real Laplace inversion for the Andrade parameters $b = 1/\tau$ and
$c = \Gamma(4/3)/\tau^{1/3}$: $\mathcal{L}_{\mathbb{R}}[\mathrm{Re}\,G_{1/3}^{\mathrm{MR}}](s)
= \tilde{G}_{1/3}(s)$. -/
theorem realLaplaceTransform_relaxationOneThirdMR_paramB_paramC (μ : ℝ) {τ s : ℝ} (hτ : 0 < τ)
    (hs : 0 < s) (hr : ∀ k, ‖cubicRoot (paramB τ) (paramC τ (1 / 3)) k‖ < s) :
    LaplaceTransform.realLaplaceTransform
        (fun t ↦ (relaxationOneThirdMR μ (paramB τ) (paramC τ (1 / 3))
          (cubicRoot (paramB τ) (paramC τ (1 / 3))) t).re) s =
      andradeRelaxationLaplace μ τ (1 / 3) s := by
  rw [realLaplaceTransform_relaxationOneThirdMR μ (paramB_pos hτ)
      (paramC_pos hτ (by norm_num)) hs hr,
    millerLaplaceModulus_paramB_paramC_eq μ hτ hs]

/-! ### Errata Counterexamples for `\label{g_1/3_decomposition}` and `\label{G_tercio_MR}` -/

/-- Literal form of `\label{g_1/3_decomposition}` (line 341) with $+ b c\,U_{2/3}(t)$ in place of
$- b c\,U_{2/3}(t)$. -/
noncomputable def relaxationOneThirdDecompLiteral (μ b c : ℝ) (r : Fin 3 → ℂ) (t : ℝ) : ℂ :=
  (μ : ℂ) * ((b : ℂ) ^ 2 * timeR r t + 2 * (b : ℂ) * timeRDeriv1 r t + timeRDeriv2 r t +
    (b : ℂ) * (c : ℂ) * timeU r (2 / 3) t - (c : ℂ) * timeUDeriv r (2 / 3) t +
    (c : ℂ) ^ 2 * timeU r (4 / 3) t)

/-- Definitional unfolding of `relaxationOneThirdDecompLiteral`. -/
lemma relaxationOneThirdDecompLiteral_def (μ b c : ℝ) (r : Fin 3 → ℂ) (t : ℝ) :
    relaxationOneThirdDecompLiteral μ b c r t =
      (μ : ℂ) * ((b : ℂ) ^ 2 * timeR r t + 2 * (b : ℂ) * timeRDeriv1 r t + timeRDeriv2 r t +
        (b : ℂ) * (c : ℂ) * timeU r (2 / 3) t - (c : ℂ) * timeUDeriv r (2 / 3) t +
        (c : ℂ) ^ 2 * timeU r (4 / 3) t) := rfl

/-- The difference between `relaxationOneThirdDecompLiteral` and `relaxationOneThirdMR` is
$2 \mu b c\,U_{2/3}(t)$. -/
theorem relaxationOneThirdDecompLiteral_sub_MR (μ b c : ℝ) (r : Fin 3 → ℂ) (t : ℝ) :
    relaxationOneThirdDecompLiteral μ b c r t - relaxationOneThirdMR μ b c r t =
      2 * (μ : ℂ) * (b : ℂ) * (c : ℂ) * timeU r (2 / 3) t := by
  rw [← relaxationOneThirdDecomp_eq_MR, relaxationOneThirdDecompLiteral_def,
    relaxationOneThirdDecomp_def]; ring

/-- Literal form of `\label{G_tercio_MR}` (line 471) with $\mathrm{E}_t(-4/3, r_k t)$ in the last
term in place of $\mathrm{E}_t(-4/3, r_k)$. -/
noncomputable def relaxationOneThirdMRLiteral (μ b c : ℝ) (r : Fin 3 → ℂ) (t : ℝ) : ℂ :=
  (μ : ℂ) * ∑ k : Fin 3, alphaCoeff r k *
    (((b : ℂ) + r k) * (((b : ℂ) + r k) * Complex.exp (r k * (t : ℂ)) -
      (c : ℂ) * millerRoss t (-(2 : ℂ) / 3) (r k)) +
    (c : ℂ) ^ 2 * millerRoss t (-(4 : ℂ) / 3) (r k * (t : ℂ)))

/-- Definitional unfolding of `relaxationOneThirdMRLiteral`. -/
lemma relaxationOneThirdMRLiteral_def (μ b c : ℝ) (r : Fin 3 → ℂ) (t : ℝ) :
    relaxationOneThirdMRLiteral μ b c r t =
      (μ : ℂ) * ∑ k : Fin 3, alphaCoeff r k *
        (((b : ℂ) + r k) * (((b : ℂ) + r k) * Complex.exp (r k * (t : ℂ)) -
          (c : ℂ) * millerRoss t (-(2 : ℂ) / 3) (r k)) +
        (c : ℂ) ^ 2 * millerRoss t (-(4 : ℂ) / 3) (r k * (t : ℂ))) := rfl

/-- Counterexample demonstrating that for any physical Andrade parameters $\mu \ne 0$, $\tau > 0$
with $b = 1/\tau$, $c = \Gamma(4/3)/\tau^{1/3}$ and the genuine Cardano roots `cubicRoot b c`,
there exists $t > 0$ where `relaxationOneThirdDecompLiteral` differs from `relaxationOneThirdMR`.
-/
theorem counterexample_g_one_third_decomp_sign {μ τ : ℝ} (hμ : μ ≠ 0) (hτ : 0 < τ) :
    let b := paramB τ
    let c := paramC τ (1 / 3)
    ∃ t > 0, relaxationOneThirdDecompLiteral μ b c (cubicRoot b c) t ≠
      relaxationOneThirdMR μ b c (cubicRoot b c) t := by
  let b : ℝ := paramB τ
  let c : ℝ := paramC τ (1 / 3)
  have hb : 0 < b := paramB_pos hτ
  have hc : 0 < c := paramC_pos hτ (by norm_num)
  by_contra h
  dsimp only at h
  push Not at h
  have hzero : ∀ t > 0, timeU (cubicRoot b c) (2 / 3) t = 0 := fun t ht ↦ by
    have hsub := relaxationOneThirdDecompLiteral_sub_MR μ b c (cubicRoot b c) t
    rw [h t ht, sub_self] at hsub
    have hcoeff_ne : 2 * (μ : ℂ) * (b : ℂ) * (c : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr hμ)) (Complex.ofReal_ne_zero.mpr hb.ne'))
        (Complex.ofReal_ne_zero.mpr hc.ne')
    exact mul_eq_zero.mp hsub.symm |>.resolve_left hcoeff_ne
  let s : ℝ := 1 + ∑ k : Fin 3, ‖cubicRoot b c k‖
  have hs_pos : 0 < s :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hr_lt : ∀ k : Fin 3, ‖cubicRoot b c k‖ < s := fun k ↦ by
    have hle : ‖cubicRoot b c k‖ ≤ ∑ j : Fin 3, ‖cubicRoot b c j‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
    dsimp only [s]; linarith
  have hlap1 : PaleyWiener.oneSidedLaplace (timeU (cubicRoot b c) (2 / 3)) (s : ℂ) = 0 := by
    rw [PaleyWiener.oneSidedLaplace_def]
    have hcongr : ∫ t in Ioi (0 : ℝ),
        Complex.exp (-(s : ℂ) * (t : ℂ)) * timeU (cubicRoot b c) (2 / 3) t =
        ∫ _ in Ioi (0 : ℝ), (0 : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by rw [hzero t ht, mul_zero]
    rw [hcongr, integral_zero]
  have hlap2 := oneSidedLaplace_timeU hb hc (ν := (2 : ℂ) / 3) (by norm_num) hs_pos hr_lt
  rw [hlap1, laplaceU_def] at hlap2
  have hs_cpow_ne : (s : ℂ) ^ ((2 : ℂ) / 3) ≠ 0 := fun h0 ↦ by
    have : ‖(s : ℂ) ^ ((2 : ℂ) / 3)‖ = 0 := by rw [h0, norm_zero]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hs_pos] at this
    exact (Real.rpow_pos_of_pos hs_pos _).ne' this
  have hp_ne : cubicPolyP b c (s : ℂ) ≠ 0 := by
    rw [cubicPolyP_eq_add_cubes]
    exact_mod_cast (by positivity : 0 < (b + s) ^ 3 + c ^ 3 * s ^ 2).ne'
  exact div_ne_zero hs_cpow_ne hp_ne hlap2.symm

/-- Asymptotic expansion of $t^{-2/3} (G_{1/3}^{\mathrm{MR,lit}}(t) - G_{1/3}^{\mathrm{MR}}(t))$
as $t \to 0^+$ for any pairwise distinct roots $r$: its limit is
$-\mu c^2 / \Gamma(5/3)$. -/
theorem tendsto_MRLiteral_sub_MR (μ b c : ℝ) {r : Fin 3 → ℂ} (hr : Function.Injective r) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (-(2 : ℂ) / 3) *
        (relaxationOneThirdMRLiteral μ b c r t - relaxationOneThirdMR μ b c r t))
      (𝓝[>] 0) (𝓝 (-(μ : ℂ) * (c : ℂ) ^ 2 * (Complex.Gamma ((5 : ℂ) / 3))⁻¹)) := by
  let term : Fin 3 → ℝ → ℂ := fun k t ↦ alphaCoeff r k * r k ^ 2 *
    ((t : ℂ) ^ 2 * Complex.mittagLeffler 1 (5 / 3) (r k * (t : ℂ) ^ 2) -
      Complex.mittagLeffler 1 (5 / 3) (r k * (t : ℂ)))
  let g : ℝ → ℂ := fun t ↦ (μ : ℂ) * (c : ℂ) ^ 2 * ∑ k : Fin 3, term k t
  have hml_cont : ∀ p : ℝ → ℂ, Continuous p →
      Continuous fun t : ℝ ↦ Complex.mittagLeffler 1 (5 / 3) (p t) := fun _ hp ↦
    (Complex.differentiable_mittagLeffler (by simp) (5 / 3)).continuous.comp hp
  have hterm_cont : ∀ k : Fin 3, Continuous (term k) := fun k ↦
    continuous_const.mul
      (((Complex.continuous_ofReal.pow 2).mul
        (hml_cont _ (continuous_const.mul (Complex.continuous_ofReal.pow 2)))).sub
        (hml_cont _ (continuous_const.mul Complex.continuous_ofReal)))
  have hg_cont : Continuous g := by
    have hsum : (fun t : ℝ ↦ ∑ k : Fin 3, term k t) =
        fun t : ℝ ↦ (term 0 t + term 1 t) + term 2 t := by
      ext t; exact Fin.sum_univ_three _
    have hsum_cont : Continuous fun t : ℝ ↦ ∑ k : Fin 3, term k t := by
      rw [hsum]; exact ((hterm_cont 0).add (hterm_cont 1)).add (hterm_cont 2)
    exact continuous_const.mul hsum_cont
  have hg0 : g 0 = -(μ : ℂ) * (c : ℂ) ^ 2 * (Complex.Gamma ((5 : ℂ) / 3))⁻¹ := by
    have hsum1 := sum_alphaCoeff_mul_sq_eq_one hr
    have ht0 : ∀ k : Fin 3, term k 0 =
        alphaCoeff r k * r k ^ 2 * (-(Complex.Gamma ((5 : ℂ) / 3))⁻¹) := fun k ↦ by
      dsimp only [term]
      rw [Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero, zero_mul,
        Complex.mittagLeffler_zero, zero_sub]
    dsimp only [g]
    simp_rw [ht0, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, hsum1, one_mul]
    ring
  have hlim : Tendsto g (𝓝[>] 0)
      (𝓝 (-(μ : ℂ) * (c : ℂ) ^ 2 * (Complex.Gamma ((5 : ℂ) / 3))⁻¹)) := by
    rw [← hg0]; exact hg_cont.continuousAt.tendsto.mono_left inf_le_left
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hdiff : relaxationOneThirdMRLiteral μ b c r t - relaxationOneThirdMR μ b c r t =
      (μ : ℂ) * (c : ℂ) ^ 2 * ∑ k : Fin 3, alphaCoeff r k *
        (millerRoss t (-(4 : ℂ) / 3) (r k * (t : ℂ)) - millerRoss t (-(4 : ℂ) / 3) (r k)) := by
    rw [relaxationOneThirdMRLiteral_def, relaxationOneThirdMR_def]
    simp only [Fin.sum_univ_three]; ring
  have hml_exp : ∀ a : ℂ,
      millerRoss t (-(4 : ℂ) / 3) a =
        (t : ℂ) ^ (-(4 : ℂ) / 3) * (Complex.Gamma (-(1 : ℂ) / 3))⁻¹ +
          a * (t : ℂ) ^ (-(1 : ℂ) / 3) * (Complex.Gamma ((2 : ℂ) / 3))⁻¹ +
          a ^ 2 * (t : ℂ) ^ ((2 : ℂ) / 3) * Complex.mittagLeffler 1 (5 / 3) (a * (t : ℂ)) :=
    fun a ↦ by
      have h := millerRoss_neg_shift2 (ν := (4 : ℂ) / 3) (by norm_num) (by norm_num)
        (by norm_num) a ht.le
      rw [show -((4 : ℂ) / 3) = -(4 : ℂ) / 3 by ring,
        show -(4 : ℂ) / 3 + 1 = -(1 : ℂ) / 3 by norm_num,
        show (1 : ℂ) - 4 / 3 = -(1 : ℂ) / 3 by norm_num,
        show (2 : ℂ) - 4 / 3 = (2 : ℂ) / 3 by norm_num] at h
      rw [h, millerRoss_def, show (2 : ℂ) / 3 + 1 = 5 / 3 by norm_num]
      ring
  have hpow : (t : ℂ) ^ (-(2 : ℂ) / 3) * (t : ℂ) ^ ((2 : ℂ) / 3) = 1 := by
    rw [← Complex.cpow_add _ _ ht_ne, show -(2 : ℂ) / 3 + 2 / 3 = 0 by norm_num, Complex.cpow_zero]
  have hterm : ∀ k : Fin 3,
      alphaCoeff r k * (millerRoss t (-(4 : ℂ) / 3) (r k * (t : ℂ)) -
        millerRoss t (-(4 : ℂ) / 3) (r k)) =
      alphaCoeff r k * r k * (((t : ℂ) - 1) * (t : ℂ) ^ (-(1 : ℂ) / 3) *
        (Complex.Gamma ((2 : ℂ) / 3))⁻¹) +
      alphaCoeff r k * r k ^ 2 * ((t : ℂ) ^ ((2 : ℂ) / 3) *
        ((t : ℂ) ^ 2 * Complex.mittagLeffler 1 (5 / 3) (r k * (t : ℂ) ^ 2) -
          Complex.mittagLeffler 1 (5 / 3) (r k * (t : ℂ)))) := fun k ↦ by
    rw [hml_exp (r k * (t : ℂ)), hml_exp (r k)]
    rw [show r k * (t : ℂ) * (t : ℂ) = r k * (t : ℂ) ^ 2 by ring]
    ring
  rw [hdiff]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_alphaCoeff_mul_eq_zero hr,
    zero_mul, zero_add]
  dsimp only [g, term]
  rw [← mul_assoc ((t : ℂ) ^ (-(2 : ℂ) / 3)),
    mul_comm ((t : ℂ) ^ (-(2 : ℂ) / 3)) ((μ : ℂ) * (c : ℂ) ^ 2),
    mul_assoc ((μ : ℂ) * (c : ℂ) ^ 2)]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc alphaCoeff r k * r k ^ 2 *
        ((t : ℂ) ^ 2 * Complex.mittagLeffler 1 (5 / 3) (r k * (t : ℂ) ^ 2) -
          Complex.mittagLeffler 1 (5 / 3) (r k * (t : ℂ)))
      = alphaCoeff r k * r k ^ 2 *
          (((t : ℂ) ^ (-(2 : ℂ) / 3) * (t : ℂ) ^ ((2 : ℂ) / 3)) *
            ((t : ℂ) ^ 2 * Complex.mittagLeffler 1 (5 / 3) (r k * (t : ℂ) ^ 2) -
              Complex.mittagLeffler 1 (5 / 3) (r k * (t : ℂ)))) := by rw [hpow, one_mul]
    _ = (t : ℂ) ^ (-(2 : ℂ) / 3) * (alphaCoeff r k * r k ^ 2 *
          ((t : ℂ) ^ ((2 : ℂ) / 3) *
            ((t : ℂ) ^ 2 * Complex.mittagLeffler 1 (5 / 3) (r k * (t : ℂ) ^ 2) -
              Complex.mittagLeffler 1 (5 / 3) (r k * (t : ℂ))))) := by ring

/-- Counterexample demonstrating that at $t = 2$, $a = 1$, the extra factor of $t$ in the second
argument of $\mathrm{E}_t(-4/3, a t)$ changes its value, and for any physical Andrade parameters
$\mu \ne 0$, $\tau > 0$ ($b = 1/\tau$, $c = \Gamma(4/3)/\tau^{1/3}$) on the genuine Cardano roots
`cubicRoot b c`, there exists $t > 0$ where `relaxationOneThirdMRLiteral` differs from
`relaxationOneThirdP`. -/
theorem counterexample_G_tercio_MR_arg {μ τ : ℝ} (hμ : μ ≠ 0) (hτ : 0 < τ) :
    let b := paramB τ
    let c := paramC τ (1 / 3)
    millerRoss 2 (-(4 : ℂ) / 3) ((1 : ℂ) * (2 : ℝ)) ≠ millerRoss 2 (-(4 : ℂ) / 3) 1 ∧
      ∃ t > 0, relaxationOneThirdMRLiteral μ b c (cubicRoot b c) t ≠
        relaxationOneThirdP μ b c (cubicRoot b c) t := by
  have hml_lt : Real.mittagLeffler 1 (-1 / 3) 2 < Real.mittagLeffler 1 (-1 / 3) 4 := by
    have hshift2 := Real.mul_mittagLeffler_add_left zero_lt_one (-1 / 3) 2
    have hshift4 := Real.mul_mittagLeffler_add_left zero_lt_one (-1 / 3) 4
    rw [show (1 : ℝ) + (-1 / 3) = 2 / 3 by ring] at hshift2 hshift4
    have hpos2 : 0 < Real.mittagLeffler 1 (2 / 3) 2 :=
      Real.mittagLeffler_pos zero_lt_one (by norm_num) (by norm_num)
    have hle24 : Real.mittagLeffler 1 (2 / 3) 2 ≤ Real.mittagLeffler 1 (2 / 3) 4 :=
      hasSum_le (fun n ↦ div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
        (Real.Gamma_pos_of_pos (by positivity)).le)
        (Real.hasSum_mittagLeffler zero_lt_one (2 / 3) 2)
        (Real.hasSum_mittagLeffler zero_lt_one (2 / 3) 4)
    linarith
  have h2_cpow_ne : ((2 : ℝ) : ℂ) ^ (-(4 : ℂ) / 3) ≠ 0 := fun h0 ↦ by
    have : ‖((2 : ℝ) : ℂ) ^ (-(4 : ℂ) / 3)‖ = 0 := by rw [h0, norm_zero]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos two_pos] at this
    exact (Real.rpow_pos_of_pos two_pos _).ne' this
  have hml_eval : ∀ (x : ℝ) (z : ℂ), z = (x : ℂ) →
      Complex.mittagLeffler 1 (-(4 : ℂ) / 3 + 1) z = (Real.mittagLeffler 1 (-1 / 3) x : ℂ) :=
    fun x z hz ↦ by rw [hz, Complex.ofReal_mittagLeffler]; congr 2; norm_num
  have hpart1 : millerRoss 2 (-(4 : ℂ) / 3) ((1 : ℂ) * (2 : ℝ)) ≠
      millerRoss 2 (-(4 : ℂ) / 3) 1 := fun heq ↦ by
    rw [millerRoss_def, millerRoss_def] at heq
    have hcancel := mul_left_cancel₀ h2_cpow_ne heq
    rw [hml_eval 4 _ (by norm_num), hml_eval 2 _ (by norm_num), Complex.ofReal_inj] at hcancel
    exact hml_lt.ne' hcancel
  refine ⟨hpart1, ?_⟩
  let b : ℝ := paramB τ
  let c : ℝ := paramC τ (1 / 3)
  have hb : 0 < b := paramB_pos hτ
  have hc : 0 < c := paramC_pos hτ (by norm_num)
  have hlim := tendsto_MRLiteral_sub_MR μ b c (cubicRoot_injective hb hc)
  have hG_ne : Complex.Gamma ((5 : ℂ) / 3) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hlim_ne : -(μ : ℂ) * (c : ℂ) ^ 2 * (Complex.Gamma ((5 : ℂ) / 3))⁻¹ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hμ))
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc.ne'))) (inv_ne_zero hG_ne)
  have hev := (hlim.eventually_ne hlim_ne).and self_mem_nhdsWithin
  obtain ⟨t, ht_ne, ht_pos⟩ := hev.exists
  refine ⟨t, ht_pos, fun heq ↦ ht_ne ?_⟩
  rw [relaxationOneThirdP_eq_MR μ b c (cubicRoot_ne_zero hb hc) ht_pos] at heq
  rw [heq, sub_self, mul_zero]

end Papers.arxiv_2408_06369
