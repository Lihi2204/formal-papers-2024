module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Kothapalli, Tom Tirer, "Can Kernel
   Methods Explain How the Data Affects Neural Collapse?", arXiv:2406.02105 (v3),
   https://arxiv.org/abs/2406.02105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_02105.LimitingKernels
public import Papers.arxiv_2406_02105.GenericExpectations
public import Papers.arxiv_2406_02105.ReluKernels

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# 1D Error-Function NNGP and NTK Asymptotic Expansions

This module formalizes Appendix E (`app:thm:exp_nc_nngp_1d_erf` and `app:relative_nc1_ntk_erf`,
Eqs. (58)–(146)) of Vignesh Kothapalli and Tom Tirer, *"Can Kernel Methods Explain How the Data
Affects Neural Collapse?"* (`arXiv:2406.02105v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_02105.erf1DKernel` and `Papers.arxiv_2406_02105.erfRho`: 1D
  specialization of the zero-bias limiting $\mathrm{erf}$ NNGP kernel $Q_{GP-Erf}^{(1)}(x, x')$
  on `embedFinOne` and its radial scale factor $\rho(x, x')$, with exact sign-factored identities
  `erf1DKernel_eq_arcsin_of_mul_pos` and `erf1DKernel_eq_neg_arcsin_of_mul_neg`.
* `Papers.arxiv_2406_02105.arcsin_sub_id_bounds` and
  `Papers.arxiv_2406_02105.inv_one_add_sub_one_sub_bounds`: quantitative Taylor remainder bounds
  for $\arcsin(u) - u$ on $[0, 1/2]$ and $(1 + t)^{-1} - (1 - t)$ on $[0, \infty)$.
* `Papers.arxiv_2406_02105.erfApproxV1`, `Papers.arxiv_2406_02105.erfApproxV2`,
  `Papers.arxiv_2406_02105.erfApproxV3Unsign`, and `Papers.arxiv_2406_02105.erfApproxV3Signed`:
  $T(c)$ moment approximations for the 1D $\mathrm{erf}$ NNGP kernel, together with balanced-class
  trace simplifications (`erf_balanced_numerator_eq`, `erf_balanced_denominator_unsign_eq`,
  `erf_balanced_denominator_signed_eq`, and finite-sample `paperExpectedTraceWithin` /
  `paperExpectedTraceBetween` counterparts) and large-mean asymptotic expansions of
  `seltmanInvSqApprox`.
* `Papers.arxiv_2406_02105.ntkErf1DKernel`, `Papers.arxiv_2406_02105.erfKappa`,
  `Papers.arxiv_2406_02105.nngpDerivKernelErf_fin_one_zero`,
  `Papers.arxiv_2406_02105.ntkErf1DKernel_of_mul_pos`, and
  `Papers.arxiv_2406_02105.ntkErf1DKernel_of_mul_neg`: exact 1D $\mathrm{erf}$ NTK decomposition
  via $\kappa(x, x')$, together with `exists_erfKappa_sqrt_expansion_mismatch`.
* `Papers.arxiv_2406_02105.exists_erf_1d_witness`: concrete non-vacuity witness on $d_0 = 1$
  evaluating the 1D $\mathrm{erf}$ NNGP and NTK kernels and sign-corrected balanced trace
  expressions.

## Source correspondence

* Appendix E.1 (`app:thm:exp_nc_nngp_1d_erf`, Eqs. (58)–(100)): `erf1DKernel`, `erfRho`,
  `one_lt_erfRho`, `erfRho_self`, `erf1DKernel_eq_arcsin_of_mul_pos`,
  `erf1DKernel_eq_neg_arcsin_of_mul_neg`, `arcsin_sub_id_bounds`,
  `inv_one_add_sub_one_sub_bounds`, `erfApproxV1`, `erfApproxV2`, `erfApproxV3Unsign`,
  `erfApproxV3Signed`, `erf_balanced_numerator_eq`, `erf_balanced_denominator_unsign_eq`,
  `erf_balanced_denominator_signed_eq`, and the `seltmanInvSqApprox` asymptotic expansions.
* Appendix E.2 (`app:relative_nc1_ntk_erf`, Eqs. (101)–(146)): `ntkErf1DKernel`, `erfKappa`,
  `nngpDerivKernelErf_fin_one_zero`, `ntkErf1DKernel_of_mul_pos`, `ntkErf1DKernel_of_mul_neg`,
  `exists_erfKappa_sqrt_expansion_mismatch`.

## Formalization Notes

1. **Omitted sign in the cross-class $\mathrm{erf}$ NNGP kernel approximation (`arXiv:2406.02105v3`,
   Appendix E.1, `eq:app:Q_GP_Erf_cases` / Eq. (87) and Eqs. (93)–(98))**: In Eq. (65), for
   $c \ne c'$,
   $Q_{GP-Erf}^{(1)}(x^{c,i}, x^{c',j}) = -\frac{2}{\pi}\arcsin(1/\rho(x^{c,i}, x^{c',j})) < 0$.
   When substituting the expansion of $\mathbb{E}[1/\rho(x^{c,i}, x^{c',j})]$ (Eq. (86)) into the
   three-case summary in Eq. (87), the overall minus sign from Eq. (65) is omitted, giving
   $1 - \frac{T(c)+T(c')}{4\sigma_w^2} - \frac{T(c)T(c')}{16\sigma_w^4}$ instead of its negation.
   In the balanced-class denominator (Eqs. (93)–(98)), this yields
   $-\frac{1}{4}\left(\frac{T(1)-T(2)}{4\sigma_w^2}\right)^2 \le 0$
   (`erf_balanced_denominator_unsign_eq`, `erf_balanced_denominator_unsign_nonpos`), which vanishes
   when $T(1) = T(2)$ and is strictly negative whenever $T(1) \ne T(2)$ (including in the
   finite-sample trace formula, `exists_paperExpectedTraceBetween_erfApprox_unsign_neg`), whereas
   restoring the minus sign from Eq. (65) yields the positive leading denominator
   $1 - \frac{T(1)+T(2)}{4\sigma_w^2} - \frac{(T(1)+T(2))^2}{64\sigma_w^4}$
   (`erf_balanced_denominator_signed_eq`).
2. **Taylor expansion of $\kappa(x, x') = \sqrt{1 - u}$ near $u \approx 1$ (`arXiv:2406.02105v3`,
   Appendix E.2, Eqs. (113)–(115), Eqs. (125)–(128), and Eqs. (135)–(136))**: Writing
   $\kappa(x, x) = \sqrt{1 - u}$ with $u = 1 - \frac{1}{\sigma_w^2 x^4} - \frac{4}{x^2}$ and
   applying $\sqrt{1 - u} = 1 - \frac{1}{2}u + \xi_{h.o.t}$ yields
   $\frac{1}{2} + \frac{1}{2\sigma_w^2 x^4} + \frac{2}{x^2} + \xi_{h.o.t}$, which is always
   $\ge 1/2$ and approaches $1/2$ as $|x| \to \infty$ (`tendsto_erfKappa_paper_approx_atTop`),
   whereas under Assumption 1 ($|x|$ large) $u$ is near $1$ rather than $0$ and the true value
   $\kappa(x, x) = \sqrt{\frac{1}{\sigma_w^2 x^4} + \frac{4}{x^2}}$ tends to $0$ as $|x| \to \infty$
   (`tendsto_erfKappa_self_atTop`, concrete witness `exists_erfKappa_sqrt_expansion_mismatch`).
3. **Large-$|\mu_c|$ expansion of $(\mu_c^2 + \sigma_c^2)^{-1}$ (`arXiv:2406.02105v3`, Appendix E.1,
   Eq. (92) and Eq. (100))**: Replacing $\mu_c^2 + \sigma_c^2$ by $\mu_c^2$ in both terms of
   $T(c) = (\mu_c^2 + \sigma_c^2)^{-1} +
   (2\sigma_c^4 + 4\sigma_c^2 \mu_c^2)(\mu_c^2 + \sigma_c^2)^{-3}$
   writes $T(c) \approx \mu_c^{-2} + 4\sigma_c^2 \mu_c^{-4}$ (and $T(c)^2 \approx \mu_c^{-4} +
   8\sigma_c^2 \mu_c^{-6} + 16\sigma_c^4 \mu_c^{-8}$), whereas expanding
   $(\mu_c^2 + \sigma_c^2)^{-1} = \mu_c^{-2} - \sigma_c^2 \mu_c^{-4} + O(\mu_c^{-6})$ shifts the
   $O(\mu_c^{-4})$ coefficient from $4$ to $3$ (`seltmanInvSqApprox_sub_asymptotic`,
   `seltmanInvSqApprox_sq_sub_asymptotic`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace MatrixOrder NNReal Topology

noncomputable section

namespace Papers.arxiv_2406_02105

/-! ### Appendix E.1: 1D Error-Function NNGP Kernel Sign-Factorization -/

/-- Zero-bias 1D limiting $\mathrm{erf}$ NNGP kernel
$Q_{GP-Erf}^{(1)}(x, x')$ evaluated on `embedFinOne x` and `embedFinOne x'`. -/
def erf1DKernel (σ_w : ℝ) (x x' : ℝ) : ℝ :=
  nngpPostKernelErf σ_w 0 (embedFinOne x) (embedFinOne x')

theorem erf1DKernel_def (σ_w : ℝ) (x x' : ℝ) :
    erf1DKernel σ_w x x' = nngpPostKernelErf σ_w 0 (embedFinOne x) (embedFinOne x') :=
  rfl

theorem erf1DKernel_comm (σ_w : ℝ) (x x' : ℝ) :
    erf1DKernel σ_w x x' = erf1DKernel σ_w x' x :=
  nngpPostKernelErf_comm σ_w 0 (embedFinOne x) (embedFinOne x')

theorem abs_erf1DKernel_le_one (σ_w : ℝ) (x x' : ℝ) :
    |erf1DKernel σ_w x x'| ≤ 1 :=
  abs_nngpPostKernelErf_le_one σ_w 0 (embedFinOne x) (embedFinOne x')

theorem erf1DKernel_self_nonneg (σ_w : ℝ) (x : ℝ) :
    0 ≤ erf1DKernel σ_w x x :=
  nngpPostKernelErf_self_nonneg σ_w 0 (embedFinOne x)

/-- Radial scale factor
$\rho(x, x') = \sqrt{1 + \frac{1}{2\sigma_w^2 x^2}} \sqrt{1 + \frac{1}{2\sigma_w^2 (x')^2}}$
for the 1D zero-bias $\mathrm{erf}$ NNGP kernel. -/
def erfRho (σ_w x x' : ℝ) : ℝ :=
  Real.sqrt (1 + 1 / (2 * σ_w ^ 2 * x ^ 2)) * Real.sqrt (1 + 1 / (2 * σ_w ^ 2 * x' ^ 2))

theorem erfRho_def (σ_w x x' : ℝ) :
    erfRho σ_w x x' =
      Real.sqrt (1 + 1 / (2 * σ_w ^ 2 * x ^ 2)) * Real.sqrt (1 + 1 / (2 * σ_w ^ 2 * x' ^ 2)) :=
  rfl

theorem erfRho_comm (σ_w x x' : ℝ) :
    erfRho σ_w x x' = erfRho σ_w x' x := by
  rw [erfRho_def, erfRho_def, mul_comm]

theorem one_le_erfRho (σ_w x x' : ℝ) :
    1 ≤ erfRho σ_w x x' := by
  rw [erfRho_def]
  have h1 : 1 ≤ Real.sqrt (1 + 1 / (2 * σ_w ^ 2 * x ^ 2)) :=
    Real.one_le_sqrt.mpr (by linarith [show 0 ≤ 1 / (2 * σ_w ^ 2 * x ^ 2) by positivity])
  have h2 : 1 ≤ Real.sqrt (1 + 1 / (2 * σ_w ^ 2 * x' ^ 2)) :=
    Real.one_le_sqrt.mpr (by linarith [show 0 ≤ 1 / (2 * σ_w ^ 2 * x' ^ 2) by positivity])
  nlinarith

/-- Strict lower bound `1 < erfRho σ_w x x'` whenever $\sigma_w, x, x' \ne 0$. -/
theorem one_lt_erfRho {σ_w x x' : ℝ} (hσ : σ_w ≠ 0) (hx : x ≠ 0) (hx' : x' ≠ 0) :
    1 < erfRho σ_w x x' := by
  rw [erfRho_def]
  have hpos1 : 0 < 1 / (2 * σ_w ^ 2 * x ^ 2) := by positivity
  have hpos2 : 0 < 1 / (2 * σ_w ^ 2 * x' ^ 2) := by positivity
  have h1 : 1 < Real.sqrt (1 + 1 / (2 * σ_w ^ 2 * x ^ 2)) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 1 / (2 * σ_w ^ 2 * x ^ 2)) :=
        Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have h2 : 1 < Real.sqrt (1 + 1 / (2 * σ_w ^ 2 * x' ^ 2)) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 1 / (2 * σ_w ^ 2 * x' ^ 2)) :=
        Real.sqrt_lt_sqrt zero_le_one (by linarith)
  nlinarith

/-- Diagonal simplification $\rho(x, x) = 1 + \frac{1}{2\sigma_w^2 x^2}$. -/
theorem erfRho_self (σ_w x : ℝ) :
    erfRho σ_w x x = 1 + 1 / (2 * σ_w ^ 2 * x ^ 2) := by
  rw [erfRho_def]
  exact Real.mul_self_sqrt (by linarith [show 0 ≤ 1 / (2 * σ_w ^ 2 * x ^ 2) by positivity])

private lemma erf1DKernel_arcsin_arg_eq {σ_w x x' : ℝ}
    (hσ : σ_w ≠ 0) (hx : x ≠ 0) (hx' : x' ≠ 0) :
    2 * nngpPreKernel σ_w 0 (embedFinOne x) (embedFinOne x') /
        (Real.sqrt (1 + 2 * nngpPreKernel σ_w 0 (embedFinOne x) (embedFinOne x)) *
          Real.sqrt (1 + 2 * nngpPreKernel σ_w 0 (embedFinOne x') (embedFinOne x'))) =
      (x * x' / |x * x'|) * (1 / erfRho σ_w x x') := by
  simp only [nngpPreKernel_fin_one, embedFinOne_apply, zero_pow two_ne_zero, zero_add]
  have hfac1 :
      1 + 2 * (σ_w ^ 2 * (x * x)) =
        (2 * σ_w ^ 2 * x ^ 2) * (1 + 1 / (2 * σ_w ^ 2 * x ^ 2)) := by
    have hne : 2 * σ_w ^ 2 * x ^ 2 ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hfac2 :
      1 + 2 * (σ_w ^ 2 * (x' * x')) =
        (2 * σ_w ^ 2 * x' ^ 2) * (1 + 1 / (2 * σ_w ^ 2 * x' ^ 2)) := by
    have hne : 2 * σ_w ^ 2 * x' ^ 2 ≠ 0 := by positivity
    field_simp [hne]
    ring
  have hsqrt1 :
      Real.sqrt (1 + 2 * (σ_w ^ 2 * (x * x))) =
        Real.sqrt (2 * σ_w ^ 2 * x ^ 2) * Real.sqrt (1 + 1 / (2 * σ_w ^ 2 * x ^ 2)) := by
    rw [hfac1, Real.sqrt_mul (by positivity)]
  have hsqrt2 :
      Real.sqrt (1 + 2 * (σ_w ^ 2 * (x' * x'))) =
        Real.sqrt (2 * σ_w ^ 2 * x' ^ 2) * Real.sqrt (1 + 1 / (2 * σ_w ^ 2 * x' ^ 2)) := by
    rw [hfac2, Real.sqrt_mul (by positivity)]
  have hprod :
      Real.sqrt (2 * σ_w ^ 2 * x ^ 2) * Real.sqrt (2 * σ_w ^ 2 * x' ^ 2) =
        2 * σ_w ^ 2 * |x * x'| := by
    rw [← Real.sqrt_mul (by positivity)]
    have hsq :
        (2 * σ_w ^ 2 * x ^ 2) * (2 * σ_w ^ 2 * x' ^ 2) = (2 * σ_w ^ 2 * |x * x'|) ^ 2 := by
      have habs : |x * x'| ^ 2 = (x * x') ^ 2 := sq_abs (x * x')
      calc
        (2 * σ_w ^ 2 * x ^ 2) * (2 * σ_w ^ 2 * x' ^ 2)
          = 4 * σ_w ^ 4 * (x * x') ^ 2 := by ring
        _ = 4 * σ_w ^ 4 * |x * x'| ^ 2 := by rw [habs]
        _ = (2 * σ_w ^ 2 * |x * x'|) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hsqrt1, hsqrt2]
  have hden :
      (Real.sqrt (2 * σ_w ^ 2 * x ^ 2) * Real.sqrt (1 + 1 / (2 * σ_w ^ 2 * x ^ 2))) *
        (Real.sqrt (2 * σ_w ^ 2 * x' ^ 2) * Real.sqrt (1 + 1 / (2 * σ_w ^ 2 * x' ^ 2))) =
        (2 * σ_w ^ 2 * |x * x'|) * erfRho σ_w x x' := by
    rw [← hprod, erfRho_def]
    ring
  rw [hden]
  have hσ2 : σ_w ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have habs_ne : |x * x'| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero hx hx')
  have hrho_ne : erfRho σ_w x x' ≠ 0 := (zero_lt_one.trans_le (one_le_erfRho σ_w x x')).ne'
  field_simp [hσ2, habs_ne, hrho_ne]

/-- Same-sign 1D $\mathrm{erf}$ NNGP kernel identity: for $\sigma_w \ne 0$ and $x x' > 0$,
$Q_{GP-Erf}^{(1)}(x, x') = \frac{2}{\pi} \arcsin(1 / \rho(x, x'))$. -/
theorem erf1DKernel_eq_arcsin_of_mul_pos {σ_w x x' : ℝ}
    (hσ : σ_w ≠ 0) (hxx' : 0 < x * x') :
    erf1DKernel σ_w x x' = (2 / Real.pi) * Real.arcsin (1 / erfRho σ_w x x') := by
  have hx : x ≠ 0 := left_ne_zero_of_mul hxx'.ne'
  have hx' : x' ≠ 0 := right_ne_zero_of_mul hxx'.ne'
  rw [erf1DKernel_def, nngpPostKernelErf_eq_arcsin, erf1DKernel_arcsin_arg_eq hσ hx hx',
    abs_of_pos hxx', div_self hxx'.ne', one_mul]

/-- Opposite-sign 1D $\mathrm{erf}$ NNGP kernel identity: for $\sigma_w \ne 0$ and $x x' < 0$,
$Q_{GP-Erf}^{(1)}(x, x') = -\frac{2}{\pi} \arcsin(1 / \rho(x, x'))$. -/
theorem erf1DKernel_eq_neg_arcsin_of_mul_neg {σ_w x x' : ℝ}
    (hσ : σ_w ≠ 0) (hxx' : x * x' < 0) :
    erf1DKernel σ_w x x' = -(2 / Real.pi) * Real.arcsin (1 / erfRho σ_w x x') := by
  have hx : x ≠ 0 := left_ne_zero_of_mul hxx'.ne
  have hx' : x' ≠ 0 := right_ne_zero_of_mul hxx'.ne
  have hneg : x * x' / |x * x'| = -1 := by
    rw [abs_of_neg hxx', div_neg, div_self hxx'.ne]
  rw [erf1DKernel_def, nngpPostKernelErf_eq_arcsin, erf1DKernel_arcsin_arg_eq hσ hx hx',
    hneg, neg_one_mul, Real.arcsin_neg]
  ring

/-! ### Taylor Remainder Bounds and $T(c)$ Algebraic Expansions -/

/-- Quantitative Taylor remainder bounds for $\arcsin(u) - u$ on $[0, 1/2]$:
$0 \le \arcsin(u) - u \le u^3$. -/
theorem arcsin_sub_id_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    0 ≤ Real.arcsin u - u ∧ Real.arcsin u - u ≤ u ^ 3 := by
  let D : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
  have hD : Convex ℝ D := convex_Icc 0 (1 / 2)
  have hint_eq : interior D = Set.Ioo (0 : ℝ) (1 / 2) := interior_Icc
  have huD : u ∈ D := ⟨hu0, hu1⟩
  have h0D : (0 : ℝ) ∈ D := ⟨le_rfl, by norm_num⟩
  have hf_cont : ContinuousOn (fun t : ℝ => Real.arcsin t - t) D :=
    (Real.continuous_arcsin.sub continuous_id).continuousOn
  have hf_deriv :
      ∀ t ∈ interior D,
        HasDerivWithinAt (fun t : ℝ => Real.arcsin t - t)
          (1 / Real.sqrt (1 - t ^ 2) - 1) (interior D) t := by
    intro t ht
    rw [hint_eq] at ht
    exact ((Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])).sub
      (hasDerivAt_id t)).hasDerivWithinAt
  have hf_nonneg : ∀ t ∈ interior D, 0 ≤ 1 / Real.sqrt (1 - t ^ 2) - 1 := by
    intro t ht
    rw [hint_eq] at ht
    have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have h2 : 1 - t ^ 2 ≤ 1 := by nlinarith [ht.1]
    have hs_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1
    have hs_le : Real.sqrt (1 - t ^ 2) ≤ 1 := Real.sqrt_le_one.mpr h2
    have hinv : 1 ≤ 1 / Real.sqrt (1 - t ^ 2) := (one_le_div hs_pos).mpr hs_le
    linarith
  have hf_mono : MonotoneOn (fun t : ℝ => Real.arcsin t - t) D :=
    monotoneOn_of_hasDerivWithinAt_nonneg hD hf_cont hf_deriv hf_nonneg
  have hlow : 0 ≤ Real.arcsin u - u := by
    have h := hf_mono h0D huD hu0
    simpa using h
  have hg_cont : ContinuousOn (fun t : ℝ => t + t ^ 3 - Real.arcsin t) D :=
    ((continuous_id.add (continuous_id.pow 3)).sub Real.continuous_arcsin).continuousOn
  have hg_deriv :
      ∀ t ∈ interior D,
        HasDerivWithinAt (fun t : ℝ => t + t ^ 3 - Real.arcsin t)
          (1 + 3 * t ^ 2 - 1 / Real.sqrt (1 - t ^ 2)) (interior D) t := by
    intro t ht
    rw [hint_eq] at ht
    have hpow : HasDerivAt (fun x : ℝ => x ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    exact (((hasDerivAt_id t).add hpow).sub
      (Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2]))).hasDerivWithinAt
  have hg_nonneg : ∀ t ∈ interior D, 0 ≤ 1 + 3 * t ^ 2 - 1 / Real.sqrt (1 - t ^ 2) := by
    intro t ht
    rw [hint_eq] at ht
    have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hs_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1
    have hs_sq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1.le
    have hpoly : 1 ≤ (1 + 3 * t ^ 2) ^ 2 * (1 - t ^ 2) := by
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have ht4_nn : 0 ≤ t ^ 4 := by positivity
      have ht2_le : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
      have ht4 : t ^ 4 ≤ (1 / 4) * t ^ 2 := by nlinarith
      have ht6 : t ^ 6 ≤ (1 / 4) * t ^ 4 := by nlinarith
      linarith [show (1 + 3 * t ^ 2) ^ 2 * (1 - t ^ 2) =
        1 + 5 * t ^ 2 + 3 * t ^ 4 - 9 * t ^ 6 by ring]
    have hprod_sq : 1 ^ 2 ≤ ((1 + 3 * t ^ 2) * Real.sqrt (1 - t ^ 2)) ^ 2 := by
      calc
        1 ^ 2 = 1 := one_pow 2
        _ ≤ (1 + 3 * t ^ 2) ^ 2 * (1 - t ^ 2) := hpoly
        _ = (1 + 3 * t ^ 2) ^ 2 * Real.sqrt (1 - t ^ 2) ^ 2 := by rw [hs_sq]
        _ = ((1 + 3 * t ^ 2) * Real.sqrt (1 - t ^ 2)) ^ 2 := by ring
    have hprod : 1 ≤ (1 + 3 * t ^ 2) * Real.sqrt (1 - t ^ 2) := by
      nlinarith [show 0 < (1 + 3 * t ^ 2) * Real.sqrt (1 - t ^ 2) by positivity]
    have hdiv : 1 / Real.sqrt (1 - t ^ 2) ≤ 1 + 3 * t ^ 2 :=
      (div_le_iff₀ hs_pos).mpr hprod
    linarith
  have hg_mono : MonotoneOn (fun t : ℝ => t + t ^ 3 - Real.arcsin t) D :=
    monotoneOn_of_hasDerivWithinAt_nonneg hD hg_cont hg_deriv hg_nonneg
  have hhigh : Real.arcsin u - u ≤ u ^ 3 := by
    have h := hg_mono h0D huD hu0
    simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.arcsin_zero, sub_self] at h
    linarith
  exact ⟨hlow, hhigh⟩

/-- Exact remainder identity for $(1 + t)^{-1} - (1 - t)$ when $t \ge 0$. -/
theorem inv_one_add_sub_one_sub_eq {t : ℝ} (ht : 0 ≤ t) :
    (1 + t)⁻¹ - (1 - t) = t ^ 2 / (1 + t) := by
  have hne : 1 + t ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Quadratic remainder bounds for $(1 + t)^{-1} - (1 - t)$ on $[0, \infty)$:
$0 \le (1 + t)^{-1} - (1 - t) \le t^2$. -/
theorem inv_one_add_sub_one_sub_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (1 + t)⁻¹ - (1 - t) ∧ (1 + t)⁻¹ - (1 - t) ≤ t ^ 2 := by
  rw [inv_one_add_sub_one_sub_eq ht]
  have h1 : 1 ≤ 1 + t := by linarith
  have hpos : 0 < 1 + t := by linarith
  exact ⟨div_nonneg (sq_nonneg t) hpos.le, div_le_self (sq_nonneg t) h1⟩

/-- First-case $T(c)$ approximation $1 - \frac{T}{2\sigma_w^2}$ for the diagonal 1D
$\mathrm{erf}$ NNGP kernel expectation. -/
def erfApproxV1 (σ_w T : ℝ) : ℝ :=
  1 - T / (2 * σ_w ^ 2)

theorem erfApproxV1_def (σ_w T : ℝ) :
    erfApproxV1 σ_w T = 1 - T / (2 * σ_w ^ 2) :=
  rfl

/-- Second-case $T(c)$ approximation $1 - \frac{T}{2\sigma_w^2} - \frac{T^2}{16\sigma_w^4}$
for the off-diagonal within-class 1D $\mathrm{erf}$ NNGP kernel expectation. -/
def erfApproxV2 (σ_w T : ℝ) : ℝ :=
  1 - T / (2 * σ_w ^ 2) - T ^ 2 / (16 * σ_w ^ 4)

theorem erfApproxV2_def (σ_w T : ℝ) :
    erfApproxV2 σ_w T = 1 - T / (2 * σ_w ^ 2) - T ^ 2 / (16 * σ_w ^ 4) :=
  rfl

/-- Unsigned third-case $T(c)$ expression
$1 - \frac{T_1 + T_2}{4\sigma_w^2} - \frac{T_1 T_2}{16\sigma_w^4}$. -/
def erfApproxV3Unsign (σ_w T₁ T₂ : ℝ) : ℝ :=
  1 - (T₁ + T₂) / (4 * σ_w ^ 2) - (T₁ * T₂) / (16 * σ_w ^ 4)

theorem erfApproxV3Unsign_def (σ_w T₁ T₂ : ℝ) :
    erfApproxV3Unsign σ_w T₁ T₂ = 1 - (T₁ + T₂) / (4 * σ_w ^ 2) - (T₁ * T₂) / (16 * σ_w ^ 4) :=
  rfl

/-- Sign-corrected third-case $T(c)$ approximation
$-\left(1 - \frac{T_1 + T_2}{4\sigma_w^2} - \frac{T_1 T_2}{16\sigma_w^4}\right)$
for opposite-sign classes. -/
def erfApproxV3Signed (σ_w T₁ T₂ : ℝ) : ℝ :=
  -erfApproxV3Unsign σ_w T₁ T₂

theorem erfApproxV3Signed_def (σ_w T₁ T₂ : ℝ) :
    erfApproxV3Signed σ_w T₁ T₂ = -erfApproxV3Unsign σ_w T₁ T₂ :=
  rfl

/-- Balanced-class leading within-class trace numerator
$\sum_{c=0}^1 \frac{V_1(c) - V_2(c)}{2} = \frac{T_0^2 + T_1^2}{32\sigma_w^4}$. -/
theorem erf_balanced_numerator_eq (σ_w : ℝ) (T : Fin 2 → ℝ) :
    (∑ c : Fin 2, (erfApproxV1 σ_w (T c) - erfApproxV2 σ_w (T c)) / 2) =
      (T 0 ^ 2 + T 1 ^ 2) / (32 * σ_w ^ 4) := by
  rw [Fin.sum_univ_two]
  simp only [erfApproxV1_def, erfApproxV2_def]
  ring

private lemma cast_totalSamples_balanced (m : ℕ) :
    (totalSamples ![m, m] : ℝ) = 2 * (m : ℝ) := by
  rw [totalSamples_succ, totalSamples_succ, totalSamples_zero]
  simp [two_mul]

private lemma paperExpectedTraceWithin_balanced {m : ℕ} (hm : 0 < m)
    (V₁ V₂ : Fin 2 → ℝ) :
    paperExpectedTraceWithin ![m, m] V₁ V₂ =
      (((m : ℝ) - 1) / (2 * (m : ℝ))) * ((V₁ 0 - V₂ 0) + (V₁ 1 - V₂ 1)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [paperExpectedTraceWithin_def, Fin.sum_univ_two, cast_totalSamples_balanced]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hm_ne]
  ring

private lemma paperExpectedTraceBetween_balanced {m : ℕ} (hm : 0 < m)
    (V₁ V₂ : Fin 2 → ℝ) (V₃ : ℝ) :
    paperExpectedTraceBetween ![m, m] V₁ V₂ V₃ =
      (((m : ℝ) - 1) / (4 * (m : ℝ))) * (V₂ 0 + V₂ 1) +
        (1 / (4 * (m : ℝ))) * (V₁ 0 + V₁ 1) - (1 / 2) * V₃ := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [paperExpectedTraceBetween_def, Fin.sum_univ_two, cast_totalSamples_balanced]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hm_ne]
  ring

/-- Exact finite-sample `paperExpectedTraceWithin` evaluation on balanced classes `![m, m]`
(`0 < m`) for `erfApproxV1` and `erfApproxV2`. -/
theorem paperExpectedTraceWithin_erfApprox_balanced {m : ℕ} (hm : 0 < m)
    (σ_w : ℝ) (T : Fin 2 → ℝ) :
    paperExpectedTraceWithin ![m, m]
        (fun c => erfApproxV1 σ_w (T c)) (fun c => erfApproxV2 σ_w (T c)) =
      (((m : ℝ) - 1) / (m : ℝ)) * ((T 0 ^ 2 + T 1 ^ 2) / (32 * σ_w ^ 4)) := by
  rw [paperExpectedTraceWithin_balanced hm]
  simp only [erfApproxV1_def, erfApproxV2_def]
  ring

/-- Balanced-class leading between-class trace denominator using the unsigned cross-class
expression `erfApproxV3Unsign`, simplifying to $-\frac{(T_0 - T_1)^2}{64\sigma_w^4} \le 0$. -/
theorem erf_balanced_denominator_unsign_eq (σ_w : ℝ) (T : Fin 2 → ℝ) :
    (erfApproxV2 σ_w (T 0) + erfApproxV2 σ_w (T 1) -
        2 * erfApproxV3Unsign σ_w (T 0) (T 1)) / 4 =
      -((T 0 - T 1) ^ 2) / (64 * σ_w ^ 4) := by
  simp only [erfApproxV2_def, erfApproxV3Unsign_def]
  ring

/-- The unsigned balanced-class between-class denominator is always nonpositive. -/
theorem erf_balanced_denominator_unsign_nonpos (σ_w : ℝ) (T : Fin 2 → ℝ) :
    (erfApproxV2 σ_w (T 0) + erfApproxV2 σ_w (T 1) -
        2 * erfApproxV3Unsign σ_w (T 0) (T 1)) / 4 ≤ 0 := by
  rw [erf_balanced_denominator_unsign_eq]
  have hnum : -((T 0 - T 1) ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
  exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)

/-- The unsigned balanced-class between-class denominator vanishes whenever `T 0 = T 1`. -/
theorem erf_balanced_denominator_unsign_eq_zero_of_eq (σ_w : ℝ) {T : Fin 2 → ℝ}
    (hT : T 0 = T 1) :
    (erfApproxV2 σ_w (T 0) + erfApproxV2 σ_w (T 1) -
        2 * erfApproxV3Unsign σ_w (T 0) (T 1)) / 4 = 0 := by
  rw [erf_balanced_denominator_unsign_eq, hT, sub_self]
  ring

/-- Balanced-class leading between-class trace denominator using the sign-corrected cross-class
expression `erfApproxV3Signed`, simplifying to
$1 - \frac{T_0 + T_1}{4\sigma_w^2} - \frac{(T_0 + T_1)^2}{64\sigma_w^4}$. -/
theorem erf_balanced_denominator_signed_eq (σ_w : ℝ) (T : Fin 2 → ℝ) :
    (erfApproxV2 σ_w (T 0) + erfApproxV2 σ_w (T 1) -
        2 * erfApproxV3Signed σ_w (T 0) (T 1)) / 4 =
      1 - (T 0 + T 1) / (4 * σ_w ^ 2) - (T 0 + T 1) ^ 2 / (64 * σ_w ^ 4) := by
  simp only [erfApproxV3Signed_def, erfApproxV2_def, erfApproxV3Unsign_def]
  ring

/-- Exact finite-sample `paperExpectedTraceBetween` evaluation on balanced classes `![m, m]`
(`0 < m`) for `erfApproxV3Unsign`. -/
theorem paperExpectedTraceBetween_erfApprox_unsign_balanced {m : ℕ} (hm : 0 < m)
    (σ_w : ℝ) (T : Fin 2 → ℝ) :
    paperExpectedTraceBetween ![m, m]
        (fun c => erfApproxV1 σ_w (T c)) (fun c => erfApproxV2 σ_w (T c))
        (erfApproxV3Unsign σ_w (T 0) (T 1)) =
      -((T 0 - T 1) ^ 2) / (64 * σ_w ^ 4) +
        (T 0 ^ 2 + T 1 ^ 2) / (64 * (m : ℝ) * σ_w ^ 4) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [paperExpectedTraceBetween_balanced hm]
  simp only [erfApproxV1_def, erfApproxV2_def, erfApproxV3Unsign_def]
  field_simp [hm_ne]
  ring

/-- Exact finite-sample `paperExpectedTraceBetween` evaluation on balanced classes `![m, m]`
(`0 < m`) for `erfApproxV3Signed`. -/
theorem paperExpectedTraceBetween_erfApprox_signed_balanced {m : ℕ} (hm : 0 < m)
    (σ_w : ℝ) (T : Fin 2 → ℝ) :
    paperExpectedTraceBetween ![m, m]
        (fun c => erfApproxV1 σ_w (T c)) (fun c => erfApproxV2 σ_w (T c))
        (erfApproxV3Signed σ_w (T 0) (T 1)) =
      1 - (T 0 + T 1) / (4 * σ_w ^ 2) - (T 0 + T 1) ^ 2 / (64 * σ_w ^ 4) +
        (T 0 ^ 2 + T 1 ^ 2) / (64 * (m : ℝ) * σ_w ^ 4) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [paperExpectedTraceBetween_balanced hm]
  simp only [erfApproxV3Signed_def, erfApproxV1_def, erfApproxV2_def, erfApproxV3Unsign_def]
  field_simp [hm_ne]
  ring

/-- Concrete finite-sample witness using `seltmanInvSqApprox` values under opposite-sign class
means (`μ = ![-2, 10]`, `σ = ![1 / 2, 1 / 2]`, `σ_w = 1`, `m = 4`) where `paperExpectedTraceBetween`
with the unsigned `erfApproxV3Unsign` is strictly negative while the sign-corrected
`erfApproxV3Signed` is strictly positive. -/
theorem exists_paperExpectedTraceBetween_erfApprox_unsign_neg :
    ∃ (μ σ : Fin 2 → ℝ),
      μ 0 < 0 ∧ 0 < μ 1 ∧ 0 < σ 0 ∧ 0 < σ 1 ∧
      let T : Fin 2 → ℝ := fun c => seltmanInvSqApprox (μ c) (σ c)
      paperExpectedTraceBetween ![4, 4]
        (fun c => erfApproxV1 1 (T c)) (fun c => erfApproxV2 1 (T c))
        (erfApproxV3Unsign 1 (T 0) (T 1)) < 0 ∧
      0 < paperExpectedTraceBetween ![4, 4]
        (fun c => erfApproxV1 1 (T c)) (fun c => erfApproxV2 1 (T c))
        (erfApproxV3Signed 1 (T 0) (T 1)) := by
  refine ⟨![-2, 10], ![1 / 2, 1 / 2], by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only
  rw [paperExpectedTraceBetween_erfApprox_unsign_balanced (by norm_num : 0 < 4),
    paperExpectedTraceBetween_erfApprox_signed_balanced (by norm_num : 0 < 4)]
  simp only [seltmanInvSqApprox_def, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  norm_num

/-- Exact remainder identity for the large-$|\mu|$ expansion of `seltmanInvSqApprox μ σ` around
$\mu^{-2} + 3\sigma^2 \mu^{-4}$. -/
theorem seltmanInvSqApprox_sub_asymptotic {μ : ℝ} (hμ : μ ≠ 0) (σ : ℝ) :
    seltmanInvSqApprox μ σ - (1 / μ ^ 2 + 3 * σ ^ 2 / μ ^ 4) =
      -σ ^ 4 * (9 * μ ^ 4 + 10 * σ ^ 2 * μ ^ 2 + 3 * σ ^ 4) /
        (μ ^ 4 * (μ ^ 2 + σ ^ 2) ^ 3) := by
  have hden : μ ^ 2 + σ ^ 2 ≠ 0 := by positivity
  rw [seltmanInvSqApprox_def]
  field_simp [hμ, hden]
  ring

/-- Exact remainder identity comparing `seltmanInvSqApprox μ σ` with
$\mu^{-2} + 4\sigma^2 \mu^{-4}$, isolating the $-\sigma^2 \mu^{-4}$ contribution from
$(\mu^2 + \sigma^2)^{-1}$. -/
theorem seltmanInvSqApprox_sub_paper_asymptotic {μ : ℝ} (hμ : μ ≠ 0) (σ : ℝ) :
    seltmanInvSqApprox μ σ - (1 / μ ^ 2 + 4 * σ ^ 2 / μ ^ 4) =
      -σ ^ 2 * (μ ^ 6 + 12 * σ ^ 2 * μ ^ 4 + 13 * σ ^ 4 * μ ^ 2 + 4 * σ ^ 6) /
        (μ ^ 4 * (μ ^ 2 + σ ^ 2) ^ 3) := by
  have hden : μ ^ 2 + σ ^ 2 ≠ 0 := by positivity
  rw [seltmanInvSqApprox_def]
  field_simp [hμ, hden]
  ring

/-- Quantitative $O(\sigma^4 / \mu^6)$ remainder bound for `seltmanInvSqApprox μ σ` when
$\sigma^2 \le \mu^2$ and $\mu \ne 0$. -/
theorem abs_seltmanInvSqApprox_sub_asymptotic_le {μ σ : ℝ} (hμ : μ ≠ 0) (hσ : σ ^ 2 ≤ μ ^ 2) :
    |seltmanInvSqApprox μ σ - (1 / μ ^ 2 + 3 * σ ^ 2 / μ ^ 4)| ≤ 22 * σ ^ 4 / μ ^ 6 := by
  rw [seltmanInvSqApprox_sub_asymptotic hμ σ]
  have hnum_nonneg : 0 ≤ σ ^ 4 * (9 * μ ^ 4 + 10 * σ ^ 2 * μ ^ 2 + 3 * σ ^ 4) := by positivity
  have hden_pos : 0 < μ ^ 4 * (μ ^ 2 + σ ^ 2) ^ 3 := by positivity
  have habs :
      |-σ ^ 4 * (9 * μ ^ 4 + 10 * σ ^ 2 * μ ^ 2 + 3 * σ ^ 4) /
          (μ ^ 4 * (μ ^ 2 + σ ^ 2) ^ 3)| =
        σ ^ 4 * (9 * μ ^ 4 + 10 * σ ^ 2 * μ ^ 2 + 3 * σ ^ 4) /
          (μ ^ 4 * (μ ^ 2 + σ ^ 2) ^ 3) := by
    rw [abs_div, abs_of_pos hden_pos, show -σ ^ 4 * (9 * μ ^ 4 + 10 * σ ^ 2 * μ ^ 2 + 3 * σ ^ 4) =
      -(σ ^ 4 * (9 * μ ^ 4 + 10 * σ ^ 2 * μ ^ 2 + 3 * σ ^ 4)) by ring,
      abs_neg, abs_of_nonneg hnum_nonneg]
  rw [habs]
  have hnum_le :
      σ ^ 4 * (9 * μ ^ 4 + 10 * σ ^ 2 * μ ^ 2 + 3 * σ ^ 4) ≤ 22 * σ ^ 4 * μ ^ 4 := by
    have hinner : 9 * μ ^ 4 + 10 * σ ^ 2 * μ ^ 2 + 3 * σ ^ 4 ≤ 22 * μ ^ 4 := by
      have hμ2 : 0 ≤ μ ^ 2 := sq_nonneg μ
      have hσ2 : 0 ≤ σ ^ 2 := sq_nonneg σ
      nlinarith
    calc
      σ ^ 4 * (9 * μ ^ 4 + 10 * σ ^ 2 * μ ^ 2 + 3 * σ ^ 4)
        ≤ σ ^ 4 * (22 * μ ^ 4) := mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = 22 * σ ^ 4 * μ ^ 4 := by ring
  have hden_ge : μ ^ 10 ≤ μ ^ 4 * (μ ^ 2 + σ ^ 2) ^ 3 := by
    have hpow : (μ ^ 2) ^ 3 ≤ (μ ^ 2 + σ ^ 2) ^ 3 :=
      pow_le_pow_left₀ (sq_nonneg μ) (by linarith [sq_nonneg σ]) 3
    calc
      μ ^ 10 = μ ^ 4 * (μ ^ 2) ^ 3 := by ring
      _ ≤ μ ^ 4 * (μ ^ 2 + σ ^ 2) ^ 3 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
  have hdiv :
      σ ^ 4 * (9 * μ ^ 4 + 10 * σ ^ 2 * μ ^ 2 + 3 * σ ^ 4) /
          (μ ^ 4 * (μ ^ 2 + σ ^ 2) ^ 3) ≤
        22 * σ ^ 4 * μ ^ 4 / μ ^ 10 :=
    div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
  refine hdiv.trans_eq ?_
  field_simp [hμ]

/-- Exact algebraic remainder identity for `seltmanInvSqApprox μ σ ^ 2` around its leading
$\mu^{-4} + 6\sigma^2 \mu^{-6}$ terms. -/
theorem seltmanInvSqApprox_sq_sub_asymptotic {μ : ℝ} (hμ : μ ≠ 0) (σ : ℝ) :
    seltmanInvSqApprox μ σ ^ 2 - (1 / μ ^ 4 + 6 * σ ^ 2 / μ ^ 6) =
      9 * σ ^ 4 / μ ^ 8 +
        2 * (1 / μ ^ 2 + 3 * σ ^ 2 / μ ^ 4) *
          (seltmanInvSqApprox μ σ - (1 / μ ^ 2 + 3 * σ ^ 2 / μ ^ 4)) +
        (seltmanInvSqApprox μ σ - (1 / μ ^ 2 + 3 * σ ^ 2 / μ ^ 4)) ^ 2 := by
  have hquad :
      (1 / μ ^ 2 + 3 * σ ^ 2 / μ ^ 4) ^ 2 - (1 / μ ^ 4 + 6 * σ ^ 2 / μ ^ 6) =
        9 * σ ^ 4 / μ ^ 8 := by
    field_simp [hμ]
    ring
  linear_combination hquad

/-- Exact algebraic remainder identity comparing `seltmanInvSqApprox μ σ ^ 2` with
$\frac{1}{\mu^4}\left(1 + \frac{8\sigma^2}{\mu^2} + \frac{16\sigma^4}{\mu^4}\right)$. -/
theorem seltmanInvSqApprox_sq_sub_paper_asymptotic {μ : ℝ} (hμ : μ ≠ 0) (σ : ℝ) :
    seltmanInvSqApprox μ σ ^ 2 -
        (1 / μ ^ 4) * (1 + 8 * σ ^ 2 / μ ^ 2 + 16 * σ ^ 4 / μ ^ 4) =
      (seltmanInvSqApprox μ σ - (1 / μ ^ 2 + 4 * σ ^ 2 / μ ^ 4)) *
        (seltmanInvSqApprox μ σ + (1 / μ ^ 2 + 4 * σ ^ 2 / μ ^ 4)) := by
  have hsq :
      (1 / μ ^ 2 + 4 * σ ^ 2 / μ ^ 4) ^ 2 =
        (1 / μ ^ 4) * (1 + 8 * σ ^ 2 / μ ^ 2 + 16 * σ ^ 4 / μ ^ 4) := by
    field_simp [hμ]
    ring
  rw [← hsq]
  ring

/-- Quantitative $O(\sigma^4 / \mu^8)$ remainder bound for `seltmanInvSqApprox μ σ ^ 2` when
$\sigma^2 \le \mu^2$ and $\mu \ne 0$. -/
theorem abs_seltmanInvSqApprox_sq_sub_asymptotic_le {μ σ : ℝ} (hμ : μ ≠ 0) (hσ : σ ^ 2 ≤ μ ^ 2) :
    |seltmanInvSqApprox μ σ ^ 2 - (1 / μ ^ 4 + 6 * σ ^ 2 / μ ^ 6)| ≤ 669 * σ ^ 4 / μ ^ 8 := by
  rw [seltmanInvSqApprox_sq_sub_asymptotic hμ σ]
  set r := seltmanInvSqApprox μ σ - (1 / μ ^ 2 + 3 * σ ^ 2 / μ ^ 4)
  set A := 1 / μ ^ 2 + 3 * σ ^ 2 / μ ^ 4
  have hr : |r| ≤ 22 * σ ^ 4 / μ ^ 6 := abs_seltmanInvSqApprox_sub_asymptotic_le hμ hσ
  have hA : |A| ≤ 4 / μ ^ 2 := by
    have hA_nonneg : 0 ≤ A := by dsimp only [A]; positivity
    rw [abs_of_nonneg hA_nonneg]
    dsimp only [A]
    have hle : 3 * σ ^ 2 / μ ^ 4 ≤ 3 / μ ^ 2 := by
      have h1 : 3 * σ ^ 2 ≤ 3 * μ ^ 2 := by linarith
      calc
        3 * σ ^ 2 / μ ^ 4 ≤ 3 * μ ^ 2 / μ ^ 4 :=
          div_le_div_of_nonneg_right h1 (by positivity)
        _ = 3 / μ ^ 2 := by field_simp [hμ]
    linarith [show 1 / μ ^ 2 + 3 / μ ^ 2 = 4 / μ ^ 2 by ring]
  have hr_coarse : |r| ≤ 22 / μ ^ 2 := by
    refine hr.trans ?_
    have hσ4 : σ ^ 4 ≤ μ ^ 4 := by nlinarith [sq_nonneg σ, sq_nonneg μ]
    calc
      22 * σ ^ 4 / μ ^ 6 ≤ 22 * μ ^ 4 / μ ^ 6 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 22 / μ ^ 2 := by field_simp [hμ]
  have hterm1 : |2 * A * r| ≤ 176 * σ ^ 4 / μ ^ 8 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      2 * |A| * |r| ≤ 2 * (4 / μ ^ 2) * (22 * σ ^ 4 / μ ^ 6) := by
        gcongr
      _ = 176 * σ ^ 4 / μ ^ 8 := by field_simp [hμ]; ring
  have hterm2 : |r ^ 2| ≤ 484 * σ ^ 4 / μ ^ 8 := by
    rw [abs_pow, sq]
    calc
      |r| * |r| ≤ (22 * σ ^ 4 / μ ^ 6) * (22 / μ ^ 2) := by
        gcongr
      _ = 484 * σ ^ 4 / μ ^ 8 := by field_simp [hμ]; ring
  have hterm0 : |9 * σ ^ 4 / μ ^ 8| = 9 * σ ^ 4 / μ ^ 8 :=
    abs_of_nonneg (by positivity)
  calc
    |9 * σ ^ 4 / μ ^ 8 + 2 * A * r + r ^ 2|
      ≤ |9 * σ ^ 4 / μ ^ 8 + 2 * A * r| + |r ^ 2| := abs_add_le _ _
    _ ≤ |9 * σ ^ 4 / μ ^ 8| + |2 * A * r| + |r ^ 2| := by
        linarith [abs_add_le (9 * σ ^ 4 / μ ^ 8) (2 * A * r)]
    _ ≤ 9 * σ ^ 4 / μ ^ 8 + 176 * σ ^ 4 / μ ^ 8 + 484 * σ ^ 4 / μ ^ 8 := by
        rw [hterm0]
        linarith
    _ = 669 * σ ^ 4 / μ ^ 8 := by ring

/-- Exact asymptotic difference identity for `seltmanInvSqApprox μ₁ σ₁ - seltmanInvSqApprox μ₂ σ₂`
with $O(\mu_1^{-6}) + O(\mu_2^{-6})$ remainder. -/
theorem seltmanInvSqApprox_diff_sub_asymptotic {μ₁ μ₂ : ℝ} (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    (σ₁ σ₂ : ℝ) :
    (seltmanInvSqApprox μ₁ σ₁ - seltmanInvSqApprox μ₂ σ₂) -
        ((1 / μ₁ ^ 2 + 3 * σ₁ ^ 2 / μ₁ ^ 4) - (1 / μ₂ ^ 2 + 3 * σ₂ ^ 2 / μ₂ ^ 4)) =
      -σ₁ ^ 4 * (9 * μ₁ ^ 4 + 10 * σ₁ ^ 2 * μ₁ ^ 2 + 3 * σ₁ ^ 4) /
          (μ₁ ^ 4 * (μ₁ ^ 2 + σ₁ ^ 2) ^ 3) -
        (-σ₂ ^ 4 * (9 * μ₂ ^ 4 + 10 * σ₂ ^ 2 * μ₂ ^ 2 + 3 * σ₂ ^ 4) /
          (μ₂ ^ 4 * (μ₂ ^ 2 + σ₂ ^ 2) ^ 3)) := by
  have h1 := seltmanInvSqApprox_sub_asymptotic hμ₁ σ₁
  have h2 := seltmanInvSqApprox_sub_asymptotic hμ₂ σ₂
  linarith

/-- Exact difference identity comparing `seltmanInvSqApprox μ₁ σ₁ - seltmanInvSqApprox μ₂ σ₂`
with $\mu_1^{-2} + 4\sigma_1^2 \mu_1^{-4} - \mu_2^{-2} - 4\sigma_2^2 \mu_2^{-4}$. -/
theorem seltmanInvSqApprox_diff_sub_paper_asymptotic {μ₁ μ₂ : ℝ} (hμ₁ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    (σ₁ σ₂ : ℝ) :
    (seltmanInvSqApprox μ₁ σ₁ - seltmanInvSqApprox μ₂ σ₂) -
        (1 / μ₁ ^ 2 + 4 * σ₁ ^ 2 / μ₁ ^ 4 - 1 / μ₂ ^ 2 - 4 * σ₂ ^ 2 / μ₂ ^ 4) =
      -σ₁ ^ 2 * (μ₁ ^ 6 + 12 * σ₁ ^ 2 * μ₁ ^ 4 + 13 * σ₁ ^ 4 * μ₁ ^ 2 + 4 * σ₁ ^ 6) /
          (μ₁ ^ 4 * (μ₁ ^ 2 + σ₁ ^ 2) ^ 3) -
        (-σ₂ ^ 2 * (μ₂ ^ 6 + 12 * σ₂ ^ 2 * μ₂ ^ 4 + 13 * σ₂ ^ 4 * μ₂ ^ 2 + 4 * σ₂ ^ 6) /
          (μ₂ ^ 4 * (μ₂ ^ 2 + σ₂ ^ 2) ^ 3)) := by
  have h1 := seltmanInvSqApprox_sub_paper_asymptotic hμ₁ σ₁
  have h2 := seltmanInvSqApprox_sub_paper_asymptotic hμ₂ σ₂
  linarith

/-! ### Appendix E.2: 1D Error-Function NTK Kernel and $\kappa(x, x')$ Decomposition -/

/-- Zero-bias 1D limiting two-layer $\mathrm{erf}$ neural tangent kernel
$\Theta_{NTK-Erf}^{(2)}(x, x')$ evaluated on `embedFinOne x` and `embedFinOne x'`. -/
def ntkErf1DKernel (σ_w : ℝ) (x x' : ℝ) : ℝ :=
  ntkKernelErf σ_w 0 (embedFinOne x) (embedFinOne x')

theorem ntkErf1DKernel_def (σ_w : ℝ) (x x' : ℝ) :
    ntkErf1DKernel σ_w x x' = ntkKernelErf σ_w 0 (embedFinOne x) (embedFinOne x') :=
  rfl

theorem ntkErf1DKernel_comm (σ_w : ℝ) (x x' : ℝ) :
    ntkErf1DKernel σ_w x x' = ntkErf1DKernel σ_w x' x :=
  ntkKernelErf_comm σ_w 0 (embedFinOne x) (embedFinOne x')

/-- Auxiliary scale function
$\kappa(x, x') = \sqrt{\frac{1}{\sigma_w^2 x^2 (x')^2} + \frac{2}{(x')^2} + \frac{2}{x^2}}$
for the 1D $\mathrm{erf}$ NTK derivative term. -/
def erfKappa (σ_w x x' : ℝ) : ℝ :=
  Real.sqrt (1 / (σ_w ^ 2 * x ^ 2 * x' ^ 2) + 2 / x' ^ 2 + 2 / x ^ 2)

theorem erfKappa_def (σ_w x x' : ℝ) :
    erfKappa σ_w x x' =
      Real.sqrt (1 / (σ_w ^ 2 * x ^ 2 * x' ^ 2) + 2 / x' ^ 2 + 2 / x ^ 2) :=
  rfl

theorem erfKappa_comm (σ_w x x' : ℝ) :
    erfKappa σ_w x x' = erfKappa σ_w x' x := by
  rw [erfKappa_def, erfKappa_def]
  congr 1
  ring

/-- Strict positivity `0 < erfKappa σ_w x x'` whenever $\sigma_w, x, x' \ne 0$. -/
theorem erfKappa_pos {σ_w x x' : ℝ} (hσ : σ_w ≠ 0) (hx : x ≠ 0) (hx' : x' ≠ 0) :
    0 < erfKappa σ_w x x' := by
  rw [erfKappa_def]
  exact Real.sqrt_pos.mpr (by positivity)

/-- Closed-form 1D zero-bias $\mathrm{erf}$ derivative kernel:
$\dot{Q}_{GP-Erf}^{(1)}(x, x') = \frac{4}{\pi \sqrt{1 + 2\sigma_w^2 x^2 + 2\sigma_w^2 (x')^2}}$. -/
theorem nngpDerivKernelErf_fin_one_zero (σ_w x x' : ℝ) :
    nngpDerivKernelErf σ_w 0 (embedFinOne x) (embedFinOne x') =
      4 / (Real.pi * Real.sqrt (1 + 2 * σ_w ^ 2 * x ^ 2 + 2 * σ_w ^ 2 * x' ^ 2)) := by
  rw [nngpDerivKernelErf_def, PaperLib.ProbabilityTheory.erfDerivActivationKernel_def]
  simp only [nngpPreKernel_fin_one, embedFinOne_apply, zero_pow two_ne_zero, zero_add]
  rw [div_div]
  congr 3
  ring

private lemma ntkErf1DKernel_deriv_term_eq {σ_w x x' : ℝ}
    (hσ : 0 < σ_w) (hx : x ≠ 0) (hx' : x' ≠ 0) :
    nngpPreKernel σ_w 0 (embedFinOne x) (embedFinOne x') *
        nngpDerivKernelErf σ_w 0 (embedFinOne x) (embedFinOne x') =
      (x * x' / |x * x'|) * ((4 * σ_w / Real.pi) / erfKappa σ_w x x') := by
  rw [nngpDerivKernelErf_fin_one_zero]
  simp only [nngpPreKernel_fin_one, embedFinOne_apply, zero_pow two_ne_zero, zero_add]
  have hσ_ne : σ_w ≠ 0 := hσ.ne'
  have hfac :
      1 + 2 * σ_w ^ 2 * x ^ 2 + 2 * σ_w ^ 2 * x' ^ 2 =
        (σ_w ^ 2 * x ^ 2 * x' ^ 2) *
          (1 / (σ_w ^ 2 * x ^ 2 * x' ^ 2) + 2 / x' ^ 2 + 2 / x ^ 2) := by
    field_simp [hσ_ne, hx, hx']
  have hsqrt_pre :
      Real.sqrt (σ_w ^ 2 * x ^ 2 * x' ^ 2) = σ_w * |x * x'| := by
    have hsq : σ_w ^ 2 * x ^ 2 * x' ^ 2 = (σ_w * |x * x'|) ^ 2 := by
      have habs : |x * x'| ^ 2 = (x * x') ^ 2 := sq_abs (x * x')
      calc
        σ_w ^ 2 * x ^ 2 * x' ^ 2 = σ_w ^ 2 * (x * x') ^ 2 := by ring
        _ = σ_w ^ 2 * |x * x'| ^ 2 := by rw [habs]
        _ = (σ_w * |x * x'|) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hsqrt :
      Real.sqrt (1 + 2 * σ_w ^ 2 * x ^ 2 + 2 * σ_w ^ 2 * x' ^ 2) =
        (σ_w * |x * x'|) * erfKappa σ_w x x' := by
    rw [hfac, Real.sqrt_mul (by positivity), hsqrt_pre, erfKappa_def]
  rw [hsqrt]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have habs_ne : |x * x'| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero hx hx')
  have hkap_ne : erfKappa σ_w x x' ≠ 0 := (erfKappa_pos hσ_ne hx hx').ne'
  field_simp [hσ_ne, hpi, habs_ne, hkap_ne]

/-- Same-sign 1D $\mathrm{erf}$ NTK decomposition: for $\sigma_w > 0$ and $x x' > 0$,
$\Theta_{NTK-Erf}^{(2)}(x, x') = \sigma_w^2 Q_{GP-Erf}^{(1)}(x, x') +
\frac{4\sigma_w}{\pi \kappa(x, x')}$. -/
theorem ntkErf1DKernel_of_mul_pos {σ_w x x' : ℝ}
    (hσ : 0 < σ_w) (hxx' : 0 < x * x') :
    ntkErf1DKernel σ_w x x' =
      σ_w ^ 2 * erf1DKernel σ_w x x' + (4 * σ_w / Real.pi) / erfKappa σ_w x x' := by
  have hx : x ≠ 0 := left_ne_zero_of_mul hxx'.ne'
  have hx' : x' ≠ 0 := right_ne_zero_of_mul hxx'.ne'
  rw [ntkErf1DKernel_def, ntkKernelErf_def, nngpLayerTwoKernel_def, ← erf1DKernel_def,
    ntkErf1DKernel_deriv_term_eq hσ hx hx', abs_of_pos hxx', div_self hxx'.ne', one_mul]
  ring

/-- Opposite-sign 1D $\mathrm{erf}$ NTK decomposition: for $\sigma_w > 0$ and $x x' < 0$,
$\Theta_{NTK-Erf}^{(2)}(x, x') = \sigma_w^2 Q_{GP-Erf}^{(1)}(x, x') -
\frac{4\sigma_w}{\pi \kappa(x, x')}$. -/
theorem ntkErf1DKernel_of_mul_neg {σ_w x x' : ℝ}
    (hσ : 0 < σ_w) (hxx' : x * x' < 0) :
    ntkErf1DKernel σ_w x x' =
      σ_w ^ 2 * erf1DKernel σ_w x x' - (4 * σ_w / Real.pi) / erfKappa σ_w x x' := by
  have hx : x ≠ 0 := left_ne_zero_of_mul hxx'.ne
  have hx' : x' ≠ 0 := right_ne_zero_of_mul hxx'.ne
  have hneg : x * x' / |x * x'| = -1 := by
    rw [abs_of_neg hxx', div_neg, div_self hxx'.ne]
  rw [ntkErf1DKernel_def, ntkKernelErf_def, nngpLayerTwoKernel_def, ← erf1DKernel_def,
    ntkErf1DKernel_deriv_term_eq hσ hx hx', hneg]
  ring

/-- The truncated Taylor expression $\frac{1}{2} + \frac{1}{2\sigma_w^2 x^4} + \frac{2}{x^2}$
is uniformly bounded below by $1/2$ for all $\sigma_w, x \in \mathbb{R}$. -/
theorem half_le_erfKappa_paper_approx (σ_w x : ℝ) :
    1 / 2 ≤ 1 / 2 + 1 / (2 * σ_w ^ 2 * x ^ 4) + 2 / x ^ 2 := by
  have h1 : 0 ≤ 1 / (2 * σ_w ^ 2 * x ^ 4) := by positivity
  have h2 : 0 ≤ 2 / x ^ 2 := by positivity
  linarith

/-- As $x \to +\infty$ with $\sigma_w \ne 0$, the true diagonal scale $\kappa(x, x)$ converges
to $0$. -/
theorem tendsto_erfKappa_self_atTop {σ_w : ℝ} (hσ : σ_w ≠ 0) :
    Tendsto (fun x : ℝ => erfKappa σ_w x x) atTop (𝓝 0) := by
  have hpow4 : Tendsto (fun x : ℝ => (1 / σ_w ^ 2) * (x ^ 4)⁻¹) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, mul_zero] using
      (tendsto_pow_atTop (α := ℝ) (by decide : 4 ≠ 0)).inv_tendsto_atTop.const_mul (1 / σ_w ^ 2)
  have hpow2 : Tendsto (fun x : ℝ => (2 : ℝ) * (x ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, mul_zero] using
      (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).inv_tendsto_atTop.const_mul (2 : ℝ)
  have hinner :
      Tendsto (fun x : ℝ => 1 / (σ_w ^ 2 * x ^ 2 * x ^ 2) + 2 / x ^ 2 + 2 / x ^ 2)
        atTop (𝓝 0) := by
    have heq :
        (fun x : ℝ => 1 / (σ_w ^ 2 * x ^ 2 * x ^ 2) + 2 / x ^ 2 + 2 / x ^ 2) =
          fun x : ℝ =>
            (1 / σ_w ^ 2) * (x ^ 4)⁻¹ + (2 : ℝ) * (x ^ 2)⁻¹ + (2 : ℝ) * (x ^ 2)⁻¹ := by
      ext x
      have hσ2 : σ_w ^ 2 ≠ 0 := pow_ne_zero 2 hσ
      field_simp [hσ2]
    rw [heq]
    simpa only [add_zero] using (hpow4.add hpow2).add hpow2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hinner
  simpa only [Function.comp_def, erfKappa_def, Real.sqrt_zero] using hsqrt

/-- As $x \to +\infty$ with $\sigma_w \ne 0$, the truncated $\sqrt{1 - u}$ expansion
$\frac{1}{2} + \frac{1}{2\sigma_w^2 x^4} + \frac{2}{x^2}$ converges to $1/2$ rather than $0$. -/
theorem tendsto_erfKappa_paper_approx_atTop {σ_w : ℝ} (hσ : σ_w ≠ 0) :
    Tendsto (fun x : ℝ => 1 / 2 + 1 / (2 * σ_w ^ 2 * x ^ 4) + 2 / x ^ 2)
      atTop (𝓝 (1 / 2)) := by
  have hpow4 : Tendsto (fun x : ℝ => (1 / (2 * σ_w ^ 2)) * (x ^ 4)⁻¹) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, mul_zero] using
      (tendsto_pow_atTop (α := ℝ) (by decide : 4 ≠ 0)).inv_tendsto_atTop.const_mul
        (1 / (2 * σ_w ^ 2))
  have hpow2 : Tendsto (fun x : ℝ => (2 : ℝ) * (x ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, mul_zero] using
      (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).inv_tendsto_atTop.const_mul (2 : ℝ)
  have heq :
      (fun x : ℝ => 1 / 2 + 1 / (2 * σ_w ^ 2 * x ^ 4) + 2 / x ^ 2) =
        fun x : ℝ => 1 / 2 + (1 / (2 * σ_w ^ 2)) * (x ^ 4)⁻¹ + (2 : ℝ) * (x ^ 2)⁻¹ := by
    ext x
    have hσ2 : σ_w ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    field_simp [hσ2]
  rw [heq]
  simpa only [add_zero] using (tendsto_const_nhds.add hpow4).add hpow2

/-- Concrete numerical witness ($\sigma_w = 1$, $x = 10$) demonstrating the mismatch between
$\kappa(x, x) < 1/4$ and its $\sqrt{1 - u} \approx 1 - \frac{1}{2}u$ truncation $> 1/2$. -/
theorem exists_erfKappa_sqrt_expansion_mismatch :
    ∃ (σ_w x : ℝ),
      0 < σ_w ∧ 0 < x ∧
      erfKappa σ_w x x < 1 / 4 ∧
      1 / 2 < 1 / 2 + 1 / (2 * σ_w ^ 2 * x ^ 4) + 2 / x ^ 2 ∧
      1 / 4 < |(1 / 2 + 1 / (2 * σ_w ^ 2 * x ^ 4) + 2 / x ^ 2) - erfKappa σ_w x x| := by
  refine ⟨1, 10, zero_lt_one, by norm_num, ?_, by norm_num, ?_⟩
  · rw [erfKappa_def]
    have hlt : 1 / ((1 : ℝ) ^ 2 * 10 ^ 2 * 10 ^ 2) + 2 / 10 ^ 2 + 2 / 10 ^ 2 < (1 / 4) ^ 2 := by
      norm_num
    calc
      Real.sqrt (1 / ((1 : ℝ) ^ 2 * 10 ^ 2 * 10 ^ 2) + 2 / 10 ^ 2 + 2 / 10 ^ 2)
        < Real.sqrt ((1 / 4) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
      _ = 1 / 4 := Real.sqrt_sq (by norm_num)
  · have hkap : erfKappa 1 10 10 < 1 / 4 := by
      rw [erfKappa_def]
      calc
        Real.sqrt (1 / ((1 : ℝ) ^ 2 * 10 ^ 2 * 10 ^ 2) + 2 / 10 ^ 2 + 2 / 10 ^ 2)
          < Real.sqrt ((1 / 4) ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by norm_num)
        _ = 1 / 4 := Real.sqrt_sq (by norm_num)
    have happrox : (10401 : ℝ) / 20000 = 1 / 2 + 1 / (2 * (1 : ℝ) ^ 2 * 10 ^ 4) + 2 / 10 ^ 2 := by
      norm_num
    rw [← happrox]
    have hpos : 0 < (10401 : ℝ) / 20000 - erfKappa 1 10 10 := by linarith
    rw [abs_of_pos hpos]
    linarith

/-! ### Non-Vacuity Witness on $d_0 = 1$ -/

/-- Concrete non-vacuity witness on $d_0 = 1$ (`σ_w = 1`, opposite-sign inputs `-2` and `2`)
evaluating `erf1DKernel`, `ntkErf1DKernel`, `erfRho`, and `erfKappa`. -/
theorem exists_erf_1d_witness :
    ∃ (σ_w x₀ x₁ : ℝ),
      0 < σ_w ∧ x₀ < 0 ∧ 0 < x₁ ∧
      erf1DKernel σ_w x₀ x₀ = (2 / Real.pi) * Real.arcsin (8 / 9) ∧
      erf1DKernel σ_w x₀ x₁ = -(2 / Real.pi) * Real.arcsin (8 / 9) ∧
      ntkErf1DKernel σ_w x₀ x₀ =
        (2 / Real.pi) * Real.arcsin (8 / 9) + 16 / (Real.pi * Real.sqrt 17) := by
  have herf_same : erf1DKernel 1 (-2) (-2) = (2 / Real.pi) * Real.arcsin (8 / 9) := by
    rw [erf1DKernel_eq_arcsin_of_mul_pos one_ne_zero (by norm_num), erfRho_self]
    norm_num
  have herf_opp : erf1DKernel 1 (-2) 2 = -(2 / Real.pi) * Real.arcsin (8 / 9) := by
    rw [erf1DKernel_eq_neg_arcsin_of_mul_neg one_ne_zero (by norm_num), erfRho_def]
    have hsqrt : Real.sqrt (1 + 1 / (2 * (1 : ℝ) ^ 2 * (-2) ^ 2)) *
        Real.sqrt (1 + 1 / (2 * (1 : ℝ) ^ 2 * 2 ^ 2)) = 9 / 8 := by
      have heq :
          (1 : ℝ) + 1 / (2 * (1 : ℝ) ^ 2 * (-2) ^ 2) =
            1 + 1 / (2 * (1 : ℝ) ^ 2 * 2 ^ 2) := by
        ring
      rw [← heq, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [hsqrt]
    norm_num
  have hntk_same :
      ntkErf1DKernel 1 (-2) (-2) =
        (2 / Real.pi) * Real.arcsin (8 / 9) + 16 / (Real.pi * Real.sqrt 17) := by
    rw [ntkErf1DKernel_of_mul_pos zero_lt_one (by norm_num), herf_same, erfKappa_def]
    have hsqrt :
        Real.sqrt (1 / ((1 : ℝ) ^ 2 * (-2) ^ 2 * (-2) ^ 2) + 2 / (-2) ^ 2 + 2 / (-2) ^ 2) =
          Real.sqrt 17 / 4 := by
      rw [show 1 / ((1 : ℝ) ^ 2 * (-2) ^ 2 * (-2) ^ 2) + 2 / (-2) ^ 2 + 2 / (-2) ^ 2 =
        17 / 4 ^ 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    ring
  exact ⟨1, -2, 2, zero_lt_one, by norm_num, by norm_num, herf_same, herf_opp, hntk_same⟩

end Papers.arxiv_2406_02105
