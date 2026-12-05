module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho-Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces III",
   arXiv:2408.10180, https://arxiv.org/abs/2408.10180, DOI:
   https://doi.org/10.1016/j.jmaa.2024.129023. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Papers.arxiv_2408_10180.KarapetyantsRubin

/-!
# Digamma–Gamma Monotonicity, Logarithmic Power Benchmarks, and Strict $K_\gamma$ Inclusions

Proves the auxiliary digamma–Gamma positivity inequality on $(1, \infty)$ and the resulting
monotonicity of scaled Gamma moments $r^{-\sigma} \Gamma(r\gamma + 1)^{1/r}$, evaluates the exact
$L^r$ and $K_\sigma$ norms of the logarithmic power benchmarks
$\phi_\gamma(t) = [\log(1/t)]^\gamma x$ on $(0, 1)$ and their affine rescalings on $(t_0, t_1)$,
and deduces the strict inclusions
$K_{\gamma_1}(t_0, t_1; X) \subsetneq K_{\gamma_2}(t_0, t_1; X)$ ($0 < \gamma_1 < \gamma_2$) and
$L^\infty(t_0, t_1; X) \subsetneq K_\gamma(t_0, t_1; X)$ ($\gamma > 0$) on nontrivial normed spaces
when $t_0 < t_1$, together with counterexamples on degenerate parameters.

## Main declarations

- `Papers.«arxiv-2408.10180».digammaGammaAux`, `Papers.«arxiv-2408.10180».digammaGammaAux_pos`,
  `Papers.«arxiv-2408.10180».rpow_mul_Gamma_rpow_inv_le_Gamma`,
  `Papers.«arxiv-2408.10180».rpow_Gamma_add_one_inv_le_self`: auxiliary function
  $\rho_\zeta(s) = \log \Gamma(s) - (s - 1)(\psi_0(s) - \zeta)$, positivity for $\zeta \ge 1$ and
  $s > 1$, and upper bounds on $r^{-\sigma} \Gamma(r\gamma + 1)^{1/r}$ and $\Gamma(r + 1)^{1/r}$.
- `Papers.«arxiv-2408.10180».logInvPowVec`, `Papers.«arxiv-2408.10180».intervalLogInvPowVec`,
  `Papers.«arxiv-2408.10180».krENorm_logInvPowVec_of_ge`,
  `Papers.«arxiv-2408.10180».krNorm_logInvPowVec_of_ge`,
  `Papers.«arxiv-2408.10180».krENorm_logInvPowVec_of_lt`: logarithmic power benchmarks and exact
  $K_\sigma$ norm evaluations.
- `Papers.«arxiv-2408.10180».krSubmodule_strictMono`,
  `Papers.«arxiv-2408.10180».lpSubmodule_top_lt_krSubmodule`: strict scale inclusions among
  $L^\infty(t_0, t_1; X)$ and $K_\gamma(t_0, t_1; X)$ when `[Nontrivial X]` and $t_0 < t_1$.

## Source correspondence

* `main.tex` (Section 4.2, Theorem 21, `\label{incluaux001}`,
  lines 412–416, strictness):
  - `Papers.«arxiv-2408.10180».krSubmodule_strictMono`,
    `Papers.«arxiv-2408.10180».krSubmodule_eq_subsingleton`.
* `main.tex` (Section 4.2, Lemma 22, `\label{lemmaaux001}`,
  lines 420–428):
  - `Papers.«arxiv-2408.10180».digammaGammaAux`,
    `Papers.«arxiv-2408.10180».digammaGammaAux_pos`,
    `Papers.«arxiv-2408.10180».rpow_mul_Gamma_rpow_inv_le_Gamma`,
    `Papers.«arxiv-2408.10180».rpow_Gamma_add_one_inv_le_self`.
* `main.tex` (Section 4.2, Lemma 23, `\label{lemmaaux002}`,
  lines 430–451):
  - `Papers.«arxiv-2408.10180».logInvPowVec`,
    `Papers.«arxiv-2408.10180».intervalLogInvPowVec`,
    `Papers.«arxiv-2408.10180».eLpNorm_logInvPowVec`,
    `Papers.«arxiv-2408.10180».mem_interAllLpSubmodule_logInvPowVec`,
    `Papers.«arxiv-2408.10180».mem_interAllLpSubmodule_intervalLogInvPowVec`,
    `Papers.«arxiv-2408.10180».krENorm_logInvPowVec_of_ge`,
    `Papers.«arxiv-2408.10180».krNorm_logInvPowVec_of_ge`,
    `Papers.«arxiv-2408.10180».krENorm_logInvPowVec_of_lt`,
    `Papers.«arxiv-2408.10180».not_memKR_logInvPowVec_of_lt`,
    `Papers.«arxiv-2408.10180».krNorm_logInvPowVec_ne_Gamma`,
    `Papers.«arxiv-2408.10180».krENorm_logInvPowVec_zero_ne_top`.
* `main.tex` (Section 4.2, Theorem 24, lines 457–461, strictness):
  - `Papers.«arxiv-2408.10180».lpSubmodule_top_lt_krSubmodule`,
    `Papers.«arxiv-2408.10180».lpSubmodule_top_eq_krSubmodule_subsingleton`.

## Formalization notes

1. **Lemma 22 (`\label{lemmaaux001}`, line 424)**: writes "for every $t > 1$" with $t$ for $s$;
   formalized with $s > 1$ in `Papers.«arxiv-2408.10180».digammaGammaAux_pos`.
2. **Lemma 23 (`\label{lemmaaux002}`, line 434)**: writes $\bigcap_{r \ge 1} L^r(t_0, t_1; X)$ for
   $\phi_\gamma : (0, 1) \to X$; formalized on $(0, 1)$ in
   `Papers.«arxiv-2408.10180».mem_interAllLpSubmodule_logInvPowVec` and on $(t_0, t_1)$ in
   `Papers.«arxiv-2408.10180».mem_interAllLpSubmodule_intervalLogInvPowVec`.
3. **Lemma 23 (`\label{lemmaaux002}`, lines 436–437)**: omits $\|x\|_X$ when $\sigma \ge \gamma$
   and $x \ne 0$ when $0 < \sigma < \gamma$; disproved in
   `Papers.«arxiv-2408.10180».krNorm_logInvPowVec_ne_Gamma` and
   `Papers.«arxiv-2408.10180».krENorm_logInvPowVec_zero_ne_top`, and repaired in
   `Papers.«arxiv-2408.10180».krNorm_logInvPowVec_of_ge` and
   `Papers.«arxiv-2408.10180».krENorm_logInvPowVec_of_lt`.
4. **Implicit nontriviality in Theorems 21 and 24 (lines 412, 457)**: strict inclusions fail on the
   zero Banach space (`Subsingleton X`), as shown in
   `Papers.«arxiv-2408.10180».krSubmodule_eq_subsingleton` and
   `Papers.«arxiv-2408.10180».lpSubmodule_top_eq_krSubmodule_subsingleton`, and hold under
   `[Nontrivial X]` together with the manuscript's standing assumption $t_0 < t_1$.
-/

public section

namespace Papers.arxiv_2408_10180

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Digamma–Gamma auxiliary positivity and scaled Gamma moment bounds -/

section DigammaGamma

/-- Auxiliary digamma–Gamma function $\rho_\zeta(s) = \log \Gamma(s) - (s - 1)(\psi_0(s) - \zeta)$
governing monotonicity of scaled Gamma moments $s^{-\sigma} \Gamma(s\gamma + 1)^{1/s}$. -/
noncomputable def digammaGammaAux (ζ s : ℝ) : ℝ :=
  Real.log (Real.Gamma s) - (s - 1) * (Real.digamma s - ζ)

lemma digammaGammaAux_def (ζ s : ℝ) :
    digammaGammaAux ζ s = Real.log (Real.Gamma s) - (s - 1) * (Real.digamma s - ζ) := by rfl

@[simp, grind =]
theorem digammaGammaAux_one (ζ : ℝ) : digammaGammaAux ζ 1 = 0 := by
  rw [digammaGammaAux_def, Real.Gamma_one, Real.log_one]; ring

/-- For every $s > 1$, the trigamma function satisfies $\psi_1(s) < 1 / (s - 1)$. -/
theorem polygamma_one_lt_one_div_sub_one {s : ℝ} (hs : 1 < s) :
    Real.polygamma 1 s < 1 / (s - 1) := by
  have hpoly : HasSum (fun k : ℕ ↦ 1 / (s + k) ^ 2) (Real.polygamma 1 s) :=
    (Real.hasSum_polygamma_of_pos (le_refl 1) (by linarith : 0 < s)).congr_fun fun _ ↦ by norm_num
  have htel_nonneg (k : ℕ) : 0 ≤ 1 / (s - 1 + k) - 1 / (s + k) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (by linarith))
  have htel : HasSum (fun k : ℕ ↦ 1 / (s - 1 + k) - 1 / (s + k)) (1 / (s - 1)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg htel_nonneg]
    have hsum (n : ℕ) : ∑ k ∈ Finset.range n, (1 / (s - 1 + k) - 1 / (s + k)) =
        1 / (s - 1) - 1 / (s - 1 + n) := by
      have hsub := Finset.sum_range_sub' (fun k : ℕ ↦ 1 / (s - 1 + k)) n
      simp only [Nat.cast_zero, add_zero] at hsub
      exact (Finset.sum_congr rfl fun k _ ↦ by push_cast; ring).trans hsub
    simp_rw [hsum]
    have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (s - 1 + (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using tendsto_const_nhds.sub htend
  have hterm (k : ℕ) : 1 / (s + k) ^ 2 < 1 / (s - 1 + k) - 1 / (s + k) := by
    have hk1 : 0 < s - 1 + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk2 : 0 < s + k := by linarith
    rw [div_sub_div _ _ hk1.ne' hk2.ne', show 1 * (s + (k : ℝ)) - (s - 1 + k) * 1 = 1 by ring]
    exact one_div_lt_one_div_of_lt (mul_pos hk1 hk2) (by nlinarith)
  exact hasSum_lt (i := 0) (fun k ↦ (hterm k).le) (hterm 0) hpoly htel

/-- For $x > 0$ and $\zeta \in \mathbb{R}$, $\rho_\zeta'(x) = \zeta - (x - 1)\psi_1(x)$. -/
theorem hasDerivAt_digammaGammaAux {x : ℝ} (ζ : ℝ) (hx : 0 < x) :
    HasDerivAt (digammaGammaAux ζ) (ζ - (x - 1) * Real.polygamma 1 x) x := by
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (Real.Gamma y)) (Real.digamma x) x :=
    Real.hasDerivAt_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdig : HasDerivAt Real.digamma (Real.polygamma 1 x) x := by
    have hd := (Real.differentiableAt_polygamma 0 fun k ↦
      by linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt
    rwa [← Real.polygamma_succ 0 x, funext Real.polygamma_zero] at hd
  exact (hlog.sub (((hasDerivAt_id' x).sub_const 1).mul (hdig.sub_const ζ))).congr_deriv (by ring)

/-- For $\zeta \ge 1$, $\rho_\zeta$ is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_digammaGammaAux {ζ : ℝ} (hζ : 1 ≤ ζ) :
    StrictMonoOn (digammaGammaAux ζ) (Ici 1) := by
  have hcont : ContinuousOn (digammaGammaAux ζ) (Ici 1) := fun x hx ↦
    (hasDerivAt_digammaGammaAux ζ (zero_lt_one.trans_le hx)).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) hcont fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_digammaGammaAux ζ (zero_lt_one.trans hx)).deriv]
  have hx1 : 0 < x - 1 := sub_pos.mpr hx
  have hmul := mul_lt_mul_of_pos_left (polygamma_one_lt_one_div_sub_one hx) hx1
  rw [mul_one_div_cancel hx1.ne'] at hmul
  linarith

/-- For $\zeta \ge 1$ and $s > 1$, $\log \Gamma(s) - (s - 1)(\psi_0(s) - \zeta) > 0$. -/
theorem digammaGammaAux_pos {ζ s : ℝ} (hζ : 1 ≤ ζ) (hs : 1 < s) : 0 < digammaGammaAux ζ s := by
  simpa using strictMonoOn_digammaGammaAux hζ (le_rfl : (1 : ℝ) ∈ Ici 1) hs.le hs

/-- For $0 < \gamma \le \sigma$ and $r \ge 1$,
$r^{-\sigma} \Gamma(r\gamma + 1)^{1/r} \le \Gamma(\gamma + 1)$. -/
theorem rpow_mul_Gamma_rpow_inv_le_Gamma {γ σ r : ℝ} (hγ : 0 < γ) (hγσ : γ ≤ σ) (hr : 1 ≤ r) :
    r ^ (-σ) * (Real.Gamma (r * γ + 1)) ^ (1 / r) ≤ Real.Gamma (γ + 1) := by
  let L : ℝ → ℝ := fun s ↦ -σ * Real.log s + s⁻¹ * Real.log (Real.Gamma (s * γ + 1))
  have hexp (s : ℝ) (hs : 0 < s) :
      Real.exp (L s) = s ^ (-σ) * (Real.Gamma (s * γ + 1)) ^ (1 / s) := by
    have hG : 0 < Real.Gamma (s * γ + 1) := Real.Gamma_pos_of_pos (by positivity)
    dsimp only [L]
    rw [Real.exp_add, mul_comm (-σ), ← Real.rpow_def_of_pos hs,
      mul_comm s⁻¹, ← one_div, ← Real.rpow_def_of_pos hG]
  have hderiv (s : ℝ) (hs : 0 < s) :
      HasDerivAt L (-(s ^ 2)⁻¹ * digammaGammaAux (σ / γ) (s * γ + 1)) s := by
    have hreg (m : ℕ) : s * γ + 1 ≠ -(m : ℝ) := by
      linarith [mul_pos hs hγ, Nat.cast_nonneg (α := ℝ) m]
    have hd1 : HasDerivAt (fun u : ℝ ↦ -σ * Real.log u) (-σ * s⁻¹) s :=
      (Real.hasDerivAt_log hs.ne').const_mul (-σ)
    have hd_lg : HasDerivAt (fun u : ℝ ↦ Real.log (Real.Gamma (u * γ + 1)))
        (Real.digamma (s * γ + 1) * (1 * γ)) s :=
      ((Real.hasDerivAt_log_Gamma hreg).comp s
        (((hasDerivAt_id s).mul_const γ).add_const 1)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
    refine (hd1.add ((hasDerivAt_inv hs.ne').mul hd_lg)).congr_deriv ?_
    rw [digammaGammaAux_def]; field_simp [hs.ne', hγ.ne']; ring
  have hanti : AntitoneOn L (Ici 1) := by
    have hcont : ContinuousOn L (Ici 1) := fun s hs ↦
      (hderiv s (zero_lt_one.trans_le hs)).continuousAt.continuousWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) hcont
      (fun s hs ↦ (hderiv s (zero_lt_one.trans (by rwa [interior_Ici] at hs))
        ).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hs_pos : 0 < s := zero_lt_one.trans hs
    rw [(hderiv s hs_pos).deriv]
    have hρ : 0 < digammaGammaAux (σ / γ) (s * γ + 1) :=
      digammaGammaAux_pos ((one_le_div hγ).mpr hγσ) (by linarith [mul_pos hs_pos hγ])
    nlinarith [inv_pos.mpr (sq_pos_of_pos hs_pos)]
  have hle := Real.exp_le_exp.mpr (hanti (le_rfl : (1 : ℝ) ∈ Ici 1) hr hr)
  rwa [hexp r (zero_lt_one.trans_le hr), hexp 1 zero_lt_one, Real.one_rpow, one_mul, one_mul,
    div_one, Real.rpow_one] at hle

/-- For every $r \ge 1$, $\Gamma(r + 1)^{1/r} \le r$. -/
theorem rpow_Gamma_add_one_inv_le_self {r : ℝ} (hr : 1 ≤ r) :
    (Real.Gamma (r + 1)) ^ (1 / r) ≤ r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have h := rpow_mul_Gamma_rpow_inv_le_Gamma zero_lt_one le_rfl hr
  rw [mul_one, Real.rpow_neg_one, Real.Gamma_add_one one_ne_zero, one_mul, Real.Gamma_one] at h
  calc
    (Real.Gamma (r + 1)) ^ (1 / r) = r * (r⁻¹ * (Real.Gamma (r + 1)) ^ (1 / r)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left h hr_pos.le
    _ = r := mul_one r

end DigammaGamma

/-! ### Logarithmic power benchmark $\phi_\gamma(t) = [\log(1/t)]^\gamma x$ and errata disproofs -/

section LogarithmicBenchmark

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Logarithmic power benchmark $\phi_\gamma(t) = [\log(1/t)]^\gamma x$ on $(0, 1)$. -/
noncomputable def logInvPowVec (γ : ℝ) (x : X) (t : ℝ) : X := (Real.log (1 / t)) ^ γ • x

lemma logInvPowVec_def (γ : ℝ) (x : X) (t : ℝ) :
    logInvPowVec γ x t = (Real.log (1 / t)) ^ γ • x := by rfl

@[simp, grind =] theorem logInvPowVec_apply (γ : ℝ) (x : X) (t : ℝ) :
    logInvPowVec γ x t = (Real.log (1 / t)) ^ γ • x := by rfl

@[simp] theorem logInvPowVec_zero_right (γ : ℝ) : logInvPowVec γ (0 : X) = 0 := by ext; simp

/-- Affine-rescaled logarithmic power benchmark
$t \mapsto [\log((t_1 - t_0)/(t - t_0))]^\gamma x$ on $(t_0, t_1)$. -/
noncomputable def intervalLogInvPowVec (γ t₀ t₁ : ℝ) (x : X) (t : ℝ) : X :=
  (Real.log ((t₁ - t₀) / (t - t₀))) ^ γ • x

lemma intervalLogInvPowVec_def (γ t₀ t₁ : ℝ) (x : X) (t : ℝ) :
    intervalLogInvPowVec γ t₀ t₁ x t = (Real.log ((t₁ - t₀) / (t - t₀))) ^ γ • x := by rfl

@[simp, grind =] theorem intervalLogInvPowVec_apply (γ t₀ t₁ : ℝ) (x : X) (t : ℝ) :
    intervalLogInvPowVec γ t₀ t₁ x t = (Real.log ((t₁ - t₀) / (t - t₀))) ^ γ • x := by rfl

@[simp] theorem intervalLogInvPowVec_zero_right (γ t₀ t₁ : ℝ) :
    intervalLogInvPowVec γ t₀ t₁ (0 : X) = 0 := by ext; simp

@[simp] theorem intervalLogInvPowVec_zero_one (γ : ℝ) (x : X) :
    intervalLogInvPowVec γ 0 1 x = logInvPowVec γ x := by ext; simp [sub_zero]

theorem stronglyMeasurable_intervalLogInvPowVec (γ t₀ t₁ : ℝ) (x : X) :
    StronglyMeasurable (intervalLogInvPowVec γ t₀ t₁ x) := by
  have hm : Measurable fun t : ℝ ↦ (Real.log ((t₁ - t₀) / (t - t₀))) ^ γ := by fun_prop
  exact hm.stronglyMeasurable.smul stronglyMeasurable_const

theorem stronglyMeasurable_logInvPowVec (γ : ℝ) (x : X) :
    StronglyMeasurable (logInvPowVec γ x) := by
  rw [← intervalLogInvPowVec_zero_one]; exact stronglyMeasurable_intervalLogInvPowVec γ 0 1 x

private theorem lintegral_interval_log_inv_rpow_Ioo {a b p : ℝ} (hab : a < b) (hp : 0 < p) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal ((Real.log ((b - a) / (t - a))) ^ p) =
      ENNReal.ofReal ((b - a) * Real.Gamma (p + 1)) := by
  have hd : 0 < b - a := sub_pos.mpr hab
  let ψ : ℝ → ℝ := fun v ↦ a + (b - a) * Real.exp (-v)
  have himg : ψ '' Ioi (0 : ℝ) = Ioo a b := by
    ext t; simp only [ψ, mem_image, mem_Ioi, mem_Ioo]
    refine ⟨?_, fun ⟨hta, htb⟩ ↦ ⟨Real.log ((b - a) / (t - a)),
      Real.log_pos ((one_lt_div (sub_pos.mpr hta)).mpr (by linarith)), ?_⟩⟩
    · rintro ⟨v, hv, rfl⟩
      have hexp1 : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hv)
      exact ⟨by nlinarith [Real.exp_pos (-v)], by nlinarith⟩
    · rw [Real.exp_neg, Real.exp_log (div_pos hd (sub_pos.mpr hta)), inv_div,
        mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  have hinj : InjOn ψ (Ioi 0) := fun _ _ _ _ h ↦
    neg_injective (Real.exp_injective (mul_left_cancel₀ hd.ne' (add_left_cancel h)))
  have hderiv (v : ℝ) (_ : v ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt ψ (-(b - a) * Real.exp (-v)) (Ioi 0) v :=
    ((((hasDerivAt_neg v).exp).const_mul (b - a)).const_add a).congr_deriv
      (by ring) |>.hasDerivWithinAt
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  have hcongr :
      ∫⁻ v in Ioi (0 : ℝ),
          ENNReal.ofReal |-(b - a) * Real.exp (-v)| *
            ENNReal.ofReal ((Real.log ((b - a) / (ψ v - a))) ^ p) =
        ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal ((b - a) * (Real.exp (-v) * v ^ p)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    have hexp_pos : 0 < (b - a) * Real.exp (-v) := mul_pos hd (Real.exp_pos _)
    rw [neg_mul, abs_neg, abs_of_pos hexp_pos, ← ENNReal.ofReal_mul hexp_pos.le]
    congr 1; simp only [ψ, add_sub_cancel_left]
    rw [div_mul_eq_div_div, div_self hd.ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp,
      mul_assoc]
  rw [hcongr]
  have hp1 : 0 < p + 1 := by linarith
  have hconv : Integrable (fun v : ℝ ↦ (b - a) * (Real.exp (-v) * v ^ p))
      (volume.restrict (Ioi 0)) := by
    simpa [add_sub_cancel_right] using (Real.GammaIntegral_convergent hp1).const_mul (b - a)
  rw [← ofReal_integral_eq_lintegral_ofReal hconv
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v (hv : 0 < v) ↦ by positivity)]
  congr 1
  rw [integral_const_mul, Real.Gamma_eq_integral hp1]
  simp [add_sub_cancel_right]

/-- Exact $L^r(t_0, t_1; X)$ norm of `intervalLogInvPowVec γ t₀ t₁ x` for $t_0 < t_1$, $\gamma > 0$,
and $r \ge 1$. -/
theorem eLpNorm_intervalLogInvPowVec {γ t₀ t₁ r : ℝ} (ht : t₀ < t₁) (hγ : 0 < γ) (hr : 1 ≤ r)
    (x : X) :
    eLpNorm (intervalLogInvPowVec γ t₀ t₁ x) (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) =
      ENNReal.ofReal ((t₁ - t₀) ^ (1 / r) * (Real.Gamma (r * γ + 1)) ^ (1 / r) * ‖x‖) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hd : 0 < t₁ - t₀ := sub_pos.mpr ht
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top
    (stronglyMeasurable_intervalLogInvPowVec γ t₀ t₁ x).aestronglyMeasurable,
    ENNReal.toReal_ofReal hr_pos.le, eLpNorm'_eq_lintegral_eNorm]
  have hm : Measurable fun t : ℝ ↦
      ENNReal.ofReal ((Real.log ((t₁ - t₀) / (t - t₀))) ^ (r * γ)) := by fun_prop
  have hcongr :
      ∫⁻ t in Ioo t₀ t₁, ‖intervalLogInvPowVec γ t₀ t₁ x t‖ₑ ^ r =
        (∫⁻ t in Ioo t₀ t₁, ENNReal.ofReal ((Real.log ((t₁ - t₀) / (t - t₀))) ^ (r * γ))) *
          ENNReal.ofReal (‖x‖ ^ r) := by
    rw [← lintegral_mul_const'' _ hm.aemeasurable.restrict]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht' ↦ ?_
    have hlog_pos : 0 < Real.log ((t₁ - t₀) / (t - t₀)) :=
      Real.log_pos ((one_lt_div (sub_pos.mpr ht'.1)).mpr (by linarith [ht'.2]))
    rw [intervalLogInvPowVec_apply, ← ofReal_norm, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le γ),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hr_pos.le,
      Real.mul_rpow (Real.rpow_nonneg hlog_pos.le γ) (norm_nonneg x),
      ← Real.rpow_mul hlog_pos.le, mul_comm γ r,
      ENNReal.ofReal_mul (Real.rpow_nonneg hlog_pos.le _)]
  rw [hcongr, lintegral_interval_log_inv_rpow_Ioo ht (mul_pos hr_pos hγ)]
  have hG_pos : 0 < Real.Gamma (r * γ + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (mul_pos hd hG_pos),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow hd.le hG_pos.le, ← Real.rpow_mul (norm_nonneg x),
    mul_one_div_cancel hr_pos.ne', Real.rpow_one, ← ENNReal.ofReal_mul (by positivity)]

/-- Exact $L^r(0, 1; X)$ norm of $\phi_\gamma(t) = [\log(1/t)]^\gamma x$ for $\gamma > 0$ and
$r \ge 1$: $\|\phi_\gamma\|_{L^r(0, 1; X)} = \Gamma(r\gamma + 1)^{1/r} \|x\|$. -/
theorem eLpNorm_logInvPowVec {γ r : ℝ} (hγ : 0 < γ) (hr : 1 ≤ r) (x : X) :
    eLpNorm (logInvPowVec γ x) (ENNReal.ofReal r) (volume.restrict (Ioo 0 1)) =
      ENNReal.ofReal ((Real.Gamma (r * γ + 1)) ^ (1 / r) * ‖x‖) := by
  simpa [intervalLogInvPowVec_zero_one] using eLpNorm_intervalLogInvPowVec zero_lt_one hγ hr x

theorem memLp_intervalLogInvPowVec {γ r : ℝ} (hγ : 0 < γ) (hr : 1 ≤ r) (t₀ t₁ : ℝ) (x : X) :
    MemLp (intervalLogInvPowVec γ t₀ t₁ x) (ENNReal.ofReal r) (volume.restrict (Ioo t₀ t₁)) := by
  rw [memLp_iff]
  rcases lt_or_ge t₀ t₁ with ht | ht
  · rw [eLpNorm_intervalLogInvPowVec ht hγ hr x]; exact ENNReal.ofReal_lt_top
  · rw [Ioo_eq_empty ht.not_gt, Measure.restrict_empty, eLpNorm_measure_zero]
    exact ENNReal.zero_lt_top

theorem memLp_logInvPowVec {γ r : ℝ} (hγ : 0 < γ) (hr : 1 ≤ r) (x : X) :
    MemLp (logInvPowVec γ x) (ENNReal.ofReal r) (volume.restrict (Ioo 0 1)) := by
  rw [← intervalLogInvPowVec_zero_one]; exact memLp_intervalLogInvPowVec hγ hr 0 1 x

/-- For $\gamma > 0$ and $x \in X$, `intervalLogInvPowVec γ t₀ t₁ x` belongs to
$\bigcap_{r \ge 1} L^r(t_0, t_1; X)$. -/
theorem mem_interAllLpSubmodule_intervalLogInvPowVec {γ : ℝ} (hγ : 0 < γ) (t₀ t₁ : ℝ) (x : X) :
    AEEqFun.mk (intervalLogInvPowVec γ t₀ t₁ x)
      (stronglyMeasurable_intervalLogInvPowVec γ t₀ t₁ x).aestronglyMeasurable ∈
        interAllLpSubmodule X t₀ t₁ := by
  rw [mem_interAllLpSubmodule_iff]
  exact fun r hr ↦ (memLp_intervalLogInvPowVec hγ hr t₀ t₁ x).ae_eq (AEEqFun.coeFn_mk _ _).symm

/-- For $\gamma > 0$ and $x \in X$, $\phi_\gamma(t) = [\log(1/t)]^\gamma x$ belongs to
$\bigcap_{r \ge 1} L^r(0, 1; X)$. -/
theorem mem_interAllLpSubmodule_logInvPowVec {γ : ℝ} (hγ : 0 < γ) (x : X) :
    AEEqFun.mk (logInvPowVec γ x) (stronglyMeasurable_logInvPowVec γ x).aestronglyMeasurable ∈
      interAllLpSubmodule X 0 1 := by
  simpa [intervalLogInvPowVec_zero_one] using mem_interAllLpSubmodule_intervalLogInvPowVec hγ 0 1 x

/-- For $0 < \gamma \le \sigma$ and every $x \in X$,
$\|\phi_\gamma\|_{K_\sigma(0, 1; X)} = \Gamma(\gamma + 1)\|x\|$ in `ℝ≥0∞`. -/
theorem krENorm_logInvPowVec_of_ge {γ σ : ℝ} (hγ : 0 < γ) (hγσ : γ ≤ σ) (x : X) :
    krENorm σ 0 1 (logInvPowVec γ x) = ENNReal.ofReal (Real.Gamma (γ + 1) * ‖x‖) := by
  refine le_antisymm ?_ ?_
  · rw [krENorm_le_iff]; intro r hr
    rw [eLpNorm_logInvPowVec hγ hr x,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_lt_one.trans_le hr).le _), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (rpow_mul_Gamma_rpow_inv_le_Gamma hγ hγσ hr) (norm_nonneg x))
  · have h1 := le_krENorm_of_one_le (γ := σ) (t₀ := 0) (t₁ := 1) le_rfl (logInvPowVec γ x)
    rwa [eLpNorm_logInvPowVec hγ le_rfl x, Real.one_rpow, ENNReal.ofReal_one, one_mul,
      one_mul, div_one, Real.rpow_one] at h1

/-- For $0 < \gamma \le \sigma$ and every $x \in X$,
$\|\phi_\gamma\|_{K_\sigma(0, 1; X)} = \Gamma(\gamma + 1)\|x\|$. -/
theorem krNorm_logInvPowVec_of_ge {γ σ : ℝ} (hγ : 0 < γ) (hγσ : γ ≤ σ) (x : X) :
    krNorm σ 0 1 (logInvPowVec γ x) = Real.Gamma (γ + 1) * ‖x‖ := by
  rw [krNorm_def, krENorm_logInvPowVec_of_ge hγ hγσ x, ENNReal.toReal_ofReal]
  exact mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (norm_nonneg x)

/-- For $0 < \gamma \le \sigma$ and every $x \in X$, $\phi_\gamma \in K_\sigma(0, 1; X)$. -/
theorem memKR_logInvPowVec_of_ge {γ σ : ℝ} (hγ : 0 < γ) (hγσ : γ ≤ σ) (x : X) :
    MemKR σ 0 1 (logInvPowVec γ x) :=
  MemKR.of_krENorm_lt_top <| by
    rw [krENorm_logInvPowVec_of_ge hγ hγσ x]; exact ENNReal.ofReal_lt_top

theorem krENorm_intervalLogInvPowVec_le_of_ge {γ σ : ℝ} (hγ : 0 < γ) (hγσ : γ ≤ σ)
    (t₀ t₁ : ℝ) (x : X) :
    krENorm σ t₀ t₁ (intervalLogInvPowVec γ t₀ t₁ x) ≤
      ENNReal.ofReal (max 1 (t₁ - t₀) * Real.Gamma (γ + 1) * ‖x‖) := by
  rcases lt_or_ge t₀ t₁ with ht | ht
  · rw [krENorm_le_iff]; intro r hr
    have hr_pos : 0 < r := zero_lt_one.trans_le hr
    have hd : 0 < t₁ - t₀ := sub_pos.mpr ht
    have hM1 : 1 ≤ max 1 (t₁ - t₀) := le_max_left _ _
    have hd_le : (t₁ - t₀) ^ (1 / r) ≤ max 1 (t₁ - t₀) :=
      (Real.rpow_le_rpow hd.le (le_max_right _ _) (by positivity)).trans
        (by simpa using Real.rpow_le_rpow_of_exponent_le hM1 (div_le_one_of_le₀ hr hr_pos.le))
    rw [eLpNorm_intervalLogInvPowVec ht hγ hr x,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hG := rpow_mul_Gamma_rpow_inv_le_Gamma hγ hγσ hr
    calc
      r ^ (-σ) * ((t₁ - t₀) ^ (1 / r) * (Real.Gamma (r * γ + 1)) ^ (1 / r) * ‖x‖)
        = (t₁ - t₀) ^ (1 / r) * (r ^ (-σ) * (Real.Gamma (r * γ + 1)) ^ (1 / r)) * ‖x‖ := by ring
      _ ≤ max 1 (t₁ - t₀) * Real.Gamma (γ + 1) * ‖x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hd_le hG (by positivity) (zero_le_one.trans hM1)) (norm_nonneg x)
  · rw [krENorm_def]; simp [Ioo_eq_empty ht.not_gt]

/-- For $0 < \gamma \le \sigma$ and any $t_0, t_1 \in \mathbb{R}$,
`intervalLogInvPowVec γ t₀ t₁ x` belongs to $K_\sigma(t_0, t_1; X)$. -/
theorem memKR_intervalLogInvPowVec_of_ge {γ σ : ℝ} (hγ : 0 < γ) (hγσ : γ ≤ σ)
    (t₀ t₁ : ℝ) (x : X) : MemKR σ t₀ t₁ (intervalLogInvPowVec γ t₀ t₁ x) :=
  MemKR.of_krENorm_lt_top <|
    (krENorm_intervalLogInvPowVec_le_of_ge hγ hγσ t₀ t₁ x).trans_lt ENNReal.ofReal_lt_top

private theorem div_four_pow_le_factorial (n : ℕ) : ((n : ℝ) / 4) ^ n ≤ (n.factorial : ℝ) := by
  have hexp1_le_four : Real.exp 1 ≤ 4 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hprod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2) = 1 := by rw [← Real.exp_add]; norm_num
    have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have h1 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
        calc
          (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n := by
              gcongr; linarith [Real.add_one_le_exp (1 / (n : ℝ))]
          _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp 1 := by rw [mul_one_div_cancel hn_pos.ne']
      have h2 : (((n : ℝ) + 1) / 4) ^ n ≤ 4 * ((n : ℝ) / 4) ^ n := by
        rw [show ((n : ℝ) + 1) / 4 = ((n : ℝ) / 4) * (1 + 1 / (n : ℝ)) by field_simp [hn_pos.ne'],
          mul_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (h1.trans hexp1_le_four) (by positivity)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      calc
        (((n : ℝ) + 1) / 4) ^ n * (((n : ℝ) + 1) / 4)
          ≤ (4 * ((n : ℝ) / 4) ^ n) * (((n : ℝ) + 1) / 4) := by gcongr
        _ = ((n : ℝ) + 1) * ((n : ℝ) / 4) ^ n := by ring
        _ ≤ ((n : ℝ) + 1) * (n.factorial : ℝ) := by gcongr

/-- For $0 < \sigma < \gamma$, $t_0 < t_1$, and $x \ne 0$, the rescaled benchmark
`intervalLogInvPowVec γ t₀ t₁ x` has infinite $K_\sigma(t_0, t_1; X)$ norm. -/
theorem krENorm_intervalLogInvPowVec_of_lt {σ γ t₀ t₁ : ℝ} {x : X}
    (hσ : 0 < σ) (hσγ : σ < γ) (ht : t₀ < t₁) (hx : x ≠ 0) :
    krENorm σ t₀ t₁ (intervalLogInvPowVec γ t₀ t₁ x) = ⊤ := by
  have hγ : 0 < γ := hσ.trans hσγ
  have hd : 0 < t₁ - t₀ := sub_pos.mpr ht
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let c : ℝ := min 1 (t₁ - t₀) * (γ / 4) ^ γ * ‖x‖
  have hc_pos : 0 < c := by have : 0 < min 1 (t₁ - t₀) := lt_min zero_lt_one hd; positivity
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  have htend : Tendsto (fun n : ℕ ↦ c * ((n : ℝ) / γ) ^ (γ - σ)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hσγ)).comp
      (tendsto_natCast_atTop_atTop.atTop_div_const hγ)).const_mul_atTop hc_pos
  obtain ⟨n, hnM, hn_ge⟩ :=
    ((htend.eventually_ge_atTop (M : ℝ)).and (eventually_ge_atTop (⌈γ⌉₊ + 1))).exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hγ_le_n : γ ≤ n := (Nat.le_ceil γ).trans (by exact_mod_cast (by omega : ⌈γ⌉₊ ≤ n))
  let r : ℝ := (n : ℝ) / γ
  have hr : 1 ≤ r := (one_le_div hγ).mpr hγ_le_n
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hd_low : min 1 (t₁ - t₀) ≤ (t₁ - t₀) ^ (1 / r) := by
    rcases le_or_gt 1 (t₁ - t₀) with hd1 | hd1
    · simpa [min_eq_left hd1] using Real.rpow_le_rpow zero_le_one hd1 (one_div_nonneg.mpr hr_pos.le)
    · simpa [min_eq_right hd1.le] using
        Real.rpow_le_rpow_of_exponent_ge hd hd1.le (div_le_one_of_le₀ hr hr_pos.le)
  have hG_low : (γ / 4) ^ γ * r ^ γ ≤ (Real.Gamma (r * γ + 1)) ^ (1 / r) := by
    rw [show r * γ = n from div_mul_cancel₀ _ hγ.ne', Real.Gamma_nat_eq_factorial]
    calc
      (γ / 4) ^ γ * r ^ γ = ((γ / 4) * r) ^ γ := (Real.mul_rpow (by positivity) hr_pos.le).symm
      _ = ((n : ℝ) / 4) ^ ((n : ℝ) * (1 / r)) := by
          congr 1 <;> (dsimp [r]; field_simp [hn_pos.ne', hγ.ne'])
      _ = (((n : ℝ) / 4) ^ n) ^ (1 / r) := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ ≤ (n.factorial : ℝ) ^ (1 / r) :=
          Real.rpow_le_rpow (by positivity) (div_four_pow_le_factorial n) (by positivity)
  have hterm_low : c * r ^ (γ - σ) ≤
      r ^ (-σ) * ((t₁ - t₀) ^ (1 / r) * (Real.Gamma (r * γ + 1)) ^ (1 / r) * ‖x‖) := by
    have hmul1 : r ^ (-σ) * ((γ / 4) ^ γ * r ^ γ) = (γ / 4) ^ γ * r ^ (γ - σ) := by
      rw [show r ^ (-σ) * ((γ / 4) ^ γ * r ^ γ) = (γ / 4) ^ γ * (r ^ γ * r ^ (-σ)) by ring,
        ← Real.rpow_add hr_pos, sub_eq_add_neg]
    calc
      c * r ^ (γ - σ) = min 1 (t₁ - t₀) * (r ^ (-σ) * ((γ / 4) ^ γ * r ^ γ)) * ‖x‖ := by
            rw [hmul1]; dsimp [c]; ring
      _ ≤ (t₁ - t₀) ^ (1 / r) * (r ^ (-σ) * (Real.Gamma (r * γ + 1)) ^ (1 / r)) * ‖x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hd_low (mul_le_mul_of_nonneg_left hG_low (by positivity))
                (by positivity) (by positivity)) hx_pos.le
      _ = r ^ (-σ) * ((t₁ - t₀) ^ (1 / r) * (Real.Gamma (r * γ + 1)) ^ (1 / r) * ‖x‖) := by ring
  calc
    (M : ℝ≥0∞) = ENNReal.ofReal (M : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ ≤ ENNReal.ofReal (r ^ (-σ) *
          ((t₁ - t₀) ^ (1 / r) * (Real.Gamma (r * γ + 1)) ^ (1 / r) * ‖x‖)) :=
        ENNReal.ofReal_le_ofReal (hnM.trans hterm_low)
    _ = ENNReal.ofReal (r ^ (-σ)) * eLpNorm (intervalLogInvPowVec γ t₀ t₁ x) (ENNReal.ofReal r)
          (volume.restrict (Ioo t₀ t₁)) := by
        rw [eLpNorm_intervalLogInvPowVec ht hγ hr x, ENNReal.ofReal_mul (by positivity)]
    _ ≤ krENorm σ t₀ t₁ (intervalLogInvPowVec γ t₀ t₁ x) := le_krENorm_of_one_le hr _

/-- For $0 < \sigma < \gamma$, $t_0 < t_1$, and $x \ne 0$, `intervalLogInvPowVec γ t₀ t₁ x` does
not belong to $K_\sigma(t_0, t_1; X)$. -/
theorem not_memKR_intervalLogInvPowVec_of_lt {σ γ t₀ t₁ : ℝ} {x : X}
    (hσ : 0 < σ) (hσγ : σ < γ) (ht : t₀ < t₁) (hx : x ≠ 0) :
    ¬ MemKR σ t₀ t₁ (intervalLogInvPowVec γ t₀ t₁ x) :=
  fun h ↦ h.krENorm_ne_top (krENorm_intervalLogInvPowVec_of_lt hσ hσγ ht hx)

/-- For $0 < \sigma < \gamma$ and $x \ne 0$, $\|\phi_\gamma\|_{K_\sigma(0, 1; X)} = \infty$. -/
theorem krENorm_logInvPowVec_of_lt {σ γ : ℝ} {x : X}
    (hσ : 0 < σ) (hσγ : σ < γ) (hx : x ≠ 0) :
    krENorm σ 0 1 (logInvPowVec γ x) = ⊤ := by
  simpa [intervalLogInvPowVec_zero_one] using
    krENorm_intervalLogInvPowVec_of_lt hσ hσγ zero_lt_one hx

/-- For $0 < \sigma < \gamma$ and $x \ne 0$, $\phi_\gamma \notin K_\sigma(0, 1; X)$. -/
theorem not_memKR_logInvPowVec_of_lt {σ γ : ℝ} {x : X}
    (hσ : 0 < σ) (hσγ : σ < γ) (hx : x ≠ 0) : ¬ MemKR σ 0 1 (logInvPowVec γ x) :=
  fun h ↦ h.krENorm_ne_top (krENorm_logInvPowVec_of_lt hσ hσγ hx)

/-- Erratum disproof: when $x = 2 \in \mathbb{R}$ and $0 < \gamma \le \sigma$,
$\|\phi_\gamma\|_{K_\sigma(0, 1; \mathbb{R})} = 2\Gamma(\gamma + 1) \ne \Gamma(\gamma + 1)$. -/
theorem krNorm_logInvPowVec_ne_Gamma {γ σ : ℝ} (hγ : 0 < γ) (hγσ : γ ≤ σ) :
    krNorm σ 0 1 (logInvPowVec γ (2 : ℝ)) ≠ Real.Gamma (γ + 1) := by
  rw [krNorm_logInvPowVec_of_ge hγ hγσ (2 : ℝ), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [Real.Gamma_pos_of_pos (by linarith : 0 < γ + 1)]

/-- Erratum disproof: when $x = 0 \in X$, $\|\phi_\gamma\|_{K_\sigma(0, 1; X)} = 0 \ne \infty$
even for $0 < \sigma < \gamma$, showing that $x \ne 0$ is required for divergence. -/
theorem krENorm_logInvPowVec_zero_ne_top (σ γ : ℝ) :
    krENorm σ 0 1 (logInvPowVec γ (0 : X)) ≠ ⊤ := by simp

theorem memKR_logInvPowVec_zero (σ γ : ℝ) : MemKR σ 0 1 (logInvPowVec γ (0 : X)) := by simp

end LogarithmicBenchmark

/-! ### Strict scale inclusions and degenerate-space disproofs -/

section StrictInclusions

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For $0 < \gamma_1 < \gamma_2$, $t_0 < t_1$, and a nontrivial normed space $X$, the inclusion
$K_{\gamma_1}(t_0, t_1; X) \subsetneq K_{\gamma_2}(t_0, t_1; X)$ is strict. -/
theorem krSubmodule_strictMono [Nontrivial X] {γ₁ γ₂ t₀ t₁ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ : γ₁ < γ₂) (ht : t₀ < t₁) :
    krSubmodule X γ₁ t₀ t₁ < krSubmodule X γ₂ t₀ t₁ := by
  refine lt_of_le_not_ge (krSubmodule_mono X hγ.le t₀ t₁) fun hge ↦ ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hγ₂ : 0 < γ₂ := hγ₁.trans hγ
  let F : ℝ →ₘ[volume.restrict (Ioo t₀ t₁)] X :=
    AEEqFun.mk (intervalLogInvPowVec γ₂ t₀ t₁ x)
      (stronglyMeasurable_intervalLogInvPowVec γ₂ t₀ t₁ x).aestronglyMeasurable
  have hF₂ : F ∈ krSubmodule X γ₂ t₀ t₁ :=
    mem_krSubmodule_iff.mpr <|
      (memKR_intervalLogInvPowVec_of_ge hγ₂ le_rfl t₀ t₁ x).congr_ae (AEEqFun.coeFn_mk _ _).symm
  exact not_memKR_intervalLogInvPowVec_of_lt hγ₁ hγ ht hx
    ((mem_krSubmodule_iff.mp (hge hF₂)).congr_ae (AEEqFun.coeFn_mk _ _))

/-- Erratum disproof: on a subsingleton normed space (such as `PUnit`),
$K_{\gamma_1}(t_0, t_1; X) = K_{\gamma_2}(t_0, t_1; X)$, showing `[Nontrivial X]` is necessary. -/
theorem krSubmodule_eq_subsingleton [Subsingleton X] (γ₁ γ₂ t₀ t₁ : ℝ) :
    krSubmodule X γ₁ t₀ t₁ = krSubmodule X γ₂ t₀ t₁ := by
  ext f
  have hf0 : f = 0 := AEEqFun.ext
    ((EventuallyEq.of_eq (funext fun t ↦ Subsingleton.elim (f t) 0)).trans AEEqFun.coeFn_zero.symm)
  subst hf0
  exact ⟨fun _ ↦ (krSubmodule X γ₂ t₀ t₁).zero_mem, fun _ ↦ (krSubmodule X γ₁ t₀ t₁).zero_mem⟩

/-- For $\gamma > 0$, $t_0 < t_1$, and a nontrivial normed space $X$, the inclusion
$L^\infty(t_0, t_1; X) \subsetneq K_\gamma(t_0, t_1; X)$ is strict. -/
theorem lpSubmodule_top_lt_krSubmodule [Nontrivial X] {γ t₀ t₁ : ℝ}
    (hγ : 0 < γ) (ht : t₀ < t₁) :
    Lp.LpSubmodule ℝ X ⊤ (volume.restrict (Ioo t₀ t₁)) < krSubmodule X γ t₀ t₁ :=
  lt_of_le_of_lt (lpSubmodule_top_le_krSubmodule X (half_pos hγ).le t₀ t₁)
    (krSubmodule_strictMono X (half_pos hγ) (half_lt_self hγ) ht)

/-- Erratum disproof: on a subsingleton normed space (such as `PUnit`),
$L^\infty(t_0, t_1; X) = K_\gamma(t_0, t_1; X)$, showing `[Nontrivial X]` is necessary. -/
theorem lpSubmodule_top_eq_krSubmodule_subsingleton [Subsingleton X] (γ t₀ t₁ : ℝ) :
    Lp.LpSubmodule ℝ X ⊤ (volume.restrict (Ioo t₀ t₁)) = krSubmodule X γ t₀ t₁ := by
  ext f
  have hf0 : f = 0 := AEEqFun.ext
    ((EventuallyEq.of_eq (funext fun t ↦ Subsingleton.elim (f t) 0)).trans AEEqFun.coeFn_zero.symm)
  subst hf0
  exact ⟨fun _ ↦ (krSubmodule X γ t₀ t₁).zero_mem, fun _ ↦ (Lp.LpSubmodule ℝ X ⊤ _).zero_mem⟩

end StrictInclusions

end Papers.arxiv_2408_10180
