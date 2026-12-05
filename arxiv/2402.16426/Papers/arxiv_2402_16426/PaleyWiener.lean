module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nenad Teofanov, Filip Tomić, Stefan Tutić,
   "Band-limited wavelets beyond Gevrey regularity", arXiv:2402.16426,
   https://arxiv.org/abs/2402.16426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PaleyWienerEntire
public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2402_16426.AssociatedFunctions
public import Papers.arxiv_2402_16426.ExtendedGevrey

import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extended Gevrey Paley–Wiener Theorem and Gelfand–Shilov Leibniz Inequality

This module formalizes Section 3 results (Proposition 3.4, Lemma 3.5, and Remark 3.6) of
Teofanov, Tomić, and Tutić, *Band-limited wavelets beyond Gevrey regularity* (`arXiv:2402.16426`),
using only standard Lean axioms:

1. **Fourier integration by parts and Proposition 3.4 (`NASPW`)**:
   For $f \in C_c^\infty(\mathbb{R})$, $\eta^n \widehat{f}(\eta) = i^n \widehat{f^{(n)}}(\eta)$
   (`pow_mul_angularInvFourier_of_compact_contDiff`), the $T_{\tau,\sigma}$ decay estimate
   (`angularInvFourier_norm_le_exp_neg_assocFunc`), and Proposition 3.4
   (`paleyWiener_extendedGevrey`): for $\sigma > 1$ and $f \in \mathcal{D}_\sigma(\mathbb{R})$,
   $\widehat{f}$ is entire/real-analytic and satisfies
   $|\widehat{f}(\eta)| \le C_h \exp(-h\, T_\sigma(|\eta|))$ for every $h > 0$ and sufficiently
   large $|\eta|$.
2. **Gelfand–Shilov Leibniz inequality (Lemma 3.5, `LemaNejednakost`)**:
   Stated over any real normed space $E$ (`gelfandShilov_mul_pow_iteratedDeriv_bound_at`,
   `gelfandShilov_mul_pow_iteratedDeriv_bound`, and scalar specializations to $\mathbb{R}$ and
   $\mathbb{C}$), preserving $x^k \varphi^{(q)}(x)$ bounds for $(x^k \varphi(x))^{(q)}$ whenever
   $k q \, m_{k-1,q-1} / m_{k,q} \le \gamma (k + q)^\theta$ with $\theta \le 1$.
3. **Remark 3.6 (`RemarkNejednakost`)**:
   The weight $m_{k,q}^{s,\tau,\sigma} = (k!)^s M_q^{\tau,\sigma}$ (`remarkWeight`) satisfies the
   condition of Lemma 3.5 uniformly for $0 \le s \le 1$ with $\theta = 1 - s$ and a constant $C > 1$
   independent of $s$ (`remarkWeight_satisfies_cond`), yielding `gelfandShilov_remarkWeight_bound`.

## Main declarations

* `Papers.arxiv_2402_16426.pow_mul_angularInvFourier_of_compact_contDiff`,
  `Papers.arxiv_2402_16426.norm_angularInvFourier_pow_le`,
  `Papers.arxiv_2402_16426.angularInvFourier_norm_le_exp_neg_assocFunc`,
  `Papers.arxiv_2402_16426.paleyWiener_extendedGevrey`,
  `Papers.arxiv_2402_16426.paleyWiener_extendedGevrey_roumieu`.
* `Papers.arxiv_2402_16426.iteratedDeriv_smul_real`,
  `Papers.arxiv_2402_16426.gelfandShilov_mul_pow_iteratedDeriv_bound_at`,
  `Papers.arxiv_2402_16426.gelfandShilov_mul_pow_iteratedDeriv_bound`,
  `Papers.arxiv_2402_16426.gelfandShilov_mul_pow_iteratedDeriv_bound_complex`,
  `Papers.arxiv_2402_16426.gelfandShilov_mul_pow_iteratedDeriv_bound_real`.
* `Papers.arxiv_2402_16426.remarkWeight`,
  `Papers.arxiv_2402_16426.remarkWeight_pos`,
  `Papers.arxiv_2402_16426.remarkWeight_satisfies_cond`,
  `Papers.arxiv_2402_16426.gelfandShilov_remarkWeight_bound`,
  `Papers.arxiv_2402_16426.gelfandShilov_remarkWeight_bound_uniform`,
  `Papers.arxiv_2402_16426.gelfandShilov_remarkWeight_bound_complex`.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2402_16426

/-! ### 1. Fourier Integration by Parts and Proposition 3.4 (`NASPW`) -/

section PaleyWiener

private lemma support_iteratedDeriv_subset_tsupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (f : ℝ → E) :
    Function.support (iteratedDeriv n f) ⊆ tsupport f := by
  intro x hx
  by_contra hnot
  have heq : Set.EqOn f 0 (tsupport f)ᶜ := fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
  have hderiv := heq.iteratedDeriv_of_isOpen (isClosed_tsupport f).isOpen_compl n hnot
  have h0 : iteratedDeriv n (0 : ℝ → E) x = 0 := by simp
  rw [h0] at hderiv
  exact hx hderiv

private lemma hasDerivAt_cexp_I_mul (x η : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (η : ℂ)))
      (Complex.exp (Complex.I * (x : ℂ) * (η : ℂ)) * (Complex.I * (η : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) * (η : ℂ))
      (Complex.I * (η : ℂ)) x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul Complex.I).mul_const (η : ℂ)
  exact hlin.cexp

private lemma norm_cexp_I_mul_real (x η : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ) * (η : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (Complex.I * (x : ℂ) * (η : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]

private lemma mul_angularInvFourier_eq_I_mul_deriv {f : ℝ → ℂ} (hf_supp : HasCompactSupport f)
    (hf_cd : ContDiff ℝ ∞ f) (η : ℝ) :
    (η : ℂ) * angularInvFourier f (η : ℂ) =
      Complex.I * angularInvFourier (deriv f) (η : ℂ) := by
  let e : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (x : ℂ) * (η : ℂ))
  let g : ℝ → ℂ := fun x ↦ f x * e x
  let g' : ℝ → ℂ := fun x ↦ deriv f x * e x + (Complex.I * (η : ℂ)) * g x
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable (by simp)
  have hf_cont : Continuous f := hf_cd.continuous
  have hdf_cont : Continuous (deriv f) := hf_cd.continuous_deriv (by simp)
  have he_cont : Continuous e := by fun_prop
  have hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    have hmul := (hf_diff x).hasDerivAt.mul (hasDerivAt_cexp_I_mul x η)
    convert hmul using 1
    dsimp only [g, g', e]
    ring
  have hg_int : Integrable g volume :=
    (hf_cont.mul he_cont).integrable_of_hasCompactSupport hf_supp.mul_right
  have hdf_int : Integrable (fun x : ℝ ↦ deriv f x * e x) volume :=
    (hdf_cont.mul he_cont).integrable_of_hasCompactSupport hf_supp.deriv.mul_right
  have hg'_int : Integrable g' volume := hdf_int.add (hg_int.const_mul _)
  have hint0 : ∫ x : ℝ, g' x = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv hg'_int hg_int
  have hsplit : ∫ x : ℝ, g' x =
      angularInvFourier (deriv f) (η : ℂ) +
        (Complex.I * (η : ℂ)) * angularInvFourier f (η : ℂ) := by
    dsimp only [g', g]
    rw [integral_add hdf_int (hg_int.const_mul _), integral_const_mul,
      angularInvFourier_apply, angularInvFourier_apply]
  rw [hsplit] at hint0
  have hmul := congr_arg (-Complex.I * ·) hint0
  simp only [mul_add, mul_zero] at hmul
  have hI : -Complex.I * (Complex.I * (η : ℂ) * angularInvFourier f (η : ℂ)) =
      (η : ℂ) * angularInvFourier f (η : ℂ) := by
    calc -Complex.I * (Complex.I * (η : ℂ) * angularInvFourier f (η : ℂ))
        = -(Complex.I * Complex.I) * ((η : ℂ) * angularInvFourier f (η : ℂ)) := by ring
      _ = (η : ℂ) * angularInvFourier f (η : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [hI] at hmul
  linear_combination hmul

/-- Fourier integration by parts on `ℝ`: for $f \in C_c^\infty(\mathbb{R})$, $n \in \mathbb{N}_0$,
and $\eta \in \mathbb{R}$,
$\eta^n \widehat{f}(\eta) = i^n \widehat{f^{(n)}}(\eta)$. -/
theorem pow_mul_angularInvFourier_of_compact_contDiff {f : ℝ → ℂ} (hf_supp : HasCompactSupport f)
    (hf_cd : ContDiff ℝ ∞ f) (n : ℕ) (η : ℝ) :
    (η : ℂ) ^ n * angularInvFourier f (η : ℂ) =
      Complex.I ^ n * angularInvFourier (iteratedDeriv n f) (η : ℂ) := by
  induction n generalizing f with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    have hdf_cd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf_cd).2
    calc (η : ℂ) ^ (n + 1) * angularInvFourier f (η : ℂ)
        = (η : ℂ) ^ n * ((η : ℂ) * angularInvFourier f (η : ℂ)) := by rw [pow_succ]; ring
      _ = (η : ℂ) ^ n * (Complex.I * angularInvFourier (deriv f) (η : ℂ)) := by
          rw [mul_angularInvFourier_eq_I_mul_deriv hf_supp hf_cd η]
      _ = Complex.I * ((η : ℂ) ^ n * angularInvFourier (deriv f) (η : ℂ)) := by ring
      _ = Complex.I * (Complex.I ^ n * angularInvFourier (iteratedDeriv n (deriv f)) (η : ℂ)) := by
          rw [ih hf_supp.deriv hdf_cd]
      _ = Complex.I ^ (n + 1) * angularInvFourier (iteratedDeriv (n + 1) f) (η : ℂ) := by
          rw [pow_succ', mul_assoc, iteratedDeriv_succ']

/-- For any $g : \mathbb{R} \to \mathbb{C}$ and $\eta \in \mathbb{R}$,
$|\widehat{g}(\eta)| \le \int_{\mathbb{R}} |g(x)|\,\mathrm{d}x$. -/
theorem norm_angularInvFourier_le_integral_norm (g : ℝ → ℂ) (η : ℝ) :
    ‖angularInvFourier g (η : ℂ)‖ ≤ ∫ x : ℝ, ‖g x‖ := by
  rw [angularInvFourier_apply]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_mul, norm_cexp_I_mul_real, mul_one]

/-- Derivative moment bound for `angularInvFourier`: if $\mathrm{supp}\,f \subseteq [-R, R]$
($R \ge 0$) and $f \in C^\infty(\mathbb{R})$, then for all $n \in \mathbb{N}_0$ and
$\eta \in \mathbb{R}$,
$|\eta|^n |\widehat{f}(\eta)| \le \int_{-R}^{R} |f^{(n)}(x)|\,\mathrm{d}x$. -/
theorem norm_angularInvFourier_pow_le {f : ℝ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hsupp : Function.support f ⊆ Set.Icc (-R) R) (hf_cd : ContDiff ℝ ∞ f) (n : ℕ) (η : ℝ) :
    |η| ^ n * ‖angularInvFourier f (η : ℂ)‖ ≤ ∫ x in (-R)..R, ‖iteratedDeriv n f x‖ := by
  have hf_supp : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  have hnorm_eq : |η| ^ n * ‖angularInvFourier f (η : ℂ)‖ =
      ‖angularInvFourier (iteratedDeriv n f) (η : ℂ)‖ := by
    calc |η| ^ n * ‖angularInvFourier f (η : ℂ)‖
        = ‖(η : ℂ) ^ n * angularInvFourier f (η : ℂ)‖ := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖Complex.I ^ n * angularInvFourier (iteratedDeriv n f) (η : ℂ)‖ := by
          rw [pow_mul_angularInvFourier_of_compact_contDiff hf_supp hf_cd n η]
      _ = ‖angularInvFourier (iteratedDeriv n f) (η : ℂ)‖ := by
          rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  have htsupp : tsupport f ⊆ Set.Icc (-R) R := closure_minimal hsupp isClosed_Icc
  have hsupp_n : Function.support (iteratedDeriv n f) ⊆ Set.Icc (-R) R :=
    (support_iteratedDeriv_subset_tsupport n f).trans htsupp
  have hint_eq : (∫ x : ℝ, ‖iteratedDeriv n f x‖) = ∫ x in (-R)..R, ‖iteratedDeriv n f x‖ := by
    have hcompl : ∀ x : ℝ, x ∉ Set.Icc (-R) R → ‖iteratedDeriv n f x‖ = 0 := fun x hx ↦ by
      have h0 : iteratedDeriv n f x = 0 :=
        Function.notMem_support.mp (fun hmem ↦ hx (hsupp_n hmem))
      rw [h0, norm_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith)]
  rw [hnorm_eq, ← hint_eq]
  exact norm_angularInvFourier_le_integral_norm (iteratedDeriv n f) η

/-- Uniform supremum bound for `angularInvFourier`: if $\mathrm{supp}\,f \subseteq [-R, R]$
($R \ge 0$), $f \in C^\infty(\mathbb{R})$, and $|f^{(n)}(x)| \le M$ on $[-R, R]$, then
$|\eta|^n |\widehat{f}(\eta)| \le 2 R M$. -/
theorem norm_angularInvFourier_pow_le_const {f : ℝ → ℂ} {R M : ℝ} (hR : 0 ≤ R)
    (hsupp : Function.support f ⊆ Set.Icc (-R) R) (hf_cd : ContDiff ℝ ∞ f)
    {n : ℕ} (hbd : ∀ x ∈ Set.Icc (-R) R, ‖iteratedDeriv n f x‖ ≤ M) (η : ℝ) :
    |η| ^ n * ‖angularInvFourier f (η : ℂ)‖ ≤ 2 * R * M := by
  have hle : ∫ x in (-R)..R, ‖iteratedDeriv n f x‖ ≤ ∫ _ in (-R)..R, M := by
    refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const fun x hx ↦
      hbd x hx
    exact (hf_cd.continuous_iteratedDeriv n (by simp)).norm.intervalIntegrable (-R) R
  refine (norm_angularInvFourier_pow_le hR hsupp hf_cd n η).trans (hle.trans_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Paley–Wiener $T_{\tau,\sigma}$ bound (`PWsaT`, eq. (25)): for $\tau > 0$, $\sigma > 1$, and
$f \in \mathcal{D}_{(\tau,\sigma)}(\mathbb{R})$, there exists $C > 0$ such that
$|\widehat{f}(\eta)| \le C \exp(-T_{\tau,\sigma}(|\eta|))$ for all $\eta \ne 0$. -/
theorem angularInvFourier_norm_le_exp_neg_assocFunc {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ)
    {f : ℝ → ℂ} (hf : CompactExtendedGevreyBeurling τ σ (fun1D f)) :
    ∃ C > (0 : ℝ), ∀ η : ℝ, η ≠ 0 →
      ‖angularInvFourier f (η : ℂ)‖ ≤ C * Real.exp (-assocFunc τ σ |η|) := by
  rw [compactExtendedGevreyBeurling_fun1D_iff] at hf
  obtain ⟨hf_supp, hf_cd, hbd⟩ := hf
  obtain ⟨R₀, hR₀⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right R₀ 1)
  have hsupp_Icc : Function.support f ⊆ Set.Icc (-R) R := fun x hx ↦ by
    have hmem : x ∈ Metric.closedBall (0 : ℝ) R₀ := hR₀ (subset_tsupport f hx)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact abs_le.mp (hmem.trans (le_max_left R₀ 1))
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := hbd (Set.Icc (-R) R) isCompact_Icc 1 zero_lt_one
  refine ⟨2 * R * C₀, by positivity, fun η hη ↦ ?_⟩
  refine le_mul_exp_neg_assocFunc hτ hσ.le (abs_pos.mpr hη) fun p ↦ ?_
  have hsup : ∀ x ∈ Set.Icc (-R) R, ‖iteratedDeriv p f x‖ ≤ C₀ * extendedGevreyM τ σ p := by
    intro x hx
    simpa [Real.one_rpow, mul_one] using hC₀_bd p x hx
  have hpow := norm_angularInvFourier_pow_le_const hR_pos.le hsupp_Icc hf_cd hsup η
  simpa [mul_assoc] using hpow

/-- Projective Beurling Paley–Wiener $T_{\tau,\sigma}$ bound: for $\sigma > 1$ and
$f \in \mathcal{D}_\sigma(\mathbb{R})$, for every $\tau > 0$ there exists $C_\tau > 0$ such that
$|\widehat{f}(\eta)| \le C_\tau \exp(-T_{\tau,\sigma}(|\eta|))$ for all $\eta \ne 0$. -/
theorem angularInvFourier_norm_le_exp_neg_assocFunc_inter {σ : ℝ} (hσ : 1 < σ) {f : ℝ → ℂ}
    (hf : CompactExtendedGevreyBeurlingInter σ (fun1D f)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C > (0 : ℝ), ∀ η : ℝ, η ≠ 0 →
      ‖angularInvFourier f (η : ℂ)‖ ≤ C * Real.exp (-assocFunc τ σ |η|) :=
  angularInvFourier_norm_le_exp_neg_assocFunc hτ hσ
    ((compactExtendedGevreyBeurlingInter_iff_forall σ (fun1D f)).mp hf τ hτ)

/-- Roumieu Paley–Wiener $T_{\tau,\sigma}$ bound: if $0 < \tau_0 < \tau$, $\sigma > 1$, and
$f \in \mathcal{D}_{\{\tau_0,\sigma\}}(\mathbb{R})$, then there exists $C > 0$ such that
$|\widehat{f}(\eta)| \le C \exp(-T_{\tau,\sigma}(|\eta|))$ for all $\eta \ne 0$. -/
theorem angularInvFourier_norm_le_exp_neg_assocFunc_roumieu {τ₀ τ σ : ℝ} (hτ₀ : τ₀ < τ)
    (hτ : 0 < τ) (hσ : 1 < σ) {f : ℝ → ℂ} (hf : CompactExtendedGevreyRoumieu τ₀ σ (fun1D f)) :
    ∃ C > (0 : ℝ), ∀ η : ℝ, η ≠ 0 →
      ‖angularInvFourier f (η : ℂ)‖ ≤ C * Real.exp (-assocFunc τ σ |η|) :=
  angularInvFourier_norm_le_exp_neg_assocFunc hτ hσ
    ⟨hf.1, hf.2.toBeurling_of_lt_tau hτ₀ (zero_lt_one.trans hσ)⟩

/-- Entire complex differentiability of $\widehat{f}$ for any continuous compactly supported
$f : \mathbb{R} \to \mathbb{C}$. -/
theorem differentiable_angularInvFourier_of_compact_continuous {f : ℝ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_cont : Continuous f) :
    Differentiable ℂ (angularInvFourier f) := by
  obtain ⟨R, hR⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hf_int : Integrable f volume := hf_cont.integrable_of_hasCompactSupport hf_supp
  refine differentiable_angularInvFourier_of_support (σ := R) hf_int
    (Eventually.of_forall fun k hk ↦ ?_)
  by_contra hne
  have hk_mem : k ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport f hne)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hk_mem
  linarith

/-- Complex analyticity of $\widehat{f}$ on $\mathbb{C}$ for continuous compactly supported $f$. -/
theorem analyticOnNhd_angularInvFourier_of_compact_continuous {f : ℝ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_cont : Continuous f) :
    AnalyticOnNhd ℂ (angularInvFourier f) Set.univ :=
  let h := differentiable_angularInvFourier_of_compact_continuous hf_supp hf_cont
  h.differentiableOn.analyticOnNhd isOpen_univ

/-- Real analyticity of $\eta \mapsto \widehat{f}(\eta)$ on $\mathbb{R}$ for continuous compactly
supported $f$. -/
theorem analyticOnNhd_real_angularInvFourier_of_compact_continuous {f : ℝ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_cont : Continuous f) :
    AnalyticOnNhd ℝ (fun η : ℝ ↦ angularInvFourier f (η : ℂ)) Set.univ :=
  (analyticOnNhd_angularInvFourier_of_compact_continuous hf_supp hf_cont).restrictScalars.comp
    (Complex.ofRealCLM.analyticOnNhd Set.univ) (Set.mapsTo_univ _ _)

/-- **Proposition 3.4 (`NASPW`)**: Let $\sigma > 1$ and $f \in \mathcal{D}_\sigma(\mathbb{R})$.
Then $\widehat{f}$ is entire on $\mathbb{C}$ (and real-analytic on $\mathbb{R}$), and for every
$h > 0$ there exist $C > 0$ and $R > 1$ such that for all $|\eta| \ge R$,
$$|\widehat{f}(\eta)| \le C \exp\bigl(-h\, T_\sigma(|\eta|)\bigr).$$ -/
theorem paleyWiener_extendedGevrey {σ : ℝ} (hσ : 1 < σ) {f : ℝ → ℂ}
    (hf : CompactExtendedGevreyBeurlingInter σ (fun1D f)) :
    Differentiable ℂ (angularInvFourier f) ∧
      AnalyticOnNhd ℂ (angularInvFourier f) Set.univ ∧
      AnalyticOnNhd ℝ (fun η : ℝ ↦ angularInvFourier f (η : ℂ)) Set.univ ∧
      ∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R > (1 : ℝ), ∀ η : ℝ, R ≤ |η| →
        ‖angularInvFourier f (η : ℂ)‖ ≤ C * Real.exp (-h * lambertAssocFunc σ |η|) := by
  have hf_supp : HasCompactSupport f :=
    (hasCompactSupport_fun1D_iff f).mp hf.hasCompactSupport
  have hf_cont : Continuous f := ((contDiff_fun1D_iff f).mp hf.contDiff).continuous
  refine ⟨differentiable_angularInvFourier_of_compact_continuous hf_supp hf_cont,
    analyticOnNhd_angularInvFourier_of_compact_continuous hf_supp hf_cont,
    analyticOnNhd_real_angularInvFourier_of_compact_continuous hf_supp hf_cont,
    fun h hh ↦ ?_⟩
  obtain ⟨_, _, B_σ, hB_σ, hasymp⟩ := assocFunc_asymptotic_bounds hσ
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  let τ : ℝ := (B_σ / h) ^ (σ - 1)
  have hτ : 0 < τ := Real.rpow_pos_of_pos (div_pos hB_σ hh) _
  obtain ⟨_, _, B_tilde, hB_tilde, k₀, hk₀, hbound⟩ := hasymp hτ
  obtain ⟨C₂, hC₂, hPW⟩ := angularInvFourier_norm_le_exp_neg_assocFunc_inter hσ hf hτ
  have hcoef : B_σ * τ ^ (-(1 / (σ - 1))) = h := by
    dsimp only [τ]
    rw [← Real.rpow_mul (div_pos hB_σ hh).le, mul_neg,
      mul_one_div_cancel hσ1.ne', Real.rpow_neg_one, inv_div]
    field_simp [hB_σ.ne']
  refine ⟨C₂ * Real.exp (-B_tilde), mul_pos hC₂ (Real.exp_pos _), k₀, hk₀, fun η hη ↦ ?_⟩
  have hη_ne : η ≠ 0 := abs_pos.mp (zero_lt_one.trans (hk₀.trans_le hη))
  have hlo : h * lambertAssocFunc σ |η| + B_tilde ≤ assocFunc τ σ |η| := by
    rw [one_div] at hcoef
    simpa [hcoef] using (hbound |η| hη).1
  have hexp : Real.exp (-assocFunc τ σ |η|) ≤
      Real.exp (-B_tilde) * Real.exp (-h * lambertAssocFunc σ |η|) := by
    calc Real.exp (-assocFunc τ σ |η|)
        ≤ Real.exp (-(h * lambertAssocFunc σ |η| + B_tilde)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-B_tilde) * Real.exp (-h * lambertAssocFunc σ |η|) := by
          rw [neg_add, Real.exp_add, mul_comm, neg_mul]
  calc ‖angularInvFourier f (η : ℂ)‖
      ≤ C₂ * Real.exp (-assocFunc τ σ |η|) := hPW η hη_ne
    _ ≤ C₂ * (Real.exp (-B_tilde) * Real.exp (-h * lambertAssocFunc σ |η|)) :=
        mul_le_mul_of_nonneg_left hexp hC₂.le
    _ = C₂ * Real.exp (-B_tilde) * Real.exp (-h * lambertAssocFunc σ |η|) := by ring

/-- Roumieu intersection variant of Proposition 3.4 (`NASPW`), via
$\mathcal{D}_\sigma(\mathbb{R}) = \bigcap_{\tau > 0} \mathcal{D}_{\{\tau,\sigma\}}(\mathbb{R})$. -/
theorem paleyWiener_extendedGevrey_roumieu {σ : ℝ} (hσ : 1 < σ) {f : ℝ → ℂ}
    (hf : CompactExtendedGevreyRoumieuInter σ (fun1D f)) :
    Differentiable ℂ (angularInvFourier f) ∧
      AnalyticOnNhd ℂ (angularInvFourier f) Set.univ ∧
      AnalyticOnNhd ℝ (fun η : ℝ ↦ angularInvFourier f (η : ℂ)) Set.univ ∧
      ∀ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ R > (1 : ℝ), ∀ η : ℝ, R ≤ |η| →
        ‖angularInvFourier f (η : ℂ)‖ ≤ C * Real.exp (-h * lambertAssocFunc σ |η|) :=
  paleyWiener_extendedGevrey hσ
    ((compactExtendedGevreyBeurlingInter_iff_roumieuInter (zero_lt_one.trans hσ)).mpr hf)

end PaleyWiener

/-! ### 2. Gelfand–Shilov Leibniz Inequality (Lemma 3.5, `LemaNejednakost`) -/

section GelfandShilovLeibniz

/-- General real-scalar Leibniz rule for iterated derivatives of `(f : ℝ → ℝ) • (φ : ℝ → E)`
in any real normed space `E`. -/
theorem iteratedDeriv_smul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} {φ : ℝ → E} {q : ℕ} {x : ℝ}
    (hf : ContDiffAt ℝ q f x) (hφ : ContDiffAt ℝ q φ x) :
    iteratedDeriv q (fun y : ℝ ↦ f y • φ y) x = ∑ j ∈ Finset.range (q + 1),
      q.choose j • iteratedDeriv j f x • iteratedDeriv (q - j) φ x := by
  change iteratedDeriv q (f • φ) x = _
  simpa only [iteratedDerivWithin_univ] using
    iteratedDerivWithin_smul (Set.mem_univ x) uniqueDiffOn_univ
      hf.contDiffWithinAt hφ.contDiffWithinAt

private lemma gelfandShilov_m_telescope {m : ℕ → ℕ → ℝ} (hm_pos : ∀ k q : ℕ, 0 < m k q)
    {γ θ : ℝ} (hγ : 0 < γ) (hθ : θ ≤ 1)
    (hm_cond : ∀ k q : ℕ, 1 ≤ k → 1 ≤ q →
      (k : ℝ) * (q : ℝ) * (m (k - 1) (q - 1) / m k q) ≤ γ * ((k + q : ℕ) : ℝ) ^ θ)
    {k q : ℕ} :
    ∀ j : ℕ, j ≤ k → j ≤ q →
      (q.descFactorial j : ℝ) * (k.descFactorial j : ℝ) * m (k - j) (q - j) ≤
        (γ * ((k + q : ℕ) : ℝ)) ^ j * m k q
  | 0, _, _ => by simp
  | j + 1, hjk, hjq => by
    have ih := gelfandShilov_m_telescope hm_pos hγ hθ hm_cond (k := k) (q := q) j
      (Nat.le_of_succ_le hjk) (Nat.le_of_succ_le hjq)
    have hkj : 1 ≤ k - j := by omega
    have hqj : 1 ≤ q - j := by omega
    have hsum_ge1 : (1 : ℝ) ≤ (((k - j) + (q - j) : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ (k - j) + (q - j) by omega)
    have hsum_le : (((k - j) + (q - j) : ℕ) : ℝ) ≤ ((k + q : ℕ) : ℝ) := by
      exact_mod_cast (show (k - j) + (q - j) ≤ k + q by omega)
    have hrpow_le : (((k - j) + (q - j) : ℕ) : ℝ) ^ θ ≤ ((k + q : ℕ) : ℝ) := by
      calc (((k - j) + (q - j) : ℕ) : ℝ) ^ θ
          ≤ (((k - j) + (q - j) : ℕ) : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hsum_ge1 hθ
        _ = (((k - j) + (q - j) : ℕ) : ℝ) := Real.rpow_one _
        _ ≤ ((k + q : ℕ) : ℝ) := hsum_le
    have hstep_div := hm_cond (k - j) (q - j) hkj hqj
    have hm_kj_pos : 0 < m (k - j) (q - j) := hm_pos (k - j) (q - j)
    have hstep_mul : ((k - j : ℕ) : ℝ) * ((q - j : ℕ) : ℝ) * m (k - (j + 1)) (q - (j + 1)) ≤
        γ * ((k + q : ℕ) : ℝ) * m (k - j) (q - j) := by
      have h1 : ((k - j : ℕ) : ℝ) * ((q - j : ℕ) : ℝ) *
          (m (k - j - 1) (q - j - 1) / m (k - j) (q - j)) ≤
          γ * ((k + q : ℕ) : ℝ) :=
        hstep_div.trans (mul_le_mul_of_nonneg_left hrpow_le hγ.le)
      have h2 := mul_le_mul_of_nonneg_right h1 hm_kj_pos.le
      have hsubk : k - (j + 1) = k - j - 1 := by omega
      have hsubq : q - (j + 1) = q - j - 1 := by omega
      rw [hsubk, hsubq]
      calc ((k - j : ℕ) : ℝ) * ((q - j : ℕ) : ℝ) * m (k - j - 1) (q - j - 1)
          = ((k - j : ℕ) : ℝ) * ((q - j : ℕ) : ℝ) *
              (m (k - j - 1) (q - j - 1) / m (k - j) (q - j)) * m (k - j) (q - j) := by
            field_simp [hm_kj_pos.ne']
        _ ≤ γ * ((k + q : ℕ) : ℝ) * m (k - j) (q - j) := h2
    have hdesc_q : (q.descFactorial (j + 1) : ℝ) = (q.descFactorial j : ℝ) * ((q - j : ℕ) : ℝ) := by
      exact_mod_cast (Nat.descFactorial_succ q j).trans (Nat.mul_comm _ _)
    have hdesc_k : (k.descFactorial (j + 1) : ℝ) = (k.descFactorial j : ℝ) * ((k - j : ℕ) : ℝ) := by
      exact_mod_cast (Nat.descFactorial_succ k j).trans (Nat.mul_comm _ _)
    rw [hdesc_q, hdesc_k]
    calc ((q.descFactorial j : ℝ) * ((q - j : ℕ) : ℝ)) *
            ((k.descFactorial j : ℝ) * ((k - j : ℕ) : ℝ)) * m (k - (j + 1)) (q - (j + 1))
        = ((q.descFactorial j : ℝ) * (k.descFactorial j : ℝ)) *
            (((k - j : ℕ) : ℝ) * ((q - j : ℕ) : ℝ) * m (k - (j + 1)) (q - (j + 1))) := by ring
      _ ≤ ((q.descFactorial j : ℝ) * (k.descFactorial j : ℝ)) *
            (γ * ((k + q : ℕ) : ℝ) * m (k - j) (q - j)) :=
          mul_le_mul_of_nonneg_left hstep_mul (by positivity)
      _ = (γ * ((k + q : ℕ) : ℝ)) *
            ((q.descFactorial j : ℝ) * (k.descFactorial j : ℝ) * m (k - j) (q - j)) := by ring
      _ ≤ (γ * ((k + q : ℕ) : ℝ)) * ((γ * ((k + q : ℕ) : ℝ)) ^ j * m k q) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (γ * ((k + q : ℕ) : ℝ)) ^ (j + 1) * m k q := by rw [pow_succ']; ring

/-- Explicit-constants pointwise version of **Lemma 3.5 (`LemaNejednakost`)** over any real
normed space `E`: with $A_1 = A \exp(\gamma / (AB))$, $B_1 = B \exp(\gamma / (AB))$, and
$C_1 = C$ (all independent of $x$ and $\varphi$). -/
theorem gelfandShilov_mul_pow_iteratedDeriv_bound_at_explicit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E} (hφ : ContDiff ℝ ∞ φ)
    {m : ℕ → ℕ → ℝ} (hm_pos : ∀ k q : ℕ, 0 < m k q)
    {A B C γ θ : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 ≤ C) (hγ : 0 < γ) (hθ : θ ≤ 1)
    (hm_cond : ∀ k q : ℕ, 1 ≤ k → 1 ≤ q →
      (k : ℝ) * (q : ℝ) * (m (k - 1) (q - 1) / m k q) ≤ γ * ((k + q : ℕ) : ℝ) ^ θ)
    {x : ℝ} (hx : ∀ k q : ℕ, ‖x ^ k • iteratedDeriv q φ x‖ ≤ C * A ^ k * B ^ q * m k q)
    (k q : ℕ) :
    ‖iteratedDeriv q (fun y : ℝ ↦ y ^ k • φ y) x‖ ≤
      C * (A * Real.exp (γ / (A * B))) ^ k * (B * Real.exp (γ / (A * B))) ^ q * m k q := by
  have hleib : iteratedDeriv q (fun y : ℝ ↦ y ^ k • φ y) x =
      ∑ j ∈ Finset.range (min k q + 1),
        q.choose j • ((k.descFactorial j : ℝ) * x ^ (k - j)) • iteratedDeriv (q - j) φ x := by
    have hpow_cd : ContDiffAt ℝ q (fun y : ℝ ↦ y ^ k) x := by fun_prop
    rw [iteratedDeriv_smul_real hpow_cd (hφ.contDiffAt.of_le (by simp))]
    have hcut : ∑ j ∈ Finset.range (q + 1),
        q.choose j • iteratedDeriv j (fun y : ℝ ↦ y ^ k) x • iteratedDeriv (q - j) φ x =
        ∑ j ∈ Finset.range (min k q + 1),
          q.choose j • iteratedDeriv j (fun y : ℝ ↦ y ^ k) x • iteratedDeriv (q - j) φ x := by
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ ?_).symm
      rw [Finset.mem_range] at hj hnot
      have hkj : k < j := by omega
      rw [iteratedDeriv_pow k j, Nat.descFactorial_eq_zero_iff_lt.mpr hkj]
      simp
    rw [hcut]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_pow k j]
  rw [hleib]
  have hm_nonneg : 0 ≤ C * A ^ k * B ^ q * m k q :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (pow_nonneg hA.le k)) (pow_nonneg hB.le q))
      (hm_pos k q).le
  have hterm_le : ∀ j ∈ Finset.range (min k q + 1),
      ‖q.choose j • ((k.descFactorial j : ℝ) * x ^ (k - j)) • iteratedDeriv (q - j) φ x‖ ≤
        C * A ^ k * B ^ q * m k q *
          ((γ / (A * B) * ((k + q : ℕ) : ℝ)) ^ j / (j.factorial : ℝ)) := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    have hjk : j ≤ k := by omega
    have hjq : j ≤ q := by omega
    have hnorm :
        ‖q.choose j • ((k.descFactorial j : ℝ) * x ^ (k - j)) • iteratedDeriv (q - j) φ x‖ =
          ((q.choose j : ℝ) * (k.descFactorial j : ℝ)) *
            ‖x ^ (k - j) • iteratedDeriv (q - j) φ x‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ (q.choose j), smul_smul, ← mul_assoc, ← smul_smul,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have htele := gelfandShilov_m_telescope hm_pos hγ hθ hm_cond j hjk hjq
    have hjfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have hchoose_eq : (q.choose j : ℝ) * (j.factorial : ℝ) = (q.descFactorial j : ℝ) := by
      exact_mod_cast (Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose q j).symm
    have hcomb_m : (q.choose j : ℝ) * (k.descFactorial j : ℝ) * m (k - j) (q - j) ≤
        ((j.factorial : ℝ)⁻¹) * (γ * ((k + q : ℕ) : ℝ)) ^ j * m k q := by
      have hdiv := div_le_div_of_nonneg_right htele hjfac_pos.le
      calc (q.choose j : ℝ) * (k.descFactorial j : ℝ) * m (k - j) (q - j)
          = ((q.choose j : ℝ) * (j.factorial : ℝ)) *
              (k.descFactorial j : ℝ) * m (k - j) (q - j) / (j.factorial : ℝ) := by
            field_simp [hjfac_pos.ne']
        _ = (q.descFactorial j : ℝ) * (k.descFactorial j : ℝ) * m (k - j) (q - j) /
              (j.factorial : ℝ) := by rw [hchoose_eq]
        _ ≤ (γ * ((k + q : ℕ) : ℝ)) ^ j * m k q / (j.factorial : ℝ) := hdiv
        _ = ((j.factorial : ℝ)⁻¹) * (γ * ((k + q : ℕ) : ℝ)) ^ j * m k q := by ring
    have hAB : A ^ (k - j) * B ^ (q - j) = A ^ k * B ^ q * (A * B)⁻¹ ^ j := by
      have hAk : A ^ k = A ^ (k - j) * A ^ j := by rw [← pow_add, Nat.sub_add_cancel hjk]
      have hBq : B ^ q = B ^ (q - j) * B ^ j := by rw [← pow_add, Nat.sub_add_cancel hjq]
      rw [hAk, hBq]
      have hinv : A ^ j * B ^ j * (A * B)⁻¹ ^ j = 1 := by
        rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ (mul_pos hA hB).ne', one_pow]
      calc A ^ (k - j) * B ^ (q - j)
          = A ^ (k - j) * B ^ (q - j) * (A ^ j * B ^ j * (A * B)⁻¹ ^ j) := by rw [hinv, mul_one]
        _ = (A ^ (k - j) * A ^ j) * (B ^ (q - j) * B ^ j) * (A * B)⁻¹ ^ j := by ring
    calc ‖q.choose j • ((k.descFactorial j : ℝ) * x ^ (k - j)) • iteratedDeriv (q - j) φ x‖
        = ((q.choose j : ℝ) * (k.descFactorial j : ℝ)) *
            ‖x ^ (k - j) • iteratedDeriv (q - j) φ x‖ := hnorm
      _ ≤ ((q.choose j : ℝ) * (k.descFactorial j : ℝ)) *
            (C * A ^ (k - j) * B ^ (q - j) * m (k - j) (q - j)) :=
          mul_le_mul_of_nonneg_left (hx (k - j) (q - j)) (by positivity)
      _ = (C * (A ^ (k - j) * B ^ (q - j))) *
            ((q.choose j : ℝ) * (k.descFactorial j : ℝ) * m (k - j) (q - j)) := by ring
      _ ≤ (C * (A ^ k * B ^ q * (A * B)⁻¹ ^ j)) *
            (((j.factorial : ℝ)⁻¹) * (γ * ((k + q : ℕ) : ℝ)) ^ j * m k q) := by
          rw [hAB]
          exact mul_le_mul_of_nonneg_left hcomb_m (by positivity)
      _ = C * A ^ k * B ^ q * m k q *
            ((γ / (A * B) * ((k + q : ℕ) : ℝ)) ^ j / (j.factorial : ℝ)) := by
          rw [div_eq_mul_inv, mul_pow, mul_pow]
          ring
  have hsum_norm : ‖∑ j ∈ Finset.range (min k q + 1),
        q.choose j • ((k.descFactorial j : ℝ) * x ^ (k - j)) • iteratedDeriv (q - j) φ x‖ ≤
      C * A ^ k * B ^ q * m k q *
        ∑ j ∈ Finset.range (min k q + 1),
          (γ / (A * B) * ((k + q : ℕ) : ℝ)) ^ j / (j.factorial : ℝ) := by
    calc ‖∑ j ∈ Finset.range (min k q + 1),
            q.choose j • ((k.descFactorial j : ℝ) * x ^ (k - j)) • iteratedDeriv (q - j) φ x‖
        ≤ ∑ j ∈ Finset.range (min k q + 1),
            ‖q.choose j • ((k.descFactorial j : ℝ) * x ^ (k - j)) •
              iteratedDeriv (q - j) φ x‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (min k q + 1),
            C * A ^ k * B ^ q * m k q *
              ((γ / (A * B) * ((k + q : ℕ) : ℝ)) ^ j / (j.factorial : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = C * A ^ k * B ^ q * m k q *
            ∑ j ∈ Finset.range (min k q + 1),
              (γ / (A * B) * ((k + q : ℕ) : ℝ)) ^ j / (j.factorial : ℝ) := by
          rw [← Finset.mul_sum]
  have hexp_sum : ∑ j ∈ Finset.range (min k q + 1),
      (γ / (A * B) * ((k + q : ℕ) : ℝ)) ^ j / (j.factorial : ℝ) ≤
      Real.exp (γ / (A * B)) ^ k * Real.exp (γ / (A * B)) ^ q := by
    calc ∑ j ∈ Finset.range (min k q + 1),
            (γ / (A * B) * ((k + q : ℕ) : ℝ)) ^ j / (j.factorial : ℝ)
        ≤ Real.exp (γ / (A * B) * ((k + q : ℕ) : ℝ)) :=
          Real.sum_le_exp_of_nonneg (by positivity) _
      _ = Real.exp ((k : ℝ) * (γ / (A * B)) + (q : ℝ) * (γ / (A * B))) := by
          push_cast; ring_nf
      _ = Real.exp (γ / (A * B)) ^ k * Real.exp (γ / (A * B)) ^ q := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  calc ‖∑ j ∈ Finset.range (min k q + 1),
          q.choose j • ((k.descFactorial j : ℝ) * x ^ (k - j)) • iteratedDeriv (q - j) φ x‖
      ≤ C * A ^ k * B ^ q * m k q *
          ∑ j ∈ Finset.range (min k q + 1),
            (γ / (A * B) * ((k + q : ℕ) : ℝ)) ^ j / (j.factorial : ℝ) := hsum_norm
    _ ≤ C * A ^ k * B ^ q * m k q *
          (Real.exp (γ / (A * B)) ^ k * Real.exp (γ / (A * B)) ^ q) :=
        mul_le_mul_of_nonneg_left hexp_sum hm_nonneg
    _ = C * (A * Real.exp (γ / (A * B))) ^ k * (B * Real.exp (γ / (A * B))) ^ q * m k q := by
        rw [mul_pow, mul_pow]; ring

/-- Pointwise version of **Lemma 3.5 (`LemaNejednakost`)** at a single point `x : ℝ` over any
real normed space `E`. -/
theorem gelfandShilov_mul_pow_iteratedDeriv_bound_at {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E} (hφ : ContDiff ℝ ∞ φ)
    {m : ℕ → ℕ → ℝ} (hm_pos : ∀ k q : ℕ, 0 < m k q)
    {A B C γ θ : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hγ : 0 < γ) (hθ : θ ≤ 1)
    (hm_cond : ∀ k q : ℕ, 1 ≤ k → 1 ≤ q →
      (k : ℝ) * (q : ℝ) * (m (k - 1) (q - 1) / m k q) ≤ γ * ((k + q : ℕ) : ℝ) ^ θ)
    {x : ℝ} (hx : ∀ k q : ℕ, ‖x ^ k • iteratedDeriv q φ x‖ ≤ C * A ^ k * B ^ q * m k q) :
    ∃ A₁ > (0 : ℝ), ∃ B₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ k q : ℕ,
      ‖iteratedDeriv q (fun y : ℝ ↦ y ^ k • φ y) x‖ ≤ C₁ * A₁ ^ k * B₁ ^ q * m k q :=
  ⟨A * Real.exp (γ / (A * B)), mul_pos hA (Real.exp_pos _),
    B * Real.exp (γ / (A * B)), mul_pos hB (Real.exp_pos _), C, hC,
    gelfandShilov_mul_pow_iteratedDeriv_bound_at_explicit hφ hm_pos hA hB hC.le hγ hθ hm_cond hx⟩

/-- Global **Lemma 3.5 (`LemaNejednakost`)** over any real normed space `E`: constants
$A_1, B_1, C_1 > 0$ are independent of $x \in \mathbb{R}$. -/
theorem gelfandShilov_mul_pow_iteratedDeriv_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : ℝ → E} (hφ : ContDiff ℝ ∞ φ)
    {m : ℕ → ℕ → ℝ} (hm_pos : ∀ k q : ℕ, 0 < m k q)
    {A B C γ θ : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hγ : 0 < γ) (hθ : θ ≤ 1)
    (hm_cond : ∀ k q : ℕ, 1 ≤ k → 1 ≤ q →
      (k : ℝ) * (q : ℝ) * (m (k - 1) (q - 1) / m k q) ≤ γ * ((k + q : ℕ) : ℝ) ^ θ)
    (hbd : ∀ x : ℝ, ∀ k q : ℕ, ‖x ^ k • iteratedDeriv q φ x‖ ≤ C * A ^ k * B ^ q * m k q) :
    ∃ A₁ > (0 : ℝ), ∃ B₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ x : ℝ, ∀ k q : ℕ,
      ‖iteratedDeriv q (fun y : ℝ ↦ y ^ k • φ y) x‖ ≤ C₁ * A₁ ^ k * B₁ ^ q * m k q :=
  ⟨A * Real.exp (γ / (A * B)), mul_pos hA (Real.exp_pos _),
    B * Real.exp (γ / (A * B)), mul_pos hB (Real.exp_pos _), C, hC, fun x ↦
      gelfandShilov_mul_pow_iteratedDeriv_bound_at_explicit hφ hm_pos hA hB hC.le hγ hθ hm_cond
        (hbd x)⟩

/-- Complex specialization of **Lemma 3.5 (`LemaNejednakost`)** for
$\varphi \in C^\infty(\mathbb{R}; \mathbb{C})$. -/
theorem gelfandShilov_mul_pow_iteratedDeriv_bound_complex {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    {m : ℕ → ℕ → ℝ} (hm_pos : ∀ k q : ℕ, 0 < m k q)
    {A B C γ θ : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hγ : 0 < γ) (hθ : θ ≤ 1)
    (hm_cond : ∀ k q : ℕ, 1 ≤ k → 1 ≤ q →
      (k : ℝ) * (q : ℝ) * (m (k - 1) (q - 1) / m k q) ≤ γ * ((k + q : ℕ) : ℝ) ^ θ)
    (hbd : ∀ x : ℝ, ∀ k q : ℕ,
      ‖(x : ℂ) ^ k * iteratedDeriv q φ x‖ ≤ C * A ^ k * B ^ q * m k q) :
    ∃ A₁ > (0 : ℝ), ∃ B₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ x : ℝ, ∀ k q : ℕ,
      ‖iteratedDeriv q (fun y : ℝ ↦ (y : ℂ) ^ k * φ y) x‖ ≤ C₁ * A₁ ^ k * B₁ ^ q * m k q := by
  have hbd' : ∀ x : ℝ, ∀ k q : ℕ, ‖x ^ k • iteratedDeriv q φ x‖ ≤ C * A ^ k * B ^ q * m k q :=
    fun x k q ↦ by simpa [Complex.real_smul, Complex.ofReal_pow] using hbd x k q
  obtain ⟨A₁, hA₁, B₁, hB₁, C₁, hC₁, hout⟩ :=
    gelfandShilov_mul_pow_iteratedDeriv_bound hφ hm_pos hA hB hC hγ hθ hm_cond hbd'
  refine ⟨A₁, hA₁, B₁, hB₁, C₁, hC₁, fun x k q ↦ ?_⟩
  have hfun : (fun y : ℝ ↦ (y : ℂ) ^ k * φ y) = fun y : ℝ ↦ y ^ k • φ y := by
    ext y; simp [Complex.real_smul, Complex.ofReal_pow]
  rw [hfun]
  exact hout x k q

/-- Real specialization of **Lemma 3.5 (`LemaNejednakost`)** for
$\varphi \in C^\infty(\mathbb{R}; \mathbb{R})$. -/
theorem gelfandShilov_mul_pow_iteratedDeriv_bound_real {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {m : ℕ → ℕ → ℝ} (hm_pos : ∀ k q : ℕ, 0 < m k q)
    {A B C γ θ : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hγ : 0 < γ) (hθ : θ ≤ 1)
    (hm_cond : ∀ k q : ℕ, 1 ≤ k → 1 ≤ q →
      (k : ℝ) * (q : ℝ) * (m (k - 1) (q - 1) / m k q) ≤ γ * ((k + q : ℕ) : ℝ) ^ θ)
    (hbd : ∀ x : ℝ, ∀ k q : ℕ,
      |x ^ k * iteratedDeriv q φ x| ≤ C * A ^ k * B ^ q * m k q) :
    ∃ A₁ > (0 : ℝ), ∃ B₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ x : ℝ, ∀ k q : ℕ,
      |iteratedDeriv q (fun y : ℝ ↦ y ^ k * φ y) x| ≤ C₁ * A₁ ^ k * B₁ ^ q * m k q := by
  have hbd' : ∀ x : ℝ, ∀ k q : ℕ, ‖x ^ k • iteratedDeriv q φ x‖ ≤ C * A ^ k * B ^ q * m k q :=
    fun x k q ↦ by simpa [Real.norm_eq_abs, smul_eq_mul] using hbd x k q
  obtain ⟨A₁, hA₁, B₁, hB₁, C₁, hC₁, hout⟩ :=
    gelfandShilov_mul_pow_iteratedDeriv_bound hφ hm_pos hA hB hC hγ hθ hm_cond hbd'
  refine ⟨A₁, hA₁, B₁, hB₁, C₁, hC₁, fun x k q ↦ ?_⟩
  simpa [Real.norm_eq_abs, smul_eq_mul] using hout x k q

end GelfandShilovLeibniz

/-! ### 3. Remark 3.6 (`RemarkNejednakost`) -/

section RemarkNejednakost

/-- The Gelfand–Shilov extended Gevrey weight
$m_{k,q}^{s,\tau,\sigma} = (k!)^s M_q^{\tau,\sigma}$ (`RemarkNejednakost`). -/
def remarkWeight (s τ σ : ℝ) (k q : ℕ) : ℝ :=
  (k.factorial : ℝ) ^ s * extendedGevreyM τ σ q

/-- Definitional unfolding of `remarkWeight`. -/
theorem remarkWeight_def (s τ σ : ℝ) :
    remarkWeight s τ σ = fun k q ↦ (k.factorial : ℝ) ^ s * extendedGevreyM τ σ q := by rfl

/-- Evaluation formula for `remarkWeight`. -/
@[simp, grind =]
theorem remarkWeight_apply (s τ σ : ℝ) (k q : ℕ) :
    remarkWeight s τ σ k q = (k.factorial : ℝ) ^ s * extendedGevreyM τ σ q := by rfl

/-- Positivity of `remarkWeight s τ σ k q` for all $s, \tau, \sigma \in \mathbb{R}$ and
$k, q \in \mathbb{N}_0$. -/
theorem remarkWeight_pos (s τ σ : ℝ) (k q : ℕ) : 0 < remarkWeight s τ σ k q := by
  exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) s)
    (extendedGevreyM_pos τ σ q)

/-- **Remark 3.6 (`RemarkNejednakost`)**: For $\tau > 0$ and $\sigma > 1$, there exists a constant
$C > 1$ (independent of $s \in [0, 1]$) such that for every $s \in [0, 1]$ and all $k, q \ge 1$,
$$k q \frac{m_{k-1,q-1}^{s,\tau,\sigma}}{m_{k,q}^{s,\tau,\sigma}} \le C (k + q)^{1 - s}.$$ -/
theorem remarkWeight_satisfies_cond {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) :
    ∃ C > (1 : ℝ), ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ k q : ℕ, 1 ≤ k → 1 ≤ q →
      (k : ℝ) * (q : ℝ) * (remarkWeight s τ σ (k - 1) (q - 1) / remarkWeight s τ σ k q) ≤
        C * ((k + q : ℕ) : ℝ) ^ (1 - s) := by
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have htend : Tendsto (fun q : ℕ ↦ τ * ((q - 1 : ℕ) : ℝ) ^ (σ - 1)) atTop atTop := by
    have hshift : Tendsto (fun q : ℕ ↦ ((q - 1 : ℕ) : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_ge b
      refine ⟨N + 1, fun n hn ↦ hN.trans (by exact_mod_cast (by omega : N ≤ n - 1))⟩
    exact ((tendsto_rpow_atTop hσ1).comp hshift).const_mul_atTop hτ
  obtain ⟨Q₀, hQ₀⟩ := tendsto_atTop_atTop.mp htend 1
  let Q : ℕ := max Q₀ 1
  let C : ℝ := max (Q : ℝ) 2
  have hC_gt1 : 1 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨C, hC_gt1, fun {s} _ hs1 k q hk hq ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hfac_eq : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    subst hk'
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hkm_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hk_ratio : (k : ℝ) * (((k - 1).factorial : ℝ) ^ s / (k.factorial : ℝ) ^ s) ≤
      ((k + q : ℕ) : ℝ) ^ (1 - s) := by
    rw [hfac_eq, Real.mul_rpow hk_pos.le hkm_pos.le]
    have hpow_ne : (k : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hk_pos s).ne'
    have hfac_ne : ((k - 1).factorial : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hkm_pos s).ne'
    have hsimp : (k : ℝ) * (((k - 1).factorial : ℝ) ^ s /
        ((k : ℝ) ^ s * ((k - 1).factorial : ℝ) ^ s)) = (k : ℝ) ^ (1 - s) := by
      rw [Real.rpow_sub hk_pos, Real.rpow_one]
      field_simp [hpow_ne, hfac_ne]
    rw [hsimp]
    exact Real.rpow_le_rpow hk_pos.le (by exact_mod_cast Nat.le_add_right k q) (sub_nonneg.mpr hs1)
  have hq_ratio_bound :
      (q : ℝ) * (extendedGevreyM τ σ (q - 1) / extendedGevreyM τ σ q) ≤ C := by
    have hNiz := extendedGevreyM_ratio_le hτ hσ hq
    have h2q_ge2 : (2 : ℝ) ≤ 2 * (q : ℝ) := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have h2q_ge1 : (1 : ℝ) ≤ 2 * (q : ℝ) := (by norm_num : (1 : ℝ) ≤ 2).trans h2q_ge2
    have hexp_nn : 0 ≤ τ * ((q - 1 : ℕ) : ℝ) ^ (σ - 1) := by positivity
    have hden_pos : 0 < (2 * (q : ℝ)) ^ (τ * ((q - 1 : ℕ) : ℝ) ^ (σ - 1)) := by positivity
    have hmul_le : (q : ℝ) * (extendedGevreyM τ σ (q - 1) / extendedGevreyM τ σ q) ≤
        (q : ℝ) / (2 * (q : ℝ)) ^ (τ * ((q - 1 : ℕ) : ℝ) ^ (σ - 1)) := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hNiz hq_pos.le
    refine hmul_le.trans ?_
    by_cases hqQ : Q ≤ q
    · have hexp_ge1 : 1 ≤ τ * ((q - 1 : ℕ) : ℝ) ^ (σ - 1) :=
        hQ₀ q ((le_max_left Q₀ 1).trans hqQ)
      have hden_ge : (q : ℝ) ≤ (2 * (q : ℝ)) ^ (τ * ((q - 1 : ℕ) : ℝ) ^ (σ - 1)) := by
        calc (q : ℝ) ≤ 2 * (q : ℝ) := by linarith
          _ = (2 * (q : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (2 * (q : ℝ)) ^ (τ * ((q - 1 : ℕ) : ℝ) ^ (σ - 1)) :=
              Real.rpow_le_rpow_of_exponent_le h2q_ge1 hexp_ge1
      have hdiv_le1 : (q : ℝ) / (2 * (q : ℝ)) ^ (τ * ((q - 1 : ℕ) : ℝ) ^ (σ - 1)) ≤ 1 :=
        (div_le_one hden_pos).mpr hden_ge
      exact hdiv_le1.trans hC_gt1.le
    · have hden_ge1 : 1 ≤ (2 * (q : ℝ)) ^ (τ * ((q - 1 : ℕ) : ℝ) ^ (σ - 1)) :=
        Real.one_le_rpow h2q_ge1 hexp_nn
      have hdiv_leq : (q : ℝ) / (2 * (q : ℝ)) ^ (τ * ((q - 1 : ℕ) : ℝ) ^ (σ - 1)) ≤ (q : ℝ) :=
        div_le_self hq_pos.le hden_ge1
      have hq_le_C : (q : ℝ) ≤ C :=
        (show (q : ℝ) ≤ (Q : ℝ) by exact_mod_cast (Nat.lt_of_not_ge hqQ).le).trans
          (le_max_left _ _)
      exact hdiv_leq.trans hq_le_C
  have hlhs_eq :
      (k : ℝ) * (q : ℝ) * (remarkWeight s τ σ (k - 1) (q - 1) / remarkWeight s τ σ k q) =
        ((k : ℝ) * (((k - 1).factorial : ℝ) ^ s / (k.factorial : ℝ) ^ s)) *
          ((q : ℝ) * (extendedGevreyM τ σ (q - 1) / extendedGevreyM τ σ q)) := by
    simp only [remarkWeight_apply]
    ring
  rw [hlhs_eq]
  have h2 : 0 ≤ (q : ℝ) * (extendedGevreyM τ σ (q - 1) / extendedGevreyM τ σ q) :=
    mul_nonneg hq_pos.le (div_nonneg (extendedGevreyM_pos τ σ _).le (extendedGevreyM_pos τ σ _).le)
  calc ((k : ℝ) * (((k - 1).factorial : ℝ) ^ s / (k.factorial : ℝ) ^ s)) *
          ((q : ℝ) * (extendedGevreyM τ σ (q - 1) / extendedGevreyM τ σ q))
      ≤ ((k + q : ℕ) : ℝ) ^ (1 - s) * C := mul_le_mul hk_ratio hq_ratio_bound h2 (by positivity)
    _ = C * ((k + q : ℕ) : ℝ) ^ (1 - s) := by ring

/-- Uniform-in-$s$ combination of Lemma 3.5 (`LemaNejednakost`) and Remark 3.6
(`RemarkNejednakost`): constants $A_1, B_1, C_1 > 0$ are independent of $s \in [0, 1]$,
$x \in \mathbb{R}$, and $\varphi$. -/
theorem gelfandShilov_remarkWeight_bound_uniform {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ σ A B C : ℝ} (hτ : 0 < τ) (hσ : 1 < σ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    ∃ A₁ > (0 : ℝ), ∃ B₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ),
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
        ∀ {φ : ℝ → E}, ContDiff ℝ ∞ φ →
          (∀ x : ℝ, ∀ k q : ℕ,
            ‖x ^ k • iteratedDeriv q φ x‖ ≤ C * A ^ k * B ^ q * remarkWeight s τ σ k q) →
          ∀ x : ℝ, ∀ k q : ℕ,
            ‖iteratedDeriv q (fun y : ℝ ↦ y ^ k • φ y) x‖ ≤
              C₁ * A₁ ^ k * B₁ ^ q * remarkWeight s τ σ k q := by
  obtain ⟨γ, hγ1, hcond⟩ := remarkWeight_satisfies_cond hτ hσ
  have hγ : 0 < γ := zero_lt_one.trans hγ1
  refine ⟨A * Real.exp (γ / (A * B)), mul_pos hA (Real.exp_pos _),
    B * Real.exp (γ / (A * B)), mul_pos hB (Real.exp_pos _), C, hC,
    fun {s} hs0 hs1 {φ} hφ hbd x k q ↦ ?_⟩
  exact gelfandShilov_mul_pow_iteratedDeriv_bound_at_explicit hφ (remarkWeight_pos s τ σ)
    hA hB hC.le hγ (sub_le_self 1 hs0) (hcond hs0 hs1) (hbd x) k q

/-- Fixed-$s$ combination of Lemma 3.5 and Remark 3.6 over any real normed space `E` for
$0 \le s \le 1$. -/
theorem gelfandShilov_remarkWeight_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s τ σ A B C : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 < τ) (hσ : 1 < σ)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    {φ : ℝ → E} (hφ : ContDiff ℝ ∞ φ)
    (hbd : ∀ x : ℝ, ∀ k q : ℕ,
      ‖x ^ k • iteratedDeriv q φ x‖ ≤ C * A ^ k * B ^ q * remarkWeight s τ σ k q) :
    ∃ A₁ > (0 : ℝ), ∃ B₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ x : ℝ, ∀ k q : ℕ,
      ‖iteratedDeriv q (fun y : ℝ ↦ y ^ k • φ y) x‖ ≤
        C₁ * A₁ ^ k * B₁ ^ q * remarkWeight s τ σ k q := by
  obtain ⟨A₁, hA₁, B₁, hB₁, C₁, hC₁, hout⟩ :=
    gelfandShilov_remarkWeight_bound_uniform (E := E) hτ hσ hA hB hC
  exact ⟨A₁, hA₁, B₁, hB₁, C₁, hC₁, hout hs0 hs1 hφ hbd⟩

/-- Complex specialization of `gelfandShilov_remarkWeight_bound` for
$\varphi \in C^\infty(\mathbb{R}; \mathbb{C})$ and $0 \le s \le 1$. -/
theorem gelfandShilov_remarkWeight_bound_complex {s τ σ A B C : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hτ : 0 < τ) (hσ : 1 < σ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hbd : ∀ x : ℝ, ∀ k q : ℕ,
      ‖(x : ℂ) ^ k * iteratedDeriv q φ x‖ ≤ C * A ^ k * B ^ q * remarkWeight s τ σ k q) :
    ∃ A₁ > (0 : ℝ), ∃ B₁ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∀ x : ℝ, ∀ k q : ℕ,
      ‖iteratedDeriv q (fun y : ℝ ↦ (y : ℂ) ^ k * φ y) x‖ ≤
        C₁ * A₁ ^ k * B₁ ^ q * remarkWeight s τ σ k q := by
  have hbd' : ∀ x : ℝ, ∀ k q : ℕ,
      ‖x ^ k • iteratedDeriv q φ x‖ ≤ C * A ^ k * B ^ q * remarkWeight s τ σ k q :=
    fun x k q ↦ by simpa [Complex.real_smul, Complex.ofReal_pow] using hbd x k q
  obtain ⟨A₁, hA₁, B₁, hB₁, C₁, hC₁, hout⟩ :=
    gelfandShilov_remarkWeight_bound hs0 hs1 hτ hσ hA hB hC hφ hbd'
  refine ⟨A₁, hA₁, B₁, hB₁, C₁, hC₁, fun x k q ↦ ?_⟩
  have hfun : (fun y : ℝ ↦ (y : ℂ) ^ k * φ y) = fun y : ℝ ↦ y ^ k • φ y := by
    ext y; simp [Complex.real_smul, Complex.ofReal_pow]
  rw [hfun]
  exact hout x k q

end RemarkNejednakost

end Papers.arxiv_2402_16426
