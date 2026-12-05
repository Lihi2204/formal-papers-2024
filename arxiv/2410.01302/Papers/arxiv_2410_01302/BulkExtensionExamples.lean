module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Blau, Donald R. Youmans,
   "$\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic Geometry and Virasoro Coadjoint
   Orbits", arXiv:2410.01302 (v1), https://arxiv.org/abs/2410.01302. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_01302.GaugeGravity
public import Papers.arxiv_2410_01302.InfinitesimalSymmetries
public import Papers.arxiv_2410_01302.Uniformisation
public import Papers.arxiv_2410_01302.VirasoroClassification
public import Papers.arxiv_2410_01302.VirasoroExoticOrbits

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Explicit Bulk Extensions of $\mathrm{Diff}^+(S^1)$ (Appendix B)

Formalization of Appendix B (§B.1–B.4) of Blau and Youmans (`arXiv:2410.01302v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **App. B.1–B.2 (Degenerate and Elliptic Monodromy)**: explicit bulk diffeomorphisms
  $\tilde f = (\rho_0, \varphi_0)$ extending $f \in \mathrm{Diff}^+(S^1)$ for constant
  representatives $L_{0,n} = n^2 / 4$ and $L_{\alpha, n_0} = (\alpha + n_0)^2 / 4$, boundary
  limits $(\rho_0, \varphi_0) \to (+\infty, f(\varphi))$, apex coverage analysis at
  $\rho_0 = 0$, and infinitesimal agreement with `fgKillVec`.
- **App. B.3 (Hyperbolic Monodromy)**: explicit bulk diffeomorphism $\tilde f$ for
  $L_{\ell, 0} = -\ell^2 / 4$, boundary limits, and infinitesimal agreement with `fgKillVec`.
- **App. B.4 (Parabolic Monodromy)**: explicit bulk diffeomorphism $\tilde f$ for $L_{+,0} = 0$,
  boundary limits, and strict positivity $e^{\rho_0} > 0$ (non-coverage of the cusp).

See `Papers/arxiv_2410_01302/ExoticCuspRange.lean` for Appendix C (range of $z_{L_{+,1}}$).

## Source correspondence & formalization notes

- `main.tex` Appendix B (§B.1–B.4, lines 5426–5829).
- **App. B.1 eq. (B.4) (`main.tex:5467–5469`)**: omits the denominator of `u`, giving modulus
  $> 1$ (`not_eq_B4_degPullback_no_denom`).
- **App. B.1 eq. (B.5) (`main.tex:5473–5474`)**: writes $u / \bar u$ (modulus $1$) in place of
  `degPullbackU` (`erratum_eq_B5_counterexample`, `not_eq_B5_degPullback_unit_circle`).
- **App. B.2 (`main.tex:5569–5573`)**: the literal prose claim that $\rho_0 = 0$ is not covered
  for general $f \in \mathrm{Diff}^+(S^1)$ fails because $f'$ is continuous and $2\pi$-periodic,
  so every $f \in \mathrm{Diff}^+(S^1)$ hits $\rho_0 = 0$ at extrema of $f'$
  (`exists_rho0EllPullback_eq_zero`, `exists_rho0DegPullback_eq_zero`,
  `erratum_appB_apex_covered_sinHalf`, `not_injective_discUniformisationMap_ell_pullback_sinHalf`).
- **App. B.2 eq. (B.24) (`main.tex:5623–5633`)**: reverses the sign of the $v''$ term from $-$ to
  $+$ (`erratum_eq_B24_sign`, `not_eq_B24_phi0EllPullback_deriv_plus`; repaired in
  `hasDerivAt_phi0EllPullback_pert`).
- **App. B.4 (`main.tex:5782`)**: omits $e^{-\rho}$ multiplying $\frac{1}{2}\mathrm{Sch}(f)$ in
  the metric component (`fgMetricGφφ_par_pullback_eq`, `not_eq_par_metric_5782`).
-/

public section

namespace Papers.arxiv_2410_01302

open Filter Function Set
open scoped ComplexConjugate ContDiff Topology UpperHalfPlane

/-! ### Private Calculus, Argument, and Perturbation Helpers -/

private lemma hasDerivAt_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt f (deriv f x) x := (hf.differentiable (by simp)).differentiableAt.hasDerivAt
private lemma hasDerivAt_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
    hasDerivAt_infty (contDiff_infty_iff_deriv.1 hf).2 x
/-- Logarithmic second derivative $f''(\varphi) / f'(\varphi)$. -/
noncomputable def logDeriv2 (f : ℝ → ℝ) (φ : ℝ) : ℝ := iteratedDeriv 2 f φ / deriv f φ
/-- Definition of `logDeriv2`. -/
theorem logDeriv2_def (f : ℝ → ℝ) :
    logDeriv2 f = fun φ ↦ iteratedDeriv 2 f φ / deriv f φ := by rfl
/-- Pointwise evaluation of `logDeriv2`. -/
@[simp, grind =] theorem logDeriv2_apply (f : ℝ → ℝ) (φ : ℝ) :
    logDeriv2 f φ = iteratedDeriv 2 f φ / deriv f φ := by rfl
private lemma deriv_div_sqrt_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    deriv (fun x ↦ g (f x) / Real.sqrt (deriv f x)) φ = (deriv g (f φ) * deriv f φ -
      (1 / 2 : ℝ) * g (f φ) * logDeriv2 f φ) / Real.sqrt (deriv f φ) := by
  have hfp := f.deriv_pos φ; have hsne := Real.sqrt_ne_zero'.mpr hfp
  have h1 : HasDerivAt (fun x ↦ g (f x)) (deriv g (f φ) * deriv f φ) φ :=
    (hasDerivAt_infty hg (f φ)).comp φ (hasDerivAt_infty f.contDiff φ)
  rw [(h1.fun_div ((hasDerivAt_deriv_infty f.contDiff φ).sqrt hfp.ne') hsne).deriv,
    logDeriv2_apply]; field_simp [hsne, hfp.ne']; rw [Real.sq_sqrt hfp.le]; ring
private lemma deriv_pullback_psi {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    deriv (coadjointPullbackBasis Ψ f).ψ₁ φ = (deriv Ψ.ψ₁ (f φ) * deriv f φ -
      (1 / 2 : ℝ) * Ψ.ψ₁ (f φ) * logDeriv2 f φ) / Real.sqrt (deriv f φ) ∧
    deriv (coadjointPullbackBasis Ψ f).ψ₂ φ = (deriv Ψ.ψ₂ (f φ) * deriv f φ -
      (1 / 2 : ℝ) * Ψ.ψ₂ (f φ) * logDeriv2 f φ) / Real.sqrt (deriv f φ) :=
  ⟨by rw [funext (coadjointPullbackBasis_ψ₁ Ψ f), deriv_div_sqrt_deriv Ψ.contDiff_ψ₁ f φ],
   by rw [funext (coadjointPullbackBasis_ψ₂ Ψ f), deriv_div_sqrt_deriv Ψ.contDiff_ψ₂ f φ]⟩
private lemma cdiv_re_im (a b c d : ℝ) :
    (((a : ℂ) + Complex.I * b) / ((c : ℂ) + Complex.I * d)).re =
      (a * c + b * d) / (c ^ 2 + d ^ 2) ∧
    (((a : ℂ) + Complex.I * b) / ((c : ℂ) + Complex.I * d)).im =
      (b * c - a * d) / (c ^ 2 + d ^ 2) ∧
    Complex.normSq ((c : ℂ) + Complex.I * d) = c ^ 2 + d ^ 2 := by
  have hns : Complex.normSq ((c : ℂ) + Complex.I * d) = c ^ 2 + d ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  exact ⟨by rw [Complex.div_re, hns]; simp; ring, by rw [Complex.div_im, hns]; simp; ring, hns⟩
private lemma hasDerivAt_arg_of_re_pos_im_zero {u : ℝ → ℂ} {u' : ℂ}
    (hu : HasDerivAt u u' 0) (hre : 0 < (u 0).re) (him : (u 0).im = 0) :
    HasDerivAt (fun t : ℝ ↦ (u t).arg) (u'.im / (u 0).re) 0 := by
  have hre_d : HasDerivAt (fun t ↦ (u t).re) u'.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hu
  have him_d : HasDerivAt (fun t ↦ (u t).im) u'.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hu
  have hev : (fun t ↦ (u t).arg) =ᶠ[𝓝 0] fun t ↦ Real.arctan ((u t).im / (u t).re) :=
    (hre_d.continuousAt.eventually (lt_mem_nhds hre)).mono fun _ ht ↦ by
      have hlt := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ht))
      dsimp only; rw [← Real.arctan_tan hlt.1 hlt.2, Complex.tan_arg]
  have hdiv : HasDerivAt (fun t ↦ (u t).im / (u t).re) (u'.im / (u 0).re) 0 := by
    have hd := him_d.fun_div hre_d hre.ne'
    rw [him, zero_mul, sub_zero] at hd
    convert hd using 1
    field_simp [hre.ne']
  have harc : HasDerivAt (fun t ↦ Real.arctan ((u t).im / (u t).re)) (u'.im / (u 0).re) 0 := by
    have ha := (Real.hasDerivAt_arctan ((u 0).im / (u 0).re)).comp 0 hdiv
    rw [him, zero_div, zero_pow two_ne_zero, add_zero, div_one, one_mul] at ha
    exact ha
  exact harc.congr_of_eventuallyEq hev
private lemma deriv_pert_apply {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (ε φ : ℝ) :
    deriv (fun x ↦ x + ε * v x) φ = 1 + ε * deriv v φ :=
  ((hasDerivAt_id' φ).fun_add ((hasDerivAt_infty hv φ).const_mul ε)).deriv
private lemma iteratedDeriv_two_pert_apply {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (ε φ : ℝ) :
    iteratedDeriv 2 (fun x ↦ x + ε * v x) φ = ε * iteratedDeriv 2 v φ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext (deriv_pert_apply hv ε)]
  simpa using ((hasDerivAt_const φ (1 : ℝ)).fun_add
    ((hasDerivAt_deriv_infty hv φ).const_mul ε)).deriv
private lemma hasDerivAt_pert_deriv {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (φ : ℝ) :
    HasDerivAt (fun ε ↦ deriv (fun x ↦ x + ε * v x) φ) (deriv v φ) 0 := by
  simp_rw [deriv_pert_apply hv]; simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (deriv v φ))
private lemma hasDerivAt_pert_logDeriv2 {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (φ : ℝ) :
    HasDerivAt (fun ε ↦ logDeriv2 (fun x ↦ x + ε * v x) φ) (iteratedDeriv 2 v φ) 0 := by
  simp_rw [logDeriv2_apply, deriv_pert_apply hv, iteratedDeriv_two_pert_apply hv]
  exact (((hasDerivAt_id' (0 : ℝ)).mul_const _).fun_div
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const _))
      (by norm_num)).congr_deriv (by simp)
private lemma pert_zero_eval {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (φ : ℝ) :
    deriv (fun x ↦ x + 0 * v x) φ = 1 ∧ logDeriv2 (fun x ↦ x + 0 * v x) φ = 0 := by
  rw [logDeriv2_apply, deriv_pert_apply hv, iteratedDeriv_two_pert_apply hv]; norm_num
private lemma exp_two_mul_eq_sq (ρ : ℝ) :
    Real.exp (2 * ρ) = Real.exp ρ ^ 2 := by rw [two_mul, Real.exp_add, sq]
private lemma exp_shift_log_div_two_pos {β : ℝ} (hβ : 0 < β) (ρ : ℝ) :
    Real.exp (ρ + Real.log (β / 2)) = β / 2 * Real.exp ρ := by
  rw [Real.exp_add, Real.exp_log (by positivity), mul_comm]
private lemma exp_two_mul_shift_log_div_two_pos {β : ℝ} (hβ : 0 < β) (ρ : ℝ) :
    Real.exp (2 * (ρ + Real.log (β / 2))) = β ^ 2 / 4 * Real.exp (2 * ρ) := by
  rw [mul_add, Real.exp_add, show 2 * Real.log (β / 2) = Real.log ((β / 2) ^ 2) by
    rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos (by positivity) 2)]; ring
private lemma tendsto_hyperbolic_ratio_atTop (s c fp ld : ℝ) (hc : c ≠ 0) (hfp : 0 < fp) :
    Tendsto (fun ρ ↦ (c ^ 2 * (Real.exp (2 * ρ) + s * fp ^ 2) + ld ^ 2) /
      (2 * c ^ 2 * Real.exp ρ * fp)) atTop atTop := by
  rw [show (fun ρ ↦ (c ^ 2 * (Real.exp (2 * ρ) + s * fp ^ 2) + ld ^ 2) /
      (2 * c ^ 2 * Real.exp ρ * fp)) = fun ρ ↦ 1 / (2 * fp) * Real.exp ρ + ((s * c ^ 2 *
      fp ^ 2 + ld ^ 2) / (2 * c ^ 2 * fp)) * Real.exp (-ρ) from funext fun ρ ↦ by
    rw [exp_two_mul_eq_sq, Real.exp_neg]; field_simp [hc, hfp.ne', Real.exp_ne_zero ρ]; ring]
  exact (Real.tendsto_exp_atTop.const_mul_atTop (by positivity)).atTop_add
    (tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero)
private noncomputable def pertHypRatio (s c : ℝ) (v : ℝ → ℝ) (ρ φ ε : ℝ) : ℝ :=
  (c ^ 2 * (Real.exp (2 * ρ) + s * deriv (fun x ↦ x + ε * v x) φ ^ 2) +
    logDeriv2 (fun x ↦ x + ε * v x) φ ^ 2) /
    (2 * c ^ 2 * Real.exp ρ * deriv (fun x ↦ x + ε * v x) φ)
private lemma pertHypRatio_zero (s : ℝ) {c : ℝ} (hc : c ≠ 0) {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ρ φ : ℝ) :
    pertHypRatio s c v ρ φ 0 = (Real.exp (2 * ρ) + s) / (2 * Real.exp ρ) := by
  obtain ⟨hd0, hl0⟩ := pert_zero_eval hv φ; dsimp [pertHypRatio]; rw [hd0, hl0]
  field_simp [hc, Real.exp_ne_zero ρ]; ring
private lemma hasDerivAt_pertHypRatio (s : ℝ) {c : ℝ} (hc : c ≠ 0) {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ρ φ : ℝ) :
    HasDerivAt (pertHypRatio s c v ρ φ) (deriv v φ * (s * Real.exp (-ρ) - Real.exp ρ) / 2) 0 := by
  obtain ⟨hd0, hl0⟩ := pert_zero_eval hv φ; have hd1 := hasDerivAt_pert_deriv hv φ
  refine (((((hasDerivAt_const (0 : ℝ) (Real.exp (2 * ρ))).fun_add
    ((hd1.fun_pow 2).const_mul s)).const_mul (c ^ 2)).fun_add
    ((hasDerivAt_pert_logDeriv2 hv φ).fun_pow 2)).fun_div
    (hd1.const_mul (2 * c ^ 2 * Real.exp ρ)) (by rw [hd0, mul_one]; positivity)).congr_deriv ?_
  rw [hd0, hl0, Real.exp_neg, exp_two_mul_eq_sq]
  simp only [mul_one, one_pow, zero_pow two_ne_zero, add_zero, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, mul_zero]; field_simp [hc, Real.exp_ne_zero ρ]; ring
private lemma four_lt_exp_two : (4 : ℝ) < Real.exp 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith

/-! ### §B.1–B.2 Degenerate and Elliptic Monodromy Bulk Extensions -/

/-- Auxiliary complex unit-disc factor $u(\rho, \varphi)$ for elliptic/degenerate bulk extensions
with real parameter $\beta > 0$ (eqs. (B.5), (B.7), (B.12)). -/
noncomputable def ellPullbackU (β : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) : ℂ :=
  ((β : ℂ) * Real.exp ρ - (β : ℂ) * deriv f φ - Complex.I * logDeriv2 f φ) /
    ((β : ℂ) * Real.exp ρ + (β : ℂ) * deriv f φ - Complex.I * logDeriv2 f φ)
theorem ellPullbackU_def (β : ℝ) (f : ℝ → ℝ) : ellPullbackU β f = fun ρ φ ↦
    ((β : ℂ) * Real.exp ρ - (β : ℂ) * deriv f φ - Complex.I * logDeriv2 f φ) /
      ((β : ℂ) * Real.exp ρ + (β : ℂ) * deriv f φ - Complex.I * logDeriv2 f φ) := by rfl
@[simp, grind =] theorem ellPullbackU_apply (β : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) :
    ellPullbackU β f ρ φ =
      ((β : ℂ) * Real.exp ρ - (β : ℂ) * deriv f φ - Complex.I * logDeriv2 f φ) /
        ((β : ℂ) * Real.exp ρ + (β : ℂ) * deriv f φ - Complex.I * logDeriv2 f φ) := by rfl
/-- Auxiliary unit-disc factor $u(\rho, \varphi)$ for degenerate monodromy $L_{0,n}^f$ (B.5). -/
noncomputable def degPullbackU (n : ℕ) (f : ℝ → ℝ) (ρ φ : ℝ) : ℂ := ellPullbackU (n : ℝ) f ρ φ
theorem degPullbackU_def (n : ℕ) (f : ℝ → ℝ) :
    degPullbackU n f = ellPullbackU (n : ℝ) f := by rfl
@[simp, grind =] theorem degPullbackU_apply (n : ℕ) (f : ℝ → ℝ) (ρ φ : ℝ) :
    degPullbackU n f ρ φ = ellPullbackU (n : ℝ) f ρ φ := by rfl
private lemma ellPullbackU_eq_cdiv (β : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) : ellPullbackU β f ρ φ =
    (((β * (Real.exp ρ - deriv f φ) : ℝ) : ℂ) + Complex.I * ((-logDeriv2 f φ : ℝ) : ℂ)) /
    (((β * (Real.exp ρ + deriv f φ) : ℝ) : ℂ) + Complex.I * ((-logDeriv2 f φ : ℝ) : ℂ)) := by
  rw [ellPullbackU_apply]; push_cast; congr 1 <;> ring
private lemma ellPullbackU_denom_ne_zero {β : ℝ} (hβ : 0 < β)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    (β : ℂ) * Real.exp ρ + (β : ℂ) * deriv f φ - Complex.I * logDeriv2 f φ ≠ 0 := fun h0 ↦ by
  have h1 := congrArg Complex.re h0
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, zero_mul, mul_zero, sub_zero] at h1
  linarith [mul_pos hβ (add_pos (Real.exp_pos ρ) (f.deriv_pos φ))]
/-- Real part $x(\rho, \varphi)$ of `ellPullbackU` (generalizing eq. (B.7)). -/
theorem ellPullbackU_re (β : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) : (ellPullbackU β f ρ φ).re =
    (β ^ 2 * (Real.exp (2 * ρ) - deriv f φ ^ 2) + logDeriv2 f φ ^ 2) /
      (β ^ 2 * (deriv f φ + Real.exp ρ) ^ 2 + logDeriv2 f φ ^ 2) := by
  rw [ellPullbackU_eq_cdiv, (cdiv_re_im _ _ _ _).1, exp_two_mul_eq_sq]; congr 1 <;> ring
/-- Imaginary part $y(\rho, \varphi)$ of `ellPullbackU` (generalizing eq. (B.7)). -/
theorem ellPullbackU_im (β : ℝ) {f : ℝ → ℝ} {ρ φ : ℝ} (hfp : deriv f φ ≠ 0) :
    (ellPullbackU β f ρ φ).im = -(2 * β * iteratedDeriv 2 f φ) /
      (β ^ 2 * (deriv f φ + Real.exp ρ) ^ 2 + logDeriv2 f φ ^ 2) := by
  rw [ellPullbackU_eq_cdiv, (cdiv_re_im _ _ _ _).2.1, logDeriv2_apply]; field_simp [hfp]; ring
/-- Real and imaginary parts of `degPullbackU` matching eq. (B.7) (`main.tex:5481–5484`). -/
theorem degPullbackU_re_im (n : ℕ) {f : ℝ → ℝ} {ρ φ : ℝ} (hfp : deriv f φ ≠ 0) :
    (degPullbackU n f ρ φ).re =
      ((n : ℝ) ^ 2 * (Real.exp (2 * ρ) - deriv f φ ^ 2) + logDeriv2 f φ ^ 2) /
        ((n : ℝ) ^ 2 * (deriv f φ + Real.exp ρ) ^ 2 + logDeriv2 f φ ^ 2) ∧
    (degPullbackU n f ρ φ).im = -(2 * (n : ℝ) * iteratedDeriv 2 f φ) /
      ((n : ℝ) ^ 2 * (deriv f φ + Real.exp ρ) ^ 2 + logDeriv2 f φ ^ 2) :=
  ⟨ellPullbackU_re n f ρ φ, ellPullbackU_im n hfp⟩
/-- Squared modulus $\|u(\rho, \varphi)\|^2$ of `ellPullbackU`. -/
theorem ellPullbackU_norm_sq (β : ℝ) (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    ‖ellPullbackU β f ρ φ‖ ^ 2 = (β ^ 2 * (Real.exp ρ - deriv f φ) ^ 2 + logDeriv2 f φ ^ 2) /
      (β ^ 2 * (deriv f φ + Real.exp ρ) ^ 2 + logDeriv2 f φ ^ 2) := by
  rw [ellPullbackU_eq_cdiv, norm_div, div_pow, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, (cdiv_re_im 0 0 _ _).2.2, (cdiv_re_im 0 0 _ _).2.2]; ring_nf
/-- Strict unit-disc bound $\|u(\rho, \varphi)\| < 1$ for `ellPullbackU` when $\beta > 0$. -/
theorem norm_ellPullbackU_lt_one {β : ℝ} (hβ : 0 < β)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) : ‖ellPullbackU β f ρ φ‖ < 1 := by
  have hfp := f.deriv_pos φ
  have hsq : ‖ellPullbackU β f ρ φ‖ ^ 2 < 1 := by
    rw [ellPullbackU_norm_sq, div_lt_one (add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _))]
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hβ)) (Real.exp_pos ρ)]
  nlinarith [norm_nonneg (ellPullbackU β f ρ φ)]
/-- Identity relating $u / \bar u$ to the paper's ratio in eqs. (B.5), (B.10), and (B.12). -/
theorem ellPullbackU_div_conj_eq (β : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) :
    ellPullbackU β f ρ φ / starRingEnd ℂ (ellPullbackU β f ρ φ) =
      ((β : ℂ) ^ 2 * Real.exp (2 * ρ) + (Complex.I * β * deriv f φ - logDeriv2 f φ) ^ 2) /
        ((β : ℂ) ^ 2 * Real.exp (2 * ρ) + (Complex.I * β * deriv f φ + logDeriv2 f φ) ^ 2) := by
  rw [ellPullbackU_apply, map_div₀]; simp only [map_sub, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I]; rw [div_div_div_eq, exp_two_mul_eq_sq, Complex.ofReal_pow]
  congr 1 <;> (ring_nf; simp only [Complex.I_sq]; ring)
private lemma coe_discUniformisationMap_trig_pullback {β : ℝ} (hβ : 0 < β) (L : ℝ → ℝ)
    (Ψ : ODE.HillBasis L) (hψ₁ : ∀ φ, Ψ.ψ₁ φ = Real.cos (β / 2 * φ) / Real.sqrt (β / 2))
    (hψ₂ : ∀ φ, Ψ.ψ₂ φ = Real.sin (β / 2 * φ) / Real.sqrt (β / 2))
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    (discUniformisationMap (coadjointPullbackBasis Ψ f) (ρ + Real.log (β / 2), φ) : ℂ) =
      Complex.exp (Complex.I * β * f φ) * ellPullbackU β f ρ φ := by
  obtain ⟨hd1, hd2⟩ := deriv_pullback_psi Ψ f φ
  rw [funext hψ₁, ((((hasDerivAt_id' (f φ)).const_mul (β / 2)).cos).div_const _).deriv] at hd1
  rw [funext hψ₂, ((((hasDerivAt_id' (f φ)).const_mul (β / 2)).sin).div_const _).deriv] at hd2
  have hsb : (Real.sqrt (β / 2) : ℂ) ≠ 0 := mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsf : (Real.sqrt (deriv f φ) : ℂ) ≠ 0 := mod_cast (Real.sqrt_pos.mpr (f.deriv_pos φ)).ne'
  set θ : ℂ := (β : ℂ) / 2 * f φ; set D : ℂ := 2 * Real.sqrt (β / 2) * Real.sqrt (deriv f φ)
  set N₁ : ℂ := (β : ℂ) * Real.exp ρ * Complex.cos θ -
    Complex.I * ((β : ℂ) * deriv f φ * Complex.sin θ + logDeriv2 f φ * Complex.cos θ)
  set N₂ : ℂ := (β : ℂ) * Real.exp ρ * Complex.sin θ +
    Complex.I * ((β : ℂ) * deriv f φ * Complex.cos θ - logDeriv2 f φ * Complex.sin θ)
  have hA : (Real.exp (ρ + Real.log (β / 2)) * (coadjointPullbackBasis Ψ f).ψ₁ φ : ℂ) +
      Complex.I * deriv (coadjointPullbackBasis Ψ f).ψ₁ φ = N₁ / D := by
    rw [coadjointPullbackBasis_ψ₁, hd1, hψ₁, exp_shift_log_div_two_pos hβ ρ]
    push_cast; simp only [← Complex.ofReal_exp]; dsimp [N₁, D, θ]; field_simp [hsb, hsf]; ring
  have hB : (Real.exp (ρ + Real.log (β / 2)) * (coadjointPullbackBasis Ψ f).ψ₂ φ : ℂ) +
      Complex.I * deriv (coadjointPullbackBasis Ψ f).ψ₂ φ = N₂ / D := by
    rw [coadjointPullbackBasis_ψ₂, hd2, hψ₂, exp_shift_log_div_two_pos hβ ρ]
    push_cast; simp only [← Complex.ofReal_exp]; dsimp [N₂, D, θ]; field_simp [hsb, hsf]
  have hN₁ : N₁ ≠ 0 := fun h0 ↦ uniformisationMap_denom_ne_zero (coadjointPullbackBasis Ψ f)
    (ρ + Real.log (β / 2), φ) (by dsimp only; rw [hA, h0, zero_div])
  rw [discUniformisationMap_def, coe_cayleyToDisc, coe_uniformisationMap, hA, hB,
    div_div_div_cancel_right₀ (mul_ne_zero (mul_ne_zero two_ne_zero hsb) hsf),
    show (Complex.I - N₂ / N₁) / (Complex.I + N₂ / N₁) =
      (Complex.I * N₁ - N₂) / (Complex.I * N₁ + N₂) by field_simp [hN₁], ellPullbackU_apply,
    show Complex.I * N₁ - N₂ = Complex.I * Complex.exp (θ * Complex.I) *
        ((β : ℂ) * Real.exp ρ - (β : ℂ) * deriv f φ - Complex.I * logDeriv2 f φ) from by
      dsimp [N₁, N₂]; rw [← Complex.cos_add_sin_I θ]; ring_nf; simp [Complex.I_sq]; ring,
    show Complex.I * N₁ + N₂ = Complex.I * Complex.exp (-(θ * Complex.I)) *
        ((β : ℂ) * Real.exp ρ + (β : ℂ) * deriv f φ - Complex.I * logDeriv2 f φ) from by
      dsimp [N₁, N₂]; rw [← neg_mul, ← Complex.cos_add_sin_I (-θ), Complex.cos_neg,
        Complex.sin_neg]; ring_nf; simp [Complex.I_sq]; ring,
    show Complex.exp (Complex.I * (β : ℂ) * (f φ : ℂ)) =
        Complex.exp (θ * Complex.I) / Complex.exp (-(θ * Complex.I)) from by
      rw [div_eq_mul_inv, ← Complex.exp_neg, neg_neg, ← Complex.exp_add]
      congr 1; dsimp [θ]; ring]
  field_simp [Complex.I_ne_zero, Complex.exp_ne_zero _, ellPullbackU_denom_ne_zero hβ f ρ φ]
/-- Poincaré disc uniformisation map for the elliptic pullback $L_{\alpha, n_0}^f$ (App. B.2). -/
theorem coe_discUniformisationMap_ell_pullback (α : ℝ) (n₀ : ℕ) (hc : 0 < α + n₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    (discUniformisationMap (coadjointPullbackBasis (ellBasis α n₀ hc) f)
        (ρ + Real.log ((α + n₀) / 2), φ) : ℂ) =
      Complex.exp (Complex.I * (α + n₀) * f φ) * ellPullbackU (α + n₀) f ρ φ := by
  simpa only [Complex.ofReal_add, Complex.ofReal_natCast] using
    coe_discUniformisationMap_trig_pullback hc _ (ellBasis α n₀ hc)
      (ellBasis_ψ₁ α n₀ hc) (ellBasis_ψ₂ α n₀ hc) f ρ φ
/-- Poincaré disc uniformisation map for the degenerate pullback $L_{0,n}^f$ (B.4–B.5). -/
theorem coe_discUniformisationMap_deg_pullback (n : ℕ) (hn : 1 ≤ n)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    (discUniformisationMap (coadjointPullbackBasis (degBasis n hn) f)
        (ρ + Real.log ((n : ℝ) / 2), φ) : ℂ) =
      Complex.exp (Complex.I * n * f φ) * degPullbackU n f ρ φ := by
  simpa [degPullbackU_apply] using coe_discUniformisationMap_trig_pullback (by positivity) _
    (degBasis n hn) (degBasis_ψ₁ n hn) (degBasis_ψ₂ n hn) f ρ φ
private lemma b4_b5_id_eval : let f : Dynamics.CircleDiffLift (2 * Real.pi) := 1
    f 0 = 0 ∧ deriv f 0 = 1 ∧ logDeriv2 f 0 = 0 ∧ ((1 : ℂ) ^ 2 * Real.exp (2 * 1) +
      (Complex.I * 1 * ((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)) ^ 2 = ((Real.exp 2 - 1 : ℝ) : ℂ)) :=
  have h1 : ⇑(1 : Dynamics.CircleDiffLift (2 * Real.pi)) = id := Dynamics.CircleDiffLift.coe_one
  ⟨by rw [h1]; rfl, by rw [h1]; simp, by rw [logDeriv2_apply, h1]; simp [iteratedDeriv_succ],
    by push_cast; ring_nf; simp [Complex.I_sq]; ring⟩
/-- **Erratum for eq. (B.4) (`main.tex:5467–5469`)**: omitting the denominator gives modulus $> 1$
at $n = 1$, $f = \mathrm{id}$, $\rho = 1$, $\varphi = 0$. -/
theorem not_eq_B4_degPullback_no_denom :
    (discUniformisationMap
        (coadjointPullbackBasis (degBasis 1 le_rfl) (1 : Dynamics.CircleDiffLift (2 * Real.pi)))
        (1 + Real.log ((1 : ℝ) / 2), 0) : ℂ) ≠
      Complex.exp (Complex.I * 1 * (1 : Dynamics.CircleDiffLift (2 * Real.pi)) 0) *
        ((1 : ℂ) ^ 2 * Real.exp (2 * 1) +
          (Complex.I * 1 * deriv (1 : Dynamics.CircleDiffLift (2 * Real.pi)) 0 -
            logDeriv2 (1 : Dynamics.CircleDiffLift (2 * Real.pi)) 0) ^ 2) := by
  intro h; obtain ⟨h0, hd, hd2, hev⟩ := b4_b5_id_eval
  have hlt := Complex.UnitDisc.norm_lt_one (discUniformisationMap (coadjointPullbackBasis
    (degBasis 1 le_rfl) (1 : Dynamics.CircleDiffLift (2 * Real.pi))) (1 + Real.log (1 / 2), 0))
  rw [h, hd, hd2, h0, hev, show Complex.exp (Complex.I * 1 * ((0 : ℝ) : ℂ)) = 1 by simp,
    one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [four_lt_exp_two])] at hlt
  linarith [four_lt_exp_two]
/-- **Erratum counterexample for eq. (B.5) (`main.tex:5473–5474`)**: at $n = 1$, $f = \mathrm{id}$,
$\rho = 1$, $\varphi = 0$, the literal eq. (B.5) quotient equals $1$ whereas $\|u\| < 1$. -/
theorem erratum_eq_B5_counterexample :
    let f : Dynamics.CircleDiffLift (2 * Real.pi) := 1
    degPullbackU 1 f 1 0 ≠
      ((1 : ℂ) ^ 2 * Real.exp (2 * 1) + (Complex.I * 1 * deriv f 0 - logDeriv2 f 0) ^ 2) /
        ((1 : ℂ) ^ 2 * Real.exp (2 * 1) + (Complex.I * 1 * deriv f 0 + logDeriv2 f 0) ^ 2) := by
  intro f h; obtain ⟨_, hd, hd2, hev⟩ := b4_b5_id_eval
  have hlt := degPullbackU_apply 1 f 1 0 ▸ norm_ellPullbackU_lt_one (by norm_num) f 1 0
  rw [h, hd, hd2, show (Complex.I * 1 * ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ)) ^ 2 =
    (Complex.I * 1 * ((1 : ℝ) : ℂ) - ((0 : ℝ) : ℂ)) ^ 2 by simp, hev,
    div_self (Complex.ofReal_ne_zero.mpr (by linarith [four_lt_exp_two])), norm_one] at hlt
  linarith
/-- Whenever `degPullbackU n f ρ φ ≠ 0`, the literal eq. (B.5) expression equals
`u / starRingEnd ℂ u` and has modulus $1 \ne \|u\| < 1$. -/
theorem not_eq_B5_degPullback_unit_circle {n : ℕ} (hn : 1 ≤ n)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) {ρ φ : ℝ} (hu : degPullbackU n f ρ φ ≠ 0) :
    let uPaper := ((n : ℂ) ^ 2 * Real.exp (2 * ρ) +
        (Complex.I * n * deriv f φ - logDeriv2 f φ) ^ 2) /
      ((n : ℂ) ^ 2 * Real.exp (2 * ρ) +
        (Complex.I * n * deriv f φ + logDeriv2 f φ) ^ 2)
    uPaper = degPullbackU n f ρ φ / starRingEnd ℂ (degPullbackU n f ρ φ) ∧
      ‖uPaper‖ = 1 ∧ degPullbackU n f ρ φ ≠ uPaper := by
  intro uPaper
  have hdiv : uPaper = degPullbackU n f ρ φ / starRingEnd ℂ (degPullbackU n f ρ φ) :=
    degPullbackU_apply n f ρ φ ▸ (ellPullbackU_div_conj_eq (n : ℝ) f ρ φ).symm
  have hnorm : ‖uPaper‖ = 1 := by
    rw [hdiv, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hu)]
  have hlt := degPullbackU_apply n f ρ φ ▸ norm_ellPullbackU_lt_one (by positivity) f ρ φ
  exact ⟨hdiv, hnorm, fun h ↦ by rw [h, hnorm] at hlt; linarith⟩
/-- Explicit radial bulk coordinate $\rho_0(\rho, \varphi)$ for elliptic/degenerate monodromy
(eqs. (B.10), (B.12)). -/
noncomputable def rho0EllPullback (β : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) : ℝ :=
  Real.arcosh ((β ^ 2 * (Real.exp (2 * ρ) + deriv f φ ^ 2) + logDeriv2 f φ ^ 2) /
    (2 * β ^ 2 * Real.exp ρ * deriv f φ))
/-- Explicit angular bulk coordinate $\varphi_0(\rho, \varphi)$ for elliptic/degenerate monodromy
(eqs. (B.9)–(B.10), (B.12)). -/
noncomputable def phi0EllPullback (β : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) : ℝ :=
  f φ + Complex.arg (ellPullbackU β f ρ φ) / β
theorem rho0EllPullback_def (β : ℝ) (f : ℝ → ℝ) : rho0EllPullback β f = fun ρ φ ↦
    Real.arcosh ((β ^ 2 * (Real.exp (2 * ρ) + deriv f φ ^ 2) + logDeriv2 f φ ^ 2) /
      (2 * β ^ 2 * Real.exp ρ * deriv f φ)) := by rfl
@[simp, grind =] theorem rho0EllPullback_apply (β : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) :
    rho0EllPullback β f ρ φ = Real.arcosh ((β ^ 2 * (Real.exp (2 * ρ) + deriv f φ ^ 2) +
      logDeriv2 f φ ^ 2) / (2 * β ^ 2 * Real.exp ρ * deriv f φ)) := by rfl
theorem phi0EllPullback_def (β : ℝ) (f : ℝ → ℝ) :
    phi0EllPullback β f = fun ρ φ ↦ f φ + Complex.arg (ellPullbackU β f ρ φ) / β := by rfl
@[simp, grind =] theorem phi0EllPullback_apply (β : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) :
    phi0EllPullback β f ρ φ = f φ + Complex.arg (ellPullbackU β f ρ φ) / β := by rfl
/-- Radial bulk coordinate $\rho_0(\rho, \varphi)$ for degenerate monodromy $L_{0,n}^f$ (B.10). -/
noncomputable def rho0DegPullback (n : ℕ) (f : ℝ → ℝ) (ρ φ : ℝ) : ℝ :=
  rho0EllPullback (n : ℝ) f ρ φ
/-- Angular bulk coordinate $\varphi_0(\rho, \varphi)$ for degenerate monodromy $L_{0,n}^f$
(B.10). -/
noncomputable def phi0DegPullback (n : ℕ) (f : ℝ → ℝ) (ρ φ : ℝ) : ℝ :=
  phi0EllPullback (n : ℝ) f ρ φ
theorem rho0DegPullback_def (n : ℕ) (f : ℝ → ℝ) :
    rho0DegPullback n f = rho0EllPullback (n : ℝ) f := by rfl
@[simp, grind =] theorem rho0DegPullback_apply (n : ℕ) (f : ℝ → ℝ) (ρ φ : ℝ) :
    rho0DegPullback n f ρ φ = rho0EllPullback (n : ℝ) f ρ φ := by rfl
theorem phi0DegPullback_def (n : ℕ) (f : ℝ → ℝ) :
    phi0DegPullback n f = phi0EllPullback (n : ℝ) f := by rfl
@[simp, grind =] theorem phi0DegPullback_apply (n : ℕ) (f : ℝ → ℝ) (ρ φ : ℝ) :
    phi0DegPullback n f ρ φ = phi0EllPullback (n : ℝ) f ρ φ := by rfl
private lemma one_le_rho0EllPullback_arg {β : ℝ} (hβ : 0 < β)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    1 ≤ (β ^ 2 * (Real.exp (2 * ρ) + deriv f φ ^ 2) + logDeriv2 f φ ^ 2) /
      (2 * β ^ 2 * Real.exp ρ * deriv f φ) := by
  have hfp := f.deriv_pos φ; rw [one_le_div (by positivity), exp_two_mul_eq_sq]
  nlinarith [sq_nonneg (β * (Real.exp ρ - deriv f φ)), sq_nonneg (logDeriv2 f φ)]
/-- Nonnegativity $\rho_0(\rho, \varphi) \ge 0$ for `rho0EllPullback`. -/
theorem rho0EllPullback_nonneg {β : ℝ} (hβ : 0 < β)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    0 ≤ rho0EllPullback β f ρ φ := Real.arcosh_nonneg (one_le_rho0EllPullback_arg hβ f ρ φ)
/-- Hyperbolic cosine identity $\cosh \rho_0(\rho, \varphi)$ for elliptic/degenerate bulk
extensions (eqs. (B.10), (B.12)). -/
theorem cosh_rho0EllPullback {β : ℝ} (hβ : 0 < β)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    Real.cosh (rho0EllPullback β f ρ φ) =
      (β ^ 2 * (Real.exp (2 * ρ) + deriv f φ ^ 2) + logDeriv2 f φ ^ 2) /
        (2 * β ^ 2 * Real.exp ρ * deriv f φ) :=
  Real.cosh_arcosh (one_le_rho0EllPullback_arg hβ f ρ φ)
/-- Hyperbolic cosine identity $\cosh \rho_0(\rho, \varphi)$ for degenerate monodromy (eq.
(B.10)). -/
theorem cosh_rho0DegPullback {n : ℕ} (hn : 1 ≤ n)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    Real.cosh (rho0DegPullback n f ρ φ) =
      ((n : ℝ) ^ 2 * (Real.exp (2 * ρ) + deriv f φ ^ 2) + logDeriv2 f φ ^ 2) /
        (2 * (n : ℝ) ^ 2 * Real.exp ρ * deriv f φ) :=
  cosh_rho0EllPullback (by positivity) f ρ φ
/-- Identity $\tanh(\rho_0 / 2) = \|u(\rho, \varphi)\|$ (eq. (B.8)). -/
theorem tanh_half_rho0EllPullback {β : ℝ} (hβ : 0 < β)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    Real.tanh (rho0EllPullback β f ρ φ / 2) = ‖ellPullbackU β f ρ φ‖ := by
  set r₀ := rho0EllPullback β f ρ φ
  refine (sq_eq_sq₀ ((Real.tanh_eq_sinh_div_cosh _).symm ▸ div_nonneg (Real.sinh_nonneg_iff.mpr
    (by linarith [rho0EllPullback_nonneg hβ f ρ φ])) (Real.cosh_pos _).le) (norm_nonneg _)).mp ?_
  have h2 := Real.cosh_two_mul (r₀ / 2); have hhyp := Real.cosh_sq_sub_sinh_sq (r₀ / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h2; have hfp := f.deriv_pos φ
  have hden1 : 2 * β ^ 2 * Real.exp ρ * deriv f φ ≠ 0 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, div_pow, show Real.sinh (r₀ / 2) ^ 2 = (Real.cosh r₀ - 1) / 2
      by linarith, show Real.cosh (r₀ / 2) ^ 2 = (Real.cosh r₀ + 1) / 2 by linarith,
    div_div_div_cancel_right₀ two_ne_zero, cosh_rho0EllPullback hβ f ρ φ,
    ellPullbackU_norm_sq β f ρ φ, exp_two_mul_eq_sq, div_sub_one hden1, div_add_one hden1,
    div_div_div_cancel_right₀ hden1, div_eq_div_iff (by positivity)
      (add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)).ne']; ring
private lemma exp_I_mul_phi0EllPullback {β : ℝ} (hβ : 0 < β) (f : ℝ → ℝ) (ρ φ : ℝ) :
    Complex.exp (Complex.I * β * phi0EllPullback β f ρ φ) = Complex.exp (Complex.I * β * f φ) *
      Complex.exp ((ellPullbackU β f ρ φ).arg * Complex.I) := by
  rw [phi0EllPullback_apply, ← Complex.exp_add]; congr 1; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hβ.ne']
private lemma coneDiscMap_ell_pullback_gen {β : ℝ} (hβ : 0 < β)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    coneDiscMap β (rho0EllPullback β f ρ φ, phi0EllPullback β f ρ φ) =
      Complex.exp (Complex.I * β * f φ) * ellPullbackU β f ρ φ := by
  rw [coneDiscMap_apply, tanh_half_rho0EllPullback hβ f ρ φ, exp_I_mul_phi0EllPullback hβ f ρ φ,
    mul_left_comm, Complex.norm_mul_exp_arg_mul_I]
/-- Exact bulk coordinate correspondence `coneDiscMap (α + n₀) (rho0, φ₀) = discUniformisationMap`
for elliptic monodromy $L_{\alpha, n_0}^f$ (App. B.2). -/
theorem coneDiscMap_ell_pullback (α : ℝ) (n₀ : ℕ) (hc : 0 < α + n₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    coneDiscMap (α + n₀) (rho0EllPullback (α + n₀) f ρ φ, phi0EllPullback (α + n₀) f ρ φ) =
      (discUniformisationMap (coadjointPullbackBasis (ellBasis α n₀ hc) f)
        (ρ + Real.log ((α + n₀) / 2), φ) : ℂ) := by
  rw [coneDiscMap_ell_pullback_gen hc f ρ φ, coe_discUniformisationMap_ell_pullback]
  simp only [Complex.ofReal_add, Complex.ofReal_natCast]
/-- Exact bulk coordinate correspondence `coneDiscMap n (rho0, φ₀) = discUniformisationMap`
for degenerate monodromy $L_{0,n}^f$ (eqs. (B.6)–(B.10)). -/
theorem coneDiscMap_deg_pullback (n : ℕ) (hn : 1 ≤ n)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    coneDiscMap (n : ℝ) (rho0DegPullback n f ρ φ, phi0DegPullback n f ρ φ) =
      (discUniformisationMap (coadjointPullbackBasis (degBasis n hn) f)
        (ρ + Real.log ((n : ℝ) / 2), φ) : ℂ) := by
  rw [rho0DegPullback_apply, phi0DegPullback_apply, coneDiscMap_ell_pullback_gen (by positivity),
    coe_discUniformisationMap_deg_pullback, degPullbackU_apply]
  simp only [Complex.ofReal_natCast]
/-- Exact squared phase formula $(e^{i \beta \varphi_0})^2 = e^{2 i \beta f(\varphi)} u / \bar{u}$
away from the origin (eq. (B.12)). -/
theorem exp_mul_phi0EllPullback_sq {β : ℝ} (hβ : 0 < β)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) {ρ φ : ℝ} (hu : ellPullbackU β f ρ φ ≠ 0) :
    Complex.exp (Complex.I * β * phi0EllPullback β f ρ φ) ^ 2 =
      Complex.exp (2 * Complex.I * β * f φ) *
        (((β : ℂ) ^ 2 * Real.exp (2 * ρ) + (Complex.I * β * deriv f φ - logDeriv2 f φ) ^ 2) /
          ((β : ℂ) ^ 2 * Real.exp (2 * ρ) +
            (Complex.I * β * deriv f φ + logDeriv2 f φ) ^ 2)) := by
  set u := ellPullbackU β f ρ φ
  have hdiv : u / starRingEnd ℂ u = Complex.exp (u.arg * Complex.I) ^ 2 := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, mul_div_mul_left _ _
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)), div_eq_mul_inv, ← Complex.exp_neg,
      ← Complex.exp_add, sq, ← Complex.exp_add]; simp [Complex.conj_I]
  rw [← ellPullbackU_div_conj_eq, exp_I_mul_phi0EllPullback hβ f ρ φ, mul_pow, hdiv,
    ← Complex.exp_nat_mul]; congr 2; push_cast; ring
/-- Exact squared phase formula $(e^{i n \varphi_0})^2$ for degenerate monodromy (eq. (B.10)). -/
theorem exp_mul_phi0DegPullback_sq {n : ℕ} (hn : 1 ≤ n)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) {ρ φ : ℝ} (hu : degPullbackU n f ρ φ ≠ 0) :
    Complex.exp (Complex.I * n * phi0DegPullback n f ρ φ) ^ 2 =
      Complex.exp (2 * Complex.I * n * f φ) *
        (((n : ℂ) ^ 2 * Real.exp (2 * ρ) + (Complex.I * n * deriv f φ - logDeriv2 f φ) ^ 2) /
          ((n : ℂ) ^ 2 * Real.exp (2 * ρ) +
            (Complex.I * n * deriv f φ + logDeriv2 f φ) ^ 2)) :=
  exp_mul_phi0EllPullback_sq (by positivity) f (by simpa [degPullbackU_apply] using hu)
/-- Radial boundary limit $\lim_{\rho \to \infty} \rho_0(\rho, \varphi) = \infty$ (eqs. (B.11),
(B.13)). -/
theorem tendsto_rho0EllPullback_atTop {β : ℝ} (hβ : 0 < β)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    Tendsto (fun ρ ↦ rho0EllPullback β f ρ φ) atTop atTop :=
  ((tendsto_atTop_atTop.mpr fun b ↦
    let ⟨M, hM⟩ := tendsto_atTop_atTop.mp Real.tendsto_log_atTop b
    ⟨max M 1, fun x hx ↦ (hM x ((le_max_left M 1).trans hx)).trans (Real.log_le_log
      (by linarith [(le_max_right M 1).trans hx]) (by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]))⟩ :
    Tendsto Real.arcosh atTop atTop).comp <| by
      simpa only [one_mul] using
        tendsto_hyperbolic_ratio_atTop 1 β (deriv f φ) (logDeriv2 f φ) hβ.ne' (f.deriv_pos φ))
private lemma tendsto_ellPullbackU_atTop {β : ℝ} (hβ : 0 < β)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    Tendsto (fun ρ ↦ ellPullbackU β f ρ φ) atTop (𝓝 (1 : ℂ)) := by
  have hfp := f.deriv_pos φ
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun ρ ↦ ?_)
    (by simpa using tendsto_const_nhds.mul Real.tendsto_exp_neg_atTop_nhds_zero :
      Tendsto (fun ρ ↦ 2 * deriv f φ * Real.exp (-ρ)) atTop (𝓝 0)))
  have hre : β * Real.exp ρ ≤ ‖(β : ℂ) * Real.exp ρ + (β : ℂ) * deriv f φ -
      Complex.I * logDeriv2 f φ‖ := by
    refine (Complex.re_le_norm _).trans' ?_
    rw [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    nlinarith
  have hnorm_eq : ‖(β : ℂ) * Real.exp ρ + (β : ℂ) * deriv f φ - Complex.I * logDeriv2 f φ‖ =
      ‖(β : ℂ) * (Real.exp ρ + deriv f φ) - Complex.I * logDeriv2 f φ‖ := by
    congr 1; ring
  rw [hnorm_eq] at hre
  have hdiv_le : 2 * β * deriv f φ /
      ‖(β : ℂ) * (Real.exp ρ + deriv f φ) - Complex.I * logDeriv2 f φ‖ ≤
      2 * deriv f φ * Real.exp (-ρ) := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hre), Real.exp_neg]
    field_simp [Real.exp_ne_zero ρ]; nlinarith
  have hnorm2 : ‖2 * β * deriv f φ‖ = 2 * β * deriv f φ :=
    Real.norm_of_nonneg (by positivity)
  rw [ellPullbackU_apply, div_sub_one (ellPullbackU_denom_ne_zero hβ f ρ φ),
    show (β : ℂ) * Real.exp ρ - (β : ℂ) * deriv f φ - Complex.I * logDeriv2 f φ -
      ((β : ℂ) * Real.exp ρ + (β : ℂ) * deriv f φ - Complex.I * logDeriv2 f φ) =
      -((2 * β * deriv f φ : ℝ) : ℂ) from by push_cast; ring,
    norm_div, norm_neg, Complex.norm_real, hnorm2]
  exact hdiv_le.trans_eq' (by congr 2; ring)
/-- Angular boundary limit $\lim_{\rho \to \infty} \varphi_0(\rho, \varphi) = f(\varphi)$ (eqs.
(B.11), (B.13)). -/
theorem tendsto_phi0EllPullback_atTop {β : ℝ} (hβ : 0 < β)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    Tendsto (fun ρ ↦ phi0EllPullback β f ρ φ) atTop (𝓝 (f φ)) := by
  have harg : Tendsto (fun ρ ↦ (ellPullbackU β f ρ φ).arg) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.arg_one] using
      (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp
        (tendsto_ellPullbackU_atTop hβ f φ)
  simpa only [phi0EllPullback_apply, zero_div, add_zero] using
    (tendsto_const_nhds (x := f φ)).add (harg.div_const β)
/-- Radial boundary limit $\lim_{\rho \to \infty} \rho_0(\rho, \varphi) = \infty$ for
degenerate monodromy (eq. (B.11)). -/
theorem tendsto_rho0DegPullback_atTop {n : ℕ} (hn : 1 ≤ n)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    Tendsto (fun ρ ↦ rho0DegPullback n f ρ φ) atTop atTop :=
  tendsto_rho0EllPullback_atTop (by positivity) f φ
/-- Angular boundary limit $\lim_{\rho \to \infty} \varphi_0(\rho, \varphi) = f(\varphi)$ for
degenerate monodromy (eq. (B.11)). -/
theorem tendsto_phi0DegPullback_atTop {n : ℕ} (hn : 1 ≤ n)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    Tendsto (fun ρ ↦ phi0DegPullback n f ρ φ) atTop (𝓝 (f φ)) :=
  tendsto_phi0EllPullback_atTop (by positivity) f φ
/-- Criterion for $\cosh \rho_0 = 1$ (`App. B.1–B.2`, `main.tex:5569–5570`):
$\cosh \rho_0(\rho, \varphi) = 1 \iff e^\rho = f'(\varphi) \wedge f''(\varphi) = 0$. -/
theorem cosh_rho0EllPullback_eq_one_iff {β : ℝ} (hβ : 0 < β)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    Real.cosh (rho0EllPullback β f ρ φ) = 1 ↔
      Real.exp ρ = deriv f φ ∧ iteratedDeriv 2 f φ = 0 := by
  have hfp := f.deriv_pos φ
  rw [cosh_rho0EllPullback hβ f ρ φ, exp_two_mul_eq_sq, div_eq_one_iff_eq (by positivity),
    show (β ^ 2 * (Real.exp ρ ^ 2 + deriv f φ ^ 2) + logDeriv2 f φ ^ 2 =
      2 * β ^ 2 * Real.exp ρ * deriv f φ) ↔ (β * (Real.exp ρ - deriv f φ)) ^ 2 +
      logDeriv2 f φ ^ 2 = 0 from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [hβ.ne', hfp.ne', sub_eq_zero, logDeriv2_apply]
/-- Criterion for $\rho_0(\rho, \varphi) = 0$ in `rho0EllPullback`. -/
theorem rho0EllPullback_eq_zero_iff {β : ℝ} (hβ : 0 < β)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    rho0EllPullback β f ρ φ = 0 ↔ Real.exp ρ = deriv f φ ∧ iteratedDeriv 2 f φ = 0 := by
  rw [← cosh_rho0EllPullback_eq_one_iff hβ f ρ φ]
  refine ⟨fun h0 ↦ by rw [h0, Real.cosh_zero], fun hch ↦ ?_⟩
  have h1 := congrArg Real.arcosh hch
  rwa [Real.arcosh_cosh (rho0EllPullback_nonneg hβ f ρ φ), ← Real.cosh_zero,
    Real.arcosh_cosh le_rfl] at h1
/-- Vanishing criterion for the elliptic pullback uniformisation map on the disc. -/
theorem discUniformisationMap_ell_pullback_eq_zero_iff (α : ℝ) (n₀ : ℕ) (hc : 0 < α + n₀)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    (discUniformisationMap (coadjointPullbackBasis (ellBasis α n₀ hc) f)
        (ρ + Real.log ((α + n₀) / 2), φ) : ℂ) = 0 ↔
      Real.exp ρ = deriv f φ ∧ iteratedDeriv 2 f φ = 0 := by
  rw [← coneDiscMap_ell_pullback α n₀ hc f ρ φ, coneDiscMap_apply]; dsimp only
  rw [mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), Complex.ofReal_eq_zero,
    Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, or_iff_left (Real.cosh_pos _).ne',
    Real.sinh_eq_zero, div_eq_zero_iff, or_iff_left (by norm_num),
    rho0EllPullback_eq_zero_iff hc f ρ φ]
/-- Whenever $f''(\varphi) \ne 0$, the bulk radius $\rho_0(\rho, \varphi)$ is strictly positive
for all $\rho \in \mathbb{R}$. -/
theorem rho0EllPullback_pos_of_iteratedDeriv_two_ne_zero {β : ℝ} (hβ : 0 < β)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) {φ : ℝ} (hf2 : iteratedDeriv 2 f φ ≠ 0) (ρ : ℝ) :
    0 < rho0EllPullback β f ρ φ :=
  lt_of_le_of_ne (rho0EllPullback_nonneg hβ f ρ φ) fun h0 ↦
    hf2 ((rho0EllPullback_eq_zero_iff hβ f ρ φ).mp h0.symm).2
/-- Criterion for $\cosh \rho_0 = 1$ in degenerate monodromy (`main.tex:5514–5521`). -/
theorem cosh_rho0DegPullback_eq_one_iff {n : ℕ} (hn : 1 ≤ n)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    Real.cosh (rho0DegPullback n f ρ φ) = 1 ↔
      Real.exp ρ = deriv f φ ∧ iteratedDeriv 2 f φ = 0 :=
  cosh_rho0EllPullback_eq_one_iff (by positivity) f ρ φ
/-- Strict positivity $\rho_0 > 0$ when $f''(\varphi) \ne 0$ for degenerate monodromy. -/
theorem rho0DegPullback_pos_of_iteratedDeriv_two_ne_zero {n : ℕ} (hn : 1 ≤ n)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) {φ : ℝ} (hf2 : iteratedDeriv 2 f φ ≠ 0) (ρ : ℝ) :
    0 < rho0DegPullback n f ρ φ :=
  rho0EllPullback_pos_of_iteratedDeriv_two_ne_zero (by positivity) f hf2 ρ
/-- Every $f \in \mathrm{Diff}^+(S^1)$ covers the apex $\rho_0 = 0$ at a global maximum of the
$2\pi$-periodic derivative $f'$ (`main.tex:5569–5573` erratum). -/
theorem exists_rho0EllPullback_eq_zero {β : ℝ} (hβ : 0 < β)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) :
    ∃ ρ : ℝ, ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), rho0EllPullback β f ρ φ = 0 := by
  have hcont : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp f.contDiff).2.continuous
  obtain ⟨φ₀, hφ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr Real.two_pi_pos.le⟩ hcont.continuousOn
  have hloc : IsLocalMax (deriv f) φ₀ := Filter.Eventually.of_forall fun x ↦ by
    obtain ⟨y, hy, hxy⟩ := f.deriv_periodic.exists_mem_Ico₀ Real.two_pi_pos x
    exact hxy.trans_le (hmax (Ico_subset_Icc_self hy))
  have hd2 : iteratedDeriv 2 f φ₀ = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hloc.deriv_eq_zero
  exact ⟨Real.log (deriv f φ₀), φ₀, hφ₀,
    (rho0EllPullback_eq_zero_iff hβ f _ _).mpr ⟨Real.exp_log (f.deriv_pos φ₀), hd2⟩⟩
/-- Every $f \in \mathrm{Diff}^+(S^1)$ covers the apex $\rho_0 = 0$ for degenerate monodromy
(`main.tex:5569–5573` erratum). -/
theorem exists_rho0DegPullback_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) :
    ∃ ρ : ℝ, ∃ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), rho0DegPullback n f ρ φ = 0 :=
  exists_rho0EllPullback_eq_zero (by positivity) f
private lemma sinHalfDiffLift_deriv_and_deriv2 (φ : ℝ) :
    deriv Dynamics.sinHalfDiffLift φ = 1 + (1 / 2 : ℝ) * Real.cos φ ∧
      iteratedDeriv 2 Dynamics.sinHalfDiffLift φ = -(1 / 2 : ℝ) * Real.sin φ := by
  have hd : deriv Dynamics.sinHalfDiffLift = fun x ↦ 1 + (1 / 2 : ℝ) * Real.cos x := by
    funext x
    rw [show (⇑Dynamics.sinHalfDiffLift : ℝ → ℝ) = fun t ↦ t + (1 / 2 : ℝ) * Real.sin t from
      funext Dynamics.sinHalfDiffLift_apply]
    exact ((hasDerivAt_id x).fun_add ((Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ))).deriv
  refine ⟨congrFun hd φ, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
  have h2 := ((hasDerivAt_const φ (1 : ℝ)).fun_add
    ((Real.hasDerivAt_cos φ).const_mul (1 / 2 : ℝ))).deriv
  linarith
/-- **Erratum witness (`main.tex:5569–5573`)**: for the non-trivial circle diffeomorphism
$f(\varphi) = \varphi + \frac{1}{2}\sin\varphi$, two distinct points $(\ln(3/2), 0)$ and
$(\ln(1/2), \pi)$ in $\mathbb{R} \times [0, 2\pi)$ both satisfy $\rho_0 = 0$. -/
theorem erratum_appB_apex_covered_sinHalf {β : ℝ} (hβ : 0 < β) :
    rho0EllPullback β Dynamics.sinHalfDiffLift (Real.log (3 / 2)) 0 = 0 ∧
      rho0EllPullback β Dynamics.sinHalfDiffLift (Real.log (1 / 2)) Real.pi = 0 := by
  obtain ⟨hd0, hd20⟩ := sinHalfDiffLift_deriv_and_deriv2 0
  obtain ⟨hdπ, hd2π⟩ := sinHalfDiffLift_deriv_and_deriv2 Real.pi
  rw [Real.cos_zero] at hd0; rw [Real.sin_zero] at hd20
  rw [Real.cos_pi] at hdπ; rw [Real.sin_pi] at hd2π
  refine ⟨(rho0EllPullback_eq_zero_iff hβ _ _ _).mpr ⟨?_, by linarith⟩,
    (rho0EllPullback_eq_zero_iff hβ _ _ _).mpr ⟨?_, by linarith⟩⟩
  · rw [Real.exp_log (by norm_num)]; linarith
  · rw [Real.exp_log (by norm_num)]; linarith
/-- Non-injectivity of the elliptic pullback disc uniformisation map for
$f(\varphi) = \varphi + \frac{1}{2}\sin\varphi$: two distinct points map to the apex $0$. -/
theorem not_injective_discUniformisationMap_ell_pullback_sinHalf (α : ℝ) (n₀ : ℕ)
    (hc : 0 < α + n₀) :
    (discUniformisationMap (coadjointPullbackBasis (ellBasis α n₀ hc) Dynamics.sinHalfDiffLift)
        (Real.log (3 / 2) + Real.log ((α + n₀) / 2), 0) : ℂ) = 0 ∧
      (discUniformisationMap (coadjointPullbackBasis (ellBasis α n₀ hc) Dynamics.sinHalfDiffLift)
        (Real.log (1 / 2) + Real.log ((α + n₀) / 2), Real.pi) : ℂ) = 0 := by
  obtain ⟨h0, hπ⟩ := erratum_appB_apex_covered_sinHalf hc
  exact ⟨(discUniformisationMap_ell_pullback_eq_zero_iff α n₀ hc _ _ _).mpr
      ((rho0EllPullback_eq_zero_iff hc _ _ _).mp h0),
    (discUniformisationMap_ell_pullback_eq_zero_iff α n₀ hc _ _ _).mpr
      ((rho0EllPullback_eq_zero_iff hc _ _ _).mp hπ)⟩
/-- Components of the Fefferman–Graham Killing vector field at $L_0 = \beta^2 / 4$ in shifted
coordinates $(\rho + \ln(\beta/2), \varphi)$ (eq. (B.19)). -/
theorem fgKillVec_ell_shifted {β : ℝ} (hβ : 0 < β) (v : ℝ → ℝ) (ρ φ : ℝ) :
    (fgKillVec (fun _ ↦ β ^ 2 / 4) v).rhoPart (ρ + Real.log (β / 2), φ) = -deriv v φ ∧
    (fgKillVec (fun _ ↦ β ^ 2 / 4) v).phiPart (ρ + Real.log (β / 2), φ) =
      v φ - iteratedDeriv 2 v φ / (2 * (β ^ 2 / 4) * (Real.exp (2 * ρ) - 1)) :=
  ⟨fgKillVec_rhoPart _ _ _,
    by rw [fgKillVec_phiPart, exp_two_mul_shift_log_div_two_pos hβ ρ]; ring_nf⟩
/-- Infinitesimal radial variation $\partial_\varepsilon|_{\varepsilon=0}\rho_0(\varepsilon) =
-v'(\varphi)$ matching `fgKillVec` (eqs. (B.21)–(B.22)). -/
theorem hasDerivAt_rho0EllPullback_pert {β : ℝ} (hβ : 0 < β) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    HasDerivAt (fun ε ↦ rho0EllPullback β (fun x ↦ x + ε * v x) ρ φ) (-deriv v φ) 0 := by
  have hg := (hasDerivAt_pertHypRatio 1 hβ.ne' hv ρ φ).congr_deriv
    (by rw [Real.sinh_eq, one_mul]; ring : _ = -deriv v φ * Real.sinh ρ)
  have hg0 : pertHypRatio 1 β v ρ φ 0 = Real.cosh ρ := by
    rw [pertHypRatio_zero 1 hβ.ne' hv, Real.cosh_eq, Real.exp_neg, exp_two_mul_eq_sq]; field_simp
  refine (((Real.hasDerivAt_arcosh (hg0 ▸ Real.one_lt_cosh.mpr hρ.ne')).comp 0
    hg).congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ by
      simp [rho0EllPullback_apply, pertHypRatio])).congr_deriv ?_
  rw [hg0, show Real.cosh ρ ^ 2 - 1 = Real.sinh ρ ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq ρ],
    Real.sqrt_sq (Real.sinh_nonneg_iff.mpr hρ.le)]; field_simp [(Real.sinh_pos_iff.mpr hρ).ne']
/-- Infinitesimal angular variation $\partial_\varepsilon|_{\varepsilon=0}\varphi_0(\varepsilon) =
v(\varphi) - v''(\varphi) / (2(\beta^2/4)(e^{2\rho} - 1))$ matching `fgKillVec`
(repaired eq. (B.24)). -/
theorem hasDerivAt_phi0EllPullback_pert {β : ℝ} (hβ : 0 < β) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    HasDerivAt (fun ε ↦ phi0EllPullback β (fun x ↦ x + ε * v x) ρ φ)
      (v φ - iteratedDeriv 2 v φ / (2 * (β ^ 2 / 4) * (Real.exp (2 * ρ) - 1))) 0 := by
  let ND (s ε : ℝ) : ℂ := (β : ℂ) * Real.exp ρ + (s : ℂ) * (β : ℂ) *
    deriv (fun x ↦ x + ε * v x) φ - Complex.I * logDeriv2 (fun x ↦ x + ε * v x) φ
  obtain ⟨hd0, hl0⟩ := pert_zero_eval hv φ
  have hND (s : ℝ) : HasDerivAt (ND s)
      ((s : ℂ) * (β : ℂ) * deriv v φ - Complex.I * iteratedDeriv 2 v φ) 0 :=
    (((hasDerivAt_const (0 : ℝ) ((β : ℂ) * Real.exp ρ)).fun_add
      ((hasDerivAt_pert_deriv hv φ).ofReal_comp.const_mul ((s : ℂ) * β))).fun_sub
      ((hasDerivAt_pert_logDeriv2 hv φ).ofReal_comp.const_mul Complex.I)).congr_deriv (by ring)
  have h0 (s : ℝ) : ND s 0 = ((β * (Real.exp ρ + s) : ℝ) : ℂ) := by
    dsimp [ND]; rw [hd0, hl0]; push_cast; ring
  have her_gt : 1 < Real.exp ρ := Real.one_lt_exp_iff.mpr hρ
  have hu0 : ND (-1) 0 / ND 1 0 = (((Real.exp ρ - 1) / (Real.exp ρ + 1) : ℝ) : ℂ) := by
    rw [h0, h0]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hβ.ne']; ring
  have harg := hasDerivAt_arg_of_re_pos_im_zero
    ((hND (-1)).fun_div (hND 1) (h0 1 ▸ Complex.ofReal_ne_zero.mpr (by positivity)))
    (by rw [hu0, Complex.ofReal_re]; exact div_pos (by linarith) (by linarith))
    (by rw [hu0, Complex.ofReal_im])
  have hf_d : HasDerivAt (fun ε ↦ φ + ε * v φ) (v φ) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) φ).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const (v φ))
  refine ((hf_d.fun_add (harg.div_const β)).congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ by
    simp [phi0EllPullback_apply, ellPullbackU_apply, ND, ← sub_eq_add_neg])).congr_deriv ?_
  rw [hu0, h0, h0, ← Complex.ofReal_pow, Complex.div_ofReal_im, Complex.ofReal_re,
    exp_two_mul_eq_sq]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, add_zero, one_mul, zero_mul]
  field_simp [hβ.ne', (by linarith : Real.exp ρ - 1 ≠ 0), (by linarith : Real.exp ρ + 1 ≠ 0),
    (by nlinarith : Real.exp ρ ^ 2 - 1 ≠ 0)]; ring
/-- Erratum for eq. (B.24) (`main.tex:5624, 5633`): the literal $+$ sign disagrees with the
$\varepsilon = 0$ derivative of $\varphi_0(\varepsilon)$ at $\beta = 2, \rho = 1, v = \cos$. -/
theorem erratum_eq_B24_sign :
    Real.cos 0 -
        iteratedDeriv 2 Real.cos 0 / (2 * ((2 : ℝ) ^ 2 / 4) * (Real.exp (2 * 1) - 1)) ≠
      Real.cos 0 +
        iteratedDeriv 2 Real.cos 0 / (2 * ((2 : ℝ) ^ 2 / 4) * (Real.exp (2 * 1) - 1)) := by
  have hd2 : iteratedDeriv 2 Real.cos 0 = -1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv Real.cos = -Real.sin from funext
      fun _ ↦ Real.deriv_cos, Pi.neg_def, ((Real.hasDerivAt_sin 0).fun_neg).deriv, Real.cos_zero]
  have : 0 < Real.exp (2 * 1) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  rw [hd2]; exact fun h ↦ (div_ne_zero (by norm_num) (by positivity) :
    (-1 : ℝ) / (2 * ((2 : ℝ) ^ 2 / 4) * (Real.exp (2 * 1) - 1)) ≠ 0) (by linarith)
/-- Negation of the literal $+$ formula of eq. (B.24) (`main.tex:5624, 5633`). -/
theorem not_eq_B24_phi0EllPullback_deriv_plus :
    ¬ HasDerivAt (fun ε ↦ phi0EllPullback 2 (fun x ↦ x + ε * Real.cos x) 1 0)
      (Real.cos 0 +
        iteratedDeriv 2 Real.cos 0 / (2 * ((2 : ℝ) ^ 2 / 4) * (Real.exp (2 * 1) - 1))) 0 :=
  fun h ↦ erratum_eq_B24_sign
    ((hasDerivAt_phi0EllPullback_pert (by norm_num) Real.contDiff_cos one_pos 0).unique h)

/-! ### §B.3 Hyperbolic Monodromy Bulk Extension -/

/-- Auxiliary upper-half-plane factor $u_{\mathrm{hyp}}(\rho, \varphi)$ for hyperbolic monodromy
$L_{\ell,0}^f$ (`main.tex:5662–5666`, eq. (B.26)). -/
noncomputable def hypPullbackU (ℓ : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) : ℂ :=
  ((Real.exp ρ : ℂ) + Complex.I * ((deriv f φ - logDeriv2 f φ / ℓ : ℝ) : ℂ)) /
    ((Real.exp ρ : ℂ) - Complex.I * ((deriv f φ + logDeriv2 f φ / ℓ : ℝ) : ℂ))
theorem hypPullbackU_def (ℓ : ℝ) (f : ℝ → ℝ) : hypPullbackU ℓ f = fun ρ φ ↦
    ((Real.exp ρ : ℂ) + Complex.I * ((deriv f φ - logDeriv2 f φ / ℓ : ℝ) : ℂ)) /
      ((Real.exp ρ : ℂ) - Complex.I * ((deriv f φ + logDeriv2 f φ / ℓ : ℝ) : ℂ)) := by rfl
@[simp, grind =] theorem hypPullbackU_apply (ℓ : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) :
    hypPullbackU ℓ f ρ φ =
      ((Real.exp ρ : ℂ) + Complex.I * ((deriv f φ - logDeriv2 f φ / ℓ : ℝ) : ℂ)) /
        ((Real.exp ρ : ℂ) - Complex.I * ((deriv f φ + logDeriv2 f φ / ℓ : ℝ) : ℂ)) := by rfl
private lemma hypPullbackU_eq_cdiv (ℓ : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) : hypPullbackU ℓ f ρ φ =
    ((Real.exp ρ : ℂ) + Complex.I * ((deriv f φ - logDeriv2 f φ / ℓ : ℝ) : ℂ)) /
      ((Real.exp ρ : ℂ) + Complex.I * ((-(deriv f φ + logDeriv2 f φ / ℓ) : ℝ) : ℂ)) := by
  rw [hypPullbackU_apply]; push_cast; ring
private lemma hypPullbackU_denom_ne_zero (ℓ : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) :
    (Real.exp ρ : ℂ) - Complex.I * ((deriv f φ + logDeriv2 f φ / ℓ : ℝ) : ℂ) ≠ 0 := fun h0 ↦ by
  have h1 := congrArg Complex.re h0
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.zero_re] at h1; linarith [Real.exp_pos ρ]
/-- Real and imaginary parts of `hypPullbackU` matching eqs. (B.27)–(B.28). -/
theorem hypPullbackU_re_im (ℓ : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) :
    (hypPullbackU ℓ f ρ φ).re =
      (Real.exp (2 * ρ) - deriv f φ ^ 2 + (logDeriv2 f φ / ℓ) ^ 2) /
        (Real.exp (2 * ρ) + (deriv f φ + logDeriv2 f φ / ℓ) ^ 2) ∧
    (hypPullbackU ℓ f ρ φ).im = (2 * Real.exp ρ * deriv f φ) /
      (Real.exp (2 * ρ) + (deriv f φ + logDeriv2 f φ / ℓ) ^ 2) := by
  obtain ⟨hr, hi, _⟩ := cdiv_re_im (Real.exp ρ) (deriv f φ - logDeriv2 f φ / ℓ)
    (Real.exp ρ) (-(deriv f φ + logDeriv2 f φ / ℓ))
  rw [hypPullbackU_eq_cdiv, hr, hi, exp_two_mul_eq_sq]
  exact ⟨by congr 1 <;> ring, by congr 1 <;> ring⟩
/-- Strict positivity $0 < \mathrm{Im}(u_{\mathrm{hyp}})$ for $f \in \mathrm{Diff}^+(S^1)$. -/
theorem hypPullbackU_im_pos (ℓ : ℝ) (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    0 < (hypPullbackU ℓ f ρ φ).im :=
  (hypPullbackU_re_im ℓ f ρ φ).2 ▸ div_pos (mul_pos (mul_pos two_pos
    (Real.exp_pos ρ)) (f.deriv_pos φ)) (add_pos_of_pos_of_nonneg (Real.exp_pos _) (sq_nonneg _))
/-- Squared modulus $\|u_{\mathrm{hyp}}(\rho, \varphi)\|^2$. -/
theorem hypPullbackU_norm_sq (ℓ : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) : ‖hypPullbackU ℓ f ρ φ‖ ^ 2 =
    (Real.exp (2 * ρ) + (deriv f φ - logDeriv2 f φ / ℓ) ^ 2) /
      (Real.exp (2 * ρ) + (deriv f φ + logDeriv2 f φ / ℓ) ^ 2) := by
  rw [hypPullbackU_eq_cdiv, norm_div, div_pow, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, (cdiv_re_im 0 0 _ _).2.2, (cdiv_re_im 0 0 _ _).2.2,
    exp_two_mul_eq_sq, neg_sq]
/-- Upper half-plane uniformisation map for the hyperbolic pullback $L_{\ell, 0}^f$
(eq. (B.26)). -/
theorem coe_uniformisationMap_hyp_pullback {ℓ : ℝ} (hℓ : 0 < ℓ)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    (uniformisationMap (coadjointPullbackBasis (hypStdBasis ℓ hℓ) f)
        (ρ + Real.log (ℓ / 2), φ) : ℂ) =
      Real.exp (ℓ * f φ) * hypPullbackU ℓ f ρ φ := by
  obtain ⟨hd1f, hd2f⟩ := deriv_pullback_psi (hypStdBasis ℓ hℓ) f φ
  rw [funext (hypStdBasis_ψ₁ ℓ hℓ),
    ((((hasDerivAt_id' (f φ)).const_mul (ℓ / 2)).fun_neg.exp).div_const _).deriv] at hd1f
  rw [funext (hypStdBasis_ψ₂ ℓ hℓ),
    ((((hasDerivAt_id' (f φ)).const_mul (ℓ / 2)).exp).div_const _).deriv] at hd2f
  have hfp := f.deriv_pos φ
  have hne {r : ℝ} (h : r ≠ 0) : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  rw [coe_uniformisationMap, coadjointPullbackBasis_ψ₁, coadjointPullbackBasis_ψ₂,
    hypStdBasis_ψ₁, hypStdBasis_ψ₂, hd1f, hd2f, exp_shift_log_div_two_pos hℓ ρ,
    hypPullbackU_apply, show (Real.exp (ℓ * f φ) : ℂ) = Real.exp (ℓ / 2 * f φ) /
      Real.exp (-(ℓ / 2 * f φ)) by rw [← Complex.ofReal_div, ← Real.exp_sub]; congr 2; ring]
  dsimp only; push_cast; simp only [← Complex.ofReal_exp]
  field_simp [hne hℓ.ne', hne (Real.exp_ne_zero _), hne (Real.sqrt_ne_zero'.mpr hℓ),
    hne (Real.sqrt_ne_zero'.mpr hfp), hypPullbackU_denom_ne_zero ℓ f ρ φ]; ring
/-- Explicit radial bulk coordinate $\rho_0(\rho, \varphi)$ for hyperbolic monodromy
$L_{\ell,0}^f$ (eq. (B.34)). -/
noncomputable def rho0HypPullback (ℓ : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) : ℝ :=
  Real.arsinh ((ℓ ^ 2 * (Real.exp (2 * ρ) - deriv f φ ^ 2) + logDeriv2 f φ ^ 2) /
    (2 * ℓ ^ 2 * Real.exp ρ * deriv f φ))
/-- Explicit angular bulk coordinate $\varphi_0(\rho, \varphi)$ for hyperbolic monodromy
$L_{\ell,0}^f$ (eq. (B.34)). -/
noncomputable def phi0HypPullback (ℓ : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) : ℝ :=
  f φ + Real.log ‖hypPullbackU ℓ f ρ φ‖ / ℓ
theorem rho0HypPullback_def (ℓ : ℝ) (f : ℝ → ℝ) : rho0HypPullback ℓ f = fun ρ φ ↦
    Real.arsinh ((ℓ ^ 2 * (Real.exp (2 * ρ) - deriv f φ ^ 2) + logDeriv2 f φ ^ 2) /
      (2 * ℓ ^ 2 * Real.exp ρ * deriv f φ)) := by rfl
@[simp, grind =] theorem rho0HypPullback_apply (ℓ : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) :
    rho0HypPullback ℓ f ρ φ =
      Real.arsinh ((ℓ ^ 2 * (Real.exp (2 * ρ) - deriv f φ ^ 2) + logDeriv2 f φ ^ 2) /
        (2 * ℓ ^ 2 * Real.exp ρ * deriv f φ)) := by rfl
theorem phi0HypPullback_def (ℓ : ℝ) (f : ℝ → ℝ) :
    phi0HypPullback ℓ f = fun ρ φ ↦ f φ + Real.log ‖hypPullbackU ℓ f ρ φ‖ / ℓ := by rfl
@[simp, grind =] theorem phi0HypPullback_apply (ℓ : ℝ) (f : ℝ → ℝ) (ρ φ : ℝ) :
    phi0HypPullback ℓ f ρ φ = f φ + Real.log ‖hypPullbackU ℓ f ρ φ‖ / ℓ := by rfl
/-- Hyperbolic sine identity $\sinh \rho_0(\rho, \varphi) = \mathrm{Re}(u)/\mathrm{Im}(u)$. -/
theorem sinh_rho0HypPullback {ℓ : ℝ} (hℓ : 0 < ℓ)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    Real.sinh (rho0HypPullback ℓ f ρ φ) =
      (hypPullbackU ℓ f ρ φ).re / (hypPullbackU ℓ f ρ φ).im := by
  obtain ⟨hre, him⟩ := hypPullbackU_re_im ℓ f ρ φ
  rw [rho0HypPullback_apply, Real.sinh_arsinh, hre, him, div_div_div_cancel_right₀
    (add_pos_of_pos_of_nonneg (Real.exp_pos _) (sq_nonneg _)).ne']
  field_simp [hℓ.ne', Real.exp_ne_zero ρ, (f.deriv_pos φ).ne']
/-- Exact bulk coordinate correspondence `funnelUHPMap ℓ (rho0, φ₀) = uniformisationMap` for
hyperbolic monodromy $L_{\ell,0}^f$ (`main.tex:5704–5725`). -/
theorem funnelUHPMap_hyp_pullback {ℓ : ℝ} (hℓ : 0 < ℓ)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    funnelUHPMap ℓ (rho0HypPullback ℓ f ρ φ, phi0HypPullback ℓ f ρ φ) =
      (uniformisationMap (coadjointPullbackBasis (hypStdBasis ℓ hℓ) f)
        (ρ + Real.log (ℓ / 2), φ) : ℂ) := by
  set u := hypPullbackU ℓ f ρ φ; have him : 0 < u.im := hypPullbackU_im_pos ℓ f ρ φ
  have hnp : 0 < ‖u‖ := him.trans_le ((le_abs_self u.im).trans (Complex.abs_im_le_norm u))
  have hch : Real.cosh (rho0HypPullback ℓ f ρ φ) = ‖u‖ / u.im := by
    refine (sq_eq_sq₀ (Real.cosh_pos _).le (div_pos hnp him).le).mp ?_
    rw [Real.cosh_sq, sinh_rho0HypPullback hℓ f ρ φ, div_pow, div_pow,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre_eq : (hypPullbackU ℓ f ρ φ).re = u.re := rfl
    have him_eq : (hypPullbackU ℓ f ρ φ).im = u.im := rfl
    rw [hre_eq, him_eq]; field_simp [him.ne']
  rw [funnelUHPMap_eq]; dsimp only
  have hu_eq : hypPullbackU ℓ f ρ φ = u := rfl
  rw [coe_uniformisationMap_hyp_pullback hℓ f ρ φ, phi0HypPullback_apply, hu_eq]
  rw [mul_add ℓ (f φ) (Real.log ‖u‖ / ℓ), mul_div_cancel₀ _ hℓ.ne', Real.exp_add, Real.exp_log hnp,
    Real.tanh_eq_sinh_div_cosh, sinh_rho0HypPullback hℓ f ρ φ, hu_eq, hch, inv_div]
  conv_rhs => rw [← Complex.re_add_im u]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hnp.ne', Complex.ofReal_ne_zero.mpr him.ne']
/-- Radial boundary limit $\lim_{\rho \to \infty} \rho_0(\rho, \varphi) = \infty$ for
hyperbolic monodromy (eq. (B.36)). -/
theorem tendsto_rho0HypPullback_atTop {ℓ : ℝ} (hℓ : 0 < ℓ)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    Tendsto (fun ρ ↦ rho0HypPullback ℓ f ρ φ) atTop atTop :=
  (tendsto_atTop_atTop.mpr fun b ↦ ⟨Real.sinh b, fun _ hx ↦
    by simpa [Real.arsinh_sinh] using Real.arsinh_le_arsinh.mpr hx⟩).comp <| by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using
      tendsto_hyperbolic_ratio_atTop (-1) ℓ (deriv f φ) (logDeriv2 f φ) hℓ.ne' (f.deriv_pos φ)
/-- Angular boundary limit $\lim_{\rho \to \infty} \varphi_0(\rho, \varphi) = f(\varphi)$ for
hyperbolic monodromy (eq. (B.36)). -/
theorem tendsto_phi0HypPullback_atTop {ℓ : ℝ} (hℓ : 0 < ℓ)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    Tendsto (fun ρ ↦ phi0HypPullback ℓ f ρ φ) atTop (𝓝 (f φ)) := by
  have hlim (c : ℝ) : Tendsto (fun ρ ↦ 1 + c * Real.exp (-(2 * ρ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := c)).mul
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)))
  have hsq : Tendsto (fun ρ ↦ ‖hypPullbackU ℓ f ρ φ‖ ^ 2) atTop (𝓝 1) := by
    simpa only [div_one] using ((hlim ((deriv f φ - logDeriv2 f φ / ℓ) ^ 2)).div
      (hlim ((deriv f φ + logDeriv2 f φ / ℓ) ^ 2)) one_ne_zero).congr fun ρ ↦ by
      symm; dsimp only [Pi.div_apply]; rw [hypPullbackU_norm_sq, Real.exp_neg]
      field_simp [Real.exp_ne_zero (2 * ρ)]
  simpa only [phi0HypPullback_apply, Function.comp_def, Real.log_one, zero_div, add_zero] using
    (tendsto_const_nhds (x := f φ)).add (((Real.continuousAt_log one_ne_zero).tendsto.comp
      (by simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using hsq.sqrt)).div_const ℓ)
/-- Components of the Fefferman–Graham Killing vector field at $L_0 = -\ell^2 / 4$ in shifted
coordinates $(\rho + \ln(\ell/2), \varphi)$ (`main.tex:5735`). -/
theorem fgKillVec_hyp_shifted {ℓ : ℝ} (hℓ : 0 < ℓ) (v : ℝ → ℝ) (ρ φ : ℝ) :
    (fgKillVec (fun _ ↦ -(ℓ ^ 2 / 4)) v).rhoPart (ρ + Real.log (ℓ / 2), φ) = -deriv v φ ∧
    (fgKillVec (fun _ ↦ -(ℓ ^ 2 / 4)) v).phiPart (ρ + Real.log (ℓ / 2), φ) =
      v φ - iteratedDeriv 2 v φ / (2 * (ℓ ^ 2 / 4) * (Real.exp (2 * ρ) + 1)) :=
  ⟨fgKillVec_rhoPart _ _ _, by
    rw [fgKillVec_phiPart, exp_two_mul_shift_log_div_two_pos hℓ ρ]; ring_nf⟩
/-- Infinitesimal radial variation $\partial_\varepsilon|_{\varepsilon=0}\rho_0(\varepsilon) =
-v'(\varphi)$ matching `fgKillVec` for hyperbolic monodromy (eqs. (B.38)–(B.39)). -/
theorem hasDerivAt_rho0HypPullback_pert {ℓ : ℝ} (hℓ : 0 < ℓ) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (ρ φ : ℝ) :
    HasDerivAt (fun ε ↦ rho0HypPullback ℓ (fun x ↦ x + ε * v x) ρ φ) (-deriv v φ) 0 := by
  have hg := (hasDerivAt_pertHypRatio (-1) hℓ.ne' hv ρ φ).congr_deriv
    (by rw [Real.cosh_eq]; ring : _ = -deriv v φ * Real.cosh ρ)
  have hg0 : pertHypRatio (-1) ℓ v ρ φ 0 = Real.sinh ρ := by
    rw [pertHypRatio_zero (-1) hℓ.ne' hv, Real.sinh_eq, Real.exp_neg, exp_two_mul_eq_sq]
    field_simp [Real.exp_ne_zero ρ]; ring
  refine (((Real.hasDerivAt_arsinh _).comp 0 hg).congr_of_eventuallyEq
    (Eventually.of_forall fun ε ↦ by
      simp [rho0HypPullback_apply, pertHypRatio, ← sub_eq_add_neg])).congr_deriv ?_
  rw [hg0, show 1 + Real.sinh ρ ^ 2 = Real.cosh ρ ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq ρ],
    Real.sqrt_sq (Real.cosh_pos ρ).le]; field_simp [(Real.cosh_pos ρ).ne']
/-- Infinitesimal angular variation $\partial_\varepsilon|_{\varepsilon=0}\varphi_0(\varepsilon) =
v(\varphi) - v''(\varphi) / (2(\ell^2/4)(e^{2\rho} + 1))$ matching `fgKillVec` for hyperbolic
monodromy (`main.tex:5762, 5768`). -/
theorem hasDerivAt_phi0HypPullback_pert {ℓ : ℝ} (hℓ : 0 < ℓ) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (ρ φ : ℝ) :
    HasDerivAt (fun ε ↦ phi0HypPullback ℓ (fun x ↦ x + ε * v x) ρ φ)
      (v φ - iteratedDeriv 2 v φ / (2 * (ℓ ^ 2 / 4) * (Real.exp (2 * ρ) + 1))) 0 := by
  obtain ⟨hd0, hl0⟩ := pert_zero_eval hv φ; have hp : Real.exp (2 * ρ) + 1 ≠ 0 := by positivity
  have hfn (s : ℝ) : HasDerivAt (fun ε ↦ Real.exp (2 * ρ) +
      (deriv (fun x ↦ x + ε * v x) φ + s * (logDeriv2 (fun x ↦ x + ε * v x) φ / ℓ)) ^ 2)
      (2 * (deriv v φ + s * (iteratedDeriv 2 v φ / ℓ))) 0 :=
    ((hasDerivAt_const (0 : ℝ) (Real.exp (2 * ρ))).fun_add (((hasDerivAt_pert_deriv hv φ).fun_add
      (((hasDerivAt_pert_logDeriv2 hv φ).div_const ℓ).const_mul s)).fun_pow 2)).congr_deriv
      (by rw [hd0, hl0]; norm_num)
  refine (((((hasDerivAt_const (0 : ℝ) φ).fun_add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (v φ))).congr_deriv (by ring)).fun_add
    ((((hfn (-1)).fun_div (hfn 1) (by positivity)).log
      (by rw [hd0, hl0]; simp [hp])).const_mul (1 / (2 * ℓ)))).congr_of_eventuallyEq
    (Eventually.of_forall fun ε ↦ by
      rw [phi0HypPullback_apply, show Real.log ‖hypPullbackU ℓ (fun x ↦ x + ε * v x) ρ φ‖ / ℓ =
          1 / (2 * ℓ) * Real.log (‖hypPullbackU ℓ (fun x ↦ x + ε * v x) ρ φ‖ ^ 2) by
        rw [Real.log_pow]; norm_num; field_simp [hℓ.ne'], hypPullbackU_norm_sq]
      simp only [neg_one_mul, one_mul, ← sub_eq_add_neg])).congr_deriv ?_
  rw [hd0, hl0]; simp only [zero_div, mul_zero, add_zero, one_mul, one_pow]
  field_simp [hℓ.ne', hp]; ring

/-! ### §B.4 Parabolic Monodromy Bulk Extension -/

/-- Fefferman–Graham metric component $g_{\varphi\varphi}$ for the parabolic pullback $L_{+,0}^f =
\frac{1}{2}\mathrm{Sch}(f)$ (repairing missing $e^{-\rho}$ in `main.tex:5782`). -/
theorem fgMetricGφφ_par_pullback_eq (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    fgMetricGφφ (virasoroAct f (fun _ ↦ 0)) ρ φ =
      (Real.exp ρ - (1 / 2 : ℝ) * Dynamics.schwarzian f φ * Real.exp (-ρ)) ^ 2 := by
  simp only [fgMetricGφφ_def, virasoroAct_apply, mul_zero, zero_add]
/-- Concrete counterexample for `main.tex:5782` at $f = \mathtt{sinHalfDiffLift}$, $\rho = 1$,
$\varphi = 0$. -/
theorem erratum_par_metric_5782_counterexample :
    fgMetricGφφ (virasoroAct Dynamics.sinHalfDiffLift (fun _ ↦ 0)) 1 0 ≠
      (Real.exp 1 - (1 / 2 : ℝ) * Dynamics.schwarzian (⇑Dynamics.sinHalfDiffLift) 0) ^ 2 := by
  rw [fgMetricGφφ_par_pullback_eq, Dynamics.schwarzian_sinHalfDiffLift_zero]
  have heneg : Real.exp (-1) < 1 :=
    Real.exp_neg 1 ▸ inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr one_pos)
  have := Real.exp_pos (1 : ℝ); have := Real.exp_pos (-1 : ℝ); intro h; nlinarith
/-- Whenever $\mathrm{Sch}(f)(\varphi) \ne 0$, the literal `main.tex:5782` formula omits
$e^{-\rho}$ and fails at $\rho = \max(1, \ln(|\frac{1}{2}\mathrm{Sch}(f)(\varphi)| + 1))$. -/
theorem not_eq_par_metric_5782 {f : Dynamics.CircleDiffLift (2 * Real.pi)} {φ : ℝ}
    (hsch : Dynamics.schwarzian f φ ≠ 0) :
    ¬ ∀ ρ : ℝ, fgMetricGφφ (virasoroAct f (fun _ ↦ 0)) ρ φ =
      (Real.exp ρ - (1 / 2 : ℝ) * Dynamics.schwarzian f φ) ^ 2 := by
  intro hall; set c : ℝ := (1 / 2 : ℝ) * Dynamics.schwarzian f φ
  have hc : c ≠ 0 := by simp [c, hsch]
  set ρ : ℝ := max 1 (Real.log (|c| + 1))
  have heneg : Real.exp (-ρ) < 1 := Real.exp_neg ρ ▸ inv_lt_one_of_one_lt₀
    (Real.one_lt_exp_iff.mpr (by linarith [le_max_left 1 (Real.log (|c| + 1))]))
  have hcle : |c * Real.exp (-ρ)| ≤ |c| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]; exact mul_le_of_le_one_right (abs_nonneg _) heneg.le
  have hce : |c| + 1 ≤ Real.exp ρ :=
    (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr (le_max_right 1 _))
  have hsq := hall ρ; rw [fgMetricGφφ_par_pullback_eq] at hsq
  change (Real.exp ρ - c * Real.exp (-ρ)) ^ 2 = (Real.exp ρ - c) ^ 2 at hsq
  have := (sq_eq_sq₀ (by linarith [hce, (abs_le.mp hcle).2])
    (by linarith [hce, le_abs_self c])).mp hsq
  exact absurd (mul_left_cancel₀ hc (by linarith : c * Real.exp (-ρ) = c * 1)) heneg.ne
/-- Upper half-plane uniformisation map for the parabolic pullback $L_{+,0}^f$ (eq. (B.40)). -/
theorem coe_uniformisationMap_par_pullback (f : Dynamics.CircleDiffLift (2 * Real.pi))
    (ρ φ : ℝ) :
    (uniformisationMap (coadjointPullbackBasis parStdBasis f) (ρ, φ) : ℂ) =
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        ((((f φ - 2 * iteratedDeriv 2 f φ /
            (4 * Real.exp (2 * ρ) + logDeriv2 f φ ^ 2) : ℝ) : ℂ)) +
          Complex.I *
            (((4 * Real.exp ρ * deriv f φ /
              (4 * Real.exp (2 * ρ) + logDeriv2 f φ ^ 2) : ℝ) : ℂ))) := by
  have hfp := f.deriv_pos φ; have h2pi := Real.two_pi_pos
  obtain ⟨hd1, hd2⟩ := deriv_pullback_psi parStdBasis f φ
  rw [funext parStdBasis_ψ₁, deriv_const] at hd1
  rw [show parStdBasis.ψ₂ = fun x ↦ x / Real.sqrt (2 * Real.pi) from funext parStdBasis_ψ₂,
    ((hasDerivAt_id' (f φ)).div_const _).deriv] at hd2
  rw [coe_uniformisationMap]; dsimp only
  rw [div_eq_iff (uniformisationMap_denom_ne_zero (coadjointPullbackBasis parStdBasis f) (ρ, φ)),
    coadjointPullbackBasis_ψ₁, coadjointPullbackBasis_ψ₂, parStdBasis_ψ₁, parStdBasis_ψ₂,
    hd1, hd2]
  apply Complex.ext <;>
  · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, sub_zero,
      zero_add]
    rw [logDeriv2_apply, exp_two_mul_eq_sq]
    field_simp [h2pi.ne', hfp.ne', Real.sqrt_ne_zero'.mpr h2pi, Real.sqrt_ne_zero'.mpr hfp,
      (by positivity : 4 * Real.exp ρ ^ 2 + (iteratedDeriv 2 f φ / deriv f φ) ^ 2 ≠ 0)]; ring_nf
    rw [show Real.pi * 2 = 2 * Real.pi by ring, Real.sq_sqrt h2pi.le]; ring
/-- Explicit radial bulk coordinate $\rho_0(\rho, \varphi)$ for parabolic monodromy $L_{+,0}^f$
(eq. (B.42)). -/
noncomputable def rho0ParPullback (f : ℝ → ℝ) (ρ φ : ℝ) : ℝ :=
  -Real.log (4 * Real.exp ρ * deriv f φ / (4 * Real.exp (2 * ρ) + logDeriv2 f φ ^ 2))
/-- Explicit angular bulk coordinate $\varphi_0(\rho, \varphi)$ for parabolic monodromy
$L_{+,0}^f$ (eq. (B.42)). -/
noncomputable def phi0ParPullback (f : ℝ → ℝ) (ρ φ : ℝ) : ℝ :=
  f φ - 2 * iteratedDeriv 2 f φ / (4 * Real.exp (2 * ρ) + logDeriv2 f φ ^ 2)
theorem rho0ParPullback_def (f : ℝ → ℝ) : rho0ParPullback f = fun ρ φ ↦
    -Real.log (4 * Real.exp ρ * deriv f φ / (4 * Real.exp (2 * ρ) + logDeriv2 f φ ^ 2)) := by rfl
@[simp, grind =] theorem rho0ParPullback_apply (f : ℝ → ℝ) (ρ φ : ℝ) : rho0ParPullback f ρ φ =
    -Real.log (4 * Real.exp ρ * deriv f φ / (4 * Real.exp (2 * ρ) + logDeriv2 f φ ^ 2)) := by rfl
theorem phi0ParPullback_def (f : ℝ → ℝ) : phi0ParPullback f = fun ρ φ ↦
    f φ - 2 * iteratedDeriv 2 f φ / (4 * Real.exp (2 * ρ) + logDeriv2 f φ ^ 2) := by rfl
@[simp, grind =] theorem phi0ParPullback_apply (f : ℝ → ℝ) (ρ φ : ℝ) : phi0ParPullback f ρ φ =
    f φ - 2 * iteratedDeriv 2 f φ / (4 * Real.exp (2 * ρ) + logDeriv2 f φ ^ 2) := by rfl
/-- Exact formula for $e^{-\rho_0(\rho, \varphi)}$ (eq. (B.42)). -/
theorem exp_neg_rho0ParPullback (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    Real.exp (-rho0ParPullback f ρ φ) =
      4 * Real.exp ρ * deriv f φ / (4 * Real.exp (2 * ρ) + logDeriv2 f φ ^ 2) := by
  have hfp := f.deriv_pos φ; rw [rho0ParPullback_apply, neg_neg, Real.exp_log (by positivity)]
/-- Exact formula for $e^{\rho_0(\rho, \varphi)}$ (eq. (B.44), `main.tex:5820`). -/
theorem exp_rho0ParPullback (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    Real.exp (rho0ParPullback f ρ φ) =
      (4 * Real.exp (2 * ρ) + logDeriv2 f φ ^ 2) / (4 * Real.exp ρ * deriv f φ) := by
  rw [← neg_neg (rho0ParPullback f ρ φ), Real.exp_neg, exp_neg_rho0ParPullback, inv_div]
/-- Strict positivity $e^{\rho_0} > 0$: $(\rho, \varphi)$ never hits the cusp (eq. (B.44)). -/
theorem exp_rho0ParPullback_pos (f : ℝ → ℝ) (ρ φ : ℝ) : 0 < Real.exp (rho0ParPullback f ρ φ) :=
  Real.exp_pos _
/-- Exact bulk correspondence `cuspUHPMap (rho0, φ₀) = uniformisationMap` for $L_{+,0}^f$
(`main.tex:5794–5805`). -/
theorem cuspUHPMap_par_pullback (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    cuspUHPMap (rho0ParPullback f ρ φ, phi0ParPullback f ρ φ) =
      (uniformisationMap (coadjointPullbackBasis parStdBasis f) (ρ, φ) : ℂ) := by
  rw [cuspUHPMap_apply, exp_neg_rho0ParPullback, phi0ParPullback_apply,
    coe_uniformisationMap_par_pullback]
/-- Radial boundary limit $\lim_{\rho \to \infty} \rho_0(\rho, \varphi) = \infty$ (eq. (B.43)). -/
theorem tendsto_rho0ParPullback_atTop (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    Tendsto (fun ρ ↦ rho0ParPullback f ρ φ) atTop atTop := by
  have hfp := f.deriv_pos φ
  have hle : ∀ ρ : ℝ, Real.exp ρ / deriv f φ ≤ Real.exp (rho0ParPullback f ρ φ) := fun ρ ↦ by
    rw [exp_rho0ParPullback, exp_two_mul_eq_sq, div_le_div_iff₀ hfp (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg (logDeriv2 f φ)) hfp.le]
  simpa only [Function.comp_def, Real.log_exp] using Real.tendsto_log_atTop.comp
    (tendsto_atTop_mono hle (Real.tendsto_exp_atTop.atTop_div_const hfp))
/-- Angular boundary limit $\lim_{\rho \to \infty} \varphi_0(\rho, \varphi) = f(\varphi)$
(eq. (B.43)). -/
theorem tendsto_phi0ParPullback_atTop (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    Tendsto (fun ρ ↦ phi0ParPullback f ρ φ) atTop (𝓝 (f φ)) := by
  have hden := ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop two_pos)).const_mul_atTop
    (by norm_num : (0 : ℝ) < 4)).atTop_add (tendsto_const_nhds (x := logDeriv2 f φ ^ 2))
  simpa only [Function.comp_def, id_eq, phi0ParPullback_apply, sub_zero] using
    (tendsto_const_nhds (x := f φ)).sub (tendsto_const_nhds.div_atTop hden)
/-- Explicit positive lower bound $|f''(\varphi)| / f'(\varphi)^2 \le e^{\rho_0(\rho, \varphi)}$.
-/
theorem abs_iteratedDeriv_div_sq_le_exp_rho0ParPullback
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) (ρ φ : ℝ) :
    |iteratedDeriv 2 f φ| / deriv f φ ^ 2 ≤ Real.exp (rho0ParPullback f ρ φ) := by
  have hfp := f.deriv_pos φ
  have hq : |iteratedDeriv 2 f φ| = |logDeriv2 f φ| * deriv f φ := by
    rw [logDeriv2_apply, abs_div, abs_of_pos hfp, div_mul_cancel₀ _ hfp.ne']
  have h1 : 4 * Real.exp ρ * |logDeriv2 f φ| ≤ 4 * Real.exp (2 * ρ) + logDeriv2 f φ ^ 2 :=
    exp_two_mul_eq_sq ρ ▸ by
      nlinarith [sq_nonneg (2 * Real.exp ρ - |logDeriv2 f φ|), sq_abs (logDeriv2 f φ)]
  rw [exp_rho0ParPullback, div_le_div_iff₀ (sq_pos_of_pos hfp) (by positivity), hq]
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (deriv f φ)), Real.exp_pos ρ]


end Papers.arxiv_2410_01302
