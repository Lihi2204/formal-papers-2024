module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian-Jin Li, "On the spectrum of a
   differential operator on a Hilbert-P\'olya space", arXiv:2404.11902,
   https://arxiv.org/abs/2404.11902. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Order.Interval.Set.Basic
public import Papers.arxiv_2404_11902.HMinus
public import Papers.arxiv_2404_11902.HilbertPolyaSpace

import PaperLib.Analysis.MellinTransform.Asymptotics
import PaperLib.Analysis.MellinTransform.Strip
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.PNat.Equiv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The Kernel $\eta \in \mathcal{H}_\cap$ and Eigenfunctions $F_\rho$ of $D_-$

Formalization of Xian-Jin Li's kernel $\eta$, its Fourier self-duality, the eigenfunction
candidate $F_\rho$, equation `(1.1)` ($DF_\rho = \rho F_\rho + Z\eta$), membership $F_\rho \in
\mathcal{H}_-$, and the eigenvalue theorem for $D_-$ on $\mathcal{H}$ from Section 1 of
`arXiv:2404.11902`.

## Main declarations

* `liEta`, `liEtaSchwartz`: Xian-Jin Li's kernel
  $\eta(x) = 8\pi x^2 (\pi x^2 - 3/2) e^{-\pi x^2}$.
* `fourier2Pi_liEta`, `liEta_mem_HCap`, `zetaOp_liEta_mem_HMinus`: Fourier self-duality
  $\mathfrak{F}\eta = \eta$, membership $\eta \in \mathcal{H}_\cap$, and $Z\eta \in \mathcal{H}_-$.
* `IsNontrivialZetaZero`, `isNontrivialZetaZero_iff_re_mem_Ioo`: nontrivial zeros of $\zeta$.
* `eigenfunctionF`, `eq1_1`: the eigenfunction $F_\rho(x) = \int_1^\infty Z\eta(tx) t^{\rho - 1} dt$
  and differential equation $D F_\rho(x) = \rho F_\rho(x) + Z\eta(x)$ for $x > 0$.
* `eigenfunctionF_mem_HMinus`, `hilbertPolyaDiffOp_eigenfunction`: $F_\rho \in \mathcal{H}_-$ and
  $D_- [F_\rho] = \rho [F_\rho]$ for every nontrivial zero $\rho$ of $\zeta$.
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace Papers.arxiv_2404_11902

/-! ### 1. The Kernel $\eta$ and its Fourier Self-Duality -/

/-- Xian-Jin Li's kernel $\eta(x) = 8\pi x^2 (\pi x^2 - 3/2) e^{-\pi x^2}$. -/
noncomputable def liEta (x : ℝ) : ℂ :=
  8 * Real.pi * (x : ℂ) ^ 2 * (Real.pi * (x : ℂ) ^ 2 - 3 / 2) *
    Complex.exp (-Real.pi * (x : ℂ) ^ 2)

/-- Definitional unfolding for `liEta`. -/
theorem liEta_def (x : ℝ) : liEta x =
    8 * Real.pi * (x : ℂ) ^ 2 * (Real.pi * (x : ℂ) ^ 2 - 3 / 2) *
      Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by rfl

/-- `liEta` is an even function on `ℝ`. -/
@[simp] theorem liEta_neg (x : ℝ) : liEta (-x) = liEta x := by simp [liEta]

/-- `liEta` vanishes at `0`. -/
@[simp] theorem liEta_zero : liEta 0 = 0 := by simp [liEta]

private lemma hasDerivAt_neg_pi_mul_sq_exp (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (-Real.pi * (t : ℂ) ^ 2))
      ((-2 * Real.pi * (x : ℂ)) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) x := by
  have hp : HasDerivAt (fun z : ℂ ↦ Complex.exp (-Real.pi * z ^ 2))
      ((-2 * Real.pi * (x : ℂ)) * Complex.exp (-Real.pi * (x : ℂ) ^ 2)) (x : ℂ) :=
    ((((hasDerivAt_id (x : ℂ)).pow 2).const_mul (-Real.pi : ℂ)).cexp).congr_deriv
      (by dsimp only [id_eq, Pi.pow_apply]; ring)
  simpa using hp.comp_ofReal

private lemma hasDerivAt_poly_mul_gaussian (P : Polynomial ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ P.eval (t : ℂ) * Complex.exp (-Real.pi * (t : ℂ) ^ 2))
      ((Polynomial.derivative P - 2 * Polynomial.C (Real.pi : ℂ) * Polynomial.X * P).eval (x : ℂ) *
        Complex.exp (-Real.pi * (x : ℂ) ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ P.eval (t : ℂ)) (P.derivative.eval (x : ℂ)) x := by
    simpa using (P.hasDerivAt (x : ℂ)).comp_ofReal
  convert h1.mul (hasDerivAt_neg_pi_mul_sq_exp x) using 1
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_C, Polynomial.eval_X]; ring

private lemma exists_poly_iteratedDeriv_gaussian (n : ℕ) : ∃ P : Polynomial ℂ, ∀ x : ℝ,
    iteratedDeriv n (fun t : ℝ ↦ Complex.exp (-Real.pi * (t : ℂ) ^ 2)) x =
      P.eval (x : ℂ) * Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by
  induction n with
  | zero => exact ⟨1, fun x ↦ by simp⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    exact ⟨Polynomial.derivative P - 2 * Polynomial.C (Real.pi : ℂ) * Polynomial.X * P,
      fun x ↦ by rw [iteratedDeriv_succ, funext hP]; exact (hasDerivAt_poly_mul_gaussian P x).deriv⟩

private lemma poly_eval_isBigO_cocompact (P : Polynomial ℂ) :
    (fun x : ℝ ↦ P.eval (x : ℂ)) =O[cocompact ℝ] (fun x : ℝ ↦ |x| ^ (P.natDegree : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (∑ i ∈ P.support, ‖P.coeff i‖) ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (1 : ℝ)] with x hx1
  rw [Real.norm_eq_abs] at hx1
  rw [Polynomial.eval_eq_sum, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← Real.rpow_natCast |x| i]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1
    (Nat.cast_le.mpr (Polynomial.le_natDegree_of_mem_supp i hi))) (norm_nonneg _)

/-- The unit Gaussian $x \mapsto e^{-\pi x^2}$ as an element of `SchwartzMap ℝ ℂ`. -/
noncomputable def gaussianSchwartz : 𝓢(ℝ, ℂ) where
  toFun x := Complex.exp (-Real.pi * (x : ℂ) ^ 2)
  smooth' := Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2))
  decay' k n := by
    classical
    obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_gaussian n
    obtain ⟨Cp, hCp_ev⟩ := (poly_eval_isBigO_cocompact P).bound
    obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp (show ∀ᶠ x : ℝ in cocompact ℝ, ‖x‖ ^ k *
        ‖iteratedFDeriv ℝ n (fun t : ℝ ↦ Complex.exp (-Real.pi * (t : ℂ) ^ 2)) x‖ ≤ max Cp 0 by
      filter_upwards [hCp_ev, (isLittleO_exp_neg_mul_sq_cocompact (a := (Real.pi : ℂ))
        (by simpa using Real.pi_pos) (-((k + P.natDegree : ℕ) : ℝ))).bound zero_lt_one,
        tendsto_norm_cocompact_atTop.eventually_ge_atTop (1 : ℝ)] with x hP_bd hexp_bd hx1
      rw [Real.norm_eq_abs] at hx1 hP_bd hexp_bd; have hx0 : 0 < |x| := zero_lt_one.trans_le hx1
      rw [abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hP_bd
      rw [abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at hexp_bd
      rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hP x, norm_mul,
        ← Real.rpow_natCast |x| k]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul
        (hP_bd.trans (mul_le_mul_of_nonneg_right (le_max_left Cp 0) (Real.rpow_nonneg hx0.le _)))
        hexp_bd (norm_nonneg _) (mul_nonneg (le_max_right Cp 0) (Real.rpow_nonneg hx0.le _)))
        (Real.rpow_nonneg hx0.le _)).trans_eq (by
          rw [show |x| ^ (k : ℝ) * ((max Cp 0 * |x| ^ (P.natDegree : ℝ)) *
              |x| ^ (-((k + P.natDegree : ℕ) : ℝ))) = max Cp 0 * (|x| ^ (k : ℝ) *
                |x| ^ (P.natDegree : ℝ) * |x| ^ (-((k + P.natDegree : ℕ) : ℝ))) by ring,
            ← Real.rpow_add hx0, ← Real.rpow_add hx0]; simp))
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℝ) (max R 0)).bddAbove_image
      ((continuous_norm.pow k).mul ((Complex.contDiff_exp.comp (contDiff_const.mul
        (Complex.ofRealCLM.contDiff.pow 2))).continuous_iteratedFDeriv
        (mod_cast le_top)).norm).continuousOn
    exact ⟨max M₀ (max Cp 0), fun x ↦ if hxK : x ∈ K then
      (hM₀ ⟨x, Metric.closedBall_subset_closedBall (le_max_left R 0) (hR hxK), rfl⟩).trans
        (le_max_left _ _) else (hK_sub hxK).trans (le_max_right _ _)⟩

/-- Pointwise evaluation of `gaussianSchwartz`. -/
@[simp] theorem gaussianSchwartz_apply (x : ℝ) :
    (gaussianSchwartz : ℝ → ℂ) x = Complex.exp (-Real.pi * (x : ℂ) ^ 2) := by rfl

/-- Xian-Jin Li's kernel `liEta` as an element of `SchwartzMap ℝ ℂ`. -/
noncomputable def liEtaSchwartz : SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ
    (fun x : ℝ ↦ 8 * Real.pi * (x : ℂ) ^ 2 * (Real.pi * (x : ℂ) ^ 2 - 3 / 2)) gaussianSchwartz

/-- Pointwise evaluation of `liEtaSchwartz`. -/
@[simp] theorem liEtaSchwartz_apply (x : ℝ) : liEtaSchwartz x = liEta x := by
  rw [liEtaSchwartz, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), smul_eq_mul,
    gaussianSchwartz_apply, liEta_def]

private lemma iteratedDeriv_poly_mul_exp (P P' : ℝ → ℂ) (hP : ∀ t : ℝ, HasDerivAt P (P' t) t) :
    deriv (fun t : ℝ ↦ P t * Complex.exp (-Real.pi * (t : ℂ) ^ 2)) =
      fun t : ℝ ↦ (P' t - 2 * Real.pi * (t : ℂ) * P t) * Complex.exp (-Real.pi * (t : ℂ) ^ 2) :=
  funext fun t ↦ ((hP t).mul (hasDerivAt_neg_pi_mul_sq_exp t)).deriv.trans (by ring)

private lemma iteratedDeriv_two_gaussian (x : ℝ) : iteratedDeriv 2 (gaussianSchwartz : ℝ → ℂ) x =
    (-2 * Real.pi + 4 * Real.pi ^ 2 * (x : ℂ) ^ 2) * gaussianSchwartz x := by
  have hd_id : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := fun t ↦
    (hasDerivAt_id t).ofReal_comp
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (gaussianSchwartz : ℝ → ℂ) =
      fun t : ℝ ↦ (-2 * Real.pi * (t : ℂ)) * Complex.exp (-Real.pi * (t : ℂ) ^ 2) from by
        rw [show (gaussianSchwartz : ℝ → ℂ) =
          fun t : ℝ ↦ (1 : ℂ) * Complex.exp (-Real.pi * (t : ℂ) ^ 2) from
            funext fun t ↦ by simp [gaussianSchwartz_apply],
          iteratedDeriv_poly_mul_exp (fun _ ↦ 1) (fun _ ↦ 0) (fun t ↦ hasDerivAt_const t 1)]
        ext t; ring,
    iteratedDeriv_poly_mul_exp (fun t : ℝ ↦ -2 * Real.pi * (t : ℂ)) (fun _ ↦ -2 * Real.pi)
      (fun t ↦ by simpa using (hd_id t).const_mul (-2 * (Real.pi : ℂ))),
    gaussianSchwartz_apply]; ring

private lemma iteratedDeriv_four_gaussian (x : ℝ) : iteratedDeriv 4 (gaussianSchwartz : ℝ → ℂ) x =
    (12 * Real.pi ^ 2 - 48 * Real.pi ^ 3 * (x : ℂ) ^ 2 +
      16 * Real.pi ^ 4 * (x : ℂ) ^ 4) * gaussianSchwartz x := by
  have hd_id : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := fun t ↦
    (hasDerivAt_id t).ofReal_comp
  rw [iteratedDeriv_succ, iteratedDeriv_succ,
    show iteratedDeriv 2 (gaussianSchwartz : ℝ → ℂ) =
      fun t : ℝ ↦ (-2 * Real.pi + 4 * Real.pi ^ 2 * (t : ℂ) ^ 2) *
        Complex.exp (-Real.pi * (t : ℂ) ^ 2) from
          funext fun t ↦ by rw [iteratedDeriv_two_gaussian t, gaussianSchwartz_apply],
    iteratedDeriv_poly_mul_exp (fun t : ℝ ↦ -2 * Real.pi + 4 * Real.pi ^ 2 * (t : ℂ) ^ 2)
      (fun t : ℝ ↦ 8 * Real.pi ^ 2 * (t : ℂ))
      (fun t ↦ (((hd_id t).pow 2).const_mul (4 * (Real.pi : ℂ) ^ 2)).const_add
        (-2 * (Real.pi : ℂ)) |>.congr_deriv (by ring)),
    show (fun t : ℝ ↦ (8 * Real.pi ^ 2 * (t : ℂ) -
        2 * Real.pi * (t : ℂ) * (-2 * Real.pi + 4 * Real.pi ^ 2 * (t : ℂ) ^ 2)) *
        Complex.exp (-Real.pi * (t : ℂ) ^ 2)) =
      fun t : ℝ ↦ (12 * Real.pi ^ 2 * (t : ℂ) - 8 * Real.pi ^ 3 * (t : ℂ) ^ 3) *
        Complex.exp (-Real.pi * (t : ℂ) ^ 2) from funext fun t ↦ by ring,
    iteratedDeriv_poly_mul_exp
      (fun t : ℝ ↦ 12 * Real.pi ^ 2 * (t : ℂ) - 8 * Real.pi ^ 3 * (t : ℂ) ^ 3)
      (fun t : ℝ ↦ 12 * Real.pi ^ 2 - 24 * Real.pi ^ 3 * (t : ℂ) ^ 2)
      (fun t ↦ (((hd_id t).const_mul (12 * (Real.pi : ℂ) ^ 2)).sub
        (((hd_id t).pow 3).const_mul (8 * (Real.pi : ℂ) ^ 3))).congr_deriv (by ring)),
    gaussianSchwartz_apply]; ring

private lemma iteratedDeriv_schwartz_eq_derivCLM (g : 𝓢(ℝ, ℂ)) (k : ℕ) :
    iteratedDeriv k (g : ℝ → ℂ) = ((SchwartzMap.derivCLM ℂ ℂ)^[k] g : ℝ → ℂ) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    exact ih (SchwartzMap.derivCLM ℂ ℂ g)

private lemma fourier_const_mul (c : ℂ) (f : ℝ → ℂ) (y : ℝ) :
    𝓕 (fun x : ℝ ↦ c * f x) y = c * 𝓕 f y := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- Self-duality of `liEta` under the Fourier transform: $\mathfrak{F} \eta = \eta$. -/
theorem fourier2Pi_liEta : ∀ y : ℝ, fourier2Pi liEta y = liEta y := by
  intro y
  rw [show liEta = (liEtaSchwartz : ℝ → ℂ) from funext fun x ↦ (liEtaSchwartz_apply x).symm,
    fourier2Pi_even_eq_fourier (fun x ↦ by simp [liEta_neg])]
  let g := gaussianSchwartz; let c₂ : ℂ := 2 * (Real.pi : ℂ) ^ 2
  have hint : ∀ k : ℕ, Integrable (iteratedDeriv k (g : ℝ → ℂ)) := fun k ↦
    ((SchwartzMap.derivCLM ℂ ℂ)^[k] g).integrable.congr
      (Eventually.of_forall (congrFun (iteratedDeriv_schwartz_eq_derivCLM g k).symm))
  have hFg : 𝓕 (g : ℝ → ℂ) y = g y := by
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show 𝓕 (g : ℝ → ℂ) y = ((Real.pi : ℂ) / (Real.pi : ℂ)) ^
        ((Module.finrank ℝ ℝ : ℂ) / 2) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖y‖ : ℂ) ^ 2 / (Real.pi : ℂ)) from by
      convert fourier_gaussian_innerProductSpace (V := ℝ) (b := (Real.pi : ℂ))
        (by simpa using Real.pi_pos) y using 2
      ext v; dsimp [g]
      rw [gaussianSchwartz_apply, ← Complex.ofReal_pow, ← sq_abs v, Complex.ofReal_pow],
      div_self hpi0, Complex.one_cpow, one_mul,
      show (‖y‖ : ℂ) ^ 2 = (y : ℂ) ^ 2 by
        rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow],
      show -(Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2 / (Real.pi : ℂ) =
        -(Real.pi : ℂ) * (y : ℂ) ^ 2 by field_simp [hpi0], gaussianSchwartz_apply]
  have hconv : ∀ (f : ℝ → ℂ), Integrable f →
      Integrable fun v : ℝ ↦ Complex.exp (↑(-2 * π * inner ℝ v y) * I) * f v := fun f hf ↦
    ((Real.fourierIntegral_convergent_iff (f := f) y).mpr hf).congr (Eventually.of_forall fun v ↦ by
      dsimp only; rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      congr 2; push_cast; ring)
  refine mul_left_cancel₀
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) ?_
  calc c₂ * 𝓕 (liEtaSchwartz : ℝ → ℂ) y
      = 𝓕 (fun x : ℝ ↦ iteratedDeriv 4 (g : ℝ → ℂ) x +
          6 * (Real.pi : ℂ) * iteratedDeriv 2 (g : ℝ → ℂ) x) y := by
        rw [← fourier_const_mul c₂ (liEtaSchwartz : ℝ → ℂ) y]
        refine congr_arg (fun f : ℝ → ℂ ↦ 𝓕 f y) (funext fun x ↦ ?_)
        rw [iteratedDeriv_four_gaussian x, iteratedDeriv_two_gaussian x, liEtaSchwartz_apply,
          liEta_def, gaussianSchwartz_apply]; dsimp [c₂]; ring
    _ = 𝓕 (iteratedDeriv 4 (g : ℝ → ℂ)) y +
          6 * (Real.pi : ℂ) * 𝓕 (iteratedDeriv 2 (g : ℝ → ℂ)) y := by
        rw [← fourier_const_mul (6 * (Real.pi : ℂ)) (iteratedDeriv 2 (g : ℝ → ℂ)) y]
        simp only [Real.fourier_eq', smul_eq_mul]
        rw [← integral_add (hconv _ (hint 4)) (hconv _ ((hint 2).const_mul _))]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    _ = ((2 * Real.pi * Complex.I * (y : ℂ)) ^ 4 +
          6 * (Real.pi : ℂ) * (2 * Real.pi * Complex.I * (y : ℂ)) ^ 2) * g y := by
        rw [congrFun (Real.fourier_iteratedDeriv (g.smooth ⊤) (fun j _ ↦ hint j)
            (le_top : (4 : ℕ∞) ≤ ⊤)) y,
          congrFun (Real.fourier_iteratedDeriv (g.smooth ⊤) (fun j _ ↦ hint j)
            (le_top : (2 : ℕ∞) ≤ ⊤)) y, hFg]; ring
    _ = c₂ * liEtaSchwartz y := by
        rw [liEtaSchwartz_apply, liEta_def, gaussianSchwartz_apply,
          show ((2 * ↑π * I * ↑y) ^ 4 + 6 * ↑π * (2 * ↑π * I * ↑y) ^ 2) *
            cexp (-↑π * ↑y ^ 2) = (16 * ↑π ^ 4 * (I ^ 2) ^ 2 * ↑y ^ 4 +
              24 * ↑π ^ 3 * I ^ 2 * ↑y ^ 2) * cexp (-↑π * ↑y ^ 2) by ring, Complex.I_sq]
        dsimp [c₂]; ring

/-- Xian-Jin Li's kernel `liEtaSchwartz` belongs to $\mathcal{H}_\cap$. -/
theorem liEta_mem_HCap : liEtaSchwartz ∈ HCap := by
  rw [HCap.mem_iff, isHCap_iff]; refine ⟨fun x ↦ by simp, by simp, ?_⟩
  rw [show (liEtaSchwartz : ℝ → ℂ) = liEta from funext liEtaSchwartz_apply,
    fourier2Pi_liEta 0, liEta_zero]

/-- $Z\eta$ belongs to $\mathcal{H}_-$. -/
theorem zetaOp_liEta_mem_HMinus : IsHMinus (zetaOp liEta) := by
  rw [show zetaOp liEta = zetaOp liEtaSchwartz from by
    ext x; rcases le_or_gt x 0 with hx | hx <;> simp [hx]]
  exact zetaOp_mem_HMinus liEtaSchwartz liEta_mem_HCap

/-! ### 2. Nontrivial Zeta Zeros and Eigenfunctions $F_\rho$ -/

/-- Predicate for nontrivial zeros of $\zeta$: $\zeta(\rho) = 0$, $\rho$ is not a trivial zero
$-2(n+1)$ ($n \in \mathbb{N}$), and $\rho \neq 1$. -/
def IsNontrivialZetaZero (ρ : ℂ) : Prop :=
  riemannZeta ρ = 0 ∧ ¬ (∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1

/-- Definitional equality for `IsNontrivialZetaZero`. -/
lemma isNontrivialZetaZero_def (ρ : ℂ) :
    IsNontrivialZetaZero ρ =
      (riemannZeta ρ = 0 ∧ ¬ (∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1) := by rfl

/-- Unfolding equivalence for `IsNontrivialZetaZero`. -/
theorem isNontrivialZetaZero_iff (ρ : ℂ) :
    IsNontrivialZetaZero ρ ↔
      riemannZeta ρ = 0 ∧ ¬ (∃ n : ℕ, ρ = -2 * (n + 1)) ∧ ρ ≠ 1 := by rfl

/-- A complex number $\rho$ is a nontrivial zero of $\zeta$ if and only if $\zeta(\rho) = 0$ and
$0 < \mathrm{Re}(\rho) < 1$. -/
theorem isNontrivialZetaZero_iff_re_mem_Ioo (ρ : ℂ) :
    IsNontrivialZetaZero ρ ↔ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := by
  refine ⟨fun ⟨hζ, htriv, _⟩ ↦ ⟨hζ, ?_, ?_⟩, fun ⟨hζ, h0, h1⟩ ↦ ⟨hζ, ?_, ?_⟩⟩
  · by_contra hle; exact htriv ((riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.mp hle)).mp hζ)
  · by_contra hge; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hζ
  · rintro ⟨n, rfl⟩
    simp only [neg_mul, neg_re, mul_re, re_ofNat, add_re, natCast_re, one_re, im_ofNat, add_im,
      natCast_im, one_im, add_zero, mul_zero, sub_zero] at h0
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro h; simp [h] at h1

/-- Xian-Jin Li's eigenfunction candidate
$F_\rho(x) = \int_1^\infty Z\eta(tx) t^{\rho - 1} \, dt$ for $x > 0$ (and $0$ for $x \le 0$). -/
noncomputable def eigenfunctionF (ρ : ℂ) (x : ℝ) : ℂ :=
  if 0 < x then ∫ t in Set.Ioi (1 : ℝ), zetaOp liEta (t * x) * (t : ℂ) ^ (ρ - 1) else 0

/-- Definitional unfolding for `eigenfunctionF`. -/
theorem eigenfunctionF_def (ρ : ℂ) (x : ℝ) : eigenfunctionF ρ x =
    if 0 < x then ∫ t in Set.Ioi (1 : ℝ), zetaOp liEta (t * x) * (t : ℂ) ^ (ρ - 1) else 0 := by
  rfl

/-- Evaluation of `eigenfunctionF` at positive arguments. -/
@[simp, grind =] theorem eigenfunctionF_apply_pos (ρ : ℂ) {x : ℝ} (hx : 0 < x) :
    eigenfunctionF ρ x = ∫ t in Set.Ioi (1 : ℝ), zetaOp liEta (t * x) * (t : ℂ) ^ (ρ - 1) := by
  exact ite_eq_left_of_eq_true _ _ (eq_true hx)

/-- Evaluation of `eigenfunctionF` at nonpositive arguments. -/
@[simp] theorem eigenfunctionF_apply_nonpos (ρ : ℂ) {x : ℝ} (hx : x ≤ 0) :
    eigenfunctionF ρ x = 0 := by
  exact ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hx))

private lemma continuousOn_zetaOp_liEta_mul_cpow (ρ : ℂ) :
    ContinuousOn (fun w : ℝ ↦ zetaOp liEta w * (w : ℂ) ^ (ρ - 1)) (Set.Ioi 0) :=
  (((isHMinus_iff_rpow_mul_iteratedDeriv_bdd (zetaOp liEta)).mp
    zetaOp_liEta_mem_HMinus).2.1.continuousOn).mul (contDiffOn_ofReal_cpow_Ioi (ρ - 1)).continuousOn

private lemma integrableOn_zetaOp_liEta_mul_cpow (ρ : ℂ) :
    IntegrableOn (fun w : ℝ ↦ zetaOp liEta w * (w : ℂ) ^ (ρ - 1)) (Set.Ioi 0) := by
  have hmeas := (continuousOn_zetaOp_liEta_mul_cpow ρ).aestronglyMeasurable
    (μ := volume) measurableSet_Ioi
  obtain ⟨C₁, _, hC₁⟩ := zetaOp_liEta_mem_HMinus.norm_mul_rpow_le (ρ.re - 1)
  obtain ⟨C₂, _, hC₂⟩ := zetaOp_liEta_mem_HMinus.norm_mul_rpow_le (ρ.re + 1)
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact (IntegrableOn.of_bound measure_Ioc_lt_top (hmeas.mono_set Set.Ioc_subset_Ioi_self) C₁
      ((ae_restrict_mem measurableSet_Ioc).mono fun w hw ↦ by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw.1, Complex.sub_re, Complex.one_re]
        exact hC₁ w hw.1)).union
    (((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C₂).mono'
      (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one))
      ((ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ by
        have hw0 : 0 < w := zero_lt_one.trans hw
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw0, Complex.sub_re, Complex.one_re,
          show w ^ (ρ.re - 1) = w ^ (ρ.re + 1) * w ^ (-2 : ℝ) by
            rw [← Real.rpow_add hw0]; congr 1; ring, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hC₂ w hw0) (Real.rpow_nonneg hw0.le _)))

private lemma eigenfunctionF_eq_cpow_mul_integral_Ioi (ρ : ℂ) {x : ℝ} (hx : 0 < x) :
    eigenfunctionF ρ x =
      (x : ℂ) ^ (-ρ) * ∫ w in Set.Ioi x, zetaOp liEta w * (w : ℂ) ^ (ρ - 1) := by
  rw [eigenfunctionF_apply_pos ρ hx]
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi
    (fun w : ℝ ↦ zetaOp liEta w * (w : ℂ) ^ (ρ - 1)) 1 hx
  rw [mul_one, Complex.real_smul, Complex.ofReal_inv, show
    (∫ t in Set.Ioi (1 : ℝ), zetaOp liEta (x * t) * ((x * t : ℝ) : ℂ) ^ (ρ - 1)) =
      (x : ℂ) ^ (ρ - 1) * ∫ t in Set.Ioi (1 : ℝ), zetaOp liEta (t * x) * (t : ℂ) ^ (ρ - 1) from by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le (zero_lt_one.trans ht).le,
      mul_comm x t]; ring] at hscale
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  calc ∫ t in Set.Ioi (1 : ℝ), zetaOp liEta (t * x) * (t : ℂ) ^ (ρ - 1)
      = (x : ℂ) ^ (1 - ρ) * ((x : ℂ) ^ (ρ - 1) *
          ∫ t in Set.Ioi (1 : ℝ), zetaOp liEta (t * x) * (t : ℂ) ^ (ρ - 1)) := by
        rw [← mul_assoc, ← Complex.cpow_add _ _ hx0,
          show (1 - ρ) + (ρ - 1) = 0 by ring, Complex.cpow_zero, one_mul]
    _ = (x : ℂ) ^ (1 - ρ) *
          ((x : ℂ)⁻¹ * ∫ w in Set.Ioi x, zetaOp liEta w * (w : ℂ) ^ (ρ - 1)) := by
        rw [hscale]
    _ = (x : ℂ) ^ (-ρ) * ∫ w in Set.Ioi x, zetaOp liEta w * (w : ℂ) ^ (ρ - 1) := by
        rw [← mul_assoc, show (x : ℂ)⁻¹ = (x : ℂ) ^ (-1 : ℂ) by
            rw [show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
              Complex.cpow_natCast, pow_one],
          ← Complex.cpow_add _ _ hx0, show (1 - ρ) + (-1 : ℂ) = -ρ by ring]

private lemma hasDerivAt_eigenfunctionF (ρ : ℂ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt (eigenfunctionF ρ)
      (-(x₀ : ℂ)⁻¹ * (ρ * eigenfunctionF ρ x₀ + zetaOp liEta x₀)) x₀ := by
  let H : ℝ → ℂ := fun w ↦ zetaOp liEta w * (w : ℂ) ^ (ρ - 1)
  let a : ℝ := x₀ / 2; have ha : 0 < a := half_pos hx₀
  have hcont_at : ContinuousAt H x₀ := ((continuousOn_zetaOp_liEta_mul_cpow ρ).continuousWithinAt
    (Set.mem_Ioi.mpr hx₀)).continuousAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx₀))
  have hcpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-ρ)) (-ρ * (x₀ : ℂ) ^ (-ρ - 1)) x₀ := by
    simpa using (Complex.hasStrictDerivAt_cpow_const (c := -ρ)
      (Or.inl (by simpa using hx₀ : 0 < ((x₀ : ℂ)).re))).hasDerivAt.comp_ofReal
  refine ((hcpow.mul
    (((hasDerivAt_const x₀ (∫ w in Set.Ioi a, H w)).sub
      (intervalIntegral.integral_hasDerivAt_right
        (((continuousOn_zetaOp_liEta_mul_cpow ρ).mono fun w (hw : w ∈ Set.Icc a x₀) ↦
          ha.trans_le hw.1).intervalIntegrable_of_Icc (half_lt_self hx₀).le)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi
          (continuousOn_zetaOp_liEta_mul_cpow ρ) x₀ hx₀) hcont_at)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Ioi_mem_nhds (half_lt_self hx₀)) fun x hax ↦ by
        have hadd := setIntegral_union (f := H)
          Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((integrableOn_zetaOp_liEta_mul_cpow ρ).mono_set fun _ h ↦ ha.trans h.1)
          ((integrableOn_zetaOp_liEta_mul_cpow ρ).mono_set
            (Set.Ioi_subset_Ioi (ha.trans hax).le))
        rw [Set.Ioc_union_Ioi_eq_Ioi hax.le] at hadd
        dsimp only [Pi.sub_apply]
        rw [intervalIntegral.integral_of_le hax.le]
        exact eq_sub_of_add_eq' hadd.symm))).congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx₀)) fun x hx ↦
      eigenfunctionF_eq_cpow_mul_integral_Ioi ρ hx)).congr_deriv ?_
  have hx0 : (x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx₀.ne'
  rw [show (x₀ : ℂ) ^ (-ρ - 1) = (x₀ : ℂ)⁻¹ * (x₀ : ℂ) ^ (-ρ) by
      rw [show -ρ - 1 = (-1 : ℂ) + -ρ by ring, Complex.cpow_add _ _ hx0,
        show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
        Complex.cpow_natCast, pow_one],
    zero_sub, mul_neg, show (x₀ : ℂ) ^ (-ρ) * H x₀ = (x₀ : ℂ)⁻¹ * zetaOp liEta x₀ by
      dsimp [H]; rw [← mul_assoc, mul_comm ((x₀ : ℂ) ^ (-ρ)), mul_assoc, ← Complex.cpow_add _ _ hx0,
        show -ρ + (ρ - 1) = (-1 : ℂ) by ring, show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num,
        Complex.cpow_neg, Complex.cpow_natCast, pow_one]; ring,
    eigenfunctionF_eq_cpow_mul_integral_Ioi ρ hx₀]
  ring

/-- Differential equation satisfied by $F_\rho$: $D F_\rho(x) = \rho F_\rho(x) + Z\eta(x)$ for all
$x > 0$ (Equation `(1.1)`). -/
theorem eq1_1 (ρ : ℂ) {x : ℝ} (hx : 0 < x) :
    eulerDiffOp (eigenfunctionF ρ) x = ρ * eigenfunctionF ρ x + zetaOp liEta x := by
  rw [eulerDiffOp_apply_pos hx, (hasDerivAt_eigenfunctionF ρ hx).deriv]
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'; field_simp [hx0]

private lemma isPreconnected_verticalStrip_sdiff_one :
    IsPreconnected (Complex.HadamardThreeLines.verticalStrip (-1) 3 \ {1}) := by
  let L : Set ℂ := Complex.reCLM ⁻¹' Set.Ioo (-1 : ℝ) 1
  let R : Set ℂ := Complex.reCLM ⁻¹' Set.Ioo (1 : ℝ) 3
  let U : Set ℂ := (Complex.reCLM ⁻¹' Set.Ioo (-1 : ℝ) 3) ∩ (Complex.imCLM ⁻¹' Set.Ioi (0 : ℝ))
  let D : Set ℂ := (Complex.reCLM ⁻¹' Set.Ioo (-1 : ℝ) 3) ∩ (Complex.imCLM ⁻¹' Set.Iio (0 : ℝ))
  have hL : IsPreconnected L :=
    ((convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hR : IsPreconnected R :=
    ((convex_Ioo (1 : ℝ) 3).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hU : IsPreconnected U :=
    (((convex_Ioo (-1 : ℝ) 3).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap)).isPreconnected
  have hD : IsPreconnected D :=
    (((convex_Ioo (-1 : ℝ) 3).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Iio (0 : ℝ)).linear_preimage Complex.imCLM.toLinearMap)).isPreconnected
  have hLU : IsPreconnected (L ∪ U) :=
    hL.union' ⟨Complex.I, by simp [L], by simp [U]⟩ hU
  have hLUR : IsPreconnected ((L ∪ U) ∪ R) :=
    hLU.union' ⟨2 + Complex.I, Or.inr (by simp [U]; norm_num), by simp [R]; norm_num⟩ hR
  have hLRU : IsPreconnected (((L ∪ U) ∪ R) ∪ D) :=
    hLUR.union' ⟨-Complex.I, Or.inl (Or.inl (by simp [L])), by simp [D]⟩ hD
  rw [show Complex.HadamardThreeLines.verticalStrip (-1) 3 \ {1} = ((L ∪ U) ∪ R) ∪ D from by
    ext z
    simp only [Complex.HadamardThreeLines.verticalStrip, Set.mem_sdiff,
      Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
      Complex.reCLM_apply, Complex.imCLM_apply, Set.mem_Ioo, Set.mem_Ioi, Set.mem_Iio,
      L, R, U, D]
    refine ⟨fun ⟨⟨h1, h2⟩, hz1⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_trichotomy z.re 1 with hlt | heq1 | hgt
      · exact Or.inl (Or.inl (Or.inl ⟨h1, hlt⟩))
      · rcases lt_or_gt_of_ne (fun him ↦ hz1 (Complex.ext heq1 him)) with him | him
        · exact Or.inr ⟨⟨h1, h2⟩, him⟩
        · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, him⟩))
      · exact Or.inl (Or.inr ⟨hgt, h2⟩)
    · rcases h with ((⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, h3⟩
      · exact ⟨⟨h1, by linarith⟩, fun h ↦ by simp [h] at h2⟩
      · exact ⟨⟨h1, h2⟩, fun h ↦ by simp [h] at h3⟩
      · exact ⟨⟨by linarith, h2⟩, fun h ↦ by simp [h] at h1⟩
      · exact ⟨⟨h1, h2⟩, fun h ↦ by simp [h] at h3⟩]
  exact hLRU

private lemma mellin_zetaOp_liEta_eq_zero {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    mellin (zetaOp liEta) ρ = 0 := by
  have hη_loc : LocallyIntegrableOn liEta (Set.Ioi 0) :=
    (by unfold liEta; fun_prop : Continuous liEta).locallyIntegrable.locallyIntegrableOn (Set.Ioi 0)
  have hη_top : liEta =O[atTop] (· ^ (-3 : ℝ)) := by
    obtain ⟨C, _, hC⟩ := liEtaSchwartz.decay 3 0
    exact Asymptotics.IsBigO.of_bound C ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
      have h := hC x; simp only [Real.norm_eq_abs, abs_of_pos hx,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_zero, liEtaSchwartz_apply,
        ← Real.rpow_natCast x 3] at h
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.rpow_neg hx.le,
        le_mul_inv_iff₀ (Real.rpow_pos_of_pos hx 3), mul_comm]; exact h)
  have hη_bot : liEta =O[𝓝[>] 0] (· ^ (-(-2 : ℝ))) :=
    Asymptotics.IsBigO.of_bound (8 * Real.pi * (Real.pi + 3 / 2))
      (Filter.Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun x ⟨hx0, hx1⟩ ↦ by
        rw [neg_neg, Real.rpow_two, Real.norm_of_nonneg (sq_nonneg x), liEta_def,
          show Complex.exp (-Real.pi * (x : ℂ) ^ 2) = ((Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) by
            rw [Complex.ofReal_exp]; push_cast; rfl,
          norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hx0.le, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hsub : ‖(Real.pi : ℂ) * (x : ℂ) ^ 2 - 3 / 2‖ ≤ Real.pi + 3 / 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_pow,
            Complex.norm_real, Real.norm_of_nonneg hx0.le,
            show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
            Real.norm_of_nonneg (by norm_num)]
          nlinarith [Real.pi_pos, show x ^ 2 ≤ 1 by nlinarith]
        have hexp : Real.exp (-Real.pi * x ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg x])
        calc 8 * Real.pi * x ^ 2 * ‖(Real.pi : ℂ) * (x : ℂ) ^ 2 - 3 / 2‖ *
              Real.exp (-Real.pi * x ^ 2)
            ≤ 8 * Real.pi * x ^ 2 * (Real.pi + 3 / 2) * 1 := by
              gcongr
          _ = 8 * Real.pi * (Real.pi + 3 / 2) * x ^ 2 := by ring)
  let a : ℕ → ℂ := fun n ↦ if n = 0 then 0 else 1
  have hnat_sum : ∀ t : ℝ, 0 < t → Summable fun n : ℕ ↦ a n • liEta ((n : ℝ) * t) := fun t ht ↦ by
    rw [← summable_nat_add_iff 1]
    obtain ⟨C, _, hC⟩ := summable_pnat_iteratedDeriv_schwartz liEtaSchwartz 0 ht
    exact (Equiv.pnatEquivNat.symm.summable_iff.mpr (Summable.of_norm_bounded
      (summable_pnat_rpow_neg_two.mul_left C) fun n ↦ by
        simpa [a, n.ne_zero] using hC n t le_rfl)).congr fun n ↦ by simp [a]
  obtain ⟨hζ, _, h1⟩ := (isNontrivialZetaZero_iff_re_mem_Ioo ρ).mp hρ
  have hU := ((analyticOnNhd_mellin_verticalStrip
    (((isHMinus_iff_rpow_mul_iteratedDeriv_bdd (zetaOp liEta)).mp
      zetaOp_liEta_mem_HMinus).2.1.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (by obtain ⟨C, _, hC⟩ := zetaOp_liEta_mem_HMinus.norm_mul_rpow_le 3
        exact Asymptotics.IsBigO.of_bound C ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Real.rpow_neg hx.le,
            le_mul_inv_iff₀ (Real.rpow_pos_of_pos hx 3)]; exact hC x hx))
    (by obtain ⟨C, _, hC⟩ := zetaOp_liEta_mem_HMinus.norm_mul_rpow_le (-1)
        exact Asymptotics.IsBigO.of_bound C
          (Filter.Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦ by
            rw [neg_neg, Real.rpow_one, Real.norm_of_nonneg hx.le]
            simpa [Real.rpow_neg hx.le, Real.rpow_one, mul_inv_le_iff₀ hx] using hC x hx))).mono
    Set.sdiff_subset).eqOn_of_preconnected_of_eventuallyEq (fun s hs ↦
      (analyticOn_riemannZeta s hs.2).mul (analyticOnNhd_mellin_verticalStrip
        hη_loc hη_top hη_bot s ⟨by linarith [hs.1.1], hs.1.2⟩))
    isPreconnected_verticalStrip_sdiff_one
    (z₀ := (2 : ℂ)) ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    (by
      filter_upwards [((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
        (by norm_num : (2 : ℂ) ∈ {s : ℂ | 1 < s.re ∧ s.re < 3})] with s ⟨hs1, hs3⟩
      change 1 < s.re at hs1
      change s.re < 3 at hs3
      have hfact := MeasureTheory.mellin_tsum_nat_smul_eq_lSeries_smul rfl
        (mellinConvergent_of_isBigO_rpow hη_loc hη_top hs3 hη_bot (by linarith))
        (Summable.of_norm_bounded (Real.summable_nat_rpow_inv.mpr hs1) fun n ↦ by
          rcases eq_or_ne n 0 with rfl | hn
          · simp [inv_nonneg.mpr (Real.rpow_nonneg le_rfl _)]
          · rw [LSeries.term_of_ne_zero hn, norm_div,
              Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), inv_eq_one_div]
            simp [a, hn])
        hnat_sum
      have hm_eq : mellin (fun t : ℝ ↦ ∑' n : ℕ, a n • liEta ((n : ℝ) * t)) s =
          mellin (zetaOp liEta) s := setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        dsimp only
        rw [zetaOp_apply_pos ht, (hnat_sum t ht).tsum_eq_zero_add]
        simp only [smul_eq_mul, a, ↓reduceIte, zero_mul, Nat.cast_zero, zero_add,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, one_mul, Nat.cast_add, Nat.cast_one]
        congr 1
        exact ((Equiv.pnatEquivNat.symm.tsum_eq (fun n : ℕ+ ↦ liEta ((n : ℝ) * t))).symm.trans
          (tsum_congr fun n ↦ by simp)).symm
      have hL_eq : LSeries a s = riemannZeta s := by
        rw [zeta_eq_tsum_one_div_nat_cpow hs1, LSeries]
        congr 1 with n; rcases eq_or_ne n 0 with rfl | hn
        · simp [Complex.ne_zero_of_one_lt_re hs1]
        · rw [LSeries.term_of_ne_zero hn]; simp [a, hn]
      rw [← hm_eq, hfact, hL_eq, smul_eq_mul]; rfl)
    ⟨⟨by linarith, by linarith⟩, fun h ↦ by subst h; norm_num at h1⟩
  rw [hU, Pi.mul_apply, hζ, zero_mul]

private lemma eigenfunctionF_eq_neg_cpow_mul_integral_Ioc {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ)
    {x : ℝ} (hx : 0 < x) :
    eigenfunctionF ρ x =
      -(x : ℂ) ^ (-ρ) * ∫ w in Set.Ioc 0 x, zetaOp liEta w * (w : ℂ) ^ (ρ - 1) := by
  rw [eigenfunctionF_eq_cpow_mul_integral_Ioi ρ hx, eq_neg_of_add_eq_zero_right (((
    setIntegral_union (f := fun w : ℝ ↦ zetaOp liEta w * (w : ℂ) ^ (ρ - 1))
      Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_zetaOp_liEta_mul_cpow ρ).mono_set Set.Ioc_subset_Ioi_self)
      ((integrableOn_zetaOp_liEta_mul_cpow ρ).mono_set (Set.Ioi_subset_Ioi hx.le))).symm.trans
    (by rw [Set.Ioc_union_Ioi_eq_Ioi hx.le, show ∫ w in Set.Ioi 0,
      zetaOp liEta w * (w : ℂ) ^ (ρ - 1) = mellin (zetaOp liEta) ρ from
        setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ by simp [smul_eq_mul, mul_comm],
      mellin_zetaOp_liEta_eq_zero hρ])))]; ring

/-- For every nontrivial zero $\rho$ of $\zeta$, $F_\rho$ belongs to $\mathcal{H}_-$. -/
theorem eigenfunctionF_mem_HMinus {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    IsHMinus (eigenfunctionF ρ) := by
  rw [isHMinus_iff_rpow_mul_iteratedDeriv_bdd]
  have hZη_smooth := ((isHMinus_iff_rpow_mul_iteratedDeriv_bdd (zetaOp liEta)).mp
    zetaOp_liEta_mem_HMinus).2.1
  have hsmooth_n : ∀ m : ℕ, ContDiffOn ℝ m (eigenfunctionF ρ) (Set.Ioi 0) := by
    intro m; induction m with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun x hx ↦ (hasDerivAt_eigenfunctionF ρ hx).continuousAt.continuousWithinAt
    | succ m ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x hx ↦ (hasDerivAt_eigenfunctionF ρ hx).differentiableAt.differentiableWithinAt,
        fun h ↦ absurd h (mod_cast (WithTop.coe_ne_top (a := (m : ℕ∞)))),
        ((((contDiffOn_ofReal_cpow_Ioi (-1)).congr fun t _ ↦ by
          rw [show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num, Complex.cpow_neg,
            Complex.cpow_natCast, pow_one]).neg.of_le (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).mul
          ((contDiffOn_const.mul ih).add
            (hZη_smooth.of_le (mod_cast (le_top : (m : ℕ∞) ≤ ⊤))))).congr
          fun x hx ↦ by rw [(hasDerivAt_eigenfunctionF ρ hx).deriv]⟩
  have hsmooth : ContDiffOn ℝ ∞ (eigenfunctionF ρ) (Set.Ioi 0) := contDiffOn_infty.mpr hsmooth_n
  refine ⟨fun _ hx ↦ eigenfunctionF_apply_nonpos ρ hx, hsmooth, fun α b ↦ ?_⟩
  induction b using Nat.strong_induction_on generalizing α with
  | _ b ih =>
    rcases b with _ | b
    · obtain ⟨_, hρ0, _⟩ := (isNontrivialZetaZero_iff_re_mem_Ioo ρ).mp hρ
      let γ : ℝ := max (-α) (1 - ρ.re); let β : ℝ := max (α + 1) (ρ.re + 1)
      obtain ⟨C₁, hC₁0, hC₁⟩ := zetaOp_liEta_mem_HMinus.norm_mul_rpow_le (-γ)
      obtain ⟨C₂, hC₂0, hC₂⟩ := zetaOp_liEta_mem_HMinus.norm_mul_rpow_le β
      refine ⟨max C₁ C₂, fun _ ⟨x, hx⟩ ↦ ?_⟩; dsimp only at hx ⊢; rw [← hx, iteratedDeriv_zero]
      rcases le_or_gt x.1 1 with hx1 | hx1
      · have hIoc_bd : ‖∫ w in Set.Ioc 0 x.1, zetaOp liEta w * (w : ℂ) ^ (ρ - 1)‖ ≤
            C₁ * x.1 ^ (γ + ρ.re) := by
          have hint_const : IntegrableOn (fun _ : ℝ ↦ C₁ * x.1 ^ (γ + ρ.re - 1))
              (Set.Ioc 0 x.1) :=
            integrableOn_const (hs := measure_Ioc_lt_top.ne)
          have hnorm := norm_integral_le_of_norm_le hint_const
            ((ae_restrict_mem measurableSet_Ioc).mono fun w ⟨hw0, hwx⟩ ↦ by
              have hre : ‖zetaOp liEta w * (w : ℂ) ^ (ρ - 1)‖ =
                  ‖zetaOp liEta w‖ * w ^ (ρ.re - 1) := by
                rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw0, Complex.sub_re,
                  Complex.one_re]
              have hpow : w ^ (ρ.re - 1) = w ^ (-γ) * w ^ (γ + ρ.re - 1) := by
                rw [← Real.rpow_add hw0]; congr 1; ring
              rw [hre, hpow, ← mul_assoc]
              exact mul_le_mul (hC₁ w hw0)
                (Real.rpow_le_rpow hw0.le hwx (by linarith [le_max_right (-α) (1 - ρ.re)]))
                (Real.rpow_nonneg hw0.le _) hC₁0.le)
          refine hnorm.trans_eq ?_
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le x.2.le, sub_zero,
            mul_comm x.1, mul_assoc, ← Real.rpow_add_one x.2.ne']
          congr 2; ring
        calc x.1 ^ α * ‖eigenfunctionF ρ x.1‖
            = x.1 ^ α * (x.1 ^ (-ρ.re) *
                ‖∫ w in Set.Ioc 0 x.1, zetaOp liEta w * (w : ℂ) ^ (ρ - 1)‖) := by
              rw [eigenfunctionF_eq_neg_cpow_mul_integral_Ioc hρ x.2, norm_mul, norm_neg,
                Complex.norm_cpow_eq_rpow_re_of_pos x.2, Complex.neg_re]
          _ ≤ x.1 ^ α * (x.1 ^ (-ρ.re) * (C₁ * x.1 ^ (γ + ρ.re))) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hIoc_bd (Real.rpow_nonneg x.2.le _))
                (Real.rpow_nonneg x.2.le _)
          _ = C₁ * x.1 ^ (α + γ) := by
              have hpow : x.1 ^ α * x.1 ^ (-ρ.re) * x.1 ^ (γ + ρ.re) = x.1 ^ (α + γ) := by
                rw [← Real.rpow_add x.2, ← Real.rpow_add x.2]; congr 1; ring
              rw [← mul_assoc, mul_left_comm _ C₁, hpow, mul_comm]
          _ ≤ C₁ * 1 := by
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_one x.2.le hx1 (by linarith [le_max_left (-α) (1 - ρ.re)]))
                hC₁0.le
          _ ≤ max C₁ C₂ := by rw [mul_one]; exact le_max_left C₁ C₂
      · have hIoi_bd : ‖∫ w in Set.Ioi x.1, zetaOp liEta w * (w : ℂ) ^ (ρ - 1)‖ ≤
            C₂ * x.1 ^ (ρ.re + 1 - β) := by
          have hint_dom : IntegrableOn (fun w : ℝ ↦ (C₂ * x.1 ^ (ρ.re + 1 - β)) * w ^ (-2 : ℝ))
              (Set.Ioi x.1) :=
            (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) x.2).const_mul _
          have hnorm := norm_integral_le_of_norm_le hint_dom
            ((ae_restrict_mem measurableSet_Ioi).mono fun w (hw : x.1 < w) ↦ by
              have hw0 : 0 < w := x.2.trans hw
              have hre : ‖zetaOp liEta w * (w : ℂ) ^ (ρ - 1)‖ =
                  ‖zetaOp liEta w‖ * w ^ (ρ.re - 1) := by
                rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hw0, Complex.sub_re,
                  Complex.one_re]
              have hpow : w ^ (ρ.re - 1) = w ^ β * (w ^ (ρ.re + 1 - β) * w ^ (-2 : ℝ)) := by
                rw [← Real.rpow_add hw0, ← Real.rpow_add hw0]; congr 1; ring
              rw [hre, hpow, ← mul_assoc, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul (hC₂ w hw0)
                (Real.rpow_le_rpow_of_nonpos x.2 hw.le
                  (by linarith [le_max_right (α + 1) (ρ.re + 1)]))
                (Real.rpow_nonneg hw0.le _) hC₂0.le) (Real.rpow_nonneg hw0.le _))
          refine hnorm.trans ?_
          rw [integral_const_mul]
          refine mul_le_of_le_one_right (mul_nonneg hC₂0.le (Real.rpow_nonneg x.2.le _)) ?_
          have hint_le :
              (∫ w in Set.Ioi x.1, w ^ (-2 : ℝ)) ≤ ∫ w in Set.Ioi (1 : ℝ), w ^ (-2 : ℝ) :=
            integral_mono_measure (Measure.restrict_mono (Set.Ioi_subset_Ioi hx1.le) le_rfl)
              ((ae_restrict_mem measurableSet_Ioi).mono fun w (hw : 1 < w) ↦
                Real.rpow_nonneg (zero_le_one.trans hw.le) (-2))
              (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one)
          refine hint_le.trans_eq ?_
          rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]; norm_num
        calc x.1 ^ α * ‖eigenfunctionF ρ x.1‖
            = x.1 ^ α * (x.1 ^ (-ρ.re) *
                ‖∫ w in Set.Ioi x.1, zetaOp liEta w * (w : ℂ) ^ (ρ - 1)‖) := by
              rw [eigenfunctionF_eq_cpow_mul_integral_Ioi ρ x.2, norm_mul,
                Complex.norm_cpow_eq_rpow_re_of_pos x.2, Complex.neg_re]
          _ ≤ x.1 ^ α * (x.1 ^ (-ρ.re) * (C₂ * x.1 ^ (ρ.re + 1 - β))) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hIoi_bd (Real.rpow_nonneg x.2.le _))
                (Real.rpow_nonneg x.2.le _)
          _ = C₂ * x.1 ^ (α + 1 - β) := by
              have hpow : x.1 ^ α * x.1 ^ (-ρ.re) * x.1 ^ (ρ.re + 1 - β) =
                  x.1 ^ (α + 1 - β) := by
                rw [← Real.rpow_add x.2, ← Real.rpow_add x.2]; congr 1; ring
              rw [← mul_assoc, mul_left_comm _ C₂, hpow, mul_comm]
          _ ≤ C₂ * 1 := by
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_one_of_one_le_of_nonpos hx1.le
                  (by linarith [le_max_left (α + 1) (ρ.re + 1)])) hC₂0.le
          _ ≤ max C₁ C₂ := by rw [mul_one]; exact le_max_right C₁ C₂
    · obtain ⟨M, hM⟩ := bddAbove_cpow_mul_iteratedDeriv_of_bdd (fun _ h ↦ h) (-1)
        ((((contDiffOn_const (c := ρ)).mul hsmooth).add hZη_smooth).neg) b α fun k hk ↦ by
          obtain ⟨M₁, hM₁⟩ := ih k (Nat.lt_succ_of_le hk) (α + (-1 : ℝ) - (b - k : ℕ))
          obtain ⟨M₂, hM₂⟩ := ((isHMinus_iff_rpow_mul_iteratedDeriv_bdd (zetaOp liEta)).mp
            zetaOp_liEta_mem_HMinus).2.2 (α + (-1 : ℝ) - (b - k : ℕ)) k
          exact ⟨‖ρ‖ * M₁ + M₂, fun (y : ℝ) ⟨x, hx⟩ ↦ by
            dsimp only at hx ⊢
            rw [← hx, show iteratedDeriv k
                (fun t : ℝ ↦ -(ρ * eigenfunctionF ρ t + zetaOp liEta t)) x.1 =
                -(ρ * iteratedDeriv k (eigenfunctionF ρ) x.1 +
                  iteratedDeriv k (zetaOp liEta) x.1) by
              rw [show (fun t : ℝ ↦ -(ρ * eigenfunctionF ρ t + zetaOp liEta t)) =
                  -((fun u : ℝ ↦ ρ * eigenfunctionF ρ u) + zetaOp liEta) from rfl,
                iteratedDeriv_neg, iteratedDeriv_add
                  (contDiffAt_const.mul (contDiffAt_of_contDiffOn_Ioi hsmooth x.2 k))
                  (contDiffAt_of_contDiffOn_Ioi hZη_smooth x.2 k),
                iteratedDeriv_const_mul_field], norm_neg]
            exact ((mul_le_mul_of_nonneg_left (by
              simpa only [norm_mul] using norm_add_le
                (ρ * iteratedDeriv k (eigenfunctionF ρ) x.1) (iteratedDeriv k (zetaOp liEta) x.1))
              (Real.rpow_nonneg x.2.le _)).trans_eq (by ring)).trans (add_le_add
                (mul_le_mul_of_nonneg_left (hM₁ ⟨x, rfl⟩) (norm_nonneg ρ)) (hM₂ ⟨x, rfl⟩))⟩
      exact ⟨M, fun _ ⟨x, hx⟩ ↦ by
        dsimp only at hx ⊢
        rw [← hx, iteratedDeriv_succ', Set.EqOn.iteratedDeriv_of_isOpen (show Set.EqOn
          (deriv (eigenfunctionF ρ)) (fun t : ℝ ↦ (t : ℂ) ^ ((-1 : ℝ) : ℂ) *
            (-(ρ * eigenfunctionF ρ t + zetaOp liEta t))) (Set.Ioi 0) from fun t ht ↦ by
          rw [(hasDerivAt_eigenfunctionF ρ ht).deriv]
          simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.cpow_neg_one]; ring)
          isOpen_Ioi b x.2]; exact hM ⟨x, rfl⟩⟩

/-- Every nontrivial zero $\rho$ of $\zeta$ is an eigenvalue of $D_-$ on $\mathcal{H} =
\mathcal{H}_- / Z\mathcal{H}_\cap$ with eigenvector $[F_\rho]$. -/
theorem hilbertPolyaDiffOp_eigenfunction {ρ : ℂ} (hρ : IsNontrivialZetaZero ρ) :
    hilbertPolyaDiffOp
        (Submodule.Quotient.mk
          (HMinus.ofIsHMinus (eigenfunctionF ρ) (eigenfunctionF_mem_HMinus hρ))) =
      ρ • Submodule.Quotient.mk
        (HMinus.ofIsHMinus (eigenfunctionF ρ) (eigenfunctionF_mem_HMinus hρ)) := by
  rw [hilbertPolyaDiffOp_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    mem_ZImageHCap_iff]
  refine ⟨liEtaSchwartz, liEta_mem_HCap, ?_⟩
  have hcoe : (HMinus.ofIsHMinus (eigenfunctionF ρ) (eigenfunctionF_mem_HMinus hρ) : ℝ → ℂ) =
      eigenfunctionF ρ := funext (HMinus.ofIsHMinus_apply _ _)
  ext x; simp only [Submodule.coe_sub, Pi.sub_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
    eulerDiffLinear_apply, hcoe]
  rcases le_or_gt x 0 with hx | hx
  · simp [hx]
  · rw [eq1_1 ρ hx, zetaOp_apply_pos hx, zetaOp_apply_pos hx]
    rw [show (∑' n : ℕ+, liEta ((n : ℝ) * x)) = ∑' n : ℕ+, liEtaSchwartz ((n : ℝ) * x) from
      tsum_congr fun n ↦ (liEtaSchwartz_apply ((n : ℝ) * x)).symm]
    ring

end Papers.arxiv_2404_11902
