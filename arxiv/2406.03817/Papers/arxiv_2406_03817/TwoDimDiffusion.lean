module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziluo Zhang, Shurui Yuan, Shigeyuki Komura,
   "Field Theory of Active Brownian Particles with Dry Friction", arXiv:2406.03817 (v2),
   https://arxiv.org/abs/2406.03817, DOI: https://doi.org/10.1088/1367-2630/ad748e. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03817.Model
public import Papers.arxiv_2406_03817.OneDimDiffusion
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# Two-Dimensional Diffusion with Dry Friction

Formalizes Section 4 (`sec:2d_diffusion`, `main.tex:930-1003`) and the 2D fourth-order effective
diffusion formula from Appendix A.1 (`eq:higher_order_effeD`, `main.tex:1294`) of Ziluo Zhang,
Shurui Yuan, and Shigeyuki Komura, *Field Theory of Active Brownian Particles with Dry Friction*
(`arXiv:2406.03817v2`).

## Main declarations

- `hasSum_inv_sqrt_one_add_sq_hermite`: the exact probabilists' Hermite series expansion
  $(1 + z^2)^{-1/2} = \mathrm{e}^{-1/4} \sum_{k=0}^\infty \frac{(-1)^k}{2^k (2k)!}
  \mathrm{He}_{2k}(\sqrt{2}\arctan z)$ (`main.tex:965`).
- `isotropicFrictionDir2D`, `isotropicFrictionDir2D_apply_zero_eq_hermite_zero`, and
  `isotropicFrictionDir2D_apply_one_eq_hermite_zero`: the leading-order ($k = 0$) isotropic
  dry-friction direction approximation $\mathrm{e}^{-1/4}[\mathrm{sign}(v_1),
  \mathrm{sign}(v_2)]^{\mathsf{T}}$ (`eq:2D_fric_approx`, `main.tex:947-960`) and its exact
  identification with the $k = 0$ truncation of the Hermite expansion.
- `isotropicDryFrictionOp2D` and `isotropicDryFrictionOp2D_prod`: the approximate isotropic 2D
  dry-friction Fokker–Planck operator $\mathcal{L}'_\mu$ (`eq:friction_approx`, `main.tex:971`)
  and its decoupling into 1D operators with coefficient $\mathrm{e}^{-1/4}\mu$ (`eq:2d_iso_FPE`).
- `beta2D`: the 2D modified dimensionless dry-friction parameter
  $\tilde{\beta} = \mathrm{e}^{-1/4}\sqrt{2/\pi}\,\mu / (\Omega\gamma)$
  (`eq:2d_dimensionless_para`, `main.tex:990`).
- `velocityCorr2DTrunc2`, `effDiffusion2D`, and `greenKuboDiffusion_velocityCorr2DTrunc2`: the
  2D velocity-velocity correlation function (`eq:2D_diffusion_effe_D`a) and effective diffusion
  coefficient $D_{\mathrm{eff}}^{(2)} = \frac{D}{1 + \tilde{\beta}}(1 -
  \frac{\tilde{\beta}}{1 + \tilde{\beta}/2})$ (`eq:2D_diffusion_effe_D`b) proved via
  `greenKuboDiffusion 2`, together with `effDiffusion2D_zero_beta`, `effDiffusion2D_sub_firstOrder`,
  `effDiffusion2D_eq_zero_at_two`, and the fourth-order correction `effDiffusion2DTrunc4`.

## Source correspondence

- `eq:2D_fric_approx` (`main.tex:947-965`): `hasSum_inv_sqrt_one_add_sq_hermite`,
  `regularizedDir_apply_zero_eq`, `regularizedDir_apply_one_eq`, `isotropicFrictionDir2D`,
  `isotropicFrictionDir2D_apply_zero_eq_hermite_zero`,
  `isotropicFrictionDir2D_apply_one_eq_hermite_zero`
- `eq:friction_approx` (`main.tex:971`) and `eq:2d_iso_FPE` (`main.tex:977`):
  `isotropicDryFrictionOp2D`, `isotropicDryFrictionOp2D_prod`
- `eq:2d_dimensionless_para` (`main.tex:990`): `beta2D`
- `eq:2D_diffusion_effe_D` (`main.tex:995-996`): `velocityCorr2DTrunc2`, `effDiffusion2D`,
  `greenKuboDiffusion_velocityCorr2DTrunc2`, `effDiffusion2D_zero_beta`,
  `effDiffusion2D_sub_firstOrder`, `effDiffusion2D_eq_zero_at_two`
- `eq:higher_order_effeD` (`main.tex:1294`): `effDiffusion2DTrunc4`,
  `effDiffusion2DTrunc4_eq_oneDim_rescaled`, `effDiffusion2DTrunc4_sub_effDiffusion2D`,
  `effDiffusion2DTrunc4_at_two`, `source_eq58_2d_counterexample`

## Formalization notes

- In `main.tex:951` (`eq:2D_fric_approx`), the second component denominator is printed as
  $\sqrt{v_2^2 + v_2^2}$ rather than $\sqrt{v_1^2 + v_2^2}$; `regularizedDir_apply_one_eq` uses
  the Euclidean norm $\sqrt{v_1^2 + v_2^2}$.
- In `main.tex:1294` (`eq:higher_order_effeD`), the 2D fourth-order effective diffusion formula
  repeats the minus sign $-\frac{\tilde{\beta}^2}{24}\cdots$ from `main.tex:1292` instead of
  $+\frac{\tilde{\beta}^2}{24}\cdots$ obtained from the fourth-order diagram resummation with
  $\tilde{\mu} = \mathrm{e}^{-1/4}\mu$ (`effDiffusion2DTrunc4_eq_oneDim_rescaled`);
  `source_eq58_2d_counterexample` refutes the printed $-\tilde{\beta}^2/24$ formula at
  $\tilde{\beta} = 2, D = 1$ ($8/315 \ne 16/315$).
-/

public section

namespace Papers.arxiv_2406_03817

open MeasureTheory Polynomial Real Filter Topology

private lemma complex_aeval_hermite_ofReal (n : ℕ) (x : ℝ) :
    Polynomial.aeval (x : ℂ) (Polynomial.hermite n) =
      ((Polynomial.aeval x (Polynomial.hermite n) : ℝ) : ℂ) := by
  simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]

private lemma complex_I_div_sqrt_two_pow_even (k : ℕ) :
    (Complex.I / (Real.sqrt 2 : ℂ)) ^ (2 * k) = (((-1 : ℝ) ^ k / (2 : ℝ) ^ k : ℝ) : ℂ) := by
  rw [pow_mul, div_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
  push_cast
  rw [div_pow]

private lemma complex_I_div_sqrt_two_pow_odd (k : ℕ) :
    (Complex.I / (Real.sqrt 2 : ℂ)) ^ (2 * k + 1) =
      ((((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * Real.sqrt 2) : ℝ) : ℂ) * Complex.I) := by
  rw [pow_succ, complex_I_div_sqrt_two_pow_even]
  push_cast
  ring

private lemma complex_hermite_term_re_even (z : ℝ) (k : ℕ) :
    (Polynomial.aeval ((Real.sqrt 2 * Real.arctan z : ℝ) : ℂ) (Polynomial.hermite (2 * k)) *
        (Complex.I / (Real.sqrt 2 : ℂ)) ^ (2 * k) / ((2 * k).factorial : ℂ)).re =
      ((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * ((2 * k).factorial : ℝ))) *
        Polynomial.aeval (Real.sqrt 2 * Real.arctan z) (Polynomial.hermite (2 * k)) := by
  rw [complex_aeval_hermite_ofReal, complex_I_div_sqrt_two_pow_even]
  have hcast :
      (((Polynomial.aeval (Real.sqrt 2 * Real.arctan z) (Polynomial.hermite (2 * k)) : ℝ) : ℂ) *
          (((-1 : ℝ) ^ k / (2 : ℝ) ^ k : ℝ) : ℂ) / ((2 * k).factorial : ℂ)) =
      ((((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * ((2 * k).factorial : ℝ))) *
          Polynomial.aeval (Real.sqrt 2 * Real.arctan z)
            (Polynomial.hermite (2 * k)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_re]

private lemma complex_hermite_term_re_odd (z : ℝ) (k : ℕ) :
    (Polynomial.aeval ((Real.sqrt 2 * Real.arctan z : ℝ) : ℂ) (Polynomial.hermite (2 * k + 1)) *
        (Complex.I / (Real.sqrt 2 : ℂ)) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)).re = 0 := by
  rw [complex_aeval_hermite_ofReal, complex_I_div_sqrt_two_pow_odd]
  have hcast :
      (((Polynomial.aeval (Real.sqrt 2 * Real.arctan z) (Polynomial.hermite (2 * k + 1)) : ℝ) : ℂ) *
          ((((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * Real.sqrt 2) : ℝ) : ℂ) * Complex.I) /
        ((2 * k + 1).factorial : ℂ)) =
      (((Polynomial.aeval (Real.sqrt 2 * Real.arctan z) (Polynomial.hermite (2 * k + 1)) *
          ((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * Real.sqrt 2)) /
          ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hcast, Complex.mul_I_re, Complex.ofReal_im, neg_zero]

private lemma complex_exp_hermite_eval_re (z : ℝ) :
    (Complex.exp
        (((Real.sqrt 2 * Real.arctan z : ℝ) : ℂ) * (Complex.I / (Real.sqrt 2 : ℂ)) -
          (Complex.I / (Real.sqrt 2 : ℂ)) ^ 2 / 2)).re =
      Real.exp (1 / 4 : ℝ) * (1 / Real.sqrt (1 + z ^ 2)) := by
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsq : (Complex.I / (Real.sqrt 2 : ℂ)) ^ 2 = (-1 / 2 : ℂ) := by
    rw [div_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hprod : ((Real.sqrt 2 * Real.arctan z : ℝ) : ℂ) * (Complex.I / (Real.sqrt 2 : ℂ)) =
      ((Real.arctan z : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [hsqrt]
  have hexp :
      ((Real.sqrt 2 * Real.arctan z : ℝ) : ℂ) * (Complex.I / (Real.sqrt 2 : ℂ)) -
        (Complex.I / (Real.sqrt 2 : ℂ)) ^ 2 / 2 =
      ((1 / 4 : ℝ) : ℂ) + ((Real.arctan z : ℝ) : ℂ) * Complex.I := by
    rw [hprod, hsq]
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Real.cos_arctan]
  ring

/-- Exact probabilists' Hermite series expansion (`eq:2D_fric_approx`, `main.tex:965`):
$(1 + z^2)^{-1/2} = \mathrm{e}^{-1/4} \sum_{k=0}^\infty \frac{(-1)^k}{2^k (2k)!}
\mathrm{He}_{2k}(\sqrt{2}\arctan z)$ for all $z \in \mathbb{R}$. -/
theorem hasSum_inv_sqrt_one_add_sq_hermite (z : ℝ) :
    HasSum
      (fun k : ℕ =>
        Real.exp (-(1 / 4 : ℝ)) *
          (((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * ((2 * k).factorial : ℝ))) *
            Polynomial.aeval (Real.sqrt 2 * Real.arctan z) (Polynomial.hermite (2 * k))))
      (1 / Real.sqrt (1 + z ^ 2)) := by
  let x : ℂ := ((Real.sqrt 2 * Real.arctan z : ℝ) : ℂ)
  let t : ℂ := Complex.I / (Real.sqrt 2 : ℂ)
  have hgen := Polynomial.hasSum_hermite_generating_function x t
  have hre : HasSum
      (fun n : ℕ => (Polynomial.aeval x (Polynomial.hermite n) * t ^ n / (n.factorial : ℂ)).re)
      (Real.exp (1 / 4 : ℝ) * (1 / Real.sqrt (1 + z ^ 2))) := by
    rw [← complex_exp_hermite_eval_re z]
    exact Complex.reCLM.hasSum hgen
  have hsupp :
      ∀ n ∉ Set.range (fun k : ℕ => 2 * k),
        (Polynomial.aeval x (Polynomial.hermite n) * t ^ n / (n.factorial : ℂ)).re = 0 := by
    intro n hn
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exfalso
      exact hn ⟨k, by ring⟩
    · exact complex_hermite_term_re_odd z k
  have hinj : Function.Injective (fun k : ℕ => 2 * k) :=
    fun a b hab => Nat.mul_left_cancel two_pos hab
  have heven :
      HasSum
        (fun k : ℕ =>
          ((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * ((2 * k).factorial : ℝ))) *
            Polynomial.aeval (Real.sqrt 2 * Real.arctan z) (Polynomial.hermite (2 * k)))
        (Real.exp (1 / 4 : ℝ) * (1 / Real.sqrt (1 + z ^ 2))) := by
    have hcomp := (hinj.hasSum_iff hsupp).mpr hre
    refine hcomp.congr_fun fun k => ?_
    exact (complex_hermite_term_re_even z k).symm
  have hmul := heven.mul_left (Real.exp (-(1 / 4 : ℝ)))
  convert hmul using 1
  rw [← mul_assoc, ← Real.exp_add]
  norm_num

/-- `tsum` form of `hasSum_inv_sqrt_one_add_sq_hermite`. -/
theorem tsum_inv_sqrt_one_add_sq_hermite (z : ℝ) :
    (∑' k : ℕ,
      Real.exp (-(1 / 4 : ℝ)) *
        (((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * ((2 * k).factorial : ℝ))) *
          Polynomial.aeval (Real.sqrt 2 * Real.arctan z) (Polynomial.hermite (2 * k)))) =
      1 / Real.sqrt (1 + z ^ 2) :=
  (hasSum_inv_sqrt_one_add_sq_hermite z).tsum_eq

/-- Evaluation of the $k = 0$ term in the Hermite expansion of $(1 + z^2)^{-1/2}$: since
$\mathrm{He}_0 = 1$, the zeroth term equals $\mathrm{e}^{-1/4}$ identically in $z$. -/
private theorem hermite_inv_sqrt_term_zero (z : ℝ) :
    Real.exp (-(1 / 4 : ℝ)) *
      (((-1 : ℝ) ^ 0 / ((2 : ℝ) ^ 0 * ((2 * 0).factorial : ℝ))) *
        Polynomial.aeval (Real.sqrt 2 * Real.arctan z) (Polynomial.hermite (2 * 0))) =
      Real.exp (-(1 / 4 : ℝ)) := by
  simp

/-- Exact factorization of the first component of the 2D dry-friction unit direction when
$v_0 \ne 0$: $\frac{v_0}{\|\mathbf{v}\|} = \frac{v_0}{|v_0|} \frac{1}{\sqrt{1 + (v_1 / v_0)^2}}$
(`eq:2D_fric_approx`, `main.tex:948-956`). -/
theorem regularizedDir_apply_zero_eq {v : EuclideanSpace ℝ (Fin 2)} (hv0 : v (0 : Fin 2) ≠ 0) :
    regularizedDir v (0 : Fin 2) =
      regularizedSign (v (0 : Fin 2)) *
        (1 / Real.sqrt (1 + (v (1 : Fin 2) / v (0 : Fin 2)) ^ 2)) := by
  have hv : v ≠ 0 := fun h => hv0 (by simp [h])
  have habs0 : 0 < |v (0 : Fin 2)| := abs_pos.mpr hv0
  have hnorm : ‖v‖ = |v (0 : Fin 2)| * Real.sqrt (1 + (v (1 : Fin 2) / v (0 : Fin 2)) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have hfac : v (0 : Fin 2) ^ 2 + v (1 : Fin 2) ^ 2 =
        v (0 : Fin 2) ^ 2 * (1 + (v (1 : Fin 2) / v (0 : Fin 2)) ^ 2) := by
      field_simp [hv0]
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [regularizedDir_of_ne_zero hv, PiLp.smul_apply, smul_eq_mul, hnorm]
  rcases lt_trichotomy (v (0 : Fin 2)) 0 with hlt | heq | hgt
  · rw [regularizedSign_of_neg hlt, abs_of_neg hlt]
    field_simp [hlt.ne]
  · exact absurd heq hv0
  · rw [regularizedSign_of_pos hgt, abs_of_pos hgt]
    field_simp [hgt.ne']

/-- Exact factorization of the second component of the 2D dry-friction unit direction when
$v_1 \ne 0$: $\frac{v_1}{\|\mathbf{v}\|} = \frac{v_1}{|v_1|} \frac{1}{\sqrt{1 + (v_0 / v_1)^2}}$
(`eq:2D_fric_approx`, `main.tex:948-956`). -/
theorem regularizedDir_apply_one_eq {v : EuclideanSpace ℝ (Fin 2)} (hv1 : v (1 : Fin 2) ≠ 0) :
    regularizedDir v (1 : Fin 2) =
      regularizedSign (v (1 : Fin 2)) *
        (1 / Real.sqrt (1 + (v (0 : Fin 2) / v (1 : Fin 2)) ^ 2)) := by
  have hv : v ≠ 0 := fun h => hv1 (by simp [h])
  have hnorm : ‖v‖ = |v (1 : Fin 2)| * Real.sqrt (1 + (v (0 : Fin 2) / v (1 : Fin 2)) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have hfac : v (0 : Fin 2) ^ 2 + v (1 : Fin 2) ^ 2 =
        v (1 : Fin 2) ^ 2 * (1 + (v (0 : Fin 2) / v (1 : Fin 2)) ^ 2) := by
      field_simp [hv1]
      ring
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [regularizedDir_of_ne_zero hv, PiLp.smul_apply, smul_eq_mul, hnorm]
  rcases lt_trichotomy (v (1 : Fin 2)) 0 with hlt | heq | hgt
  · rw [regularizedSign_of_neg hlt, abs_of_neg hlt]
    field_simp [hlt.ne]
  · exact absurd heq hv1
  · rw [regularizedSign_of_pos hgt, abs_of_pos hgt]
    field_simp [hgt.ne']

/-- Full probabilists' Hermite series representation of the first component of
`regularizedDir v` for $v_0 \ne 0$. -/
theorem hasSum_regularizedDir_apply_zero {v : EuclideanSpace ℝ (Fin 2)} (hv0 : v (0 : Fin 2) ≠ 0) :
    HasSum
      (fun k : ℕ =>
        regularizedSign (v (0 : Fin 2)) *
          (Real.exp (-(1 / 4 : ℝ)) *
            (((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * ((2 * k).factorial : ℝ))) *
              Polynomial.aeval (Real.sqrt 2 * Real.arctan (v (1 : Fin 2) / v (0 : Fin 2)))
                (Polynomial.hermite (2 * k)))))
      (regularizedDir v (0 : Fin 2)) := by
  rw [regularizedDir_apply_zero_eq hv0]
  exact (hasSum_inv_sqrt_one_add_sq_hermite (v (1 : Fin 2) / v (0 : Fin 2))).mul_left _

/-- Full probabilists' Hermite series representation of the second component of
`regularizedDir v` for $v_1 \ne 0$. -/
theorem hasSum_regularizedDir_apply_one {v : EuclideanSpace ℝ (Fin 2)} (hv1 : v (1 : Fin 2) ≠ 0) :
    HasSum
      (fun k : ℕ =>
        regularizedSign (v (1 : Fin 2)) *
          (Real.exp (-(1 / 4 : ℝ)) *
            (((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * ((2 * k).factorial : ℝ))) *
              Polynomial.aeval (Real.sqrt 2 * Real.arctan (v (0 : Fin 2) / v (1 : Fin 2)))
                (Polynomial.hermite (2 * k)))))
      (regularizedDir v (1 : Fin 2)) := by
  rw [regularizedDir_apply_one_eq hv1]
  exact (hasSum_inv_sqrt_one_add_sq_hermite (v (0 : Fin 2) / v (1 : Fin 2))).mul_left _

/-- Leading-order ($k = 0$) isotropic dry-friction direction approximation in 2D
(`eq:2D_fric_approx`, `main.tex:956-960`):
$\mathbf{v} / \|\mathbf{v}\| \approx \mathrm{e}^{-1/4}[\mathrm{sign}(v_1),
\mathrm{sign}(v_2)]^{\mathsf{T}}$. -/
noncomputable def isotropicFrictionDir2D (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  Real.exp (-(1 / 4 : ℝ)) • !₂[regularizedSign (v (0 : Fin 2)), regularizedSign (v (1 : Fin 2))]

theorem isotropicFrictionDir2D_def (v : EuclideanSpace ℝ (Fin 2)) :
    isotropicFrictionDir2D v =
      Real.exp (-(1 / 4 : ℝ)) •
        !₂[regularizedSign (v (0 : Fin 2)), regularizedSign (v (1 : Fin 2))] := by
  simp [isotropicFrictionDir2D]

@[simp]
theorem isotropicFrictionDir2D_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    isotropicFrictionDir2D v (0 : Fin 2) =
      Real.exp (-(1 / 4 : ℝ)) * regularizedSign (v (0 : Fin 2)) := by
  simp [isotropicFrictionDir2D]

@[simp]
theorem isotropicFrictionDir2D_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    isotropicFrictionDir2D v (1 : Fin 2) =
      Real.exp (-(1 / 4 : ℝ)) * regularizedSign (v (1 : Fin 2)) := by
  simp [isotropicFrictionDir2D]

@[simp]
theorem isotropicFrictionDir2D_zero : isotropicFrictionDir2D 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- Componentwise identity between `isotropicFrictionDir2D v 0` and the $k = 0$ truncation of the
Hermite expansion of `regularizedDir v 0` (`eq:2D_fric_approx`, `main.tex:956-969`). -/
theorem isotropicFrictionDir2D_apply_zero_eq_hermite_zero (v : EuclideanSpace ℝ (Fin 2)) :
    isotropicFrictionDir2D v (0 : Fin 2) =
      regularizedSign (v (0 : Fin 2)) *
        (Real.exp (-(1 / 4 : ℝ)) *
          (((-1 : ℝ) ^ 0 / ((2 : ℝ) ^ 0 * ((2 * 0).factorial : ℝ))) *
            Polynomial.aeval (Real.sqrt 2 * Real.arctan (v (1 : Fin 2) / v (0 : Fin 2)))
              (Polynomial.hermite (2 * 0)))) := by
  rw [isotropicFrictionDir2D_apply_zero, hermite_inv_sqrt_term_zero, mul_comm]

/-- Componentwise identity between `isotropicFrictionDir2D v 1` and the $k = 0$ truncation of the
Hermite expansion of `regularizedDir v 1` (`eq:2D_fric_approx`, `main.tex:956-969`). -/
theorem isotropicFrictionDir2D_apply_one_eq_hermite_zero (v : EuclideanSpace ℝ (Fin 2)) :
    isotropicFrictionDir2D v (1 : Fin 2) =
      regularizedSign (v (1 : Fin 2)) *
        (Real.exp (-(1 / 4 : ℝ)) *
          (((-1 : ℝ) ^ 0 / ((2 : ℝ) ^ 0 * ((2 * 0).factorial : ℝ))) *
            Polynomial.aeval (Real.sqrt 2 * Real.arctan (v (0 : Fin 2) / v (1 : Fin 2)))
              (Polynomial.hermite (2 * 0)))) := by
  rw [isotropicFrictionDir2D_apply_one, hermite_inv_sqrt_term_zero, mul_comm]

/-- Approximate isotropic 2D dry-friction Fokker–Planck operator
$\mathcal{L}'_\mu P(\mathbf{v}) = \mu \mathrm{e}^{-1/4} \bigl(\partial_{v_1}[\mathrm{sign}(v_1) P]
+ \partial_{v_2}[\mathrm{sign}(v_2) P]\bigr)$ (`eq:friction_approx`, `main.tex:971-973`). -/
noncomputable def isotropicDryFrictionOp2D (μ : ℝ) (P : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  μ * Real.exp (-(1 / 4 : ℝ)) *
    (deriv (fun t : ℝ => regularizedSign (v (0 : Fin 2) + t) * P (v + t • e0)) 0 +
      deriv (fun t : ℝ => regularizedSign (v (1 : Fin 2) + t) * P (v + t • e1)) 0)

theorem isotropicDryFrictionOp2D_def (μ : ℝ) (P : EuclideanSpace ℝ (Fin 2) → ℝ) :
    isotropicDryFrictionOp2D μ P = fun v =>
      let e0 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
      let e1 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
      μ * Real.exp (-(1 / 4 : ℝ)) *
        (deriv (fun t : ℝ => regularizedSign (v (0 : Fin 2) + t) * P (v + t • e0)) 0 +
          deriv (fun t : ℝ => regularizedSign (v (1 : Fin 2) + t) * P (v + t • e1)) 0) := by
  ext v; simp [isotropicDryFrictionOp2D]

/-- Dimensional reduction (`eq:2d_iso_FPE`, `main.tex:977-979`): on a separable density
$P(\mathbf{v}) = f(v_1) g(v_2)$, the approximate isotropic dry-friction operator decouples into
two 1D dry-friction operators with effective coefficient $\tilde{\mu} = \mathrm{e}^{-1/4}\mu$. -/
theorem isotropicDryFrictionOp2D_prod (μ : ℝ) (f g : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    isotropicDryFrictionOp2D μ (fun u => f (u (0 : Fin 2)) * g (u (1 : Fin 2))) v =
      (μ * Real.exp (-(1 / 4 : ℝ)) *
          deriv (fun x : ℝ => regularizedSign x * f x) (v (0 : Fin 2))) * g (v (1 : Fin 2)) +
        f (v (0 : Fin 2)) *
          (μ * Real.exp (-(1 / 4 : ℝ)) *
            deriv (fun y : ℝ => regularizedSign y * g y) (v (1 : Fin 2))) := by
  have h0 :
      (fun t : ℝ =>
        regularizedSign (v (0 : Fin 2) + t) *
          (f ((v + t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) (0 : Fin 2)) *
            g ((v + t • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) (1 : Fin 2)))) =
      fun t : ℝ => (regularizedSign (v (0 : Fin 2) + t) * f (v (0 : Fin 2) + t)) *
        g (v (1 : Fin 2)) := by
    ext t; simp [mul_assoc]
  have h1 :
      (fun t : ℝ =>
        regularizedSign (v (1 : Fin 2) + t) *
          (f ((v + t • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) (0 : Fin 2)) *
            g ((v + t • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) (1 : Fin 2)))) =
      fun t : ℝ => f (v (0 : Fin 2)) *
        (regularizedSign (v (1 : Fin 2) + t) * g (v (1 : Fin 2) + t)) := by
    ext t; simp [mul_left_comm]
  have hd0 :
      deriv (fun t : ℝ => regularizedSign (v (0 : Fin 2) + t) * f (v (0 : Fin 2) + t)) 0 =
        deriv (fun x : ℝ => regularizedSign x * f x) (v (0 : Fin 2)) := by
    simpa [add_comm] using
      (deriv_comp_const_add (fun x : ℝ => regularizedSign x * f x) (v (0 : Fin 2)) 0)
  have hd1 :
      deriv (fun t : ℝ => regularizedSign (v (1 : Fin 2) + t) * g (v (1 : Fin 2) + t)) 0 =
        deriv (fun y : ℝ => regularizedSign y * g y) (v (1 : Fin 2)) := by
    simpa [add_comm] using
      (deriv_comp_const_add (fun y : ℝ => regularizedSign y * g y) (v (1 : Fin 2)) 0)
  rw [isotropicDryFrictionOp2D]
  dsimp only
  rw [h0, h1, deriv_mul_const_field, deriv_const_mul_field, hd0, hd1]
  ring

/-- Two-dimensional modified dimensionless dry-friction parameter
$\tilde{\beta} = \mathrm{e}^{-1/4}\sqrt{2/\pi}\,\frac{\mu}{\Omega\gamma}$
(`eq:2d_dimensionless_para`, `main.tex:990`). -/
noncomputable def beta2D (μ Ω γ : ℝ) : ℝ :=
  Real.exp (-(1 / 4 : ℝ)) * (Real.sqrt (2 / Real.pi) * (μ / (Ω * γ)))

theorem beta2D_def (μ Ω γ : ℝ) :
    beta2D μ Ω γ = Real.exp (-(1 / 4 : ℝ)) * (Real.sqrt (2 / Real.pi) * (μ / (Ω * γ))) := by
  simp [beta2D]

@[simp]
theorem beta2D_zero_friction (Ω γ : ℝ) : beta2D 0 Ω γ = 0 := by
  simp [beta2D]

theorem beta2D_pos {μ Ω γ : ℝ} (hμ : 0 < μ) (hΩ : 0 < Ω) (hγ : 0 < γ) : 0 < beta2D μ Ω γ := by
  rw [beta2D]
  positivity

/-- Second-order truncated 2D velocity-velocity correlation function
$\langle \mathbf{v}(t) \cdot \mathbf{v}(t') \rangle = 2 D \gamma
\mathrm{e}^{-\gamma(1 + \tilde{\beta})\tau}
\bigl(1 - \frac{\tilde{\beta}}{1 + \tilde{\beta}/2}\bigr)$
for elapsed time $\tau = t - t' \ge 0$ (`eq:2D_diffusion_effe_D`a, `main.tex:995`). -/
noncomputable def velocityCorr2DTrunc2 (D γ βtilde τ : ℝ) : ℝ :=
  2 * D * γ * Real.exp (-(γ * (1 + βtilde) * τ)) * (1 - βtilde / (1 + βtilde / 2))

theorem velocityCorr2DTrunc2_def (D γ βtilde : ℝ) :
    velocityCorr2DTrunc2 D γ βtilde = fun τ =>
      2 * D * γ * Real.exp (-(γ * (1 + βtilde) * τ)) * (1 - βtilde / (1 + βtilde / 2)) := by
  ext τ; simp [velocityCorr2DTrunc2]

@[simp]
theorem velocityCorr2DTrunc2_zero_time (D γ βtilde : ℝ) :
    velocityCorr2DTrunc2 D γ βtilde 0 = 2 * D * γ * (1 - βtilde / (1 + βtilde / 2)) := by
  simp [velocityCorr2DTrunc2]

@[simp]
theorem velocityCorr2DTrunc2_zero_beta (D γ τ : ℝ) :
    velocityCorr2DTrunc2 D γ 0 τ = 2 * D * γ * Real.exp (-(γ * τ)) := by
  simp [velocityCorr2DTrunc2]

/-- Second-order truncated 2D effective diffusion coefficient
$D_{\mathrm{eff}}^{(2)} = \frac{D}{1 + \tilde{\beta}}\bigl(1 -
\frac{\tilde{\beta}}{1 + \tilde{\beta}/2}\bigr)$ (`eq:2D_diffusion_effe_D`b, `main.tex:996`). -/
noncomputable def effDiffusion2D (D βtilde : ℝ) : ℝ :=
  (D / (1 + βtilde)) * (1 - βtilde / (1 + βtilde / 2))

theorem effDiffusion2D_def (D βtilde : ℝ) :
    effDiffusion2D D βtilde = (D / (1 + βtilde)) * (1 - βtilde / (1 + βtilde / 2)) := by
  simp [effDiffusion2D]

/-- Derivation of the 2D effective diffusion coefficient (`eq:2D_diffusion_effe_D`b) from the
2D velocity-velocity correlation function (`eq:2D_diffusion_effe_D`a) via the Green–Kubo integral
`greenKuboDiffusion 2`. -/
theorem greenKuboDiffusion_velocityCorr2DTrunc2 {D γ βtilde : ℝ} (hγ : 0 < γ) (hβ : -1 < βtilde) :
    greenKuboDiffusion 2 (velocityCorr2DTrunc2 D γ βtilde) = effDiffusion2D D βtilde := by
  have h1β : 0 < 1 + βtilde := by linarith
  have hc : 0 < γ * (1 + βtilde) := mul_pos hγ h1β
  have hexp_int :
      (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(γ * (1 + βtilde) * τ))) = (γ * (1 + βtilde))⁻¹ := by
    have hfn :
        (fun τ : ℝ => Real.exp (-(γ * (1 + βtilde) * τ))) =
          fun τ : ℝ => Real.exp (-(γ * (1 + βtilde)) * τ) := by
      ext τ; ring_nf
    rw [hfn, integral_exp_mul_Ioi (a := -(γ * (1 + βtilde))) (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hc.ne']
  rw [greenKuboDiffusion_def, velocityCorr2DTrunc2_def]
  have hrew :
      (fun τ : ℝ =>
        2 * D * γ * Real.exp (-(γ * (1 + βtilde) * τ)) * (1 - βtilde / (1 + βtilde / 2))) =
      fun τ : ℝ =>
        (2 * D * γ * (1 - βtilde / (1 + βtilde / 2))) * Real.exp (-(γ * (1 + βtilde) * τ)) := by
    ext τ; ring
  rw [hrew, integral_const_mul, hexp_int, effDiffusion2D]
  field_simp [hγ.ne', h1β.ne']

/-- Zero-dry-friction limit $\tilde{\beta} \to 0$ recovers the normal translational diffusion
coefficient $D_{\mathrm{eff}}^{(2)}|_{\tilde{\beta}=0} = D$. -/
@[simp]
theorem effDiffusion2D_zero_beta (D : ℝ) : effDiffusion2D D 0 = D := by
  simp [effDiffusion2D]

/-- Exact rational remainder of the first-order expansion
$D_{\mathrm{eff}}^{(2)} = D(1 - 2\tilde{\beta}) + \mathcal{O}(\tilde{\beta}^2)$
(2D counterpart of `eq:1d_first_order_correction`, `main.tex:925, 996`). -/
theorem effDiffusion2D_sub_firstOrder {D βtilde : ℝ} (h1 : 1 + βtilde ≠ 0)
    (h2 : 1 + βtilde / 2 ≠ 0) :
    effDiffusion2D D βtilde - D * (1 - 2 * βtilde) =
      D * βtilde ^ 2 * (5 / 2 + βtilde) / ((1 + βtilde) * (1 + βtilde / 2)) := by
  have h2' : 2 + βtilde ≠ 0 := by intro h; apply h2; linarith
  rw [effDiffusion2D]
  field_simp [h1, h2, h2']
  ring

/-- Spurious zero crossing of the second-order truncated 2D effective diffusion coefficient at
$\tilde{\beta} = 2$ (explaining the deviation at large $\tilde{\beta}$ in Fig. 1(a),
`main.tex:1001, 1185`). -/
@[simp]
theorem effDiffusion2D_eq_zero_at_two (D : ℝ) : effDiffusion2D D 2 = 0 := by
  rw [effDiffusion2D]
  norm_num

/-- Fourth-order truncated 2D effective diffusion coefficient from Appendix A.1
(`eq:higher_order_effeD`, `main.tex:1294`, with the corrected sign $+\tilde{\beta}^2/24$ matching
the diagrammatic resummation under $\tilde{\mu} = \mathrm{e}^{-1/4}\mu$), retaining Hermite orders
up to $n = 4$. -/
noncomputable def effDiffusion2DTrunc4 (D βtilde : ℝ) : ℝ :=
  (D / (1 + βtilde)) *
    (1 -
      (βtilde / (1 + βtilde / 2)) *
        (1 - ((βtilde ^ 2 / 16) / (1 + βtilde ^ 2 / 16)) * (1 / (1 + 3 * βtilde / 8))) +
      (βtilde ^ 2 / 24) * (1 / (1 + βtilde / 2)) *
        (1 / (1 + βtilde ^ 2 / 16)) * (1 / (1 + 3 * βtilde / 8)))

theorem effDiffusion2DTrunc4_def (D βtilde : ℝ) :
    effDiffusion2DTrunc4 D βtilde =
      (D / (1 + βtilde)) *
        (1 -
          (βtilde / (1 + βtilde / 2)) *
             (1 - ((βtilde ^ 2 / 16) / (1 + βtilde ^ 2 / 16)) * (1 / (1 + 3 * βtilde / 8))) +
          (βtilde ^ 2 / 24) * (1 / (1 + βtilde / 2)) *
            (1 / (1 + βtilde ^ 2 / 16)) * (1 / (1 + 3 * βtilde / 8))) := by
  simp [effDiffusion2DTrunc4]

@[simp]
theorem effDiffusion2DTrunc4_zero_beta (D : ℝ) : effDiffusion2DTrunc4 D 0 = D := by
  simp [effDiffusion2DTrunc4]

/-- Derivation of `effDiffusion2DTrunc4` from the fourth-order 1D diagrammatic resummation
`effDiffusion1DTrunc4` under the isotropic 2D effective friction substitution
$\tilde{\mu} = \mathrm{e}^{-1/4}\mu$ (`eq:2d_iso_FPE`, `eq:higher_order_effeD`). -/
theorem effDiffusion2DTrunc4_eq_oneDim_rescaled (D μ : ℝ) {Ω γ : ℝ} (hΩ : 0 < Ω) (hγ : γ ≠ 0) :
    effDiffusion1DTrunc4 D (μ * Real.exp (-(1 / 4 : ℝ))) Ω γ =
      effDiffusion2DTrunc4 D (beta2D μ Ω γ) := by
  have hbeta : beta1D (μ * Real.exp (-(1 / 4 : ℝ))) Ω γ = beta2D μ Ω γ := by
    rw [beta1D_def, beta2D_def]
    ring
  rw [effDiffusion1DTrunc4_eq_repaired D (μ * Real.exp (-(1 / 4 : ℝ))) hΩ hγ, hbeta,
    effDiffusion2DTrunc4_def]

/-- Exact algebraic difference between the fourth-order (`eq:higher_order_effeD`) and
second-order (`eq:2D_diffusion_effe_D`b) 2D effective diffusion approximations, demonstrating that
the correction is of order $\mathcal{O}(\tilde{\beta}^2)$ and strictly positive for all
$\tilde{\beta} > 0$, $D > 0$. -/
theorem effDiffusion2DTrunc4_sub_effDiffusion2D {D βtilde : ℝ} (h1 : 1 + βtilde ≠ 0)
    (h2 : 1 + βtilde / 2 ≠ 0) (h3 : 1 + βtilde ^ 2 / 16 ≠ 0) (h4 : 1 + 3 * βtilde / 8 ≠ 0) :
    effDiffusion2DTrunc4 D βtilde - effDiffusion2D D βtilde =
      D * βtilde ^ 2 * (3 * βtilde + 2) /
        (48 * (1 + βtilde) * (1 + βtilde / 2) * (1 + βtilde ^ 2 / 16) * (1 + 3 * βtilde / 8)) := by
  have h2' : 2 + βtilde ≠ 0 := by intro h; apply h2; linarith
  have h3' : 16 + βtilde ^ 2 ≠ 0 := by intro h; apply h3; linarith
  have h4' : 8 + 3 * βtilde ≠ 0 := by intro h; apply h4; linarith
  have hq : 16 + βtilde * 14 + βtilde ^ 2 * 3 ≠ 0 := by
    have hfac : 16 + βtilde * 14 + βtilde ^ 2 * 3 = (2 + βtilde) * (8 + 3 * βtilde) := by ring
    rw [hfac]
    exact mul_ne_zero h2' h4'
  rw [effDiffusion2DTrunc4, effDiffusion2D]
  field_simp [h1, h2, h3, h4, h2', h3', h4', hq]
  ring

/-- Value of the repaired fourth-order 2D effective diffusion approximation at $\tilde{\beta} = 2$:
$D_{\mathrm{eff}}^{(2)} = \frac{16}{315} D > 0$ for $D > 0$, eliminating the spurious zero crossing
`effDiffusion2D D 2 = 0` at large friction. -/
theorem effDiffusion2DTrunc4_at_two (D : ℝ) : effDiffusion2DTrunc4 D 2 = 16 * D / 315 := by
  rw [effDiffusion2DTrunc4]
  ring

/-- Discrepancy witness for `main.tex:1294` (`eq:higher_order_effeD`): at $\tilde{\beta} = 2$,
$D = 1$, the printed 2D formula with $-\tilde{\beta}^2/24$ evaluates to $8/315$, whereas the
diagrammatically derived fourth-order value (`effDiffusion2DTrunc4`) evaluates to $16/315$. -/
theorem source_eq58_2d_counterexample :
    let βtilde : ℝ := 2
    let D : ℝ := 1
    (D / (1 + βtilde)) *
      (1 -
        (βtilde / (1 + βtilde / 2)) *
          (1 - ((βtilde ^ 2 / 16) / (1 + βtilde ^ 2 / 16)) * (1 / (1 + 3 * βtilde / 8))) -
        (βtilde ^ 2 / 24) * (1 / (1 + βtilde / 2)) *
          (1 / (1 + βtilde ^ 2 / 16)) * (1 / (1 + 3 * βtilde / 8))) ≠
      effDiffusion2DTrunc4 D βtilde := by
  dsimp only [effDiffusion2DTrunc4]
  norm_num

end Papers.arxiv_2406_03817

end
