module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asghar Qadir, Aamina Jamshaid, "New
   identities for the family of Zeta function by using distributional representations",
   arXiv:2409.11029v1, https://arxiv.org/abs/2409.11029v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import PaperLib.NumberTheory.LSeries.ComplexHurwitz
public import PaperLib.NumberTheory.LSeries.DirichletEta.Basic
public import PaperLib.NumberTheory.LSeries.DirichletLambda
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.HurwitzZeta
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# The Zeta Function Family and Chaudhry–Zubair Extensions

This module formalizes Section 1 (Eq. (1)) and Section 2 (Eqs. (7)–(14)) of Asghar Qadir and
Aamina Jamshaid, *New identities for the family of Zeta function by using distributional
representations* (`arXiv:2409.11029v1`), stating the definitions on canonical `Mathlib` and
`PaperLib` carriers (`Complex.Gamma`, `riemannZeta`, `HurwitzZeta.complexHurwitzZeta`,
`HurwitzZeta.hurwitzZeta`, `Complex.polylog`, `PaperLib.DirichletEta.dirichletEta`,
`DirichletLambda.dirichletLambda`).

## Main declarations

- `Papers.arxiv_2409_11029.extendedGamma`: Chaudhry–Zubair extended gamma function $\Gamma_b(s)$
  (Eq. (1)).
- `Papers.arxiv_2409_11029.extendedRiemannZeta`: extended Riemann zeta function $\zeta_b(s)$
  (Eq. (8)), together with `rawExtendedRiemannZeta` and `sourceLiteralRiemannZeta`.
- `Papers.arxiv_2409_11029.hurwitzZetaIntegral`,
  `Papers.arxiv_2409_11029.extendedHurwitzZeta`: Hurwitz zeta integral representation (Eq. (9))
  and extended Hurwitz zeta function $\zeta_b(s, a)$ (Eq. (10)).
- `Papers.arxiv_2409_11029.hurwitzLerchZeta`,
  `Papers.arxiv_2409_11029.extendedHurwitzLerchZeta`: Hurwitz–Lerch zeta function
  $\Phi(z, s, a)$ (Eq. (11)) and extended Hurwitz–Lerch zeta function $\Phi(z, s, a; b)$
  (Eq. (12)).
- `Papers.arxiv_2409_11029.paperDirichletLambda`: the paper's scaled Dirichlet Lambda function
  $\Lambda(s) = 2(1 - 2^{1-s})\zeta(s)$ (Eq. (14)), paired with the canonical `PaperLib` carriers
  `PaperLib.DirichletEta.dirichletEta` (Eq. (13)) and `DirichletLambda.dirichletLambda`.
- `Papers.arxiv_2409_11029.extendedGamma_zero_eq_Gamma`,
  `Papers.arxiv_2409_11029.riemannZeta_eq_integral`,
  `Papers.arxiv_2409_11029.hurwitzZetaIntegral_eq_complexHurwitzZeta`,
  `Papers.arxiv_2409_11029.hurwitzZetaIntegral_eq_hurwitzZeta`,
  `Papers.arxiv_2409_11029.mul_hurwitzLerchZeta_one_eq_polylog`,
  `Papers.arxiv_2409_11029.extendedRiemannZeta_neg_nat`,
  `Papers.arxiv_2409_11029.extendedHurwitzZeta_neg_nat`,
  `Papers.arxiv_2409_11029.extendedHurwitzLerchZeta_neg_nat`: Mellin integral identities,
  polylogarithm bridge, hierarchical parameter specializations, and vanishing at non-positive
  integers on the convergent domains.

## Source correspondence

- `main.tex` (`arXiv:2409.11029v1`, lines 65–67, Eq. (1)):
  `extendedGamma`, `extendedGamma_zero_eq_Gamma`.
- `main.tex` (`arXiv:2409.11029v1`, lines 129–178, Eqs. (7)–(14)):
  `riemannZeta_eq_integral`, `extendedRiemannZeta`, `hurwitzZetaIntegral`,
  `hurwitzZetaIntegral_eq_complexHurwitzZeta`, `hurwitzZetaIntegral_eq_hurwitzZeta`,
  `extendedHurwitzZeta`, `hurwitzLerchZeta`, `extendedHurwitzLerchZeta`,
  `PaperLib.DirichletEta.dirichletEta` (`PaperLib.NumberTheory.LSeries.DirichletEta.Basic`),
  `dirichletEta_eq_of_ne_one`, `paperDirichletLambda`, `DirichletLambda.dirichletLambda`,
  `dirichletLambda_def`.

## Formalization Notes

- `main.tex` (`arXiv:2409.11029v1`, Eqs. (7)–(9), lines 132–145):
  Eqs. (7) and (8) omit the normalizing factor $1/\Gamma(s)$ and write $(1 - e^t)^{-1}$ instead
  of $(1 - e^{-t})^{-1}$ (which flips the sign and introduces an extra $e^{-t}$ factor; contrast
  Eqs. (10) and (25)–(26) which use $1/\Gamma(s)$ and $(1 - e^{-t})^{-1}$). Eq. (9) retains
  $1/\Gamma(s)$ but likewise writes $1 - e^t$ in the denominator instead of $1 - e^{-t}$.
  Eq. (14) defines $\Lambda(s) = 2(1 - 2^{1-s})\zeta(s) = 2\eta(s)$ rather than the standard
  Dirichlet lambda function $\lambda(s) = (1 - 2^{-s})\zeta(s)$.
-/

public section

namespace Papers.arxiv_2409_11029

open Complex MeasureTheory Set
open PaperLib.DirichletEta (dirichletEta)
open DirichletLambda (dirichletLambda)
open scoped Real Topology

/-! ### Definitions of the Extended Gamma and Zeta Function Family -/

/-- Chaudhry–Zubair extended gamma function $\Gamma_b(s) = \int_0^\infty t^{s-1} e^{-t - b/t}\,dt$
(`arXiv:2409.11029v1`, Eq. (1)). -/
@[expose, nolint defsWithUnderscore] noncomputable def extendedGamma (b : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ) - (b : ℂ) / (t : ℂ))

/-- Definitional unfolding of `extendedGamma`. -/
theorem extendedGamma_def (b : ℝ) (s : ℂ) :
    extendedGamma b s =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ) - (b : ℂ) / (t : ℂ)) := rfl

/-- Extended Riemann zeta function $\zeta_b(s) = \frac{1}{\Gamma(s)} \int_0^\infty
\frac{t^{s-1} e^{-t - b/t}}{1 - e^{-t}}\,dt$ (`arXiv:2409.11029v1`, Eq. (8), normalized to agree
with Eq. (10) at $a = 1$ and Eq. (23)). -/
@[expose, nolint defsWithUnderscore] noncomputable def extendedRiemannZeta (b : ℝ) (s : ℂ) : ℂ :=
  (Complex.Gamma s)⁻¹ *
    ∫ t in Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ) - (b : ℂ) / (t : ℂ)) / (1 - Real.exp (-t))

/-- Definitional unfolding of `extendedRiemannZeta`. -/
theorem extendedRiemannZeta_def (b : ℝ) (s : ℂ) :
    extendedRiemannZeta b s =
      (Complex.Gamma s)⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ) - (b : ℂ) / (t : ℂ)) /
            (1 - Real.exp (-t)) := rfl

/-- Unnormalized extended Riemann zeta integral without the $1/\Gamma(s)$ prefactor. -/
@[expose, nolint defsWithUnderscore] noncomputable def rawExtendedRiemannZeta (b : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ),
    (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ) - (b : ℂ) / (t : ℂ)) / (1 - Real.exp (-t))

/-- Source-literal integrand of Eq. (7) (`\int_0^\infty t^{s-1}(1 - e^t)^{-1} e^{-t}\,dt`),
recorded to exhibit the sign and $1/\Gamma(s)$ discrepancy in Eq. (7). -/
@[expose, nolint defsWithUnderscore] noncomputable def sourceLiteralRiemannZeta (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ),
    (t : ℂ) ^ (s - 1) * ((1 - (Real.exp t : ℂ))⁻¹) * Complex.exp (-(t : ℂ))

/-- Integral representation of the Hurwitz zeta function
$\zeta(s, a) = \frac{1}{\Gamma(s)} \int_0^\infty \frac{t^{s-1} e^{-at}}{1 - e^{-t}}\,dt$
(`arXiv:2409.11029v1`, Eq. (9)). -/
@[expose, nolint defsWithUnderscore] noncomputable def hurwitzZetaIntegral (a s : ℂ) : ℂ :=
  (Complex.Gamma s)⁻¹ *
    ∫ t in Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) * Complex.exp (-a * (t : ℂ)) / (1 - Real.exp (-t))

/-- Definitional unfolding of `hurwitzZetaIntegral`. -/
theorem hurwitzZetaIntegral_def (a s : ℂ) :
    hurwitzZetaIntegral a s =
      (Complex.Gamma s)⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 1) * Complex.exp (-a * (t : ℂ)) / (1 - Real.exp (-t)) := rfl

/-- Extended Hurwitz zeta function
$\zeta_b(s, a) = \frac{1}{\Gamma(s)} \int_0^\infty \frac{t^{s-1} e^{-at}}{1 - e^{-t}} e^{-b/t}\,dt$
(`arXiv:2409.11029v1`, Eq. (10)). -/
@[expose, nolint defsWithUnderscore] noncomputable def extendedHurwitzZeta (b : ℝ) (s a : ℂ) : ℂ :=
  (Complex.Gamma s)⁻¹ *
    ∫ t in Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) * Complex.exp (-a * (t : ℂ) - (b : ℂ) / (t : ℂ)) / (1 - Real.exp (-t))

/-- Definitional unfolding of `extendedHurwitzZeta`. -/
theorem extendedHurwitzZeta_def (b : ℝ) (s a : ℂ) :
    extendedHurwitzZeta b s a =
      (Complex.Gamma s)⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 1) * Complex.exp (-a * (t : ℂ) - (b : ℂ) / (t : ℂ)) /
            (1 - Real.exp (-t)) := rfl

/-- Hurwitz–Lerch zeta function
$\Phi(z, s, a) = \frac{1}{\Gamma(s)} \int_0^\infty \frac{t^{s-1} e^{-at}}{1 - z e^{-t}}\,dt$
(`arXiv:2409.11029v1`, Eq. (11)). -/
@[expose, nolint defsWithUnderscore] noncomputable def hurwitzLerchZeta (z s a : ℂ) : ℂ :=
  (Complex.Gamma s)⁻¹ *
    ∫ t in Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) * Complex.exp (-a * (t : ℂ)) / (1 - z * Real.exp (-t))

/-- Definitional unfolding of `hurwitzLerchZeta`. -/
theorem hurwitzLerchZeta_def (z s a : ℂ) :
    hurwitzLerchZeta z s a =
      (Complex.Gamma s)⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 1) * Complex.exp (-a * (t : ℂ)) / (1 - z * Real.exp (-t)) := rfl

/-- Extended Hurwitz–Lerch zeta function
$\Phi(z, s, a; b) = \frac{1}{\Gamma(s)} \int_0^\infty
\frac{t^{s-1} e^{-at}}{1 - z e^{-t}} e^{-b/t}\,dt$ (`arXiv:2409.11029v1`, Eq. (12)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def extendedHurwitzLerchZeta (z s a : ℂ) (b : ℝ) : ℂ :=
  (Complex.Gamma s)⁻¹ *
    ∫ t in Ioi (0 : ℝ),
      (t : ℂ) ^ (s - 1) * Complex.exp (-a * (t : ℂ) - (b : ℂ) / (t : ℂ)) /
        (1 - z * Real.exp (-t))

/-- Definitional unfolding of `extendedHurwitzLerchZeta`. -/
theorem extendedHurwitzLerchZeta_def (z s a : ℂ) (b : ℝ) :
    extendedHurwitzLerchZeta z s a b =
      (Complex.Gamma s)⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 1) * Complex.exp (-a * (t : ℂ) - (b : ℂ) / (t : ℂ)) /
            (1 - z * Real.exp (-t)) := rfl

/-- The paper's scaled Dirichlet Lambda function $\Lambda(s) = 2(1 - 2^{1 - s})\zeta(s)$
(`arXiv:2409.11029v1`, Eq. (14)). -/
@[expose, nolint defsWithUnderscore] noncomputable def paperDirichletLambda (s : ℂ) : ℂ :=
  2 * (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s

/-- Definitional unfolding of `paperDirichletLambda`. -/
theorem paperDirichletLambda_def (s : ℂ) :
    paperDirichletLambda s = 2 * (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := rfl

/-- For $s \ne 1$, $\eta(s) = (1 - 2^{1 - s})\zeta(s)$ (`arXiv:2409.11029v1`, Eq. (13)). -/
theorem dirichletEta_eq_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    dirichletEta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s :=
  PaperLib.DirichletEta.dirichletEta_eq_of_ne_one hs

/-- Definitional unfolding of `DirichletLambda.dirichletLambda`. -/
theorem dirichletLambda_def (s : ℂ) :
    dirichletLambda s = (1 - (2 : ℂ) ^ (-s)) * riemannZeta s :=
  DirichletLambda.dirichletLambda_def s

/-! ### Elementary Algebraic & Hierarchical Parameter Relations -/

/-- For $s \ne 1$, the paper's $\Lambda(s)$ equals $2 \eta(s)$ (`arXiv:2409.11029v1`,
Eqs. (13)–(14)). -/
theorem paperDirichletLambda_eq_two_mul_dirichletEta {s : ℂ} (hs : s ≠ 1) :
    paperDirichletLambda s = 2 * dirichletEta s := by
  rw [paperDirichletLambda_def, dirichletEta_eq_of_ne_one hs, mul_assoc]

/-- For $s \ne 1$, the standard Dirichlet lambda function satisfies
$\zeta(s) + \eta(s) = 2 \lambda(s)$. -/
theorem riemannZeta_add_dirichletEta_eq_two_mul_dirichletLambda {s : ℂ} (hs : s ≠ 1) :
    riemannZeta s + dirichletEta s = 2 * dirichletLambda s := by
  have h2 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
  rw [dirichletEta_eq_of_ne_one hs, dirichletLambda_def, h2]
  ring

/-- At $b = 0$, the extended Hurwitz–Lerch zeta function reduces to `hurwitzLerchZeta`. -/
@[simp, grind =]
theorem extendedHurwitzLerchZeta_zero (z s a : ℂ) :
    extendedHurwitzLerchZeta z s a 0 = hurwitzLerchZeta z s a := by
  simp [extendedHurwitzLerchZeta, hurwitzLerchZeta]

/-- At $z = 1$, the extended Hurwitz–Lerch zeta function reduces to `extendedHurwitzZeta`. -/
@[simp, grind =]
theorem extendedHurwitzLerchZeta_one (s a : ℂ) (b : ℝ) :
    extendedHurwitzLerchZeta 1 s a b = extendedHurwitzZeta b s a := by
  simp [extendedHurwitzLerchZeta, extendedHurwitzZeta]

/-- At $b = 0$, the extended Hurwitz zeta function reduces to `hurwitzZetaIntegral`. -/
@[simp, grind =]
theorem extendedHurwitzZeta_zero (s a : ℂ) :
    extendedHurwitzZeta 0 s a = hurwitzZetaIntegral a s := by
  simp [extendedHurwitzZeta, hurwitzZetaIntegral]

/-- At $a = 1$, the extended Hurwitz zeta function reduces to `extendedRiemannZeta`. -/
@[simp, grind =]
theorem extendedHurwitzZeta_one (b : ℝ) (s : ℂ) :
    extendedHurwitzZeta b s 1 = extendedRiemannZeta b s := by
  simp only [extendedHurwitzZeta, extendedRiemannZeta, neg_one_mul]

/-- At $z = 1, a = 1, b = 0$, `extendedHurwitzLerchZeta` reduces to `extendedRiemannZeta 0`. -/
theorem extendedHurwitzLerchZeta_one_one_zero (s : ℂ) :
    extendedHurwitzLerchZeta 1 s 1 0 = extendedRiemannZeta 0 s := by
  rw [extendedHurwitzLerchZeta_one, extendedHurwitzZeta_one]

/-- At $b = 0$ and $\mathrm{Re}(s) > 0$, `extendedGamma 0 s` equals `Complex.Gamma s`
(`arXiv:2409.11029v1`, Eq. (1)). -/
theorem extendedGamma_zero_eq_Gamma {s : ℂ} (hs : 0 < s.re) :
    extendedGamma 0 s = Complex.Gamma s := by
  rw [extendedGamma, Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [Complex.ofReal_zero, zero_div, sub_zero, Complex.ofReal_exp, Complex.ofReal_neg,
    mul_comm]

/-- For every $b > 0$ and $m \in \mathbb{N}$, $\zeta_b(-m) = 0$ because the defining integral
converges (`integrableOn_extendedHurwitzZeta_integrand` at $a = 1$) while $1 / \Gamma(-m) = 0$
(`Complex.Gamma_neg_nat_eq_zero`). -/
theorem extendedRiemannZeta_neg_nat {b : ℝ} (_hb : 0 < b) (m : ℕ) :
    extendedRiemannZeta b (-(m : ℂ)) = 0 := by
  simp [extendedRiemannZeta, Complex.Gamma_neg_nat_eq_zero]

/-- For every $b > 0$, $q \in \mathbb{C}$ with $\mathrm{Re}(q) > 0$, and $m \in \mathbb{N}$,
$\zeta_b(-m, q) = 0$ because the defining integral converges
(`integrableOn_extendedHurwitzZeta_integrand`) while $1 / \Gamma(-m) = 0$. -/
theorem extendedHurwitzZeta_neg_nat {b : ℝ} (_hb : 0 < b) (m : ℕ) {q : ℂ} (_hq : 0 < q.re) :
    extendedHurwitzZeta b (-(m : ℂ)) q = 0 := by
  simp [extendedHurwitzZeta, Complex.Gamma_neg_nat_eq_zero]

/-- For every $z, a \in \mathbb{C}$ with $\|z\| \le 1$ and $\mathrm{Re}(a) > 0$, $b > 0$, and
$m \in \mathbb{N}$, $\Phi(z, -m, a; b) = 0$ because the defining integral converges
(`integrableOn_extendedHurwitzLerchZeta_integrand`) while $1 / \Gamma(-m) = 0$. -/
theorem extendedHurwitzLerchZeta_neg_nat {z a : ℂ} (_hz : ‖z‖ ≤ 1) (_ha : 0 < a.re)
    {b : ℝ} (_hb : 0 < b) (m : ℕ) :
    extendedHurwitzLerchZeta z (-(m : ℂ)) a b = 0 := by
  simp [extendedHurwitzLerchZeta, Complex.Gamma_neg_nat_eq_zero]

/-! ### Convergence & Mellin Integral Representations -/

private lemma integrableOn_rpow_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * Real.exp (-c * t)) (Ioi 0) := by
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hσ hc).congr_fun (fun t _ ↦ ?_)
    measurableSet_Ioi
  rw [neg_mul]

private lemma one_sub_exp_neg_ge_half_min {t : ℝ} (ht : 0 < t) :
    min (t / 2) (1 / 2) ≤ 1 - Real.exp (-t) := by
  by_cases ht1 : t ≤ 1
  · have h1 : min (t / 2) (1 / 2) = t / 2 := min_eq_left (by linarith)
    rw [h1]
    have hexp : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
      have h := Real.sum_le_exp_of_nonneg (x := t) ht.le 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat, zero_add] at h
      have hmul : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hpos : 0 < Real.exp t := Real.exp_pos t
      nlinarith [Real.exp_pos (-t)]
    nlinarith
  · push Not at ht1
    have h1 : min (t / 2) (1 / 2) = 1 / 2 := min_eq_right (by linarith)
    rw [h1]
    have hexp : Real.exp (-t) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
    have he1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith

private lemma one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-t) :=
  lt_of_lt_of_le (lt_min (half_pos ht) (one_half_pos (α := ℝ)))
    (one_sub_exp_neg_ge_half_min ht)

private lemma integrableOn_rpow_mul_exp_div_one_sub_exp {c : ℝ} (hc : 0 < c) {σ : ℝ}
    (hσ : 1 < σ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (σ - 1) * Real.exp (-c * t) / (1 - Real.exp (-t))) (Ioi 0) := by
  have h1 := (integrableOn_rpow_mul_exp_neg_mul hc (by linarith : 0 < σ - 1)).const_mul 2
  have h2 := (integrableOn_rpow_mul_exp_neg_mul hc (by linarith : 0 < σ)).const_mul 2
  refine (h1.add h2).mono' ?_ ?_
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hden_pos : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht0
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases ht1 : t ≤ 1
    · have hmin : min (t / 2) (1 / 2) = t / 2 := min_eq_left (by linarith)
      have hge : t / 2 ≤ 1 - Real.exp (-t) := hmin ▸ one_sub_exp_neg_ge_half_min ht0
      have hdiv : t ^ (σ - 1) * Real.exp (-c * t) / (1 - Real.exp (-t)) ≤
          2 * (t ^ (σ - 1 - 1) * Real.exp (-c * t)) := by
        rw [div_le_iff₀ hden_pos]
        have hrpow : t ^ (σ - 1) = t ^ (σ - 1 - 1) * t := by
          rw [← Real.rpow_add_one ht0.ne', sub_add_cancel]
        have hpos_term : 0 ≤ t ^ (σ - 1 - 1) * Real.exp (-c * t) := by positivity
        calc t ^ (σ - 1) * Real.exp (-c * t)
            = (t ^ (σ - 1 - 1) * Real.exp (-c * t)) * t := by rw [hrpow]; ring
          _ = 2 * (t ^ (σ - 1 - 1) * Real.exp (-c * t)) * (t / 2) := by ring
          _ ≤ 2 * (t ^ (σ - 1 - 1) * Real.exp (-c * t)) * (1 - Real.exp (-t)) := by gcongr
      exact hdiv.trans (le_add_of_nonneg_right (by positivity))
    · push Not at ht1
      have hmin : min (t / 2) (1 / 2) = 1 / 2 := min_eq_right (by linarith)
      have hge : 1 / 2 ≤ 1 - Real.exp (-t) := hmin ▸ one_sub_exp_neg_ge_half_min ht0
      have hdiv : t ^ (σ - 1) * Real.exp (-c * t) / (1 - Real.exp (-t)) ≤
          2 * (t ^ (σ - 1) * Real.exp (-c * t)) := by
        rw [div_le_iff₀ hden_pos]
        have hpos_term : 0 ≤ t ^ (σ - 1) * Real.exp (-c * t) := by positivity
        calc t ^ (σ - 1) * Real.exp (-c * t)
            = 2 * (t ^ (σ - 1) * Real.exp (-c * t)) * (1 / 2) := by ring
          _ ≤ 2 * (t ^ (σ - 1) * Real.exp (-c * t)) * (1 - Real.exp (-t)) := by gcongr
      exact hdiv.trans (le_add_of_nonneg_left (by positivity))

private lemma exp_neg_div_le_factorial_mul_rpow {b : ℝ} (hb : 0 < b) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-b / t) ≤ (k.factorial : ℝ) / b ^ k * t ^ k := by
  have hu : 0 ≤ b / t := div_nonneg hb.le ht.le
  have hsum := Real.sum_le_exp_of_nonneg hu (k + 1)
  have hterm : (b / t) ^ k / (k.factorial : ℝ) ≤ Real.exp (b / t) := by
    refine (Finset.single_le_sum (fun i _ ↦ ?_)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hsum
    positivity
  have hpos : 0 < Real.exp (b / t) := Real.exp_pos _
  rw [show -b / t = -(b / t) by ring, Real.exp_neg, inv_le_comm₀ hpos (by positivity)]
  have heq : ((k.factorial : ℝ) / b ^ k * t ^ k)⁻¹ = (b / t) ^ k / (k.factorial : ℝ) := by
    rw [div_pow, div_div, mul_comm (t ^ k), ← div_div, mul_inv, inv_div]
    ring
  rwa [heq]

/-- For $b > 0$ and any $s, a \in \mathbb{C}$ with $\mathrm{Re}(a) > 0$, the integrand of
$\zeta_b(s, a)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_extendedHurwitzZeta_integrand {b : ℝ} (hb : 0 < b) (s : ℂ) {a : ℂ}
    (ha : 0 < a.re) :
    IntegrableOn
      (fun t : ℝ ↦
        (t : ℂ) ^ (s - 1) * Complex.exp (-a * (t : ℂ) - (b : ℂ) / (t : ℂ)) /
          (1 - Real.exp (-t))) (Ioi 0) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 - s.re)
  obtain ⟨m, hm⟩ := exists_nat_ge (s.re - 1)
  let C : ℝ := max ((k.factorial : ℝ) / b ^ k) 1
  have hm_gt : 1 < (m : ℝ) + 2 := by linarith [m.cast_nonneg (α := ℝ)]
  have hdom : IntegrableOn
      (fun t : ℝ ↦
        C * ((t ^ ((2 : ℝ) - 1) * Real.exp (-a.re * t) / (1 - Real.exp (-t))) +
          (t ^ (((m : ℝ) + 2) - 1) * Real.exp (-a.re * t) / (1 - Real.exp (-t))))) (Ioi 0) :=
    ((integrableOn_rpow_mul_exp_div_one_sub_exp ha (by norm_num : (1 : ℝ) < 2)).add
      (integrableOn_rpow_mul_exp_div_one_sub_exp ha hm_gt)).const_mul C
  refine hdom.mono' ?_ ?_
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hden_pos : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht0
    have hnorm :
        ‖(t : ℂ) ^ (s - 1) * Complex.exp (-a * (t : ℂ) - (b : ℂ) / (t : ℂ)) /
          (1 - (Real.exp (-t) : ℂ))‖ =
          t ^ (s.re - 1) * Real.exp (-a.re * t) * Real.exp (-b / t) / (1 - Real.exp (-t)) := by
      rw [norm_div, norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp,
        show (1 - (Real.exp (-t) : ℂ)) = ((1 - Real.exp (-t) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
      have hre : (-a * (t : ℂ) - (b : ℂ) / (t : ℂ)).re = -a.re * t + (-b / t) := by
        simp [sub_eq_add_neg, div_eq_mul_inv, ht0.ne']
      rw [hre, Real.exp_add, mul_assoc]
      rfl
    rw [hnorm]
    by_cases ht1 : t ≤ 1
    · have hexp_b := exp_neg_div_le_factorial_mul_rpow hb k ht0
      have hpow : t ^ (s.re - 1) * t ^ k ≤ t ^ ((2 : ℝ) - 1) := by
        rw [← Real.rpow_natCast t k, ← Real.rpow_add ht0]
        exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
      have hC1 : (k.factorial : ℝ) / b ^ k ≤ C := le_max_left _ _
      calc t ^ (s.re - 1) * Real.exp (-a.re * t) * Real.exp (-b / t) / (1 - Real.exp (-t))
          ≤ t ^ (s.re - 1) * Real.exp (-a.re * t) * ((k.factorial : ℝ) / b ^ k * t ^ k) /
              (1 - Real.exp (-t)) := by gcongr
        _ = ((k.factorial : ℝ) / b ^ k) *
              ((t ^ (s.re - 1) * t ^ k) * Real.exp (-a.re * t) / (1 - Real.exp (-t))) := by
            ring
        _ ≤ C * (t ^ ((2 : ℝ) - 1) * Real.exp (-a.re * t) / (1 - Real.exp (-t))) := by gcongr
        _ ≤ C * ((t ^ ((2 : ℝ) - 1) * Real.exp (-a.re * t) / (1 - Real.exp (-t))) +
              (t ^ (((m : ℝ) + 2) - 1) * Real.exp (-a.re * t) / (1 - Real.exp (-t)))) := by
            gcongr
            exact le_add_of_nonneg_right (by positivity)
    · push Not at ht1
      have hexp_b : Real.exp (-b / t) ≤ 1 := Real.exp_le_one_iff.mpr (by
        rw [neg_div, Left.neg_nonpos_iff]; exact div_nonneg hb.le ht0.le)
      have hpow : t ^ (s.re - 1) ≤ t ^ (((m : ℝ) + 2) - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      have hC2 : (1 : ℝ) ≤ C := le_max_right _ _
      calc t ^ (s.re - 1) * Real.exp (-a.re * t) * Real.exp (-b / t) / (1 - Real.exp (-t))
          ≤ t ^ (s.re - 1) * Real.exp (-a.re * t) * 1 / (1 - Real.exp (-t)) := by gcongr
        _ = 1 * (t ^ (s.re - 1) * Real.exp (-a.re * t) / (1 - Real.exp (-t))) := by ring
        _ ≤ C * (t ^ (((m : ℝ) + 2) - 1) * Real.exp (-a.re * t) / (1 - Real.exp (-t))) := by
            gcongr
        _ ≤ C * ((t ^ ((2 : ℝ) - 1) * Real.exp (-a.re * t) / (1 - Real.exp (-t))) +
              (t ^ (((m : ℝ) + 2) - 1) * Real.exp (-a.re * t) / (1 - Real.exp (-t)))) := by
            gcongr
            exact le_add_of_nonneg_left (by positivity)

/-- For $b > 0$, $\|z\| \le 1$, and any $s, a \in \mathbb{C}$ with $\mathrm{Re}(a) > 0$, the
integrand of $\Phi(z, s, a; b)$ is integrable on $(0, \infty)$. -/
theorem integrableOn_extendedHurwitzLerchZeta_integrand {z a : ℂ} (hz : ‖z‖ ≤ 1)
    (ha : 0 < a.re) {b : ℝ} (hb : 0 < b) (s : ℂ) :
    IntegrableOn
      (fun t : ℝ ↦
        (t : ℂ) ^ (s - 1) * Complex.exp (-a * (t : ℂ) - (b : ℂ) / (t : ℂ)) /
          (1 - z * Real.exp (-t))) (Ioi 0) := by
  refine Integrable.mono (integrableOn_extendedHurwitzZeta_integrand hb s ha) ?_ ?_
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hden_pos : 0 < 1 - Real.exp (-t) := one_sub_exp_neg_pos ht0
    have hden_le : 1 - Real.exp (-t) ≤ ‖1 - z * (Real.exp (-t) : ℂ)‖ := by
      have hexp_nn : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
      have hnorm_ze : ‖z * (Real.exp (-t) : ℂ)‖ ≤ Real.exp (-t) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp_nn]
        exact mul_le_of_le_one_left hexp_nn hz
      have hrev : (1 : ℝ) - ‖z * (Real.exp (-t) : ℂ)‖ ≤ ‖(1 : ℂ) - z * (Real.exp (-t) : ℂ)‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) (z * (Real.exp (-t) : ℂ))
      linarith
    rw [norm_div, norm_div,
      show (1 - (Real.exp (-t) : ℂ)) = ((1 - Real.exp (-t) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hden_pos hden_le

private lemma integral_rpow_mul_exp_neg_ofReal {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(c : ℂ) * (t : ℂ))) =
      (c : ℂ) ^ (-s) * Complex.Gamma s := by
  have hm := mellin_comp_mul_left (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) s hc
  simp only [mellin, smul_eq_mul, Complex.ofReal_mul] at hm
  have h1 : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(c : ℂ) * (t : ℂ))) =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-((c : ℂ) * (t : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring_nf
  rw [h1, hm, Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

private lemma integral_cpow_mul_exp_neg_complex_Ioi {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-w * (t : ℂ))) =
      w ^ (-s) * Complex.Gamma s := by
  let U : Set ℂ := {ζ : ℂ | 0 < ζ.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h_rhs : AnalyticOnNhd ℂ (fun ζ : ℂ ↦ ζ ^ (-s) * Complex.Gamma s) U := by
    refine DifferentiableOn.analyticOnNhd (fun ζ hζ ↦ ?_) hU_open
    have hslit : ζ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hζ)
    exact ((differentiableAt_id.cpow_const hslit).mul_const _).differentiableWithinAt
  have h_lhs : AnalyticOnNhd ℂ
      (fun ζ : ℂ ↦ ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-ζ * (t : ℂ))) U := by
    refine DifferentiableOn.analyticOnNhd (fun ζ₀ hζ₀ ↦ ?_) hU_open
    let α : ℝ := ζ₀.re / 2
    have hα : 0 < α := half_pos hζ₀
    let V : Set ℂ := {ζ : ℂ | α < ζ.re}
    have hV_nhds : V ∈ 𝓝 ζ₀ :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hζ₀)
    have hF_meas : ∀ᶠ ζ in 𝓝 ζ₀, AEStronglyMeasurable
        (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-ζ * (t : ℂ)))
        (volume.restrict (Ioi (0 : ℝ))) := by
      refine Filter.Eventually.of_forall fun ζ ↦ ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_)
        measurableSet_Ioi
      exact ((Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht))).mul
        (by fun_prop)).continuousWithinAt
    have hF_int : Integrable (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-ζ₀ * (t : ℂ)))
        (volume.restrict (Ioi (0 : ℝ))) := by
      refine ((integrableOn_rpow_mul_exp_neg_mul hζ₀ hs).const_mul 1).mono'
        (hF_meas.self_of_nhds) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      rw [one_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re,
        Complex.norm_exp]
      simp
    let F' : ℂ → ℝ → ℂ := fun ζ t ↦ (t : ℂ) ^ (s - 1) * (-(t : ℂ) * Complex.exp (-ζ * (t : ℂ)))
    have hF'_meas : AEStronglyMeasurable (F' ζ₀) (volume.restrict (Ioi (0 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      exact ((Complex.continuousAt_ofReal_cpow_const t (s - 1) (Or.inr (ne_of_gt ht))).mul
        (by fun_prop)).continuousWithinAt
    have h_bound : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ ζ ∈ V,
        ‖F' ζ t‖ ≤ t ^ ((s.re + 1) - 1) * Real.exp (-α * t) := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      rw [mem_Ioi] at ht
      intro ζ hζ
      dsimp only [F']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht,
        Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_exp,
        sub_re, one_re, add_sub_cancel_right]
      have hpow : t ^ (s.re - 1) * t = t ^ s.re := by
        calc t ^ (s.re - 1) * t = t ^ (s.re - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ (s.re - 1 + 1) := (Real.rpow_add ht _ _).symm
          _ = t ^ s.re := by ring_nf
      have hre : (-ζ * (t : ℂ)).re ≤ -α * t := by
        have hζre : α < ζ.re := hζ
        simp only [neg_mul, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        nlinarith
      rw [← mul_assoc, hpow]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (Real.rpow_nonneg ht.le _)
    have h_diff : ∀ᵐ t : ℝ ∂volume.restrict (Ioi (0 : ℝ)), ∀ ζ ∈ V,
        HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-z * (t : ℂ))) (F' ζ t) ζ := by
      filter_upwards with t ζ _
      have h1 : HasDerivAt (fun z : ℂ ↦ -z * (t : ℂ)) (-(t : ℂ)) ζ := by
        simpa using (differentiableAt_id.hasDerivAt.neg.mul_const (t : ℂ))
      refine (h1.cexp.const_mul ((t : ℂ) ^ (s - 1))).congr_deriv ?_
      dsimp only [F']
      ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV_nhds hF_meas hF_int hF'_meas
      h_bound (integrableOn_rpow_mul_exp_neg_mul hα (by linarith))
      h_diff).2.differentiableAt.differentiableWithinAt
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (1 : ℂ),
      (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-ζ * (t : ℂ))) =
        ζ ^ (-s) * Complex.Gamma s := by
    have htend : Filter.Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp only [mem_compl_iff, mem_singleton_iff]
      exact_mod_cast (ne_of_gt hr)
    refine htend.frequently (Filter.Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact integral_rpow_mul_exp_neg_ofReal (zero_lt_one.trans hr) hs
  exact h_lhs.eqOn_of_preconnected_of_frequently_eq h_rhs hU_conn (by simp [U]) hfreq hw

/-- Mellin integral representation of the Hurwitz zeta function (`arXiv:2409.11029v1`, Eq. (9)):
for $\mathrm{Re}(q) > 0$ and $\mathrm{Re}(s) > 1$,
`hurwitzZetaIntegral q s = HurwitzZeta.complexHurwitzZeta s q`. -/
theorem hurwitzZetaIntegral_eq_complexHurwitzZeta {q : ℂ} (hq : 0 < q.re) {s : ℂ}
    (hs : 1 < s.re) :
    hurwitzZetaIntegral q s = HurwitzZeta.complexHurwitzZeta s q := by
  have hGamma : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  rw [hurwitzZetaIntegral, inv_mul_eq_iff_eq_mul₀ hGamma]
  let F : ℕ → ℝ → ℂ := fun n t ↦
    (t : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) + q) * (t : ℂ))
  let bound : ℕ → ℝ → ℝ := fun n t ↦ t ^ (s.re - 1) * Real.exp (-((n : ℝ) + q.re) * t)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) := fun _ ↦
    Measurable.aestronglyMeasurable (by fun_prop)
  have h_bound : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioi 0)), ‖F n t‖ ≤ bound n t := by
    intro n
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    dsimp only [F, bound]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp, Complex.sub_re,
      Complex.one_re]
    have hre : (-((n : ℂ) + q) * (t : ℂ)).re = -((n : ℝ) + q.re) * t := by
      simp [mul_re]
    rw [hre]
  have h_hasSum_bound : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      HasSum (fun n : ℕ ↦ bound n t)
        (t ^ (s.re - 1) * Real.exp (-q.re * t) / (1 - Real.exp (-t))) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hlt).mul_left
      (t ^ (s.re - 1) * Real.exp (-q.re * t))
    rw [div_eq_mul_inv]
    refine hgeom.congr_fun fun n ↦ ?_
    dsimp only [bound]
    calc t ^ (s.re - 1) * Real.exp (-((n : ℝ) + q.re) * t)
        = t ^ (s.re - 1) * Real.exp (-q.re * t + (n : ℝ) * -t) := by congr 2; ring
      _ = t ^ (s.re - 1) * (Real.exp (-q.re * t) * Real.exp ((n : ℝ) * -t)) := by
          rw [Real.exp_add]
      _ = t ^ (s.re - 1) * Real.exp (-q.re * t) * Real.exp (-t) ^ n := by
          rw [Real.exp_nat_mul, mul_assoc]
  have h_summable : ∀ᵐ t ∂(volume.restrict (Ioi 0)), Summable (fun n : ℕ ↦ bound n t) :=
    h_hasSum_bound.mono fun _ h ↦ h.summable
  have h_tsum_bound :
      (fun t : ℝ ↦ ∑' n : ℕ, bound n t) =ᵐ[volume.restrict (Ioi 0)]
        fun t : ℝ ↦ t ^ (s.re - 1) * Real.exp (-q.re * t) / (1 - Real.exp (-t)) :=
    h_hasSum_bound.mono fun _ h ↦ h.tsum_eq
  have hbound_sum : Integrable (fun t : ℝ ↦ ∑' n : ℕ, bound n t) (volume.restrict (Ioi 0)) :=
    (integrableOn_rpow_mul_exp_div_one_sub_exp hq hs).congr h_tsum_bound.symm
  have h_lim : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      HasSum (fun n : ℕ ↦ F n t)
        ((t : ℂ) ^ (s - 1) * Complex.exp (-q * (t : ℂ)) / (1 - Real.exp (-t))) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hlt : ‖(Real.exp (-t) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
      linarith
    have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left
      ((t : ℂ) ^ (s - 1) * Complex.exp (-q * (t : ℂ)))
    rw [div_eq_mul_inv]
    refine hgeom.congr_fun fun n ↦ ?_
    dsimp only [F]
    calc (t : ℂ) ^ (s - 1) * Complex.exp (-((n : ℂ) + q) * (t : ℂ))
        = (t : ℂ) ^ (s - 1) * Complex.exp (-q * (t : ℂ) + (n : ℂ) * -(t : ℂ)) := by
          congr 2; ring
      _ = (t : ℂ) ^ (s - 1) *
            (Complex.exp (-q * (t : ℂ)) * Complex.exp ((n : ℂ) * -(t : ℂ))) := by
          rw [Complex.exp_add]
      _ = (t : ℂ) ^ (s - 1) * Complex.exp (-q * (t : ℂ)) * (Real.exp (-t) : ℂ) ^ n := by
          rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.exp_nat_mul, mul_assoc]
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas h_bound
    h_summable hbound_sum h_lim
  have hhasSum_hz := (HurwitzZeta.hasSum_complexHurwitzZeta_of_one_lt_re hs q).mul_left
    (Complex.Gamma s)
  refine hdom.unique (hhasSum_hz.congr_fun fun n ↦ ?_)
  have hre : 0 < ((n : ℂ) + q).re := by
    rw [Complex.add_re, Complex.natCast_re]
    linarith [n.cast_nonneg (α := ℝ)]
  dsimp only [F]
  rw [integral_cpow_mul_exp_neg_complex_Ioi (by linarith : 0 < s.re) hre, mul_comm]

/-- Specialization of `hurwitzZetaIntegral_eq_complexHurwitzZeta` to Mathlib's `UnitAddCircle`
parameterization (`arXiv:2409.11029v1`, Eq. (9)): for $q \in (0, 1]$ and $\mathrm{Re}(s) > 1$,
`hurwitzZetaIntegral q s = HurwitzZeta.hurwitzZeta q s`. -/
theorem hurwitzZetaIntegral_eq_hurwitzZeta {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) {s : ℂ}
    (hs : 1 < s.re) :
    hurwitzZetaIntegral (q : ℂ) s = HurwitzZeta.hurwitzZeta (q : UnitAddCircle) s := by
  have hre : 0 < (q : ℂ).re := by simpa using hq.1
  have hs1 : s ≠ 1 := by
    intro h
    simp [h] at hs
  rw [hurwitzZetaIntegral_eq_complexHurwitzZeta hre hs,
    HurwitzZeta.complexHurwitzZeta_ofReal_eq_hurwitzZeta hq hs1]

/-- Mellin integral representation of the Riemann zeta function (`arXiv:2409.11029v1`, Eq. (7)):
for $\mathrm{Re}(s) > 1$,
$\zeta(s) = \frac{1}{\Gamma(s)} \int_0^\infty \frac{t^{s-1} e^{-t}}{1 - e^{-t}}\,dt$. -/
theorem riemannZeta_eq_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      (Complex.Gamma s)⁻¹ *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ)) / (1 - Real.exp (-t)) := by
  have h1 := hurwitzZetaIntegral_eq_hurwitzZeta (q := 1) ⟨zero_lt_one, le_rfl⟩ hs
  simp only [hurwitzZetaIntegral, Complex.ofReal_one, neg_one_mul, AddCircle.coe_period,
    HurwitzZeta.hurwitzZeta_zero] at h1
  exact h1.symm

/-- At $b = 0$ and $\mathrm{Re}(s) > 1$, `extendedRiemannZeta 0 s` equals `riemannZeta s`
(`arXiv:2409.11029v1`, Eq. (8)). -/
theorem extendedRiemannZeta_zero_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    extendedRiemannZeta 0 s = riemannZeta s := by
  rw [riemannZeta_eq_integral hs, extendedRiemannZeta]
  simp only [Complex.ofReal_zero, zero_div, sub_zero]

/-- Bridge between the Hurwitz–Lerch zeta function $\Phi(z, s, 1)$ (Eq. (11)) and
`Complex.polylog s z` on the open unit disc $\|z\| < 1$ for $\mathrm{Re}(s) > 0$:
$z \cdot \Phi(z, s, 1) = \mathrm{Li}_s(z)$. -/
theorem mul_hurwitzLerchZeta_one_eq_polylog {z s : ℂ} (hz : ‖z‖ < 1) (hs : 0 < s.re) :
    z * hurwitzLerchZeta z s 1 = Complex.polylog s z := by
  have hGamma : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  rw [hurwitzLerchZeta, ← mul_assoc, mul_comm z _, mul_assoc, inv_mul_eq_iff_eq_mul₀ hGamma]
  let F : ℕ → ℝ → ℂ := fun n t ↦
    z ^ (n + 1) * ((t : ℂ) ^ (s - 1) * Complex.exp (-((n + 1 : ℝ) : ℂ) * (t : ℂ)))
  let bound : ℕ → ℝ → ℝ := fun n t ↦ ‖z‖ ^ (n + 1) * (t ^ (s.re - 1) * Real.exp (-t))
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) := fun _ ↦
    Measurable.aestronglyMeasurable (by fun_prop)
  have h_bound : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioi 0)), ‖F n t‖ ≤ bound n t := by
    intro n
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    dsimp only [F, bound]
    rw [norm_mul, norm_pow, norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp,
      Complex.sub_re, Complex.one_re]
    have hre : (-((n + 1 : ℝ) : ℂ) * (t : ℂ)).re = -(n + 1 : ℝ) * t := by simp
    rw [hre]
    have hexp_le : Real.exp (-(n + 1 : ℝ) * t) ≤ Real.exp (-t) :=
      Real.exp_le_exp.mpr (by nlinarith [n.cast_nonneg (α := ℝ)])
    gcongr
  have h_hasSum_bound : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      HasSum (fun n : ℕ ↦ bound n t) (‖z‖ / (1 - ‖z‖) * (t ^ (s.re - 1) * Real.exp (-t))) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hgeom := (hasSum_geometric_of_lt_one (norm_nonneg z) hz).mul_left
      (‖z‖ * (t ^ (s.re - 1) * Real.exp (-t)))
    convert hgeom.congr_fun fun n ↦ ?_ using 1
    · rw [div_eq_mul_inv]; ring
    · dsimp only [bound]; rw [pow_succ']; ring
  have h_summable : ∀ᵐ t ∂(volume.restrict (Ioi 0)), Summable (fun n : ℕ ↦ bound n t) :=
    h_hasSum_bound.mono fun _ h ↦ h.summable
  have h_tsum_bound :
      (fun t : ℝ ↦ ∑' n : ℕ, bound n t) =ᵐ[volume.restrict (Ioi 0)]
        fun t : ℝ ↦ ‖z‖ / (1 - ‖z‖) * (t ^ (s.re - 1) * Real.exp (-t)) :=
    h_hasSum_bound.mono fun _ h ↦ h.tsum_eq
  have hbound_sum : Integrable (fun t : ℝ ↦ ∑' n : ℕ, bound n t) (volume.restrict (Ioi 0)) := by
    have h0 := (integrableOn_rpow_mul_exp_neg_mul zero_lt_one hs).const_mul (‖z‖ / (1 - ‖z‖))
    have h1 : Integrable (fun t : ℝ ↦ ‖z‖ / (1 - ‖z‖) * (t ^ (s.re - 1) * Real.exp (-t)))
        (volume.restrict (Ioi 0)) := by
      simpa only [neg_one_mul] using h0
    exact h1.congr h_tsum_bound.symm
  have h_lim : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      HasSum (fun n : ℕ ↦ F n t)
        (z * ((t : ℂ) ^ (s - 1) * Complex.exp (-1 * (t : ℂ)) / (1 - z * Real.exp (-t)))) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hlt : ‖z * (Real.exp (-t) : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc ‖z‖ * Real.exp (-t) ≤ ‖z‖ * 1 := by gcongr
        _ < 1 := by linarith
    have hgeom := (hasSum_geometric_of_norm_lt_one hlt).mul_left
      (z * ((t : ℂ) ^ (s - 1) * Complex.exp (-1 * (t : ℂ))))
    convert hgeom.congr_fun fun n ↦ ?_ using 1
    · rw [div_eq_mul_inv]; ring
    · dsimp only [F]
      calc z ^ (n + 1) * ((t : ℂ) ^ (s - 1) * Complex.exp (-((n + 1 : ℝ) : ℂ) * (t : ℂ)))
          = (z * z ^ n) *
              ((t : ℂ) ^ (s - 1) * Complex.exp (-1 * (t : ℂ) + (n : ℂ) * -(t : ℂ))) := by
            rw [pow_succ']; congr 3; push_cast; ring
        _ = (z * z ^ n) * ((t : ℂ) ^ (s - 1) *
              (Complex.exp (-1 * (t : ℂ)) * (Real.exp (-t) : ℂ) ^ n)) := by
            rw [Complex.exp_add, Complex.ofReal_exp, Complex.ofReal_neg, Complex.exp_nat_mul]
        _ = z * ((t : ℂ) ^ (s - 1) * Complex.exp (-1 * (t : ℂ))) *
              (z * (Real.exp (-t) : ℂ)) ^ n := by
            rw [mul_pow]; ring
  have hdom := MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas h_bound
    h_summable hbound_sum h_lim
  rw [MeasureTheory.integral_const_mul] at hdom
  have hhasSum_pl := (Complex.hasSum_polylog s hz).mul_left (Complex.Gamma s)
  refine hdom.unique (hhasSum_pl.congr_fun fun n ↦ ?_)
  have hcn : 0 < (n + 1 : ℝ) := by positivity
  dsimp only [F]
  rw [MeasureTheory.integral_const_mul, integral_rpow_mul_exp_neg_ofReal hcn hs]
  have hcp : (((n + 1 : ℝ) : ℂ) ^ (-s)) = (1 / ((n + 1 : ℂ) ^ s)) := by
    rw [one_div, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.cpow_neg]
  rw [hcp]
  ring

end Papers.arxiv_2409_11029
