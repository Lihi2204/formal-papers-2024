module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Quasi-exactly solvable
   potentials in Wigner-Dunkl quantum mechanics", arXiv:2401.04586 (v1),
   https://arxiv.org/abs/2401.04586. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.DunklOperator
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.GeneralizedHermite
public import Papers.arxiv_2401_04586.PlanarDunklPolar
public import Papers.arxiv_2401_04586.RadialOscillatorQES

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Exactly and Quasi-Exactly Solvable 1D Dunkl Oscillators

Formalizes Section 2 of Quesne (2024), `arXiv:2401.04586v1`
(`main.tex` lines 69–168, Eqs. (1)–(3), (9)–(13)), under
standard Lean axioms:
* The reflection `reflection1D`, Dunkl harmonic oscillator `lineDunklOscHam` (Eq. (1)),
  generalized Hermite eigenfunctions, Laguerre bridges, radial similarity on `(0, ∞)`, global
  eigenvalue equation (Eq. (3)), and weighted `L²(ℝ, |x|^(2μ) dx)` orthogonality.
* The QES 1D Dunkl oscillator `lineDunklQESHam` (Eq. (9)), extended Dunkl derivative `extDunklOp`,
  and exact operator equivalence `lineDunklQESHam_eq_ext` (Eq. (10)) for `C²` functions on `ℝ`.
* The QES ansatz `lineDunklQESAnsatz`, polynomial operator bridge, existence of `n + 1` strictly
  ordered nodal eigenstates (`exists_lineDunklQES_eigenstates`), global weighted `L²`
  orthogonality within and across parity sectors, parity-sector ground-state minimality, and
  explicit `n = 0` (repaired Eq. (11) with factor `b`) and `n = 1` (Eqs. (12)–(13)) solutions.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_04586

open Filter MeasureTheory Polynomial Set
open scoped ContDiff Topology

/-! ### Section 1: 1D Reflection and Dunkl Oscillator Hamiltonian (Eqs. (1)–(2)) -/

/-- One-dimensional reflection operator `R f(x) = f(-x)`. -/
def reflection1D (f : ℝ → ℝ) (x : ℝ) : ℝ := f (-x)
/-- Definitional expansion of `reflection1D`. -/
theorem reflection1D_def (f : ℝ → ℝ) : reflection1D f = fun x ↦ f (-x) := by rfl
/-- Pointwise evaluation of `reflection1D`. -/
@[simp, grind =] theorem reflection1D_apply (f : ℝ → ℝ) (x : ℝ) :
    reflection1D f x = f (-x) := by rfl

/-- Involution property of `reflection1D`. -/
theorem reflection1D_reflection1D (f : ℝ → ℝ) (x : ℝ) :
    reflection1D (reflection1D f) x = f x := by simp [reflection1D_apply]

private lemma deriv_comp_neg_eq (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun t ↦ f (-t)) x = -deriv f (-x) := by
  by_cases h : DifferentiableAt ℝ f (-x)
  · exact (h.hasDerivAt.comp x (hasDerivAt_neg x)).deriv.trans (by ring)
  · have hn : ¬DifferentiableAt ℝ (fun t ↦ f (-t)) x := fun hd ↦ h <| by
      have hc := (by simpa only [neg_neg] using hd :
        DifferentiableAt ℝ (fun t ↦ f (-t)) (-(-x))).comp (-x) differentiableAt_id.neg
      simpa only [Function.comp_def, neg_neg] using hc
    rw [deriv_zero_of_not_differentiableAt h, deriv_zero_of_not_differentiableAt hn, neg_zero]

/-- Anticommutation `D_μ (R f) x = -D_μ f (-x)` of the 1D Dunkl derivative and reflection. -/
theorem dunklAnalyticOp_anticomm_reflection (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    dunklAnalyticOp μ (reflection1D f) x = -dunklAnalyticOp μ f (-x) := by
  by_cases hx : x = 0
  · subst hx
    rw [dunklAnalyticOp_zero_at, neg_zero, dunklAnalyticOp_zero_at, reflection1D_def,
      deriv_comp_neg_eq]
    simp only [neg_zero]; ring
  · rw [dunklAnalyticOp_of_ne_zero μ _ hx, dunklAnalyticOp_of_ne_zero μ _ (neg_ne_zero.mpr hx),
      reflection1D_def]
    dsimp only; rw [deriv_comp_neg_eq, neg_neg]; ring

/-- The 1D Dunkl harmonic oscillator Hamiltonian `H_μ = 1/2 (-D_μ^2 + x^2)` (Eq. (1)). -/
def lineDunklOscHam (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-dunklAnalyticOp μ (dunklAnalyticOp μ f) x + x ^ 2 * f x)
/-- Definitional expansion of `lineDunklOscHam`. -/
theorem lineDunklOscHam_def (μ : ℝ) (f : ℝ → ℝ) :
    lineDunklOscHam μ f =
      fun x ↦ (1 / 2 : ℝ) * (-dunklAnalyticOp μ (dunklAnalyticOp μ f) x + x ^ 2 * f x) := by rfl
/-- Pointwise evaluation of `lineDunklOscHam`. -/
@[simp, grind =] theorem lineDunklOscHam_apply (μ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    lineDunklOscHam μ f x =
      (2⁻¹ : ℝ) * (-dunklAnalyticOp μ (dunklAnalyticOp μ f) x + x ^ 2 * f x) := by
  simp [lineDunklOscHam_def]

/-- Second-order diff-difference expansion of `lineDunklOscHam` away from `0` (Eq. (1)). -/
theorem lineDunklOscHam_eq_diff_of_ne_zero (μ : ℝ) {f : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hf : ContDiffAt ℝ 2 f x) (hfn : DifferentiableAt ℝ f (-x)) :
    lineDunklOscHam μ f x = (1 / 2 : ℝ) * (-deriv (deriv f) x - (2 * μ / x) * deriv f x +
      (μ / x ^ 2) * (f x - reflection1D f x) + x ^ 2 * f x) := by
  rw [lineDunklOscHam_def]; dsimp only
  rw [dunklAnalyticOp_sq_of_ne_zero μ hx hf hfn, reflection1D_apply]; ring

/-! ### Section 2: Exactly Solvable 1D Dunkl Oscillator (Eq. (3) and Similarity) -/

/-- Eigenfunctions `ψ^{(μ)}_m(x) = exp (-1/2 x^2) H^{(μ)}_m(x)` of `lineDunklOscHam` (Eq. (3)). -/
def lineDunklOscEigenfun (μ : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * x ^ 2) * (Polynomial.genHermite ℝ μ m).eval x
/-- Definitional expansion of `lineDunklOscEigenfun`. -/
theorem lineDunklOscEigenfun_def (μ : ℝ) (m : ℕ) :
    lineDunklOscEigenfun μ m =
      fun x ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2) * (Polynomial.genHermite ℝ μ m).eval x := by rfl
/-- Pointwise evaluation of `lineDunklOscEigenfun`. -/
@[simp, grind =] theorem lineDunklOscEigenfun_apply (μ : ℝ) (m : ℕ) (x : ℝ) :
    lineDunklOscEigenfun μ m x =
      Real.exp (-(2⁻¹ * x ^ 2)) * (Polynomial.genHermite ℝ μ m).eval x := by
  simp [lineDunklOscEigenfun_def]

/-- Energy eigenvalues `2k + ε + μ + 1/2` of the 1D Dunkl harmonic oscillator (Eq. (3)). -/
def lineDunklOscEnergy (μ : ℝ) (k ε : ℕ) : ℝ := 2 * (k : ℝ) + (ε : ℝ) + μ + 1 / 2
/-- Definitional expansion of `lineDunklOscEnergy`. -/
theorem lineDunklOscEnergy_def (μ : ℝ) (k ε : ℕ) :
    lineDunklOscEnergy μ k ε = 2 * (k : ℝ) + (ε : ℝ) + μ + 1 / 2 := by rfl
/-- Pointwise evaluation of `lineDunklOscEnergy`. -/
@[simp, grind =] theorem lineDunklOscEnergy_apply (μ : ℝ) (k ε : ℕ) :
    lineDunklOscEnergy μ k ε = 2 * (k : ℝ) + (ε : ℝ) + μ + 2⁻¹ := by
  simp [lineDunklOscEnergy_def]

/-- Parity of `lineDunklOscEigenfun μ m` under reflection `x ↦ -x`. -/
theorem lineDunklOscEigenfun_reflect (μ : ℝ) (m : ℕ) (x : ℝ) :
    reflection1D (lineDunklOscEigenfun μ m) x = (-1 : ℝ) ^ m * lineDunklOscEigenfun μ m x := by
  simp only [reflection1D_apply, lineDunklOscEigenfun_apply, neg_sq, eval_neg_genHermite]; ring

private lemma contDiff_poly_eval (q : ℝ[X]) : ContDiff ℝ ⊤ (fun x : ℝ ↦ q.eval x) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simpa only [eval_add] using hp₁.add hp₂
  | monomial m c =>
    simp only [eval_monomial]
    exact contDiff_const.mul (contDiff_id.pow m)

private lemma dunklAnalyticOp_mul_even_poly (μ : ℝ) {w : ℝ → ℝ} (hw_even : ∀ t, w (-t) = w t)
    {u : ℝ[X]} (hw_d : ∀ t, HasDerivAt w (u.eval t * w t) t) (r : ℝ[X]) (t : ℝ) :
    dunklAnalyticOp μ (fun s ↦ w s * r.eval s) t = w t * (u * r + dunklOp μ r).eval t := by
  have hm := dunklAnalyticOp_mul_even μ hw_even (hw_d t).differentiableAt r.differentiableAt
  rw [hm, ← eval_dunklOp_eq_dunklAnalyticOp μ r t, (hw_d t).deriv]
  simp only [eval_add, eval_mul]; ring

/-- Smoothness (`C^∞`) of `lineDunklOscEigenfun μ m` on `ℝ`. -/
theorem contDiff_lineDunklOscEigenfun (μ : ℝ) (m : ℕ) :
    ContDiff ℝ ⊤ (lineDunklOscEigenfun μ m) :=
  ((contDiff_const.mul (contDiff_id.pow 2)).exp).mul
    (contDiff_poly_eval (Polynomial.genHermite ℝ μ m))

private lemma real_half_add_nat_ne_zero {μ : ℝ} (hμ : -1 / 2 < μ) (k : ℕ) :
    μ + 2⁻¹ + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Generalized Laguerre representation for even `lineDunklOscEigenfun` when `-1/2 < μ`. -/
theorem lineDunklOscEigenfun_two_mul_eq_genLaguerre {μ : ℝ} (hμ : -1 / 2 < μ) (m : ℕ) (x : ℝ) :
    lineDunklOscEigenfun μ (2 * m) x =
      ((-1 : ℝ) ^ m * (Nat.factorial (2 * m) : ℝ) / (ascPochhammer ℝ m).eval (μ + 1 / 2)) *
        Real.exp (-(1 / 2 : ℝ) * x ^ 2) *
        (Polynomial.genLaguerre ℝ (μ - 1 / 2) m).eval (x ^ 2) := by
  rw [lineDunklOscEigenfun_def]; dsimp only
  rw [Polynomial.genHermite_two_mul_eq_genLaguerre ℝ (fun k _ ↦ real_half_add_nat_ne_zero hμ k)]
  simp only [eval_mul, eval_C, eval_comp, eval_pow, eval_X, one_div]; ring

/-- Generalized Laguerre representation for odd `lineDunklOscEigenfun` when `-1/2 < μ`. -/
theorem lineDunklOscEigenfun_two_mul_add_one_eq_genLaguerre {μ : ℝ} (hμ : -1 / 2 < μ) (m : ℕ)
    (x : ℝ) :
    lineDunklOscEigenfun μ (2 * m + 1) x =
      ((-1 : ℝ) ^ m * (Nat.factorial (2 * m + 1) : ℝ) /
        (ascPochhammer ℝ (m + 1)).eval (μ + 1 / 2)) *
        Real.exp (-(1 / 2 : ℝ) * x ^ 2) * x *
        (Polynomial.genLaguerre ℝ (μ + 1 / 2) m).eval (x ^ 2) := by
  rw [lineDunklOscEigenfun_def]; dsimp only
  rw [Polynomial.genHermite_two_mul_add_one_eq_genLaguerre ℝ
    (fun k _ ↦ real_half_add_nat_ne_zero hμ k)]
  simp only [eval_mul, eval_C, eval_comp, eval_pow, eval_X, one_div]; ring

/-- Similarity relation connecting `lineDunklOscEigenfun` to `radialOscEigenfun` on `(0, ∞)`
via `l = μ - 1 + ε` and multiplication by `x ^ (-μ)`. -/
theorem lineDunklOscEigenfun_eq_radialOscEigenfun {μ : ℝ} (hμ : -1 / 2 < μ) (k : ℕ) {ε : ℕ}
    (hε : ε = 0 ∨ ε = 1) {x : ℝ} (hx : 0 < x) :
    lineDunklOscEigenfun μ (2 * k + ε) x =
      ((-1 : ℝ) ^ k * (Nat.factorial (2 * k + ε) : ℝ) /
        (ascPochhammer ℝ (k + ε)).eval (μ + 1 / 2)) *
        (x ^ (-μ) * radialOscEigenfun (μ - 1 + (ε : ℝ)) k x) := by
  rcases hε with rfl | rfl
  · rw [add_zero, add_zero, lineDunklOscEigenfun_two_mul_eq_genLaguerre hμ, radialOscEigenfun_def,
      Nat.cast_zero, add_zero, show μ - 1 + 1 = μ by ring, show μ - 1 + 1 / 2 = μ - 1 / 2 by ring]
    have hrpow : x ^ (-μ) * x ^ μ = 1 := by
      rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
    dsimp only; linear_combination -((-1 : ℝ) ^ k * (Nat.factorial (2 * k) : ℝ) /
      (ascPochhammer ℝ k).eval (μ + 1 / 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) *
      (Polynomial.genLaguerre ℝ (μ - 1 / 2) k).eval (x ^ 2)) * hrpow
  · rw [lineDunklOscEigenfun_two_mul_add_one_eq_genLaguerre hμ, radialOscEigenfun_def,
      Nat.cast_one, show μ - 1 + 1 + 1 = μ + 1 by ring,
      show μ - 1 + 1 + 1 / 2 = μ + 1 / 2 by ring]
    have hrpow : x ^ (-μ) * x ^ (μ + 1) = x := by
      rw [← Real.rpow_add hx, show -μ + (μ + 1) = 1 by ring, Real.rpow_one]
    dsimp only; linear_combination -((-1 : ℝ) ^ k * (Nat.factorial (2 * k + 1) : ℝ) /
      (ascPochhammer ℝ (k + 1)).eval (μ + 1 / 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) *
      (Polynomial.genLaguerre ℝ (μ + 1 / 2) k).eval (x ^ 2)) * hrpow

private lemma dunklAnalyticOp_sq_similarity_of_parity (μ : ℝ) {ε : ℕ} (hε : ε = 0 ∨ ε = 1)
    {f φ : ℝ → ℝ} (hf_par : ∀ t, f (-t) = (-1 : ℝ) ^ ε * f t)
    (hf_eq : ∀ r > 0, f r = r ^ (-μ) * φ r) {x : ℝ} (hx : 0 < x) (hφ : ContDiffAt ℝ 2 φ x) :
    -dunklAnalyticOp μ (dunklAnalyticOp μ f) x = x ^ (-μ) *
      (-deriv (deriv φ) x + ((μ - 1 + (ε : ℝ)) * (μ - 1 + (ε : ℝ) + 1) / x ^ 2) * φ x) := by
  have hev : f =ᶠ[𝓝 x] fun r ↦ r ^ (-μ) * φ r :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hx) hf_eq
  have hx_ne : x ≠ 0 := hx.ne'
  have hp : ∀ r, 0 < r → HasDerivAt (fun t : ℝ ↦ t ^ (-μ)) (-μ * r ^ (-μ - 1)) r := fun _ hr ↦
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hp2 : HasDerivAt (fun r : ℝ ↦ -μ * r ^ (-μ - 1)) (-μ * (-μ - 1) * x ^ (-μ - 2)) x :=
    ((Real.hasDerivAt_rpow_const (x := x) (p := -μ - 1) (Or.inl hx_ne)).const_mul
      (-μ)).congr_deriv (by rw [show -μ - 1 - 1 = -μ - 2 by ring]; ring)
  have hφ1 := (hφ.differentiableAt (by norm_num)).hasDerivAt
  have hφ2 := ((hφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hcd_pow : ContDiffAt ℝ 2 (fun r : ℝ ↦ r ^ (-μ)) x :=
    (contDiffOn_id.rpow_const_of_ne fun _ (hr : 0 < _) ↦ hr.ne').contDiffAt
      (isOpen_Ioi.mem_nhds hx)
  have hf_cd : ContDiffAt ℝ 2 f x := (hcd_pow.mul hφ).congr_of_eventuallyEq hev
  have hcomp : DifferentiableAt ℝ (fun t ↦ (-1 : ℝ) ^ ε * f (-t)) (-x) :=
    ((by simpa only [neg_neg] using hf_cd.differentiableAt (by norm_num) :
      DifferentiableAt ℝ f (-(-x))).comp (-x) differentiableAt_id.neg).const_mul ((-1 : ℝ) ^ ε)
  have hf_neg : DifferentiableAt ℝ f (-x) := hcomp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [← hf_par (-t), neg_neg])
  have hev_d : deriv f =ᶠ[𝓝 x] (fun r ↦ -μ * r ^ (-μ - 1)) * φ + (fun t ↦ t ^ (-μ)) * deriv φ :=
    by filter_upwards [Ioi_mem_nhds hx, hφ.eventually (by norm_num)] with r hr hφr
       have hev_r : f =ᶠ[𝓝 r] fun t ↦ t ^ (-μ) * φ t :=
         Filter.mem_of_superset (isOpen_Ioi.mem_nhds hr) hf_eq
       rw [hev_r.deriv_eq]
       exact ((hp r hr).mul (hφr.differentiableAt (by norm_num)).hasDerivAt).deriv
  have h1 : x ^ (-μ - 1) = x ^ (-μ) / x := by rw [Real.rpow_sub hx, Real.rpow_one]
  have h2 : x ^ (-μ - 2) = x ^ (-μ) / x ^ 2 := by rw [Real.rpow_sub hx]; norm_num
  have hd1 : deriv f x = -μ * x ^ (-μ - 1) * φ x + x ^ (-μ) * deriv φ x := by
    rw [hev.deriv_eq]; exact ((hp x hx).mul hφ1).deriv
  have hd2 : deriv (deriv f) x = (-μ * (-μ - 1) * x ^ (-μ - 2) * φ x +
      -μ * x ^ (-μ - 1) * deriv φ x) + (-μ * x ^ (-μ - 1) * deriv φ x +
      x ^ (-μ) * deriv (deriv φ) x) := by
    rw [hev_d.deriv_eq]; exact ((hp2.mul hφ1).add ((hp x hx).mul hφ2)).deriv
  rw [dunklAnalyticOp_sq_of_ne_zero μ hx_ne hf_cd hf_neg, hd2, hd1, hf_par x, hf_eq x hx, h1, h2]
  rcases hε with rfl | rfl <;> field_simp [hx_ne] <;> ring

/-- Operator similarity for `lineDunklOscHam` on `(0, ∞)` (Eqs. (1)–(4)). -/
theorem lineDunklOscHam_eq_radialOscHam_of_parity (μ : ℝ) {ε : ℕ} (hε : ε = 0 ∨ ε = 1)
    {f φ : ℝ → ℝ} (hf_par : ∀ t, f (-t) = (-1 : ℝ) ^ ε * f t)
    (hf_eq : ∀ r > 0, f r = r ^ (-μ) * φ r) {x : ℝ} (hx : 0 < x) (hφ : ContDiffAt ℝ 2 φ x) :
    lineDunklOscHam μ f x = (1 / 2 : ℝ) * x ^ (-μ) * radialOscHam (μ - 1 + (ε : ℝ)) φ x := by
  rw [lineDunklOscHam_def, radialOscHam_apply]; dsimp only
  rw [dunklAnalyticOp_sq_similarity_of_parity μ hε hf_par hf_eq hx hφ, hf_eq x hx]; ring

/-- Global 1D Dunkl harmonic oscillator Schrödinger equation for all `x : ℝ` (Eq. (3)). -/
theorem lineDunklOscHam_eigenfun {μ : ℝ} (hμ : -1 / 2 < μ) (k : ℕ) {ε : ℕ}
    (hε : ε = 0 ∨ ε = 1) (x : ℝ) :
    lineDunklOscHam μ (lineDunklOscEigenfun μ (2 * k + ε)) x =
      lineDunklOscEnergy μ k ε * lineDunklOscEigenfun μ (2 * k + ε) x := by
  let m := 2 * k + ε; let p : ℝ[X] := Polynomial.genHermite ℝ μ m
  let w : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  have hw_even : ∀ t, w (-t) = w t := fun t ↦ by simp [w]
  have hw_d : ∀ t, HasDerivAt w ((-X : ℝ[X]).eval t * w t) t := fun t ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * s ^ 2) (-t) t :=
      ((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
    simpa [w, mul_comm] using h0.exp
  let q : ℝ[X] := -X * p + dunklOp μ p
  have h1 : dunklAnalyticOp μ (lineDunklOscEigenfun μ m) = fun t ↦ w t * q.eval t :=
    funext fun t ↦ by
      rw [lineDunklOscEigenfun_def]
      exact dunklAnalyticOp_mul_even_poly μ hw_even hw_d p t
  have h2 : dunklAnalyticOp μ (dunklAnalyticOp μ (lineDunklOscEigenfun μ m)) x =
      w x * (-X * q + dunklOp μ q).eval x := by
    rw [h1]; exact dunklAnalyticOp_mul_even_poly μ hw_even hw_d q x
  have heig := Polynomial.dunklOp_sq_sub_two_X_mul_dunklOp_genHermite ℝ (μ := μ) (n := m)
    (fun j _ ↦ real_half_add_nat_ne_zero hμ j)
  have hXmul : dunklOp μ (X * p) = p + X * dunklOp μ p + C (2 * μ * (-1 : ℝ) ^ m) * p := by
    rw [Polynomial.dunklOp_X_mul, Polynomial.genHermite_comp_neg_X ℝ μ m, ← mul_assoc, ← C_mul]
  have hq_eq : -X * q + dunklOp μ q =
      X ^ 2 * p - C (2 * dunklGamma μ m + 1 + 2 * μ * (-1 : ℝ) ^ m) * p := by
    dsimp only [q]
    rw [show -X * p + dunklOp μ p = -(X * p) + dunklOp μ p by ring, dunklOp_add, dunklOp_neg,
      hXmul]
    simp only [map_add, map_mul, map_one, map_ofNat] at heig ⊢; linear_combination heig
  rw [lineDunklOscHam_def]; dsimp only
  rw [h2, hq_eq, lineDunklOscEigenfun_def]; dsimp only [m, p, w]
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  rcases hε with rfl | rfl
  · rw [add_zero, dunklGamma_two_mul, show (-1 : ℝ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num,
      lineDunklOscEnergy_def, Nat.cast_zero]; ring
  · rw [dunklGamma_two_mul_add_one,
      show (-1 : ℝ) ^ (2 * k + 1) = -1 by rw [pow_add, pow_mul]; norm_num,
      lineDunklOscEnergy_def, Nat.cast_one]; ring

private lemma lineDunklOscEigenfun_mul_weight_eq (μ : ℝ) (j n : ℕ) (x : ℝ) :
    |x| ^ (2 * μ) * (lineDunklOscEigenfun μ j x * lineDunklOscEigenfun μ n x) =
      (Polynomial.genHermite ℝ μ j).eval x * (Polynomial.genHermite ℝ μ n).eval x *
        genHermiteWeight μ x := by
  simp only [lineDunklOscEigenfun_def, Polynomial.genHermiteWeight_def]
  rw [show Real.exp (-(x ^ 2)) =
    Real.exp (-(1 / 2 : ℝ) * x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) by
      rw [← Real.exp_add]; congr 1; ring]; ring

/-- Global weighted `L²(ℝ, |x|^(2μ) dx)` integrability of products of `lineDunklOscEigenfun`
for `-1/2 < μ`. -/
theorem integrable_lineDunklOscEigenfun_mul {μ : ℝ} (hμ : -1 / 2 < μ) (j n : ℕ) :
    Integrable (fun x : ℝ ↦
      |x| ^ (2 * μ) * (lineDunklOscEigenfun μ j x * lineDunklOscEigenfun μ n x)) := by
  refine (Polynomial.integrable_poly_mul_genHermiteWeight hμ
    (Polynomial.genHermite ℝ μ j * Polynomial.genHermite ℝ μ n)).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [lineDunklOscEigenfun_mul_weight_eq, eval_mul]

/-- Weighted `L²(ℝ, |x|^(2μ) dx)` inner product of `lineDunklOscEigenfun` for `-1/2 < μ`. -/
theorem integral_lineDunklOscEigenfun_mul {μ : ℝ} (hμ : -1 / 2 < μ) (j n : ℕ) :
    ∫ x : ℝ, |x| ^ (2 * μ) * (lineDunklOscEigenfun μ j x * lineDunklOscEigenfun μ n x) =
      if j = n then genHermiteNormSq μ n else 0 := by
  rw [show (fun x : ℝ ↦ |x| ^ (2 * μ) *
      (lineDunklOscEigenfun μ j x * lineDunklOscEigenfun μ n x)) = _ from
      funext (lineDunklOscEigenfun_mul_weight_eq μ j n),
    Polynomial.integral_genHermite_mul hμ j n]

/-- Weighted `L²(ℝ, |x|^(2μ) dx)` orthogonality of distinct `lineDunklOscEigenfun`
for `-1/2 < μ`. -/
theorem integral_lineDunklOscEigenfun_mul_eq_zero {μ : ℝ} (hμ : -1 / 2 < μ) {j n : ℕ}
    (hjn : j ≠ n) :
    ∫ x : ℝ, |x| ^ (2 * μ) * (lineDunklOscEigenfun μ j x * lineDunklOscEigenfun μ n x) = 0 := by
  simpa [hjn] using integral_lineDunklOscEigenfun_mul hμ j n

/-! ### Section 3: QES 1D Dunkl Oscillator and Extended Dunkl Derivative (Eqs. (9)–(10)) -/

/-- QES 1D Dunkl oscillator Hamiltonian `H^{(n)}_{a,b,μ}` (Eq. (9)). -/
def lineDunklQESHam (a b μ : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-dunklAnalyticOp μ (dunklAnalyticOp μ f) x + a ^ 2 * x ^ 6 * f x +
    2 * a * b * x ^ 4 * f x + (b ^ 2 - (2 * μ + 4 + 4 * (n : ℝ)) * a) * x ^ 2 * f x +
    a * x ^ 2 * reflection1D f x)
/-- Definitional expansion of `lineDunklQESHam`. -/
theorem lineDunklQESHam_def (a b μ : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    lineDunklQESHam a b μ n f = fun x ↦
      (1 / 2 : ℝ) * (-dunklAnalyticOp μ (dunklAnalyticOp μ f) x + a ^ 2 * x ^ 6 * f x +
        2 * a * b * x ^ 4 * f x + (b ^ 2 - (2 * μ + 4 + 4 * (n : ℝ)) * a) * x ^ 2 * f x +
        a * x ^ 2 * reflection1D f x) := by rfl
/-- Pointwise evaluation of `lineDunklQESHam`. -/
@[simp, grind =] theorem lineDunklQESHam_apply (a b μ : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    lineDunklQESHam a b μ n f x =
      (2⁻¹ : ℝ) * (-dunklAnalyticOp μ (dunklAnalyticOp μ f) x + a ^ 2 * x ^ 6 * f x +
        2 * a * b * x ^ 4 * f x + (b ^ 2 - (2 * μ + 4 + 4 * (n : ℝ)) * a) * x ^ 2 * f x +
        a * x ^ 2 * f (-x)) := by
  simp [lineDunklQESHam_def]

/-- Extended Dunkl derivative `\hat{D}_{μ,a} = D_μ - 1/3 a x^3 R` (Eq. (10)). -/
def extDunklOp (μ a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  dunklAnalyticOp μ f x - (1 / 3 : ℝ) * a * x ^ 3 * reflection1D f x
/-- Definitional expansion of `extDunklOp`. -/
theorem extDunklOp_def (μ a : ℝ) (f : ℝ → ℝ) :
    extDunklOp μ a f =
      fun x ↦ dunklAnalyticOp μ f x - (1 / 3 : ℝ) * a * x ^ 3 * reflection1D f x := by rfl
/-- Pointwise evaluation of `extDunklOp`. -/
@[simp, grind =] theorem extDunklOp_apply (μ a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    extDunklOp μ a f x = dunklAnalyticOp μ f x - (3⁻¹ : ℝ) * a * x ^ 3 * f (-x) := by
  simp [extDunklOp_def]

/-- Extended-derivative form of the QES 1D Dunkl oscillator Hamiltonian (Eq. (10)). -/
def lineDunklQESHamExt (a b μ : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-extDunklOp μ a (extDunklOp μ a f) x + (8 / 9 : ℝ) * a ^ 2 * x ^ 6 * f x +
    2 * a * b * x ^ 4 * f x + (b ^ 2 - (8 / 3 * μ + 4 + 4 * (n : ℝ)) * a) * x ^ 2 * f x)
/-- Definitional expansion of `lineDunklQESHamExt`. -/
theorem lineDunklQESHamExt_def (a b μ : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    lineDunklQESHamExt a b μ n f = fun x ↦
      (1 / 2 : ℝ) * (-extDunklOp μ a (extDunklOp μ a f) x + (8 / 9 : ℝ) * a ^ 2 * x ^ 6 * f x +
        2 * a * b * x ^ 4 * f x +
        (b ^ 2 - (8 / 3 * μ + 4 + 4 * (n : ℝ)) * a) * x ^ 2 * f x) := by rfl
/-- Pointwise evaluation of `lineDunklQESHamExt`. -/
@[simp, grind =] theorem lineDunklQESHamExt_apply (a b μ : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    lineDunklQESHamExt a b μ n f x =
      (2⁻¹ : ℝ) * (-dunklAnalyticOp μ (extDunklOp μ a f) x +
        3⁻¹ * a * x ^ 3 * (dunklAnalyticOp μ f (-x) + 3⁻¹ * a * x ^ 3 * f x) +
        (8 / 9 : ℝ) * a ^ 2 * x ^ 6 * f x + 2 * a * b * x ^ 4 * f x +
        (b ^ 2 - (8 / 3 * μ + 4 + 4 * (n : ℝ)) * a) * x ^ 2 * f x) := by
  simp only [lineDunklQESHamExt_def, extDunklOp_apply, one_div, neg_neg,
    show (-x) ^ 3 = -(x ^ 3) by ring]; ring

private lemma hasDerivAt_dunklQuot_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    HasDerivAt (fun t : ℝ ↦ if t = 0 then 2 * deriv f 0 else (f t - f (-t)) / t) 0 0 := by
  let g : ℝ → ℝ := fun t ↦ if t = 0 then 2 * deriv f 0 else (f t - f (-t)) / t
  let h : ℝ → ℝ := fun t ↦ f t - f (-t) - 2 * deriv f 0 * t
  let h' : ℝ → ℝ := fun t ↦ deriv f t + deriv f (-t) - 2 * deriv f 0
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdf1 : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by norm_num)
  have hh : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t ↦ by
    have hn : HasDerivAt (fun s : ℝ ↦ f (-s)) (-deriv f (-t)) t :=
      ((hf1 (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * deriv f 0 * s) (2 * deriv f 0) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * deriv f 0)
    exact (((hf1 t).hasDerivAt.sub hn).sub hlin).congr_deriv (by dsimp [h']; ring)
  have hh'0 : HasDerivAt h' 0 0 := by
    have h2 : HasDerivAt (fun s ↦ deriv f (-s)) (-deriv (deriv f) 0) 0 :=
      ((hdf1 (-0)).hasDerivAt.comp (0 : ℝ) (hasDerivAt_neg 0)).congr_deriv (by simp)
    exact (((hdf1 0).hasDerivAt.add h2).sub_const _).congr_deriv (by ring)
  have hlo : (fun t ↦ h' t) =o[𝓝 0] (fun t ↦ t) := by
    simpa [h', two_mul] using hh'0.isLittleO
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp ((Asymptotics.isLittleO_iff.mp hlo) hc)
  refine Filter.Eventually.mono (Metric.ball_mem_nhds 0 hδ0) fun t ht ↦ ?_
  rw [Real.dist_eq, sub_zero] at ht
  rw [ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0, sub_zero, smul_eq_mul, mul_zero, sub_zero,
    Real.norm_eq_abs, Real.norm_eq_abs]
  change |g t - 2 * deriv f 0| ≤ c * |t|
  rcases eq_or_ne t 0 with rfl | ht0; · simp [g]
  have hgt : g t = (f t - f (-t)) / t := ite_eq_right_iff.mpr fun h0 ↦ absurd h0 ht0
  have hslope : (h t - h 0) / (t - 0) = g t - 2 * deriv f 0 := by
    rw [hgt]; dsimp only [h]; simp only [neg_zero, sub_self, mul_zero]; field_simp [ht0]; ring
  have hmvt : ∃ s, |s| ≤ |t| ∧ g t - 2 * deriv f 0 = h' s := by
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope h h' hneg
        (fun s _ ↦ (hh s).continuousAt.continuousWithinAt) (fun s _ ↦ hh s)
      have hslope' : (h 0 - h t) / (0 - t) = g t - 2 * deriv f 0 := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub, hslope]
      exact ⟨s, by rw [abs_of_neg hs.2, abs_of_neg hneg]; linarith [hs.1], hslope' ▸ hsl.symm⟩
    · obtain ⟨s, hs, hsl⟩ := exists_hasDerivAt_eq_slope h h' hpos
        (fun s _ ↦ (hh s).continuousAt.continuousWithinAt) (fun s _ ↦ hh s)
      exact ⟨s, by rw [abs_of_pos hs.1, abs_of_pos hpos]; linarith [hs.2], hslope ▸ hsl.symm⟩
  obtain ⟨s, hsl, hs_eq⟩ := hmvt
  have hsb : |h' s| ≤ c * |s| := by
    simpa [Real.norm_eq_abs] using hδ (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero]; exact hsl.trans_lt ht))
  rw [hs_eq]; exact hsb.trans (mul_le_mul_of_nonneg_left hsl hc.le)

/-- Differentiability of `dunklAnalyticOp μ f` on all of `ℝ` when `f` is `C²`. -/
theorem differentiableAt_dunklAnalyticOp (μ : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    DifferentiableAt ℝ (dunklAnalyticOp μ f) x := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdf1 : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by norm_num)
  by_cases hx : x = 0
  · subst hx
    rw [show dunklAnalyticOp μ f =
      fun t ↦ deriv f t + μ * (if t = 0 then 2 * deriv f 0 else (f t - f (-t)) / t) from
        funext (dunklAnalyticOp_def μ f)]
    exact (hdf1 0).add ((hasDerivAt_dunklQuot_zero hf).differentiableAt.const_mul μ)
  · have hq : DifferentiableAt ℝ (fun t : ℝ ↦ deriv f t + μ * ((f t - f (-t)) / t)) x :=
      (hdf1 x).add ((((hf1 x).sub ((hf1 (-x)).comp x differentiableAt_id.neg)).div
        differentiableAt_id hx).const_mul μ)
    exact hq.congr_of_eventuallyEq (Filter.mem_of_superset (isOpen_ne.mem_nhds hx)
      fun _ ht ↦ dunklAnalyticOp_of_ne_zero μ f ht)

private lemma dunklAnalyticOp_sub (μ : ℝ) {u v : ℝ → ℝ} {x : ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dunklAnalyticOp μ (fun t ↦ u t - v t) x = dunklAnalyticOp μ u x - dunklAnalyticOp μ v x := by
  have hd : deriv (fun t ↦ u t - v t) x = deriv u x - deriv v x :=
    (hu.hasDerivAt.sub hv.hasDerivAt).deriv
  by_cases hx : x = 0
  · subst hx; simp only [dunklAnalyticOp_zero_at, hd]; ring
  · simp only [dunklAnalyticOp_of_ne_zero μ _ hx, hd]; ring

/-- Equivalence of the two QES 1D Dunkl oscillator Hamiltonians (Eqs. (9) and (10)) for every
`C²` function `f` and every `x : ℝ`, including `x = 0`. -/
theorem lineDunklQESHam_eq_ext (a b μ : ℝ) (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    lineDunklQESHam a b μ n f x = lineDunklQESHamExt a b μ n f x := by
  let u : ℝ → ℝ := dunklAnalyticOp μ f
  let v : ℝ → ℝ := fun t ↦ (1 / 3 : ℝ) * a * t ^ 3 * f (-t)
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hv_d : ∀ t : ℝ, HasDerivAt v
      ((1 / 3 : ℝ) * a * (3 * t ^ 2 * f (-t) - t ^ 3 * deriv f (-t))) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * a * s ^ 3)
        ((1 / 3 : ℝ) * a * (3 * t ^ 2)) t := by
      simpa using (hasDerivAt_pow 3 t).const_mul ((1 / 3 : ℝ) * a)
    have h2 : HasDerivAt (fun s : ℝ ↦ f (-s)) (-deriv f (-t)) t :=
      ((hf1 (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hsub : dunklAnalyticOp μ (extDunklOp μ a f) x =
      dunklAnalyticOp μ u x - dunklAnalyticOp μ v x := by
    rw [show extDunklOp μ a f = fun t ↦ u t - v t from by ext t; rfl]
    exact dunklAnalyticOp_sub μ (differentiableAt_dunklAnalyticOp μ hf x)
      (hv_d x).differentiableAt
  rw [lineDunklQESHam_def, lineDunklQESHamExt_def]; dsimp only
  rw [extDunklOp_def]; dsimp only; rw [hsub, reflection1D_apply]
  by_cases hx : x = 0
  · subst hx
    have hdv0 : deriv v 0 = 0 := by simpa using (hv_d 0).deriv
    simp [dunklAnalyticOp_zero_at, hdv0, u]
  · have hdv : dunklAnalyticOp μ v x = (1 / 3 : ℝ) * a *
        (3 * x ^ 2 * f (-x) - x ^ 3 * deriv f (-x) + μ * x ^ 2 * (f (-x) + f x)) := by
      rw [dunklAnalyticOp_of_ne_zero μ v hx, (hv_d x).deriv]
      dsimp only [v]; rw [neg_neg]; field_simp [hx]; ring
    have href : reflection1D (extDunklOp μ a f) x =
        dunklAnalyticOp μ f (-x) + (1 / 3 : ℝ) * a * x ^ 3 * f x := by
      rw [reflection1D_apply, extDunklOp_def]; dsimp only
      rw [reflection1D_apply, neg_neg, show (-x) ^ 3 = -(x ^ 3) by ring]; ring
    have hd_neg : dunklAnalyticOp μ f (-x) = deriv f (-x) - μ * ((f (-x) - f x) / x) := by
      rw [dunklAnalyticOp_of_ne_zero μ f (neg_ne_zero.mpr hx), neg_neg]; ring
    rw [hdv, href, hd_neg]; dsimp only [u]; field_simp [hx]; ring

/-! ### Section 4: QES 1D Ansatz, Similarity, Spectrum, Nodal Counts, and Orthogonality -/

/-- QES 1D Dunkl oscillator ansatz `exp (-a/4 x^4 - b/2 x^2) x^ε q(x^2)` (Eq. (13)). -/
def lineDunklQESAnsatz (a b : ℝ) (ε : ℕ) (q : ℝ[X]) (x : ℝ) : ℝ :=
  Real.exp (-a / 4 * x ^ 4 - b / 2 * x ^ 2) * x ^ ε * q.eval (x ^ 2)
/-- Definitional expansion of `lineDunklQESAnsatz`. -/
theorem lineDunklQESAnsatz_def (a b : ℝ) (ε : ℕ) (q : ℝ[X]) :
    lineDunklQESAnsatz a b ε q =
      fun x ↦ Real.exp (-a / 4 * x ^ 4 - b / 2 * x ^ 2) * x ^ ε * q.eval (x ^ 2) := by rfl
/-- Pointwise evaluation of `lineDunklQESAnsatz`. -/
@[simp, grind =] theorem lineDunklQESAnsatz_apply (a b : ℝ) (ε : ℕ) (q : ℝ[X]) (x : ℝ) :
    lineDunklQESAnsatz a b ε q x =
      Real.exp (-a / 4 * x ^ 4 - b / 2 * x ^ 2) * x ^ ε * q.eval (x ^ 2) := by rfl

/-- Parity of `lineDunklQESAnsatz a b ε q` under `x ↦ -x`. -/
theorem lineDunklQESAnsatz_neg (a b : ℝ) (ε : ℕ) (q : ℝ[X]) (x : ℝ) :
    lineDunklQESAnsatz a b ε q (-x) = (-1 : ℝ) ^ ε * lineDunklQESAnsatz a b ε q x := by
  rw [lineDunklQESAnsatz_apply, lineDunklQESAnsatz_apply,
    show (-x) ^ 4 = x ^ 4 by ring, neg_sq, neg_pow]; ring

/-- Parity of `lineDunklQESAnsatz a b ε q` under `reflection1D`. -/
theorem lineDunklQESAnsatz_reflect (a b : ℝ) (ε : ℕ) (q : ℝ[X]) (x : ℝ) :
    reflection1D (lineDunklQESAnsatz a b ε q) x =
      (-1 : ℝ) ^ ε * lineDunklQESAnsatz a b ε q x := by
  rw [reflection1D_apply, lineDunklQESAnsatz_neg]

/-- Smoothness (`C^∞`) of `lineDunklQESAnsatz a b ε q` on `ℝ`. -/
theorem contDiff_lineDunklQESAnsatz (a b : ℝ) (ε : ℕ) (q : ℝ[X]) :
    ContDiff ℝ ⊤ (lineDunklQESAnsatz a b ε q) :=
  ((((contDiff_const.mul (contDiff_id.pow 4)).sub
    (contDiff_const.mul (contDiff_id.pow 2))).exp).mul (contDiff_id.pow ε)).mul
    ((contDiff_poly_eval q).comp (contDiff_id.pow 2))

/-- Relation between `lineDunklQESAnsatz` and `radialQESOscAnsatz` on `(0, ∞)` with
`l = μ - 1 + ε`. -/
theorem lineDunklQESAnsatz_eq_radialQESOscAnsatz (a b μ : ℝ) (ε : ℕ) (q : ℝ[X]) {x : ℝ}
    (hx : 0 < x) :
    lineDunklQESAnsatz a b ε q x =
      x ^ (-μ) * radialQESOscAnsatz a b (μ - 1 + (ε : ℝ)) q x := by
  rw [lineDunklQESAnsatz_apply, radialQESOscAnsatz_apply]
  have hrpow : x ^ (-μ) * x ^ (μ - 1 + (ε : ℝ) + 1) = x ^ ε := by
    rw [← Real.rpow_add hx, show -μ + (μ - 1 + (ε : ℝ) + 1) = (ε : ℝ) by ring, Real.rpow_natCast]
  linear_combination -(Real.exp (-a / 4 * x ^ 4 - b / 2 * x ^ 2) * q.eval (x ^ 2)) * hrpow

/-- Similarity relation connecting `lineDunklQESHam` to `radialQESOscHam` on `(0, ∞)` with
`l = μ - 1 + ε` (Eqs. (6) and (9)). -/
theorem lineDunklQESHam_eq_radialQESOscHam_of_parity (a b μ : ℝ) (n : ℕ) {ε : ℕ}
    (hε : ε = 0 ∨ ε = 1) {f φ : ℝ → ℝ} (hf_par : ∀ t, f (-t) = (-1 : ℝ) ^ ε * f t)
    (hf_eq : ∀ r > 0, f r = r ^ (-μ) * φ r) {x : ℝ} (hx : 0 < x) (hφ : ContDiffAt ℝ 2 φ x) :
    lineDunklQESHam a b μ n f x =
      (1 / 2 : ℝ) * x ^ (-μ) * radialQESOscHam a b (μ - 1 + (ε : ℝ)) n φ x := by
  rw [lineDunklQESHam_def, radialQESOscHam_apply]; dsimp only
  rw [dunklAnalyticOp_sq_similarity_of_parity μ hε hf_par hf_eq hx hφ,
    reflection1D_apply, hf_par x, hf_eq x hx]
  rcases hε with rfl | rfl <;> norm_num <;> ring

private lemma lineDunklQESHam_ansatz_continuous (a b μ : ℝ) (n ε : ℕ) (q : ℝ[X]) :
    Continuous (lineDunklQESHam a b μ n (lineDunklQESAnsatz a b ε q)) := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (-a / 4 * t ^ 4 - b / 2 * t ^ 2)
  let u : ℝ[X] := -C a * X ^ 3 - C b * X
  let p : ℝ[X] := X ^ ε * q.comp (X ^ 2)
  have hw_even : ∀ t, w (-t) = w t := fun t ↦ by
    simp only [w, show (-t) ^ 4 = t ^ 4 by ring, neg_sq]
  have hw_d : ∀ t, HasDerivAt w (u.eval t * w t) t := fun t ↦ by
    have h0 : HasDerivAt (fun s : ℝ ↦ -a / 4 * s ^ 4 - b / 2 * s ^ 2)
        (-a * t ^ 3 - b * t) t :=
      (((hasDerivAt_pow 4 t).const_mul (-a / 4)).sub
        ((hasDerivAt_pow 2 t).const_mul (b / 2))).congr_deriv (by ring)
    exact (h0.exp).congr_deriv (by simp [w, u]; ring)
  let P₁ : ℝ[X] := u * p + dunklOp μ p
  let P₂ : ℝ[X] := u * P₁ + dunklOp μ P₁
  have h1 : dunklAnalyticOp μ (lineDunklQESAnsatz a b ε q) = fun t ↦ w t * P₁.eval t :=
    funext fun t ↦ by
      rw [show lineDunklQESAnsatz a b ε q = fun s ↦ w s * p.eval s from
        funext fun s ↦ by simp [lineDunklQESAnsatz_apply, w, p, mul_assoc]]
      exact dunklAnalyticOp_mul_even_poly μ hw_even hw_d p t
  rw [show lineDunklQESHam a b μ n (lineDunklQESAnsatz a b ε q) = fun x ↦
      (1 / 2 : ℝ) * (-(w x * P₂.eval x) + (a ^ 2 * x ^ 6 + 2 * a * b * x ^ 4 +
        (b ^ 2 - (2 * μ + 4 + 4 * (n : ℝ)) * a) * x ^ 2 + (-1 : ℝ) ^ ε * a * x ^ 2) *
        lineDunklQESAnsatz a b ε q x) from funext fun x ↦ by
      rw [lineDunklQESHam_def]; dsimp only
      rw [h1, dunklAnalyticOp_mul_even_poly μ hw_even hw_d P₁ x, lineDunklQESAnsatz_reflect]
      ring]
  exact continuous_const.mul ((((by fun_prop : Continuous w).mul P₂.continuous).neg).add
    ((by fun_prop : Continuous fun x : ℝ ↦ a ^ 2 * x ^ 6 + 2 * a * b * x ^ 4 +
      (b ^ 2 - (2 * μ + 4 + 4 * (n : ℝ)) * a) * x ^ 2 + (-1 : ℝ) ^ ε * a * x ^ 2).mul
      (contDiff_lineDunklQESAnsatz a b ε q).continuous))

private lemma dunklAnalyticOp_const_mul (μ c : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    dunklAnalyticOp μ (fun s ↦ c * g s) t = c * dunklAnalyticOp μ g t := by
  by_cases ht : t = 0
  · subst ht; simp [dunklAnalyticOp_zero_at, deriv_const_mul_field']; ring
  · simp [dunklAnalyticOp_of_ne_zero μ _ ht, deriv_const_mul_field']; ring

private lemma lineDunklQESHam_ansatz_reflect (a b μ : ℝ) (n ε : ℕ) (q : ℝ[X]) (x : ℝ) :
    lineDunklQESHam a b μ n (lineDunklQESAnsatz a b ε q) (-x) =
      (-1 : ℝ) ^ ε * lineDunklQESHam a b μ n (lineDunklQESAnsatz a b ε q) x := by
  let f := lineDunklQESAnsatz a b ε q
  have hD1 : ∀ t, dunklAnalyticOp μ f (-t) = -((-1 : ℝ) ^ ε) * dunklAnalyticOp μ f t := fun t ↦ by
    have hsm := dunklAnalyticOp_anticomm_reflection μ f t
    rw [show reflection1D f = fun s ↦ (-1 : ℝ) ^ ε * f s from
      funext (lineDunklQESAnsatz_reflect a b ε q), dunklAnalyticOp_const_mul] at hsm; linarith
  have hD2 : dunklAnalyticOp μ (dunklAnalyticOp μ f) (-x) =
      (-1 : ℝ) ^ ε * dunklAnalyticOp μ (dunklAnalyticOp μ f) x := by
    have hsm := dunklAnalyticOp_anticomm_reflection μ (dunklAnalyticOp μ f) x
    rw [show reflection1D (dunklAnalyticOp μ f) =
        fun t ↦ -((-1 : ℝ) ^ ε) * dunklAnalyticOp μ f t from funext hD1,
      dunklAnalyticOp_const_mul] at hsm; linarith
  rw [lineDunklQESHam_def]; dsimp only
  rw [hD2, reflection1D_apply, reflection1D_apply, neg_neg, lineDunklQESAnsatz_neg a b ε q x,
    show (-x) ^ 6 = x ^ 6 by ring, show (-x) ^ 4 = x ^ 4 by ring, neg_sq]
  have hsq : (-1 : ℝ) ^ ε * ((-1 : ℝ) ^ ε * f x) = f x := by
    rw [← mul_assoc, ← sq, ← pow_mul, mul_comm ε 2, pow_mul, neg_one_sq, one_pow, one_mul]
  linear_combination -((1 / 2 : ℝ) * a * x ^ 2) * hsq

/-- Exact equivalence between the global 1D QES Dunkl Schrödinger equation for
`lineDunklQESAnsatz` and the polynomial operator eigenvalue equation. -/
theorem lineDunklQESHam_ansatz_iff_polyOp (a b μ : ℝ) (n : ℕ) {ε : ℕ} (hε : ε = 0 ∨ ε = 1)
    (q : ℝ[X]) (E : ℝ) :
    (∀ x : ℝ, lineDunklQESHam a b μ n (lineDunklQESAnsatz a b ε q) x =
        E * lineDunklQESAnsatz a b ε q x) ↔
      radialQESOscPolyOp a b (μ - 1 + (ε : ℝ)) n q = C (2 * E) * q := by
  let l : ℝ := μ - 1 + (ε : ℝ)
  have heq : ∀ r > 0, lineDunklQESAnsatz a b ε q r = r ^ (-μ) * radialQESOscAnsatz a b l q r :=
    fun _ hr ↦ lineDunklQESAnsatz_eq_radialQESOscAnsatz a b μ ε q hr
  have hsim : ∀ r > 0, lineDunklQESHam a b μ n (lineDunklQESAnsatz a b ε q) r =
      (1 / 2 : ℝ) * r ^ (-μ) * radialQESOscHam a b l n (radialQESOscAnsatz a b l q) r :=
    fun _ hr ↦ lineDunklQESHam_eq_radialQESOscHam_of_parity a b μ n hε
      (lineDunklQESAnsatz_neg a b ε q) heq hr
      ((contDiffOn_radialQESOscAnsatz a b l q).contDiffAt (isOpen_Ioi.mem_nhds hr))
  rw [← radialQESOscHam_radialQESOscAnsatz_iff_polyOp a b l n q (2 * E)]
  refine ⟨fun h r hr ↦ ?_, fun h x ↦ ?_⟩
  · have h1 := h r; rw [hsim r hr, heq r hr] at h1
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (Real.rpow_pos_of_pos hr _).ne') (by linear_combination h1)
  · have hpos : ∀ r > 0, lineDunklQESHam a b μ n (lineDunklQESAnsatz a b ε q) r =
        E * lineDunklQESAnsatz a b ε q r := fun r hr ↦ by rw [hsim r hr, h r hr, heq r hr]; ring
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hnx := hpos (-x) (neg_pos.mpr hx)
      rw [lineDunklQESHam_ansatz_reflect, lineDunklQESAnsatz_neg, mul_left_comm E] at hnx
      exact mul_left_cancel₀ (pow_ne_zero ε (by norm_num)) hnx
    · exact tendsto_nhds_unique
        ((lineDunklQESHam_ansatz_continuous a b μ n ε q).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)
        (((contDiff_lineDunklQESAnsatz a b ε q).continuous.const_mul
          E).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.congr'
          (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
            fun r hr ↦ (hpos r hr).symm))
    · exact hpos x hx

/-- Global weighted `L²(ℝ, |x|^(2μ) dx)` integrability of products of `lineDunklQESAnsatz`
when `0 < a` and `-1/2 < μ`. -/
theorem integrable_lineDunklQESAnsatz_mul {a : ℝ} (ha : 0 < a) (b : ℝ) {μ : ℝ} (hμ : -1 / 2 < μ)
    (ε₁ ε₂ : ℕ) (q₁ q₂ : ℝ[X]) :
    Integrable (fun x : ℝ ↦
      |x| ^ (2 * μ) * (lineDunklQESAnsatz a b ε₁ q₁ x * lineDunklQESAnsatz a b ε₂ q₂ x)) := by
  let f : ℝ → ℝ := fun x ↦
    |x| ^ (2 * μ) * (lineDunklQESAnsatz a b ε₁ q₁ x * lineDunklQESAnsatz a b ε₂ q₂ x)
  have hIoi : IntegrableOn f (Set.Ioi 0) := by
    have hs : -1 < 2 * μ + (ε₁ : ℝ) + (ε₂ : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) ε₁, Nat.cast_nonneg (α := ℝ) ε₂]
    refine (integrableOn_Ioi_poly_sq_rpow_mul_exp_neg_quartic hs (half_pos ha) b
      (q₁ * q₂)).congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    simp only [f, lineDunklQESAnsatz_apply, abs_of_pos hx, eval_mul]
    rw [Real.rpow_add hx, Real.rpow_add hx, Real.rpow_natCast, Real.rpow_natCast,
      show Real.exp (-(a / 2) * x ^ 4 - b * x ^ 2) = Real.exp (-a / 4 * x ^ 4 - b / 2 * x ^ 2) *
        Real.exp (-a / 4 * x ^ 4 - b / 2 * x ^ 2) by rw [← Real.exp_add]; congr 1; ring]
    ring
  have hIio : IntegrableOn f (Set.Iio 0) := by
    have hcomp : IntegrableOn (fun x ↦ f (-x)) (Set.Iio 0) := by
      rw [← show (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi 0 = Set.Iio 0 by ext x; simp]
      exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hIoi
    refine (hcomp.const_mul ((-1 : ℝ) ^ (ε₁ + ε₂))).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [f, abs_neg, lineDunklQESAnsatz_neg]
    have hp : (-1 : ℝ) ^ (ε₁ + ε₂) * ((-1 : ℝ) ^ ε₁ * (-1 : ℝ) ^ ε₂) = 1 := by
      rw [← pow_add, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    linear_combination (|x| ^ (2 * μ) *
      (lineDunklQESAnsatz a b ε₁ q₁ x * lineDunklQESAnsatz a b ε₂ q₂ x)) * hp
  have hunion : IntegrableOn f ({0}ᶜ) := by
    rw [show ({0}ᶜ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 by
      ext x; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
      exact ne_iff_lt_or_gt]
    exact hIio.union hIoi
  rwa [IntegrableOn, Measure.restrict_congr_set
    (ae_eq_univ.mpr (by simp : volume ({0}ᶜ : Set ℝ)ᶜ = 0)), Measure.restrict_univ] at hunion

/-- Same-parity relation between the full-line weighted `L²` inner product of `lineDunklQESAnsatz`
and twice the half-line `radialQESOscAnsatz` inner product. -/
theorem integral_lineDunklQESAnsatz_mul_of_same_parity (a b μ : ℝ) (ε : ℕ) (q₁ q₂ : ℝ[X]) :
    ∫ x : ℝ, |x| ^ (2 * μ) * (lineDunklQESAnsatz a b ε q₁ x * lineDunklQESAnsatz a b ε q₂ x) =
      2 * ∫ r in Set.Ioi 0, radialQESOscAnsatz a b (μ - 1 + (ε : ℝ)) q₁ r *
        radialQESOscAnsatz a b (μ - 1 + (ε : ℝ)) q₂ r := by
  let g : ℝ → ℝ := fun r ↦
    |r| ^ (2 * μ) * (lineDunklQESAnsatz a b ε q₁ r * lineDunklQESAnsatz a b ε q₂ r)
  have hev : (fun x ↦ g x) = fun x ↦ g |x| := funext fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx]; dsimp only [g]
      rw [abs_neg, lineDunklQESAnsatz_neg, lineDunklQESAnsatz_neg]
      have hp : (-1 : ℝ) ^ ε * (-1 : ℝ) ^ ε = 1 := by rw [← mul_pow]; norm_num
      linear_combination -(g x) * hp
  rw [hev, integral_comp_abs (f := g)]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  dsimp only [g]
  rw [lineDunklQESAnsatz_eq_radialQESOscAnsatz a b μ ε q₁ hr,
    lineDunklQESAnsatz_eq_radialQESOscAnsatz a b μ ε q₂ hr, abs_of_pos hr]
  have hr2 : r ^ (2 * μ) * (r ^ (-μ) * r ^ (-μ)) = 1 := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr, show 2 * μ + (-μ + -μ) = 0 by ring,
      Real.rpow_zero]
  linear_combination (radialQESOscAnsatz a b (μ - 1 + (ε : ℝ)) q₁ r *
    radialQESOscAnsatz a b (μ - 1 + (ε : ℝ)) q₂ r) * hr2

/-- Cross-parity weighted `L²(ℝ, |x|^(2μ) dx)` orthogonality of `lineDunklQESAnsatz` for opposite
parities `ε₁ ≠ ε₂` in `{0, 1}`. -/
theorem integral_lineDunklQESAnsatz_mul_eq_zero_of_ne_parity (a b μ : ℝ) {ε₁ ε₂ : ℕ}
    (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (hne : ε₁ ≠ ε₂) (q₁ q₂ : ℝ[X]) :
    ∫ x : ℝ, |x| ^ (2 * μ) *
      (lineDunklQESAnsatz a b ε₁ q₁ x * lineDunklQESAnsatz a b ε₂ q₂ x) = 0 := by
  refine MeasureTheory.integral_eq_zero_of_odd fun x ↦ ?_
  rw [abs_neg, lineDunklQESAnsatz_neg, lineDunklQESAnsatz_neg]
  rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
  · exact absurd rfl hne
  · norm_num
  · norm_num
  · exact absurd rfl hne

/-- Parity-sector ground-state minimality: no smooth `ε`-parity state
`ψ(r) = exp (-a/4 r^4 - b/2 r^2) r^ε f(r)` with `f` right-continuous and nonvanishing at `0` and
vanishing Wronskian of `r^μ ψ(r)` against the radial ground state at `0⁺` and `∞` can solve
`lineDunklQESHam a b μ n ψ = E' ψ` with `E' < E₀`. -/
theorem lineDunklQES_no_eigenvalue_below_ground_state (a b μ : ℝ) (n : ℕ) {ε : ℕ}
    (hε : ε = 0 ∨ ε = 1) {p₀ : ℝ[X]} {E₀ E' : ℝ}
    (hp₀_ne : p₀ ≠ 0) (hp₀_cnt : posRootsCount p₀ = 0)
    (hp₀_ham : ∀ x : ℝ, lineDunklQESHam a b μ n (lineDunklQESAnsatz a b ε p₀) x =
      E₀ * lineDunklQESAnsatz a b ε p₀ x)
    {ψ f : ℝ → ℝ} (hψ_par : ∀ t, ψ (-t) = (-1 : ℝ) ^ ε * ψ t)
    (hψ : ∀ r > 0, ψ r = Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) * r ^ ε * f r)
    (hf_cont : ContinuousWithinAt f (Set.Ici 0) 0) (hf0 : f 0 ≠ 0)
    (hcψ : ContDiffOn ℝ 2 ψ (Set.Ioi 0))
    (hψ_ham : ∀ r > 0, lineDunklQESHam a b μ n ψ r = E' * ψ r) (hE' : E' < E₀)
    (hW₀ : Tendsto (fun r ↦ deriv (fun t ↦ t ^ μ * ψ t) r *
        radialQESOscAnsatz a b (μ - 1 + (ε : ℝ)) p₀ r -
      (r ^ μ * ψ r) * deriv (radialQESOscAnsatz a b (μ - 1 + (ε : ℝ)) p₀) r) (𝓝[>] 0) (𝓝 0))
    (hWtop : Tendsto (fun r ↦ deriv (fun t ↦ t ^ μ * ψ t) r *
        radialQESOscAnsatz a b (μ - 1 + (ε : ℝ)) p₀ r -
      (r ^ μ * ψ r) * deriv (radialQESOscAnsatz a b (μ - 1 + (ε : ℝ)) p₀) r) atTop (𝓝 0)) :
    False := by
  let l : ℝ := μ - 1 + (ε : ℝ)
  let φ : ℝ → ℝ := fun r ↦ r ^ μ * ψ r
  have hψ_rad : ∀ r > 0, ψ r = r ^ (-μ) * φ r := fun r hr ↦ by
    dsimp [φ]; rw [← mul_assoc, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
  have hcφ : ContDiffOn ℝ 2 φ (Set.Ioi 0) :=
    (contDiffOn_id.rpow_const_of_ne fun _ hr ↦ ne_of_gt hr).mul hcψ
  have hp₀_rad : ∀ r > 0, radialQESOscHam a b l n (radialQESOscAnsatz a b l p₀) r =
      (2 * E₀) * radialQESOscAnsatz a b l p₀ r :=
    (radialQESOscHam_radialQESOscAnsatz_iff_polyOp a b l n p₀ (2 * E₀)).mpr
      ((lineDunklQESHam_ansatz_iff_polyOp a b μ n hε p₀ E₀).mp hp₀_ham)
  have hφ_eq : ∀ r > 0, φ r = Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) * r ^ (l + 1) * f r := by
    intro r hr; dsimp [φ, l]; rw [hψ r hr]
    have hrpow : r ^ μ * (r ^ ε : ℝ) = r ^ (μ - 1 + (ε : ℝ) + 1) := by
      rw [← Real.rpow_natCast r ε, ← Real.rpow_add hr]; congr 1; ring
    linear_combination (Real.exp (-a / 4 * r ^ 4 - b / 2 * r ^ 2) * f r) * hrpow
  have hφ_ham : ∀ r > 0, radialQESOscHam a b l n φ r = (2 * E') * φ r := fun r hr ↦ by
    have h1 := hψ_ham r hr
    rw [lineDunklQESHam_eq_radialQESOscHam_of_parity a b μ n hε hψ_par hψ_rad hr
      (hcφ.contDiffAt (isOpen_Ioi.mem_nhds hr)), hψ_rad r hr] at h1
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (Real.rpow_pos_of_pos hr _).ne') (by linear_combination h1)
  exact radialQESOsc_no_eigenvalue_below_ground_state a b l n hp₀_ne hp₀_cnt hp₀_rad hφ_eq
    hf_cont hf0 hcφ hφ_ham (by linarith) hW₀ hWtop

/-- Parity-sector ground-state minimality for arbitrary nontrivial polynomial ansätze
`lineDunklQESAnsatz a b ε q`. -/
theorem lineDunklQES_no_poly_eigenvalue_below_ground_state {a : ℝ} (ha : 0 < a) (b : ℝ)
    {μ : ℝ} (hμ : -1 / 2 < μ) (n : ℕ) {ε : ℕ} (hε : ε = 0 ∨ ε = 1) {p₀ q : ℝ[X]} {E₀ E' : ℝ}
    (hp₀_ne : p₀ ≠ 0) (hp₀_cnt : posRootsCount p₀ = 0)
    (hp₀_ham : ∀ x : ℝ, lineDunklQESHam a b μ n (lineDunklQESAnsatz a b ε p₀) x =
      E₀ * lineDunklQESAnsatz a b ε p₀ x)
    (hq_ne : q ≠ 0)
    (hq_ham : ∀ x : ℝ, lineDunklQESHam a b μ n (lineDunklQESAnsatz a b ε q) x =
      E' * lineDunklQESAnsatz a b ε q x)
    (hE' : E' < E₀) : False := by
  let l : ℝ := μ - 1 + (ε : ℝ)
  have hl : -3 / 2 < l := by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) ε]
  have toRad : ∀ {g : ℝ[X]} {Eg : ℝ},
      (∀ x : ℝ, lineDunklQESHam a b μ n (lineDunklQESAnsatz a b ε g) x =
        Eg * lineDunklQESAnsatz a b ε g x) →
      ∀ r > 0, radialQESOscHam a b l n (radialQESOscAnsatz a b l g) r =
        (2 * Eg) * radialQESOscAnsatz a b l g r := fun {g Eg} hg ↦
    (radialQESOscHam_radialQESOscAnsatz_iff_polyOp a b l n g (2 * Eg)).mpr
      ((lineDunklQESHam_ansatz_iff_polyOp a b μ n hε g Eg).mp hg)
  exact radialQESOsc_no_poly_eigenvalue_below_ground_state
    ha b hl n hp₀_ne hp₀_cnt (toRad hp₀_ham) hq_ne (toRad hq_ham) (by linarith)

/-- Existence of `n + 1` QES 1D Dunkl oscillator eigenstates in the `ε`-parity sector with
strictly increasing energies, monic polynomials, global eigenvalue equations for both `H` and
`H_ext`, nodal counts, global weighted `L²` integrability and orthogonality (same-parity and
cross-parity), degree-`≤ n` completeness, and parity-sector ground-state minimality. -/
theorem exists_lineDunklQES_eigenstates {a : ℝ} (ha : 0 < a) (b : ℝ) {μ : ℝ} (hμ : -1 / 2 < μ)
    {ε : ℕ} (hε : ε = 0 ∨ ε = 1) (n : ℕ) :
    ∃ (E : Fin (n + 1) → ℝ) (p : Fin (n + 1) → ℝ[X]),
      StrictMono E ∧
      (∀ k, (p k).Monic ∧ (p k).natDegree = n ∧ (p k).eval 0 ≠ 0) ∧
      (∀ k, ∀ x : ℝ, lineDunklQESHam a b μ n (lineDunklQESAnsatz a b ε (p k)) x =
        E k * lineDunklQESAnsatz a b ε (p k) x) ∧
      (∀ k, ∀ x : ℝ, lineDunklQESHamExt a b μ n (lineDunklQESAnsatz a b ε (p k)) x =
        E k * lineDunklQESAnsatz a b ε (p k) x) ∧
      (∀ k, posRootsCount (p k) = k.1) ∧
      (∀ k, Integrable (fun x : ℝ ↦
        |x| ^ (2 * μ) * (lineDunklQESAnsatz a b ε (p k) x) ^ 2)) ∧
      (∀ j k, j ≠ k → ∫ x : ℝ, |x| ^ (2 * μ) *
        (lineDunklQESAnsatz a b ε (p j) x * lineDunklQESAnsatz a b ε (p k) x) = 0) ∧
      (∀ k, ∀ ε' : ℕ, (ε' = 0 ∨ ε' = 1) → ε' ≠ ε → ∀ q : ℝ[X],
        ∫ x : ℝ, |x| ^ (2 * μ) *
          (lineDunklQESAnsatz a b ε (p k) x * lineDunklQESAnsatz a b ε' q x) = 0) ∧
      (∀ E' : ℝ, ∀ q : ℝ[X], q ≠ 0 → q.natDegree ≤ n →
        (∀ x : ℝ, lineDunklQESHam a b μ n (lineDunklQESAnsatz a b ε q) x =
          E' * lineDunklQESAnsatz a b ε q x) → E' ∈ Set.range E) ∧
      (∀ E' : ℝ, ∀ q : ℝ[X], q ≠ 0 →
        (∀ x : ℝ, lineDunklQESHam a b μ n (lineDunklQESAnsatz a b ε q) x =
          E' * lineDunklQESAnsatz a b ε q x) → E 0 ≤ E') := by
  let l : ℝ := μ - 1 + (ε : ℝ)
  have hl : -3 / 2 < l := by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) ε]
  obtain ⟨Er, p, hEr_mono, hp_monic, hp_rad, hp_nodal, _, hp_orth, hp_comp⟩ :=
    exists_radialQESOsc_eigenstates ha b hl n
  let E : Fin (n + 1) → ℝ := fun k ↦ (1 / 2 : ℝ) * Er k
  have hE_mono : StrictMono E := fun j k hjk ↦ mul_lt_mul_of_pos_left (hEr_mono hjk) (by norm_num)
  have hp_ham : ∀ k, ∀ x : ℝ, lineDunklQESHam a b μ n (lineDunklQESAnsatz a b ε (p k)) x =
      E k * lineDunklQESAnsatz a b ε (p k) x := fun k ↦
    (lineDunklQESHam_ansatz_iff_polyOp a b μ n hε (p k) (E k)).mpr
      (by simpa [E, l] using (radialQESOscHam_radialQESOscAnsatz_iff_polyOp a b l n (p k)
        (Er k)).mp (hp_rad k))
  have hp_ext : ∀ k, ∀ x : ℝ, lineDunklQESHamExt a b μ n (lineDunklQESAnsatz a b ε (p k)) x =
      E k * lineDunklQESAnsatz a b ε (p k) x := fun k x ↦ by
    rw [← lineDunklQESHam_eq_ext a b μ n ((contDiff_lineDunklQESAnsatz a b ε (p k)).of_le le_top)
      x]
    exact hp_ham k x
  refine ⟨E, p, hE_mono, hp_monic, hp_ham, hp_ext, hp_nodal,
    fun k ↦ by simpa only [sq] using integrable_lineDunklQESAnsatz_mul ha b hμ ε ε (p k) (p k),
    fun j k hjk ↦ by
      rw [integral_lineDunklQESAnsatz_mul_of_same_parity a b μ ε (p j) (p k), hp_orth j k hjk,
        mul_zero],
    fun k ε' hε' hne q ↦
      integral_lineDunklQESAnsatz_mul_eq_zero_of_ne_parity a b μ hε hε' hne.symm (p k) q,
    fun E' q hq0 hqdeg hqham ↦ by
      obtain ⟨k, hk⟩ := hp_comp (2 * E') q hq0 hqdeg
        ((lineDunklQESHam_ansatz_iff_polyOp a b μ n hε q E').mp hqham)
      exact ⟨k, by dsimp [E]; linarith⟩,
    fun E' q hq0 hqham ↦ by
      by_contra hlt; push Not at hlt
      exact lineDunklQES_no_poly_eigenvalue_below_ground_state ha b hμ n hε
        (hp_monic 0).1.ne_zero (hp_nodal 0) (hp_ham 0) hq0 hqham hlt⟩

/-! ### Section 5: Explicit `n = 0` and `n = 1` QES 1D Solutions (Eqs. (11)–(13)) -/

/-- Repaired `n = 0` QES 1D Dunkl oscillator energy `(μ + ε + 1/2) * b` (Eq. (11), restoring the
missing factor `b` in the source formula `μ + ε + 1/2`). -/
def lineDunklQES_n0_energy (μ : ℝ) (ε : ℕ) (b : ℝ) : ℝ := (μ + (ε : ℝ) + 1 / 2) * b
/-- Definitional expansion of `lineDunklQES_n0_energy`. -/
theorem lineDunklQES_n0_energy_def (μ : ℝ) (ε : ℕ) (b : ℝ) :
    lineDunklQES_n0_energy μ ε b = (μ + (ε : ℝ) + 1 / 2) * b := by rfl
/-- Pointwise evaluation of `lineDunklQES_n0_energy`. -/
@[simp, grind =] theorem lineDunklQES_n0_energy_apply (μ : ℝ) (ε : ℕ) (b : ℝ) :
    lineDunklQES_n0_energy μ ε b = (μ + (ε : ℝ) + 2⁻¹) * b := by
  simp [lineDunklQES_n0_energy_def]

/-- Explicit `n = 0` QES eigenstate for `lineDunklQESHam` on all of `ℝ` (repaired Eq. (11)). -/
theorem lineDunklQES_n0_ham (a b μ : ℝ) {ε : ℕ} (hε : ε = 0 ∨ ε = 1) (x : ℝ) :
    lineDunklQESHam a b μ 0 (lineDunklQESAnsatz a b ε 1) x =
      lineDunklQES_n0_energy μ ε b * lineDunklQESAnsatz a b ε 1 x := by
  refine (lineDunklQESHam_ansatz_iff_polyOp a b μ 0 hε 1 _).mpr ?_ x
  rw [radialQESOscPolyOp_n0 a b (μ - 1 + (ε : ℝ)), lineDunklQES_n0_energy_def]
  congr 1; congr 1; ring

/-- Explicit `n = 0` QES eigenstate for `lineDunklQESHamExt` on all of `ℝ` (Eqs. (10)–(11)). -/
theorem lineDunklQES_n0_hamExt (a b μ : ℝ) {ε : ℕ} (hε : ε = 0 ∨ ε = 1) (x : ℝ) :
    lineDunklQESHamExt a b μ 0 (lineDunklQESAnsatz a b ε 1) x =
      lineDunklQES_n0_energy μ ε b * lineDunklQESAnsatz a b ε 1 x := by
  rw [← lineDunklQESHam_eq_ext a b μ 0 ((contDiff_lineDunklQESAnsatz a b ε 1).of_le le_top) x]
  exact lineDunklQES_n0_ham a b μ hε x

/-- Explicit `n = 1` QES 1D Dunkl oscillator energy branches (`σ = 1` ground, `σ = -1` excited,
Eq. (12)). -/
def lineDunklQES_n1_energy (a b μ σ : ℝ) (ε : ℕ) : ℝ :=
  (μ + (ε : ℝ) + 3 / 2) * b - σ * Real.sqrt (b ^ 2 + 2 * a * (2 * μ + 2 * (ε : ℝ) + 1))
/-- Definitional expansion of `lineDunklQES_n1_energy`. -/
theorem lineDunklQES_n1_energy_def (a b μ σ : ℝ) (ε : ℕ) :
    lineDunklQES_n1_energy a b μ σ ε =
      (μ + (ε : ℝ) + 3 / 2) * b - σ * Real.sqrt (b ^ 2 + 2 * a * (2 * μ + 2 * (ε : ℝ) + 1)) :=
  by rfl
/-- Pointwise evaluation of `lineDunklQES_n1_energy`. -/
@[simp, grind =] theorem lineDunklQES_n1_energy_apply (a b μ σ : ℝ) (ε : ℕ) :
    lineDunklQES_n1_energy a b μ σ ε =
      (μ + (ε : ℝ) + 3 / 2) * b - σ * Real.sqrt (b ^ 2 + 2 * a * (2 * μ + 2 * (ε : ℝ) + 1)) :=
  by rfl

/-- Explicit `n = 1` QES polynomial factor `2 a X + b + σ √(b² + 2a(2μ + 2ε + 1))` (Eq. (13)). -/
def lineDunklQES_n1_poly (a b μ σ : ℝ) (ε : ℕ) : ℝ[X] :=
  2 * C a * X + C (b + σ * Real.sqrt (b ^ 2 + 2 * a * (2 * μ + 2 * (ε : ℝ) + 1)))
/-- Definitional expansion of `lineDunklQES_n1_poly`. -/
theorem lineDunklQES_n1_poly_def (a b μ σ : ℝ) (ε : ℕ) :
    lineDunklQES_n1_poly a b μ σ ε =
      2 * C a * X + C (b + σ * Real.sqrt (b ^ 2 + 2 * a * (2 * μ + 2 * (ε : ℝ) + 1))) := by rfl
/-- Pointwise evaluation of `lineDunklQES_n1_poly`. -/
@[simp, grind =] theorem lineDunklQES_n1_poly_apply (a b μ σ : ℝ) (ε : ℕ) :
    lineDunklQES_n1_poly a b μ σ ε =
      2 * C a * X + (C b + C σ * C (Real.sqrt (b ^ 2 + 2 * a * (2 * μ + 2 * (ε : ℝ) + 1)))) :=
  by simp [lineDunklQES_n1_poly_def]

/-- Explicit `n = 1` QES eigenstate equation for `lineDunklQESHam` (`σ² = 1`, Eqs. (12)–(13)). -/
theorem lineDunklQES_n1_ham (a b μ σ : ℝ) {ε : ℕ} (hε : ε = 0 ∨ ε = 1) (hσ : σ ^ 2 = 1)
    (hΔ : 0 ≤ b ^ 2 + 2 * a * (2 * μ + 2 * (ε : ℝ) + 1)) (x : ℝ) :
    lineDunklQESHam a b μ 1 (lineDunklQESAnsatz a b ε (lineDunklQES_n1_poly a b μ σ ε)) x =
      lineDunklQES_n1_energy a b μ σ ε *
        lineDunklQESAnsatz a b ε (lineDunklQES_n1_poly a b μ σ ε) x := by
  refine (lineDunklQESHam_ansatz_iff_polyOp a b μ 1 hε _ _).mpr ?_ x
  have hΔ' : 0 ≤ b ^ 2 + 2 * a * (2 * (μ - 1 + (ε : ℝ)) + 3) := by
    linarith [show 2 * (μ - 1 + (ε : ℝ)) + 3 = 2 * μ + 2 * (ε : ℝ) + 1 by ring]
  have hop := radialQESOscPolyOp_n1_branch a b (μ - 1 + (ε : ℝ)) σ hσ hΔ'
  dsimp only at hop
  rw [show 2 * (μ - 1 + (ε : ℝ)) + 3 = 2 * μ + 2 * (ε : ℝ) + 1 by ring,
    show b * (2 * (μ - 1 + (ε : ℝ)) + 5) - 2 * σ * Real.sqrt
      (b ^ 2 + 2 * a * (2 * μ + 2 * (ε : ℝ) + 1)) = 2 * lineDunklQES_n1_energy a b μ σ ε by
      rw [lineDunklQES_n1_energy_def]; ring] at hop
  exact hop

/-- Explicit `n = 1` QES eigenstate equation for `lineDunklQESHamExt` (`σ² = 1`, Eqs. (10),
(12)–(13)). -/
theorem lineDunklQES_n1_hamExt (a b μ σ : ℝ) {ε : ℕ} (hε : ε = 0 ∨ ε = 1) (hσ : σ ^ 2 = 1)
    (hΔ : 0 ≤ b ^ 2 + 2 * a * (2 * μ + 2 * (ε : ℝ) + 1)) (x : ℝ) :
    lineDunklQESHamExt a b μ 1 (lineDunklQESAnsatz a b ε (lineDunklQES_n1_poly a b μ σ ε)) x =
      lineDunklQES_n1_energy a b μ σ ε *
        lineDunklQESAnsatz a b ε (lineDunklQES_n1_poly a b μ σ ε) x := by
  rw [← lineDunklQESHam_eq_ext a b μ 1
    ((contDiff_lineDunklQESAnsatz a b ε (lineDunklQES_n1_poly a b μ σ ε)).of_le le_top) x]
  exact lineDunklQES_n1_ham a b μ σ hε hσ hΔ x

/-- Nodal count `0` for the `n = 1` ground-state polynomial (`σ = 1`) when `0 < a`, `-1/2 < μ`. -/
theorem posRootsCount_lineDunklQES_n1_ground {a : ℝ} (ha : 0 < a) (b : ℝ) {μ : ℝ}
    (hμ : -1 / 2 < μ) (ε : ℕ) :
    posRootsCount (lineDunklQES_n1_poly a b μ 1 ε) = 0 := by
  have hl : -3 / 2 < μ - 1 + (ε : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) ε]
  simpa only [lineDunklQES_n1_poly_def, one_mul,
    show 2 * (μ - 1 + (ε : ℝ)) + 3 = 2 * μ + 2 * (ε : ℝ) + 1 by ring] using
    posRootsCount_n1_ground ha b hl

/-- Nodal count `1` for the `n = 1` excited-state polynomial (`σ = -1`) when `0 < a`,
`-1/2 < μ`. -/
theorem posRootsCount_lineDunklQES_n1_excited {a : ℝ} (ha : 0 < a) (b : ℝ) {μ : ℝ}
    (hμ : -1 / 2 < μ) (ε : ℕ) :
    posRootsCount (lineDunklQES_n1_poly a b μ (-1) ε) = 1 := by
  have hl : -3 / 2 < μ - 1 + (ε : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) ε]
  simpa only [lineDunklQES_n1_poly_def, neg_mul, one_mul, ← sub_eq_add_neg,
    show 2 * (μ - 1 + (ε : ℝ)) + 3 = 2 * μ + 2 * (ε : ℝ) + 1 by ring] using
    posRootsCount_n1_excited ha b hl

end Papers.arxiv_2401_04586

end
end
