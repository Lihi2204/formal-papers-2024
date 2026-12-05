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
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Planar Dunkl Operators, Polar Separation, and Angular Jacobi Eigenfunctions

Formalizes Section 3 of Quesne (2024), `arXiv:2401.04586v1`
(`main.tex` lines 172–193, Eqs. (14)–(16)): 2D Dunkl operators
and Hamiltonian (repaired `-1/2` kinetic sign), polar separation of variables, Jacobi-polynomial
angular eigenfunctions, radial similarity transformation, and weighted planar `L²` integrability.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_04586

open Filter MeasureTheory Polynomial Set
open scoped Topology ENNReal

/-! ### Section 1: 2D Dunkl Operators and Hamiltonian -/

/-- The 2D Dunkl derivative in the first coordinate with parameter `μ₁`. -/
def dunklOp2DX (μ₁ : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dunklAnalyticOp μ₁ (fun x ↦ f (x, p.2)) p.1
theorem dunklOp2DX_def (μ₁ : ℝ) (f : ℝ × ℝ → ℝ) :
    dunklOp2DX μ₁ f = fun p ↦ dunklAnalyticOp μ₁ (fun x ↦ f (x, p.2)) p.1 := by rfl
@[simp, grind =] theorem dunklOp2DX_apply (μ₁ : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dunklOp2DX μ₁ f p = dunklAnalyticOp μ₁ (fun x ↦ f (x, p.2)) p.1 := by rfl

/-- The 2D Dunkl derivative in the second coordinate with parameter `μ₂`. -/
def dunklOp2DY (μ₂ : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  dunklAnalyticOp μ₂ (fun y ↦ f (p.1, y)) p.2
theorem dunklOp2DY_def (μ₂ : ℝ) (f : ℝ × ℝ → ℝ) :
    dunklOp2DY μ₂ f = fun p ↦ dunklAnalyticOp μ₂ (fun y ↦ f (p.1, y)) p.2 := by rfl
@[simp, grind =] theorem dunklOp2DY_apply (μ₂ : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dunklOp2DY μ₂ f p = dunklAnalyticOp μ₂ (fun y ↦ f (p.1, y)) p.2 := by rfl

/-- The 2D Dunkl Hamiltonian with potential `V`, using the repaired kinetic sign `-1/2`. -/
def dunklHamiltonian2D (μ₁ μ₂ : ℝ) (V f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (dunklOp2DX μ₁ (dunklOp2DX μ₁ f) p + dunklOp2DY μ₂ (dunklOp2DY μ₂ f) p) +
    V p * f p
theorem dunklHamiltonian2D_def (μ₁ μ₂ : ℝ) (V f : ℝ × ℝ → ℝ) :
    dunklHamiltonian2D μ₁ μ₂ V f = fun p ↦ -(1 / 2 : ℝ) * (dunklOp2DX μ₁ (dunklOp2DX μ₁ f) p +
      dunklOp2DY μ₂ (dunklOp2DY μ₂ f) p) + V p * f p := by rfl
@[simp, grind =] theorem dunklHamiltonian2D_apply (μ₁ μ₂ : ℝ) (V f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dunklHamiltonian2D μ₁ μ₂ V f p = -(1 / 2 : ℝ) * (dunklOp2DX μ₁ (dunklOp2DX μ₁ f) p +
      dunklOp2DY μ₂ (dunklOp2DY μ₂ f) p) + V p * f p := by rfl

/-- Second iterate of the 1D real-analytic Dunkl operator away from `0`. -/
theorem dunklAnalyticOp_sq_of_ne_zero (μ : ℝ) {g : ℝ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hg : ContDiffAt ℝ 2 g x) (hgn : DifferentiableAt ℝ g (-x)) :
    dunklAnalyticOp μ (dunklAnalyticOp μ g) x =
      deriv (deriv g) x + (2 * μ / x) * deriv g x - (μ / x ^ 2) * (g x - g (-x)) := by
  have hd : HasDerivAt (fun t : ℝ ↦ deriv g t + μ * ((g t - g (-t)) / t))
      (deriv (deriv g) x + μ * (((deriv g x - deriv g (-x) * (-1)) * x -
        (g x - g (-x)) * 1) / x ^ 2)) x :=
    ((hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt.add
      ((((hg.differentiableAt (by norm_num)).hasDerivAt.sub
        (hgn.hasDerivAt.comp x (hasDerivAt_neg x))).div (hasDerivAt_id x) hx).const_mul μ)
  have hev : dunklAnalyticOp μ g =ᶠ[𝓝 x] fun t : ℝ ↦ deriv g t + μ * ((g t - g (-t)) / t) :=
    Filter.mem_of_superset (isOpen_ne.mem_nhds hx) fun _ ht ↦ dunklAnalyticOp_of_ne_zero μ g ht
  rw [dunklAnalyticOp_of_ne_zero μ _ hx, hev.deriv_eq, hd.deriv,
    dunklAnalyticOp_of_ne_zero μ g hx, dunklAnalyticOp_of_ne_zero μ g (neg_ne_zero.mpr hx),
    neg_neg]
  field_simp [hx]; ring

/-- Expanded second-order `x`-Dunkl operator at `(x, y)` with `x ≠ 0`. -/
theorem dunklOp2DX_sq_of_ne_zero (μ₁ : ℝ) (f : ℝ × ℝ → ℝ) {x y : ℝ} (hx : x ≠ 0)
    (hf : ContDiffAt ℝ 2 (fun t ↦ f (t, y)) x)
    (hfn : DifferentiableAt ℝ (fun t ↦ f (t, y)) (-x)) :
    dunklOp2DX μ₁ (dunklOp2DX μ₁ f) (x, y) = deriv (deriv (fun t ↦ f (t, y))) x +
      (2 * μ₁ / x) * deriv (fun t ↦ f (t, y)) x - (μ₁ / x ^ 2) * (f (x, y) - f (-x, y)) := by
  simpa only [dunklOp2DX_apply] using dunklAnalyticOp_sq_of_ne_zero μ₁ hx hf hfn

/-- Expanded second-order `y`-Dunkl operator at `(x, y)` with `y ≠ 0`. -/
theorem dunklOp2DY_sq_of_ne_zero (μ₂ : ℝ) (f : ℝ × ℝ → ℝ) {x y : ℝ} (hy : y ≠ 0)
    (hf : ContDiffAt ℝ 2 (fun s ↦ f (x, s)) y)
    (hfn : DifferentiableAt ℝ (fun s ↦ f (x, s)) (-y)) :
    dunklOp2DY μ₂ (dunklOp2DY μ₂ f) (x, y) = deriv (deriv (fun s ↦ f (x, s))) y +
      (2 * μ₂ / y) * deriv (fun s ↦ f (x, s)) y - (μ₂ / y ^ 2) * (f (x, y) - f (x, -y)) := by
  simpa only [dunklOp2DY_apply] using dunklAnalyticOp_sq_of_ne_zero μ₂ hy hf hfn

/-! ### Section 2: Polar Coordinates and Separation of Variables -/

/-- Polar radius `√(x² + y²)` on `ℝ × ℝ`, matching `(polarCoord p).1`. -/
def polarRadius (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
theorem polarRadius_def : polarRadius = fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by rfl
@[simp, grind =] theorem polarRadius_apply (p : ℝ × ℝ) :
    polarRadius p = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by rfl
/-- `polarRadius p` coincides with `(polarCoord p).1`. -/
theorem polarRadius_eq_polarCoord_fst (p : ℝ × ℝ) : polarRadius p = (polarCoord p).1 := by rfl

/-- Polar angle `arg (x + i y)` on `ℝ × ℝ`, matching `(polarCoord p).2`. -/
def polarAngle (p : ℝ × ℝ) : ℝ := Complex.arg (Complex.equivRealProd.symm p)
theorem polarAngle_def :
    polarAngle = fun p : ℝ × ℝ ↦ Complex.arg (Complex.equivRealProd.symm p) := by rfl
@[simp, grind =] theorem polarAngle_apply (p : ℝ × ℝ) :
    polarAngle p = Complex.arg (Complex.equivRealProd.symm p) := by rfl
/-- `polarAngle p` coincides with `(polarCoord p).2`. -/
theorem polarAngle_eq_polarCoord_snd (p : ℝ × ℝ) : polarAngle p = (polarCoord p).2 := by rfl

/-- Separated polar ansatz `R(ρ) Φ(φ)` on `ℝ × ℝ \ {0}` (and `0` at the origin). -/
def polarSep (R Φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p = 0 then 0 else R (polarRadius p) * Φ (polarAngle p)
theorem polarSep_def (R Φ : ℝ → ℝ) :
    polarSep R Φ = fun p ↦ if p = 0 then 0 else R (polarRadius p) * Φ (polarAngle p) := by rfl
@[simp, grind =] theorem polarSep_apply (R Φ : ℝ → ℝ) (p : ℝ × ℝ) :
    polarSep R Φ p = if p = 0 then 0 else R (polarRadius p) * Φ (polarAngle p) := by rfl
/-- Evaluation of `polarSep` away from the origin. -/
theorem polarSep_of_ne_zero (R Φ : ℝ → ℝ) {p : ℝ × ℝ} (hp : p ≠ 0) :
    polarSep R Φ p = R (polarRadius p) * Φ (polarAngle p) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- Angular Dunkl operator on `(0, 2π)` (away from the coordinate axes). -/
def angularDunklOp (μ₁ μ₂ : ℝ) (Φ : ℝ → ℝ) (φ : ℝ) : ℝ :=
  -deriv (deriv Φ) φ +
    (2 * μ₁ * Real.tan φ - 2 * μ₂ * (Real.cos φ / Real.sin φ)) * deriv Φ φ +
    (μ₁ / (Real.cos φ) ^ 2) * (Φ φ - Φ (Real.pi - φ)) +
    (μ₂ / (Real.sin φ) ^ 2) * (Φ φ - Φ (-φ))
theorem angularDunklOp_def (μ₁ μ₂ : ℝ) (Φ : ℝ → ℝ) :
    angularDunklOp μ₁ μ₂ Φ = fun φ ↦ -deriv (deriv Φ) φ +
      (2 * μ₁ * Real.tan φ - 2 * μ₂ * (Real.cos φ / Real.sin φ)) * deriv Φ φ +
      (μ₁ / (Real.cos φ) ^ 2) * (Φ φ - Φ (Real.pi - φ)) +
      (μ₂ / (Real.sin φ) ^ 2) * (Φ φ - Φ (-φ)) := by rfl
@[simp, grind =] theorem angularDunklOp_apply (μ₁ μ₂ : ℝ) (Φ : ℝ → ℝ) (φ : ℝ) :
    angularDunklOp μ₁ μ₂ Φ φ = -deriv (deriv Φ) φ +
      (2 * μ₁ * Real.tan φ - 2 * μ₂ * (Real.cos φ / Real.sin φ)) * deriv Φ φ +
      (μ₁ / (Real.cos φ) ^ 2) * (Φ φ - Φ (Real.pi - φ)) +
      (μ₂ / (Real.sin φ) ^ 2) * (Φ φ - Φ (-φ)) := by rfl

private lemma polarAngle_neg_snd {x y : ℝ} (hy : y ≠ 0) :
    polarAngle (x, -y) = -polarAngle (x, y) := by
  let z : ℂ := Complex.equivRealProd.symm (x, y)
  simp only [polarAngle_apply, show Complex.equivRealProd.symm (x, -y) = starRingEnd ℂ z from
    Complex.ext rfl (by simp [z]), Complex.arg_conj,
    (Complex.arg_lt_pi_iff.mpr (Or.inr (show z.im ≠ 0 by simp [z, hy]))).ne, ↓reduceIte, z]

private lemma periodic_polarAngle_neg_fst {x y : ℝ} (hy : y ≠ 0) {Φ : ℝ → ℝ}
    (hΦ : ∀ θ, Φ (θ + 2 * Real.pi) = Φ θ) :
    Φ (polarAngle (-x, y)) = Φ (Real.pi - polarAngle (x, y)) := by
  let z : ℂ := Complex.equivRealProd.symm (x, y)
  have harg : Complex.arg (starRingEnd ℂ z) = -Complex.arg z := by simp [Complex.arg_conj,
    (Complex.arg_lt_pi_iff.mpr (Or.inr (show z.im ≠ 0 by simp [z, hy]))).ne]
  rw [polarAngle_apply, polarAngle_apply, show Complex.equivRealProd.symm (-x, y) =
    -(starRingEnd ℂ z) from Complex.ext (by simp [z]) (by simp [z])]
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simp [z, hlt]), harg,
      show -Complex.arg z - Real.pi = (Real.pi - Complex.arg z) - 2 * Real.pi by ring,
      ← hΦ (Real.pi - Complex.arg z - 2 * Real.pi), sub_add_cancel]
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simp [z, hgt]), harg, sub_eq_neg_add]

private lemma sqrt_sq_add_sq_props {b : ℝ} (hb : b ≠ 0) (a : ℝ) :
    ContDiffAt ℝ 2 (fun u : ℝ ↦ Real.sqrt (u ^ 2 + b ^ 2)) a ∧
      deriv (fun u : ℝ ↦ Real.sqrt (u ^ 2 + b ^ 2)) a = a / Real.sqrt (a ^ 2 + b ^ 2) ∧
      deriv (deriv (fun u : ℝ ↦ Real.sqrt (u ^ 2 + b ^ 2))) a =
        b ^ 2 / (Real.sqrt (a ^ 2 + b ^ 2)) ^ 3 := by
  let f : ℝ → ℝ := fun u ↦ Real.sqrt (u ^ 2 + b ^ 2)
  have hpos : ∀ t : ℝ, 0 < t ^ 2 + b ^ 2 := fun _ ↦ by positivity
  have hr_ne : f a ≠ 0 := (Real.sqrt_pos.mpr (hpos a)).ne'
  have h1 : ∀ t : ℝ, HasDerivAt f (t / f t) t := fun t ↦
    ((by simpa using (hasDerivAt_pow 2 t).add_const (b ^ 2) : HasDerivAt
      (fun u : ℝ ↦ u ^ 2 + b ^ 2) (2 * t) t).sqrt (hpos t).ne').congr_deriv (by
      simp [f]; field_simp)
  have hd2 : HasDerivAt (fun t ↦ t / f t) ((1 * f a - a * (a / f a)) / f a ^ 2) a :=
    (hasDerivAt_id a).div (h1 a) hr_ne
  refine ⟨((contDiff_id.pow 2).add contDiff_const).contDiffAt.sqrt (hpos a).ne', (h1 a).deriv, ?_⟩
  rw [show deriv f = fun t ↦ t / f t from funext fun t ↦ (h1 t).deriv, hd2.deriv,
    show (1 * f a - a * (a / f a)) / f a ^ 2 = (f a ^ 2 - a ^ 2) / f a ^ 3 by field_simp [hr_ne],
    Real.sq_sqrt (hpos a).le]; ring

private lemma im_clog_affine {c₀ c₁ : ℂ} {t : ℝ} (hs : (c₁ * (t : ℂ) + c₀).im ≠ 0) :
    ContDiffAt ℝ 2 (fun u : ℝ ↦ (Complex.log (c₁ * (u : ℂ) + c₀)).im) t ∧
      deriv (fun u : ℝ ↦ (Complex.log (c₁ * (u : ℂ) + c₀)).im) t =
        (c₁ / (c₁ * (t : ℂ) + c₀)).im ∧
      deriv (deriv (fun u : ℝ ↦ (Complex.log (c₁ * (u : ℂ) + c₀)).im)) t =
        (-(c₁ ^ 2) / (c₁ * (t : ℂ) + c₀) ^ 2).im := by
  let g : ℝ → ℂ := fun u ↦ c₁ * (u : ℂ) + c₀
  have hg_cd : ContDiffAt ℝ 2 g t :=
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).add contDiff_const).contDiffAt
  have hg_d : ∀ u : ℝ, HasDerivAt g c₁ u := fun u ↦ by
    simpa [g] using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c₁).add_const c₀
  have hlog : ∀ {u : ℝ}, g u ∈ Complex.slitPlane → HasDerivAt (fun v ↦ (Complex.log (g v)).im)
      (c₁ / g u).im u := fun {u} hu ↦ (Complex.imCLM.hasFDerivAt.comp u
    ((hg_d u).clog_real hu).hasFDerivAt).hasDerivAt.congr_deriv (by simp [g])
  have hd_ev : deriv (fun u ↦ (Complex.log (g u)).im) =ᶠ[𝓝 t] fun u ↦ (c₁ / g u).im :=
    Filter.mem_of_superset (hg_cd.continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (Or.inr hs))) fun _ hu ↦ (hlog hu).deriv
  have hd2_im : HasDerivAt (fun u : ℝ ↦ (c₁ / g u).im) (-(c₁ ^ 2) / g t ^ 2).im t :=
    (Complex.imCLM.hasFDerivAt.comp t ((hasDerivAt_const t c₁).div (hg_d t)
      (fun h0 ↦ hs (by simp [g, h0]))).hasFDerivAt).hasDerivAt.congr_deriv (by simp [sq, neg_div])
  exact ⟨Complex.imCLM.contDiff.contDiffAt.comp t
    (((Complex.contDiffAt_log (x := g t) (Or.inr hs) (n := 2)).restrict_scalars ℝ).comp t hg_cd),
    (hlog (Or.inr hs)).deriv, by rw [hd_ev.deriv_eq, hd2_im.deriv]⟩

private lemma secondDeriv_comp_mul_comp (R Φ r θ : ℝ → ℝ) {x : ℝ}
    (hR : ContDiffAt ℝ 2 R (r x)) (hΦ : ContDiffAt ℝ 2 Φ (θ x))
    (hr : ContDiffAt ℝ 2 r x) (hθ : ContDiffAt ℝ 2 θ x) :
    ContDiffAt ℝ 2 (fun t ↦ R (r t) * Φ (θ t)) x ∧ deriv (fun t ↦ R (r t) * Φ (θ t)) x =
        deriv R (r x) * deriv r x * Φ (θ x) + R (r x) * (deriv Φ (θ x) * deriv θ x) ∧
      deriv (deriv (fun t ↦ R (r t) * Φ (θ t))) x =
        (deriv (deriv R) (r x) * (deriv r x) ^ 2 + deriv R (r x) * deriv (deriv r) x) *
          Φ (θ x) + 2 * (deriv R (r x) * deriv r x) * (deriv Φ (θ x) * deriv θ x) +
          R (r x) * (deriv (deriv Φ) (θ x) * (deriv θ x) ^ 2 +
            deriv Φ (θ x) * deriv (deriv θ) x) := by
  let d1 (f : ℝ → ℝ) {z : ℝ} (hf : ContDiffAt ℝ 2 f z) :=
    (hf.differentiableAt (by norm_num)).hasDerivAt
  let d2 (f : ℝ → ℝ) {z : ℝ} (hf : ContDiffAt ℝ 2 f z) :=
    ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hev : deriv (fun t ↦ R (r t) * Φ (θ t)) =ᶠ[𝓝 x] (deriv R ∘ r) * deriv r * (Φ ∘ θ) +
      (R ∘ r) * ((deriv Φ ∘ θ) * deriv θ) := by
    filter_upwards [hr.eventually (by norm_num), hθ.eventually (by norm_num),
      hr.continuousAt.eventually (hR.eventually (by norm_num)),
      hθ.continuousAt.eventually (hΦ.eventually (by norm_num))] with t hrt hθt hRt hΦt
    exact ((d1 R hRt |>.comp t (d1 r hrt)).mul (d1 Φ hΦt |>.comp t (d1 θ hθt))).deriv
  have hRr := (d1 R hR).comp x (d1 r hr); have hΦθ := (d1 Φ hΦ).comp x (d1 θ hθ)
  refine ⟨(hR.comp x hr).mul (hΦ.comp x hθ), (hRr.mul hΦθ).deriv, by
    rw [hev.deriv_eq, ((((d2 R hR |>.comp x (d1 r hr)).mul (d2 r hr)).mul hΦθ).add
      (hRr.mul ((d2 Φ hΦ |>.comp x (d1 θ hθ)).mul (d2 θ hθ)))).deriv]; dsimp; ring⟩

private lemma polarSep_alg (μ₁ μ₂ r0 r1 r2 p0 p1 p2 pmx pmy v0 ρ x y c s : ℝ)
    (hρ : ρ ≠ 0) (hc : c ≠ 0) (hs : s ≠ 0) (hx : x = ρ * c) (hy : y = ρ * s)
    (hcs : c ^ 2 + s ^ 2 = 1) :
    -(1 / 2 : ℝ) * (((r2 * (x / ρ) ^ 2 + r1 * (y ^ 2 / ρ ^ 3)) * p0 + 2 * (r1 * (x / ρ)) *
        (p1 * (-y / ρ ^ 2)) + r0 * (p2 * (-y / ρ ^ 2) ^ 2 + p1 * (2 * x * y / ρ ^ 4))) +
        2 * μ₁ / x * (r1 * (x / ρ) * p0 + r0 * (p1 * (-y / ρ ^ 2))) - μ₁ / x ^ 2 *
        (r0 * p0 - r0 * pmx) + (((r2 * (y / ρ) ^ 2 + r1 * (x ^ 2 / ρ ^ 3)) * p0 +
        2 * (r1 * (y / ρ)) * (p1 * (x / ρ ^ 2)) + r0 * (p2 * (x / ρ ^ 2) ^ 2 +
        p1 * (-2 * x * y / ρ ^ 4))) + 2 * μ₂ / y * (r1 * (y / ρ) * p0 +
        r0 * (p1 * (x / ρ ^ 2))) - μ₂ / y ^ 2 * (r0 * p0 - r0 * pmy))) + v0 * (r0 * p0) =
      (1 / 2 : ℝ) * (-r2 - (2 * μ₁ + 2 * μ₂ + 1) / ρ * r1 + 2 * v0 * r0) * p0 +
        1 / (2 * ρ ^ 2) * r0 * (-p2 + (2 * μ₁ * (s / c) - 2 * μ₂ * (c / s)) * p1 +
          μ₁ / c ^ 2 * (p0 - pmx) + μ₂ / s ^ 2 * (p0 - pmy)) := by
  subst hx hy; field_simp [hρ, hc, hs]
  linear_combination -(c ^ 2 * s ^ 2) * (ρ * r1 * p0 + ρ ^ 2 * r2 * p0 + r0 * p2) * hcs

/-- **Polar separation of variables** for the 2D Dunkl Hamiltonian with radial potential
`q ↦ vRad (polarRadius q)` at any `(x, y)` with `x ≠ 0` and `y ≠ 0`. -/
theorem dunklHamiltonian2D_polarSep (μ₁ μ₂ : ℝ) (vRad R Φ : ℝ → ℝ)
    (hΦ_per : ∀ θ, Φ (θ + 2 * Real.pi) = Φ θ) (hΦ : ContDiff ℝ 2 Φ)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hR : ContDiffAt ℝ 2 R (polarRadius (x, y))) :
    let ρ := polarRadius (x, y); let φ := polarAngle (x, y);
    dunklHamiltonian2D μ₁ μ₂ (fun q ↦ vRad (polarRadius q)) (polarSep R Φ) (x, y) =
      (1 / 2 : ℝ) * (-deriv (deriv R) ρ - ((2 * μ₁ + 2 * μ₂ + 1) / ρ) * deriv R ρ +
        2 * vRad ρ * R ρ) * Φ φ + (1 / (2 * ρ ^ 2)) * R ρ * angularDunklOp μ₁ μ₂ Φ φ := by
  intro ρ φ
  have hρ_ne : ρ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : x ^ 2 + y ^ 2 = ρ ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have ⟨hx_pol, hy_pol⟩ : x = ρ * Real.cos φ ∧ y = ρ * Real.sin φ := by
    simpa [ρ, φ, polarCoord, polarRadius_apply, polarAngle_apply, Prod.ext_iff] using
      (polarCoord.left_inv (Or.inr hy : (x, y) ∈ polarCoord.source)).symm
  have hc_ne : Real.cos φ ≠ 0 := fun hc ↦ hx (by rw [hx_pol, hc, mul_zero])
  have hs_ne : Real.sin φ ≠ 0 := fun hs ↦ hy (by rw [hy_pol, hs, mul_zero])
  have hrf : (fun u : ℝ ↦ polarRadius (u, y)) = fun u ↦ Real.sqrt (u ^ 2 + y ^ 2) := rfl
  have hrs : (fun v : ℝ ↦ polarRadius (x, v)) = fun v ↦ Real.sqrt (v ^ 2 + x ^ 2) :=
    funext fun v ↦ by simp [polarRadius_apply, add_comm]
  have hr1 := sqrt_sq_add_sq_props hy x; have hr1n := sqrt_sq_add_sq_props hy (-x)
  have hr2 := sqrt_sq_add_sq_props hx y; have hr2n := sqrt_sq_add_sq_props hx (-y)
  rw [← hrf] at hr1 hr1n; rw [← hrs] at hr2 hr2n
  have haf : (fun u : ℝ ↦ polarAngle (u, y)) =
      fun u : ℝ ↦ (Complex.log (1 * (u : ℂ) + (y : ℂ) * Complex.I)).im :=
    funext fun u ↦ by simp [polarAngle_apply, Complex.log_im]
  have has : (fun v : ℝ ↦ polarAngle (x, v)) =
      fun v : ℝ ↦ (Complex.log (Complex.I * (v : ℂ) + (x : ℂ))).im :=
    funext fun v ↦ by simp [polarAngle_apply, Complex.log_im, add_comm, mul_comm]
  have hθ1 := im_clog_affine (c₀ := (y : ℂ) * Complex.I) (c₁ := 1) (t := x) (by simp [hy])
  have hθ1n := im_clog_affine (c₀ := (y : ℂ) * Complex.I) (c₁ := 1) (t := -x) (by simp [hy])
  have hθ2 := im_clog_affine (c₀ := (x : ℂ)) (c₁ := Complex.I) (t := y) (by simp [hy])
  have hθ2n := im_clog_affine (c₀ := (x : ℂ)) (c₁ := Complex.I) (t := -y) (by simp [hy])
  rw [← haf] at hθ1 hθ1n; rw [← has] at hθ2 hθ2n
  let z : ℂ := x + y * Complex.I
  have hns : Complex.normSq z = ρ ^ 2 := by rw [Complex.normSq_add_mul_I, hsq]
  have him : (z ^ 2).im = 2 * x * y := by rw [sq]; simp [z]; ring
  have hθ1_d : deriv (fun u ↦ polarAngle (u, y)) x = -y / ρ ^ 2 := by
    rw [hθ1.2.1]; simp [Complex.normSq_add_mul_I, hsq, neg_div]
  have hθ1_d2 : deriv (deriv (fun u ↦ polarAngle (u, y))) x = 2 * x * y / ρ ^ 4 := by
    rw [hθ1.2.2, show (1 : ℂ) * x + y * Complex.I = z by simp [z], Complex.div_im,
      map_pow, hns, him]; simp [z]; ring
  have hθ2_d : deriv (fun v ↦ polarAngle (x, v)) y = x / ρ ^ 2 := by
    rw [hθ2.2.1, show Complex.I * y + x = z by dsimp [z]; ring, Complex.div_im]; simp [z, hns]
  have hθ2_d2 : deriv (deriv (fun v ↦ polarAngle (x, v))) y = -2 * x * y / ρ ^ 4 := by
    rw [hθ2.2.2, show Complex.I * y + x = z by dsimp [z]; ring, Complex.div_im,
      map_pow, hns, him]; simp [z, Complex.I_sq]; ring
  have hXf : (fun t ↦ polarSep R Φ (t, y)) =
      fun t ↦ R (polarRadius (t, y)) * Φ (polarAngle (t, y)) :=
    funext fun _ ↦ polarSep_of_ne_zero R Φ fun h ↦ hy (congrArg Prod.snd h)
  have hYf : (fun s ↦ polarSep R Φ (x, s)) =
      fun s ↦ R (polarRadius (x, s)) * Φ (polarAngle (x, s)) :=
    funext fun _ ↦ polarSep_of_ne_zero R Φ fun h ↦ hx (congrArg Prod.fst h)
  have hXp := secondDeriv_comp_mul_comp R Φ (fun u ↦ polarRadius (u, y))
    (fun u ↦ polarAngle (u, y)) hR hΦ.contDiffAt hr1.1 hθ1.1
  have hYp := secondDeriv_comp_mul_comp R Φ (fun v ↦ polarRadius (x, v))
    (fun v ↦ polarAngle (x, v)) hR hΦ.contDiffAt hr2.1 hθ2.1
  have hR' : ContDiffAt ℝ 2 R ρ := hR
  have hprn : polarRadius (-x, y) = ρ ∧ polarRadius (x, -y) = ρ := by simp [ρ, polarRadius_apply]
  have hDX2 := dunklOp2DX_sq_of_ne_zero μ₁ (polarSep R Φ) hx (hXf ▸ hXp.1)
    ((hXf ▸ ((hprn.1.symm ▸ hR').comp (-x) hr1n.1).mul (hΦ.contDiffAt.comp (-x)
      hθ1n.1)).differentiableAt (by norm_num))
  have hDY2 := dunklOp2DY_sq_of_ne_zero μ₂ (polarSep R Φ) hy (hYf ▸ hYp.1)
    ((hYf ▸ ((hprn.2.symm ▸ hR').comp (-y) hr2n.1).mul (hΦ.contDiffAt.comp (-y)
      hθ2n.1)).differentiableAt (by norm_num))
  rw [dunklHamiltonian2D_apply, hDX2, hDY2, hXf, hYf, hXp.2.1, hXp.2.2, hYp.2.1, hYp.2.2,
    hr1.2.1, hr1.2.2, hθ1_d, hθ1_d2, hr2.2.1, hr2.2.2, hθ2_d, hθ2_d2,
    show Real.sqrt (x ^ 2 + y ^ 2) = ρ from rfl, show Real.sqrt (y ^ 2 + x ^ 2) = ρ by
      rw [add_comm]; rfl, congrFun hXf x, congrFun hXf (-x), congrFun hYf (-y), hprn.1,
    hprn.2, periodic_polarAngle_neg_fst hy hΦ_per, polarAngle_neg_snd hy,
    angularDunklOp_apply, Real.tan_eq_sin_div_cos]
  exact polarSep_alg μ₁ μ₂ (R ρ) (deriv R ρ) (deriv (deriv R) ρ) (Φ φ) (deriv Φ φ)
    (deriv (deriv Φ) φ) (Φ (Real.pi - φ)) (Φ (-φ)) (vRad ρ) ρ x y (Real.cos φ) (Real.sin φ)
    hρ_ne hc_ne hs_ne hx_pol hy_pol (Real.cos_sq_add_sin_sq φ)

/-! ### Section 3: Angular Eigenfunctions, Radial Similarity, and `L²` Integrability -/

/-- Angular quantum number `ν = m + (ε₁ + ε₂) / 2`. -/
def nuVal (ε₁ ε₂ m : ℕ) : ℝ := (m : ℝ) + ((ε₁ + ε₂ : ℕ) : ℝ) / 2
theorem nuVal_def (ε₁ ε₂ m : ℕ) : nuVal ε₁ ε₂ m = (m : ℝ) + ((ε₁ + ε₂ : ℕ) : ℝ) / 2 := by rfl
@[simp, grind =] theorem nuVal_apply (ε₁ ε₂ m : ℕ) :
    nuVal ε₁ ε₂ m = (m : ℝ) + ((ε₁ + ε₂ : ℕ) : ℝ) / 2 := by rfl

/-- Angular separation constant `M² = 4 * ν * (ν + μ₁ + μ₂)`. -/
def M2Val (μ₁ μ₂ ν : ℝ) : ℝ := 4 * ν * (ν + μ₁ + μ₂)
theorem M2Val_def (μ₁ μ₂ ν : ℝ) : M2Val μ₁ μ₂ ν = 4 * ν * (ν + μ₁ + μ₂) := by rfl
@[simp, grind =] theorem M2Val_apply (μ₁ μ₂ ν : ℝ) :
    M2Val μ₁ μ₂ ν = 4 * ν * (ν + μ₁ + μ₂) := by rfl

/-- Explicit angular Dunkl eigenfunctions expressed via `Polynomial.jacobiPoly`. -/
def dunklAngularEigenfun (μ₁ μ₂ : ℝ) (ε₁ ε₂ m : ℕ) (φ : ℝ) : ℝ :=
  (Real.cos φ) ^ ε₁ * (Real.sin φ) ^ ε₂ *
    (jacobiPoly ℝ (μ₂ + (ε₂ : ℝ) - 1 / 2) (μ₁ + (ε₁ : ℝ) - 1 / 2) m).eval (Real.cos (2 * φ))
theorem dunklAngularEigenfun_def (μ₁ μ₂ : ℝ) (ε₁ ε₂ m : ℕ) :
    dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m = fun φ ↦ (Real.cos φ) ^ ε₁ * (Real.sin φ) ^ ε₂ *
      (jacobiPoly ℝ (μ₂ + (ε₂ : ℝ) - 1 / 2) (μ₁ + (ε₁ : ℝ) - 1 / 2) m).eval
        (Real.cos (2 * φ)) := by rfl
@[simp, grind =] theorem dunklAngularEigenfun_apply (μ₁ μ₂ : ℝ) (ε₁ ε₂ m : ℕ) (φ : ℝ) :
    dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m φ = (Real.cos φ) ^ ε₁ * (Real.sin φ) ^ ε₂ *
      (jacobiPoly ℝ (μ₂ + (ε₂ : ℝ) - 1 / 2) (μ₁ + (ε₁ : ℝ) - 1 / 2) m).eval
        (Real.cos (2 * φ)) := by rfl

/-- `2π`-periodicity of `dunklAngularEigenfun`. -/
theorem dunklAngularEigenfun_periodic (μ₁ μ₂ : ℝ) (ε₁ ε₂ m : ℕ) (φ : ℝ) :
    dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m (φ + 2 * Real.pi) =
      dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m φ := by
  simp only [dunklAngularEigenfun_apply, Real.cos_add_two_pi, Real.sin_add_two_pi,
    show 2 * (φ + 2 * Real.pi) = (2 * φ + 2 * Real.pi) + 2 * Real.pi by ring]

/-- Smoothness (`C^∞` / analytic `⊤`) of `dunklAngularEigenfun`. -/
theorem contDiff_dunklAngularEigenfun (μ₁ μ₂ : ℝ) (ε₁ ε₂ m : ℕ) :
    ContDiff ℝ ⊤ (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m) := by
  let P := jacobiPoly ℝ (μ₂ + (ε₂ : ℝ) - 1 / 2) (μ₁ + (ε₁ : ℝ) - 1 / 2) m
  simpa only [dunklAngularEigenfun_def, Function.comp_def, aeval_def, Algebra.algebraMap_self,
    eval₂_id] using ((Real.contDiff_cos.pow ε₁).mul (Real.contDiff_sin.pow ε₂)).mul
    ((contDiff_aeval P (⊤ : WithTop ℕ∞)).comp (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id : ContDiff ℝ ⊤ (fun φ : ℝ ↦ (2 : ℝ) * φ))))

/-- Reflection symmetry under `φ ↦ π - φ` (`x ↦ -x`). -/
theorem dunklAngularEigenfun_reflectX (μ₁ μ₂ : ℝ) (ε₁ ε₂ m : ℕ) (φ : ℝ) :
    dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m (Real.pi - φ) =
      (-1 : ℝ) ^ ε₁ * dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m φ := by
  rw [dunklAngularEigenfun_apply, dunklAngularEigenfun_apply, Real.cos_pi_sub, Real.sin_pi_sub,
    show 2 * (Real.pi - φ) = 2 * Real.pi - 2 * φ by ring, Real.cos_two_pi_sub, neg_pow]; ring

/-- Reflection symmetry under `φ ↦ -φ` (`y ↦ -y`). -/
theorem dunklAngularEigenfun_reflectY (μ₁ μ₂ : ℝ) (ε₁ ε₂ m : ℕ) (φ : ℝ) :
    dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m (-φ) =
      (-1 : ℝ) ^ ε₂ * dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m φ := by
  rw [dunklAngularEigenfun_apply, dunklAngularEigenfun_apply, Real.cos_neg, Real.sin_neg,
    mul_neg, Real.cos_neg, neg_pow]; ring

private lemma hasDerivAt_eval_cos_two (P : ℝ[X]) (θ : ℝ) :
    HasDerivAt (fun t ↦ P.eval (Real.cos (2 * t)))
      ((-4 * Real.cos θ * Real.sin θ) * P.derivative.eval (Real.cos (2 * θ))) θ := by
  refine ((P.hasDerivAt (Real.cos (2 * θ))).comp θ ((Real.hasDerivAt_cos (2 * θ)).comp θ
    (by simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)))).congr_deriv ?_
  simp only [Real.sin_two_mul]; ring

private lemma trig_weight_derivs {ε₁ ε₂ : ℕ} (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1)
    {φ : ℝ} (hc : Real.cos φ ≠ 0) (hs : Real.sin φ ≠ 0) :
    let w : ℝ → ℝ := fun θ ↦ (Real.cos θ) ^ ε₁ * (Real.sin θ) ^ ε₂
    let w' : ℝ → ℝ := fun θ ↦
      (-((ε₁ : ℝ) * (Real.sin θ / Real.cos θ)) + (ε₂ : ℝ) * (Real.cos θ / Real.sin θ)) * w θ
    (∀ θ, Real.cos θ ≠ 0 → Real.sin θ ≠ 0 → HasDerivAt w (w' θ) θ) ∧
      HasDerivAt w' (-((ε₁ + ε₂ : ℝ) ^ 2) * w φ) φ := by
  intro w w'
  have hc_nhds := (isOpen_ne.preimage Real.continuous_cos).mem_nhds hc
  have hs_nhds := (isOpen_ne.preimage Real.continuous_sin).mem_nhds hs
  refine ⟨fun θ hct hst ↦ ?_, ?_⟩ <;> rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
  · simpa [w, w'] using hasDerivAt_const θ (1 : ℝ)
  · simpa [w, w', div_mul_cancel₀ _ hst] using Real.hasDerivAt_sin θ
  · simpa [w, w', neg_mul, div_mul_cancel₀ _ hct] using Real.hasDerivAt_cos θ
  · exact (((Real.hasDerivAt_cos θ).mul (Real.hasDerivAt_sin θ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [w])).congr_deriv
      (by simp [w, w']; field_simp [hct, hst])
  · simpa [w, w'] using hasDerivAt_const φ (0 : ℝ)
  · refine ((Real.hasDerivAt_cos φ).congr_of_eventuallyEq (Filter.mem_of_superset hs_nhds
      fun _ (hst : Real.sin _ ≠ 0) ↦ by simp [w, w']; field_simp [hst])).congr_deriv (by simp [w])
  · refine ((Real.hasDerivAt_sin φ).neg.congr_of_eventuallyEq (Filter.mem_of_superset hc_nhds
      fun _ (hct : Real.cos _ ≠ 0) ↦ by simp [w, w']; field_simp [hct])).congr_deriv (by simp [w])
  · refine ((((Real.hasDerivAt_cos φ).pow 2).sub
      ((Real.hasDerivAt_sin φ).pow 2)).congr_of_eventuallyEq (Filter.mem_of_superset
        (Filter.inter_mem hc_nhds hs_nhds) fun θ ⟨hct, hst⟩ ↦ by
          have hct' : Real.cos θ ≠ 0 := hct; have hst' : Real.sin θ ≠ 0 := hst
          simp [w, w']; field_simp [hct', hst']; ring)).congr_deriv (by simp [w]; ring)

/-- Eigenvalue equation `angularDunklOp μ₁ μ₂ Φ φ = M2Val μ₁ μ₂ (nuVal ε₁ ε₂ m) * Φ φ`
derived from `Polynomial.jacobiPoly_ode`. -/
theorem angularDunklOp_dunklAngularEigenfun (μ₁ μ₂ : ℝ) {ε₁ ε₂ : ℕ}
    (hε₁ : ε₁ = 0 ∨ ε₁ = 1) (hε₂ : ε₂ = 0 ∨ ε₂ = 1) (m : ℕ) {φ : ℝ}
    (hc : Real.cos φ ≠ 0) (hs : Real.sin φ ≠ 0) :
    angularDunklOp μ₁ μ₂ (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m) φ =
      M2Val μ₁ μ₂ (nuVal ε₁ ε₂ m) * dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m φ := by
  let α : ℝ := μ₂ + (ε₂ : ℝ) - 1 / 2; let β : ℝ := μ₁ + (ε₁ : ℝ) - 1 / 2
  set P : ℝ[X] := jacobiPoly ℝ α β m
  let w : ℝ → ℝ := fun θ ↦ (Real.cos θ) ^ ε₁ * (Real.sin θ) ^ ε₂
  let Q : ℝ → ℝ := fun θ ↦ P.eval (Real.cos (2 * θ))
  let w' : ℝ → ℝ := fun θ ↦
    (-((ε₁ : ℝ) * (Real.sin θ / Real.cos θ)) + (ε₂ : ℝ) * (Real.cos θ / Real.sin θ)) * w θ
  let Q' : ℝ → ℝ := fun θ ↦ (-4 * Real.cos θ * Real.sin θ) * P.derivative.eval (Real.cos (2 * θ))
  obtain ⟨hw_d, hw_d2⟩ := trig_weight_derivs hε₁ hε₂ hc hs
  have hcs_d : HasDerivAt (fun θ ↦ -4 * Real.cos θ * Real.sin θ) (-4 * Real.cos (2 * φ)) φ :=
    (((Real.hasDerivAt_cos φ).const_mul (-4 : ℝ)).mul (Real.hasDerivAt_sin φ)).congr_deriv
      (by rw [Real.cos_two_mul']; ring)
  have hQ_d2 : HasDerivAt Q' (16 * (Real.cos φ) ^ 2 * (Real.sin φ) ^ 2 *
      P.derivative.derivative.eval (Real.cos (2 * φ)) -
      4 * Real.cos (2 * φ) * P.derivative.eval (Real.cos (2 * φ))) φ :=
    (hcs_d.mul (hasDerivAt_eval_cos_two P.derivative φ)).congr_deriv (by ring)
  have hΦ_eq : dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m = w * Q :=
    funext fun θ ↦ by simp [dunklAngularEigenfun_apply, w, Q, P, α, β]
  have hev : deriv (dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m) =ᶠ[𝓝 φ] w' * Q + w * Q' :=
    Filter.mem_of_superset (Filter.inter_mem ((isOpen_ne.preimage Real.continuous_cos).mem_nhds
      hc) ((isOpen_ne.preimage Real.continuous_sin).mem_nhds hs)) fun θ ⟨hct, hst⟩ ↦ by
      rw [hΦ_eq]; exact ((hw_d θ hct hst).mul (hasDerivAt_eval_cos_two P θ)).deriv
  have hode := congrArg (eval (Real.cos (2 * φ))) (jacobiPoly_ode ℝ α β m)
  simp only [eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, eval_zero] at hode
  change (1 - Real.cos (2 * φ) ^ 2) * P.derivative.derivative.eval (Real.cos (2 * φ)) +
    (β - α - (α + β + 2) * Real.cos (2 * φ)) * P.derivative.eval (Real.cos (2 * φ)) +
    (m : ℝ) * (m + α + β + 1) * P.eval (Real.cos (2 * φ)) = 0 at hode
  have he1 : (-1 : ℝ) ^ ε₁ = 1 - 2 * (ε₁ : ℝ) := by rcases hε₁ with rfl | rfl <;> norm_num
  have he2 : (-1 : ℝ) ^ ε₂ = 1 - 2 * (ε₂ : ℝ) := by rcases hε₂ with rfl | rfl <;> norm_num
  rw [angularDunklOp_apply, dunklAngularEigenfun_reflectX, dunklAngularEigenfun_reflectY,
    he1, he2, hev.deriv_eq.trans ((hw_d2.mul (hasDerivAt_eval_cos_two P φ)).add
      ((hw_d φ hc hs).mul hQ_d2)).deriv, hΦ_eq,
    ((hw_d φ hc hs).mul (hasDerivAt_eval_cos_two P φ)).deriv, Real.tan_eq_sin_div_cos,
    M2Val_apply, nuVal_apply, Nat.cast_add]
  dsimp only [Q, w', Q', α, β, Pi.mul_apply] at *
  rw [Real.cos_two_mul] at hode ⊢; field_simp [hc, hs]; rw [Real.sin_sq]
  linear_combination -16 * w φ * Real.cos φ ^ 2 * (1 - Real.cos φ ^ 2) * hode

/-- Existence of a point `φ` away from the axes where `dunklAngularEigenfun` is nonzero. -/
theorem exists_ne_zero_dunklAngularEigenfun (μ₁ μ₂ : ℝ) (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂)
    (ε₁ ε₂ m : ℕ) :
    ∃ φ : ℝ, Real.cos φ ≠ 0 ∧ Real.sin φ ≠ 0 ∧ dunklAngularEigenfun μ₁ μ₂ ε₁ ε₂ m φ ≠ 0 := by
  let α : ℝ := μ₂ + (ε₂ : ℝ) - 1 / 2; let β : ℝ := μ₁ + (ε₁ : ℝ) - 1 / 2
  let P : ℝ[X] := jacobiPoly ℝ α β m
  have hP_ne : P ≠ 0 := fun h0 ↦ coeff_jacobiPoly_self_ne_zero α β m (fun k _ ↦ by
    have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    dsimp only [α, β]; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) ε₁,
      Nat.cast_nonneg (α := ℝ) ε₂]) (by simp [P, h0])
  have h_inj : InjOn (fun φ : ℝ ↦ Real.cos (2 * φ)) (Ioo 0 (Real.pi / 2)) := fun a ha b hb hab ↦
    by linarith [Real.strictAntiOn_cos.injOn (⟨by linarith [ha.1], by linarith [ha.2]⟩ :
        2 * a ∈ Icc 0 Real.pi) (⟨by linarith [hb.1], by linarith [hb.2]⟩ :
        2 * b ∈ Icc 0 Real.pi) hab]
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hy_nroot⟩ :=
    (((Ioo_infinite (by positivity : (0 : ℝ) < Real.pi / 2)).image h_inj).sdiff
      P.roots.toFinset.finite_toSet).nonempty
  have hc : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, hφ.2], hφ.2⟩).ne'
  have hs : Real.sin φ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.1, hφ.2])).ne'
  refine ⟨φ, hc, hs, ?_⟩; rw [dunklAngularEigenfun_apply]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero ε₁ hc) (pow_ne_zero ε₂ hs))
    fun hev ↦ hy_nroot (Multiset.mem_toFinset.mpr ((mem_roots hP_ne).mpr hev))

/-- **Radial similarity transformation**: substituting `R(r) = r^{-(μ₁ + μ₂ + 1/2)} Q(r)`
converts the first-derivative radial Dunkl operator into a Schrödinger centrifugal term with
effective angular momentum `l = 2ν + μ₁ + μ₂ - 1/2`. -/
theorem radialSimilarity_eq (μ₁ μ₂ ν : ℝ) {Q : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hQ : ContDiffAt ℝ 2 Q ρ) :
    let R : ℝ → ℝ := fun r ↦ r ^ (-(μ₁ + μ₂ + 1 / 2)) * Q r;
    let l : ℝ := 2 * ν + μ₁ + μ₂ - 1 / 2;
    -deriv (deriv R) ρ - ((2 * μ₁ + 2 * μ₂ + 1) / ρ) * deriv R ρ +
        (M2Val μ₁ μ₂ ν / ρ ^ 2) * R ρ =
      ρ ^ (-(μ₁ + μ₂ + 1 / 2)) * (-deriv (deriv Q) ρ + (l * (l + 1) / ρ ^ 2) * Q ρ) := by
  intro R l; set c : ℝ := -(μ₁ + μ₂ + 1 / 2); have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hp : ∀ r, 0 < r → HasDerivAt (fun t : ℝ ↦ t ^ c) (c * r ^ (c - 1)) r := fun _ hr ↦
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hp2 : HasDerivAt (fun r : ℝ ↦ c * r ^ (c - 1)) (c * (c - 1) * ρ ^ (c - 2)) ρ :=
    ((Real.hasDerivAt_rpow_const (x := ρ) (p := c - 1) (Or.inl hρ_ne)).const_mul c).congr_deriv
      (by rw [show c - 1 - 1 = c - 2 by ring]; ring)
  have hQ1 := (hQ.differentiableAt (by norm_num)).hasDerivAt
  have hQ2 := ((hQ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  have hev : deriv R =ᶠ[𝓝 ρ] (fun r ↦ c * r ^ (c - 1)) * Q + (fun t ↦ t ^ c) * deriv Q := by
    filter_upwards [Ioi_mem_nhds hρ, hQ.eventually (by norm_num)] with r hr hQr
    exact ((hp r hr).mul (hQr.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hc1 : ρ ^ (c - 1) = ρ ^ c / ρ := by rw [Real.rpow_sub hρ, Real.rpow_one]
  have hc2 : ρ ^ (c - 2) = ρ ^ c / ρ ^ 2 := by rw [Real.rpow_sub hρ]; norm_num
  have hR1 : deriv R ρ = c * ρ ^ (c - 1) * Q ρ + ρ ^ c * deriv Q ρ := ((hp ρ hρ).mul hQ1).deriv
  rw [hev.deriv_eq.trans ((hp2.mul hQ1).add ((hp ρ hρ).mul hQ2)).deriv, hR1, hc1, hc2,
    M2Val_apply]
  dsimp only [R, l]; rw [show c = -(μ₁ + μ₂ + 1 / 2) from rfl]; field_simp [hρ_ne]; ring

private lemma intervalIntegrable_cos_sin_rpow_half_pi (r₁ r₂ : ℝ) (hr₁ : -1 < r₁)
    (hr₂ : -1 < r₂) :
    IntervalIntegrable (fun φ : ℝ ↦ |Real.cos φ| ^ r₁ * |Real.sin φ| ^ r₂) volume
      0 (Real.pi / 2) := by
  let a : ℝ := min r₁ 0; let b : ℝ := min r₂ 0; let C : ℝ := (2 / Real.pi) ^ (a + b)
  let g : ℝ → ℝ := fun φ ↦ C * (|φ - Real.pi / 2| ^ a * |φ - 0| ^ b)
  have ha : -1 < a := lt_min hr₁ (by norm_num); have hb : -1 < b := lt_min hr₂ (by norm_num)
  have hcs_pos : ∀ φ ∈ Ioo (0 : ℝ) (Real.pi / 2), 0 < Real.cos φ ∧ 0 < Real.sin φ :=
    fun φ hφ ↦ ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, hφ.2], hφ.2⟩,
      Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.1, hφ.2])⟩
  have hg_int : IntervalIntegrable g volume 0 (Real.pi / 2) :=
    ((TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := 0) (q := Real.pi / 2)
      hb ha).congr fun _ _ ↦ by ring).const_mul C
  have hset : uIoc 0 (Real.pi / 2) =ᵐ[volume] Ioo 0 (Real.pi / 2) := by
    rw [uIoc_of_le (by positivity)]; exact Ioo_ae_eq_Ioc.symm
  refine hg_int.mono_fun' (by
    rw [Measure.restrict_congr_set hset]
    exact ((Real.continuous_cos.abs.continuousOn.rpow_const fun φ hφ ↦
      Or.inl (abs_pos.mpr (hcs_pos φ hφ).1.ne').ne').mul
      (Real.continuous_sin.abs.continuousOn.rpow_const fun φ hφ ↦
        Or.inl (abs_pos.mpr (hcs_pos φ hφ).2.ne').ne')).aestronglyMeasurable
      measurableSet_Ioo) ?_
  change ∀ᵐ φ ∂volume.restrict (uIoc 0 (Real.pi / 2)),
    ‖|Real.cos φ| ^ r₁ * |Real.sin φ| ^ r₂‖ ≤ g φ
  rw [ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (by positivity)]
  filter_upwards [ae_iff.mpr (by simp : volume {φ : ℝ | ¬φ ≠ Real.pi / 2} = 0)] with φ hne hIoc
  have hφ : φ ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨hIoc.1, lt_of_le_of_ne hIoc.2 hne⟩
  obtain ⟨hc, hs⟩ := hcs_pos φ hφ; have hp2 : 0 < 2 / Real.pi := by positivity
  have hj2 : 2 / Real.pi * (Real.pi / 2 - φ) ≤ Real.cos φ := Real.sin_pi_div_two_sub φ ▸
    Real.mul_le_sin (by linarith [hφ.2]) (by linarith [hφ.1])
  have hca : Real.cos φ ^ r₁ ≤ (2 / Real.pi) ^ a * |φ - Real.pi / 2| ^ a :=
    (Real.rpow_le_rpow_of_exponent_ge hc (Real.cos_le_one φ) (min_le_left r₁ 0)).trans
      ((Real.rpow_le_rpow_of_nonpos (mul_pos hp2 (sub_pos.mpr hφ.2)) hj2
        (min_le_right r₁ 0)).trans_eq (by rw [Real.mul_rpow hp2.le (sub_pos.mpr hφ.2).le,
          abs_sub_comm, abs_of_pos (sub_pos.mpr hφ.2)]))
  have hsb : Real.sin φ ^ r₂ ≤ (2 / Real.pi) ^ b * |φ - 0| ^ b :=
    (Real.rpow_le_rpow_of_exponent_ge hs (Real.sin_le_one φ) (min_le_left r₂ 0)).trans
      ((Real.rpow_le_rpow_of_nonpos (mul_pos hp2 hφ.1) (Real.mul_le_sin hφ.1.le hφ.2.le)
        (min_le_right r₂ 0)).trans_eq (by rw [Real.mul_rpow hp2.le hφ.1.le, sub_zero,
          abs_of_pos hφ.1]))
  rw [Real.norm_of_nonneg (by positivity), abs_of_pos hc, abs_of_pos hs]
  exact (mul_le_mul hca hsb (Real.rpow_nonneg hs.le _) (by positivity)).trans_eq
    (by simp only [g, C, Real.rpow_add hp2]; ring)

private lemma integrableOn_abs_cos_sin_rpow (r₁ r₂ : ℝ) (hr₁ : -1 < r₁) (hr₂ : -1 < r₂) :
    IntegrableOn (fun φ : ℝ ↦ |Real.cos φ| ^ r₁ * |Real.sin φ| ^ r₂)
      (Ioo (-Real.pi) Real.pi) := by
  have h02 : IntervalIntegrable (fun φ : ℝ ↦ |Real.cos φ| ^ r₁ * |Real.sin φ| ^ r₂) volume
      (Real.pi / 2) Real.pi := by
    have hsw := (intervalIntegrable_cos_sin_rpow_half_pi r₂ r₁ hr₂ hr₁).comp_add_right
      (-(Real.pi / 2))
    rw [zero_sub, neg_neg, sub_neg_eq_add,
      show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at hsw
    exact hsw.congr fun φ _ ↦ by rw [show φ + -(Real.pi / 2) = φ - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, abs_neg]; ring
  have hpos := (intervalIntegrable_cos_sin_rpow_half_pi r₁ r₂ hr₁ hr₂).trans h02
  have hneg : IntervalIntegrable (fun φ : ℝ ↦ |Real.cos φ| ^ r₁ * |Real.sin φ| ^ r₂) volume
      (-Real.pi) 0 := by
    rw [IntervalIntegrable.iff_comp_neg, neg_zero, neg_neg]
    simpa [Real.cos_neg, Real.sin_neg, abs_neg] using hpos.symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])).mp
    (hneg.trans hpos)

/-- **Planar weighted `L²` integrability** of `polarSep R Φ` from 1D radial weighted `L²`
integrability when `-1 / 2 < μ₁` and `-1 / 2 < μ₂`. -/
theorem integrable_polarSep_weight {μ₁ μ₂ : ℝ} (hμ₁ : -1 / 2 < μ₁) (hμ₂ : -1 / 2 < μ₂)
    {R Φ : ℝ → ℝ} (hΦ : Continuous Φ) (hR_cont : ContinuousOn R (Ioi 0))
    (hR_int : IntegrableOn (fun ρ ↦ ρ ^ (2 * μ₁ + 2 * μ₂ + 1) * (R ρ) ^ 2) (Ioi 0)) :
    Integrable (fun p : ℝ × ℝ ↦ |p.1| ^ (2 * μ₁) * |p.2| ^ (2 * μ₂) * (polarSep R Φ p) ^ 2) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ |p.1| ^ (2 * μ₁) * |p.2| ^ (2 * μ₂) * (polarSep R Φ p) ^ 2
  have hrest : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (polarSep R Φ p) ^ 2) := by
    rw [← Measure.restrict_univ (μ := volume),
      ← Measure.restrict_congr_set polarCoord_source_ae_eq_univ]
    exact ((((hR_cont.comp polarCoord.continuousOn_toFun.fst fun _ hp ↦
      (polarCoord.map_source hp).1).mul (hΦ.continuousOn.comp polarCoord.continuousOn_toFun.snd
      (mapsTo_univ _ _))).pow 2).congr fun p hp ↦ by
        rw [polarSep_of_ne_zero R Φ fun h0 ↦ by subst h0; rcases hp with h | h <;> simp at h]
        rfl).aestronglyMeasurable polarCoord.open_source.measurableSet
  have hbase := integrableOn_abs_cos_sin_rpow (2 * μ₁) (2 * μ₂) (by linarith) (by linarith)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hΦ.continuousOn.pow 2) : ContinuousOn (fun φ ↦ (Φ φ) ^ 2) (Icc (-Real.pi) Real.pi))
  have hΦ_int : IntegrableOn
      (fun φ : ℝ ↦ |Real.cos φ| ^ (2 * μ₁) * |Real.sin φ| ^ (2 * μ₂) * (Φ φ) ^ 2)
      (Ioo (-Real.pi) Real.pi) := by
    refine (hbase.const_mul C).mono'
      (hbase.aestronglyMeasurable.mul ((hΦ.pow 2).measurable.aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
    rw [Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      (by simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using
        hC φ ⟨hφ.1.le, hφ.2.le⟩) (by positivity)).trans_eq (by ring)
  refine ⟨(((continuous_abs.comp continuous_fst).measurable.pow_const _).mul
    ((continuous_abs.comp continuous_snd).measurable.pow_const _)).aestronglyMeasurable.mul
    hrest, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ by positivity),
    ← _root_.lintegral_comp_polarCoord_symm]
  have hcongr : EqOn (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 • ENNReal.ofReal (g (polarCoord.symm q)))
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ (2 * μ₁ + 2 * μ₂ + 1) * (R q.1) ^ 2) *
        ENNReal.ofReal (|Real.cos q.2| ^ (2 * μ₁) * |Real.sin q.2| ^ (2 * μ₂) *
          (Φ q.2) ^ 2)) polarCoord.target := by
    rintro ⟨ρ, φ⟩ hq; dsimp only; have hρ : 0 < ρ := hq.1
    have hsymm : polarCoord.symm (ρ, φ) ≠ 0 := fun h0 ↦ by
      have hm := polarCoord.map_target hq; rw [h0] at hm; rcases hm with h | h <;> simp at h
    rw [smul_eq_mul, ← ENNReal.ofReal_mul hρ.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [g]
    rw [polarSep_of_ne_zero R Φ hsymm, polarRadius_eq_polarCoord_fst,
      polarAngle_eq_polarCoord_snd, polarCoord.right_inv hq, polarCoord_symm_apply]
    dsimp only; rw [abs_mul, abs_mul, abs_of_pos hρ, Real.mul_rpow hρ.le (abs_nonneg _),
      Real.mul_rpow hρ.le (abs_nonneg _), Real.rpow_add hρ, Real.rpow_add hρ, Real.rpow_one]; ring
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hR_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      hΦ_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  exact ENNReal.mul_lt_top ((hasFiniteIntegral_iff_ofReal (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
      exact mul_nonneg (Real.rpow_nonneg hρ.le _) (sq_nonneg _))).mp
    hR_int.hasFiniteIntegral) ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
    fun _ ↦ by positivity)).mp hΦ_int.hasFiniteIntegral)

end Papers.arxiv_2401_04586

end
end
