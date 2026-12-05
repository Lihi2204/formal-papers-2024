module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. Dowker, "Casimir energy of hyperbolic
   elements", arXiv:2402.04107 (v1), https://arxiv.org/abs/2402.04107. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04107.IdentityZeta
public import Papers.arxiv_2402_04107.GeodesicHeatKernelSum
public import Papers.arxiv_2402_04107.HyperbolicZeta
public import PaperLib.NumberTheory.SelbergZeta.Defs

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Cartier–Voros Conformal Zeta Representation, Logarithmic Derivative, and Mellin Recovery

This module formalizes Section 5 (`eq. (candv)` and its logarithmic-derivative / Mellin-recovery /
convergence analysis, `main.tex` lines 2485–2496) of J. S. Dowker,
*"Casimir energy of hyperbolic elements"*, `arXiv:2402.04107v1`, under standard Lean axioms.

## Main declarations

- **Identity contribution on `Γ_g`**: `candvIdentityTerm`, `hyperbolicSurfaceGroup_genus_and_candv`,
  bridging `TauCeti.Fuchsian.surfaceGenus` on `hyperbolicSurfaceGroup` with `compactSurfaceIdZeta`.
- **Selberg Euler product logarithm & logarithmic derivative**:
  `selbergLogTerm`, `selbergLogDerivTerm`, `selbergLogDerivSeries`,
  `selbergLogTerm_eq_neg_tsum_exp_div_sinh`, `cexp_tsum_selbergLogTerm_eq_selbergEulerProduct`,
  `hasDerivAt_selbergEulerProduct`, `logDeriv_selbergEulerProduct`,
  `logDeriv_selbergEulerProduct_shift_half`.
- **Termwise and single-geodesic Mellin recovery in `(candv)` (with repaired `κ^(-2s)`)**:
  `cartierVorosIntegrandTerm`, `cartierVorosSingleGeodesicIntegrand`,
  `sin_pi_mul_Gamma_one_sub_two_mul`, `integrableOn_cartierVorosIntegrandTerm`,
  `cartierVorosIntegrandTerm_integral_eq`, `cartierVorosSingleGeodesicIntegrand_integral_eq`,
  `cartierVorosSingleGeodesicIntegrand_integral_eq_polylog`.
- **Literal `κ^(2s)` exponent counterexamples**:
  `cartierVorosLiteralTerm`, `not_integrableOn_cartierVorosLiteralTerm_neg_half`,
  `cartierVorosLiteralTerm_neg_fourth_ne_hypzet`.
- **Non-vacuity on `Γ₂`**: `genusTwoSurface_cartierVoros_nonvacuity`.
-/

public section

namespace Papers.arxiv_2402_04107

open Complex Filter MeasureTheory Set Topology UpperHalfPlane
open TauCeti.Fuchsian
open scoped MatrixGroups

/-! ### 1. Identity Term & Genus Bridge (`(candv)` First Term) -/

/-- The identity contribution `(1 - g) / cos(π s) * ζ_{S²}(s)` appearing as the first term of the
Cartier–Voros trace formula `(candv)` for a compact hyperbolic surface of genus `g`. -/
noncomputable def candvIdentityTerm (g : ℕ) (s : ℂ) : ℂ :=
  ((1 - (g : ℂ)) / Complex.cos ((Real.pi : ℂ) * s)) * zetaS2 s

/-- Unapplied definitional equality for `candvIdentityTerm`. -/
theorem candvIdentityTerm_def :
    candvIdentityTerm = fun (g : ℕ) (s : ℂ) ↦
      ((1 - (g : ℂ)) / Complex.cos ((Real.pi : ℂ) * s)) * zetaS2 s := by
  funext g s; rw [candvIdentityTerm]

/-- Pointwise evaluation formula for `candvIdentityTerm`. -/
@[simp]
theorem candvIdentityTerm_apply (g : ℕ) (s : ℂ) :
    candvIdentityTerm g s = ((1 - (g : ℂ)) / Complex.cos ((Real.pi : ℂ) * s)) * zetaS2 s := by
  rw [candvIdentityTerm]

/-- Bridges `TauCeti.Fuchsian.surfaceGenus` on the explicit genus-`g` surface group
`Γ_g := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg` (`g ≥ 2`) with `compactSurfaceIdZeta`
and the exact `(1 - g) / cos(π s) * zetaS2 s` first term of `(candv)`. -/
theorem hyperbolicSurfaceGroup_genus_and_candv {g : ℕ} (hg : 2 ≤ g) {s : ℂ}
    (hno_neg : ∀ n : ℕ, s ≠ -(n : ℂ)) (hcos : Complex.cos ((Real.pi : ℂ) * s) ≠ 0)
    (hs1 : s ≠ 1) :
    let Γg := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup hg
    surfaceGenus Γg = g ∧
      (((covolume Γg ℍ).toReal : ℝ) : ℂ) * zetaId s = candvIdentityTerm (surfaceGenus Γg) s ∧
      compactSurfaceIdZeta (surfaceGenus Γg) s = candvIdentityTerm g s := by
  dsimp only
  have hgen := surfaceGenus_hyperbolicSurfaceGroup hg
  refine ⟨hgen, ?_, ?_⟩
  · rw [hgen, candvIdentityTerm_apply]
    exact covolume_mul_zetaId_eq_candv_first_term hg hno_neg hcos hs1
  · rw [hgen, candvIdentityTerm_apply]
    exact compactSurfaceIdZeta_eq_candv_first_term g hno_neg hcos hs1

/-! ### 2. Selberg Euler Product Logarithm and Logarithmic Derivative -/

/-- Single primitive-geodesic logarithm factor `∑' n : ℕ, log (1 - N(P)^(-w - n))` of the Selberg
Euler product. -/
noncomputable def selbergLogTerm {Γ : Subgroup PSL(2, ℝ)} (P : PrimitiveGeodesic Γ)
    (w : ℂ) : ℂ :=
  ∑' n : ℕ, Complex.log (1 - (P.norm : ℂ) ^ (-w - (n : ℂ)))

/-- Unapplied definitional equality for `selbergLogTerm`. -/
theorem selbergLogTerm_def {Γ : Subgroup PSL(2, ℝ)} (P : PrimitiveGeodesic Γ) :
    selbergLogTerm P = fun w : ℂ ↦
      ∑' n : ℕ, Complex.log (1 - (P.norm : ℂ) ^ (-w - (n : ℂ))) := by
  funext w; rw [selbergLogTerm]

/-- Pointwise evaluation formula for `selbergLogTerm`. -/
@[simp]
theorem selbergLogTerm_apply {Γ : Subgroup PSL(2, ℝ)} (P : PrimitiveGeodesic Γ) (w : ℂ) :
    selbergLogTerm P w = ∑' n : ℕ, Complex.log (1 - (P.norm : ℂ) ^ (-w - (n : ℂ))) := by
  rw [selbergLogTerm]

/-- Single `(P, k)` summand
`l(P) * exp(-(k + 1)(w - 1/2) l(P)) / (2 sinh((k + 1) l(P) / 2))` of the logarithmic derivative
of `selbergEulerProduct Γ`. -/
noncomputable def selbergLogDerivTerm {Γ : Subgroup PSL(2, ℝ)} (P : PrimitiveGeodesic Γ)
    (w : ℂ) (k : ℕ) : ℂ :=
  (P.length : ℂ) * Complex.exp (-((k + 1 : ℂ) * (w - 1 / 2) * (P.length : ℂ))) /
    ((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ)

/-- Unapplied definitional equality for `selbergLogDerivTerm`. -/
theorem selbergLogDerivTerm_def {Γ : Subgroup PSL(2, ℝ)} (P : PrimitiveGeodesic Γ) :
    selbergLogDerivTerm P = fun (w : ℂ) (k : ℕ) ↦
      (P.length : ℂ) * Complex.exp (-((k + 1 : ℂ) * (w - 1 / 2) * (P.length : ℂ))) /
        ((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ) := by
  funext w k; rw [selbergLogDerivTerm]

/-- Pointwise evaluation formula for `selbergLogDerivTerm`. -/
@[simp]
theorem selbergLogDerivTerm_apply {Γ : Subgroup PSL(2, ℝ)} (P : PrimitiveGeodesic Γ)
    (w : ℂ) (k : ℕ) :
    selbergLogDerivTerm P w k =
      (P.length : ℂ) * Complex.exp (-((k + 1 : ℂ) * (w - 1 / 2) * (P.length : ℂ))) /
        ((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ) := by
  rw [selbergLogDerivTerm]

/-- Total logarithmic derivative series `∑' P, ∑' k, selbergLogDerivTerm P w k` of the Selberg
Euler product. -/
noncomputable def selbergLogDerivSeries (Γ : Subgroup PSL(2, ℝ)) (w : ℂ) : ℂ :=
  ∑' P : PrimitiveGeodesic Γ, ∑' k : ℕ, selbergLogDerivTerm P w k

/-- Unapplied definitional equality for `selbergLogDerivSeries`. -/
theorem selbergLogDerivSeries_def (Γ : Subgroup PSL(2, ℝ)) :
    selbergLogDerivSeries Γ = fun w : ℂ ↦
      ∑' P : PrimitiveGeodesic Γ, ∑' k : ℕ, selbergLogDerivTerm P w k := by
  funext w; rw [selbergLogDerivSeries]

/-- Pointwise evaluation formula for `selbergLogDerivSeries`. -/
@[simp]
theorem selbergLogDerivSeries_apply (Γ : Subgroup PSL(2, ℝ)) (w : ℂ) :
    selbergLogDerivSeries Γ w =
      ∑' P : PrimitiveGeodesic Γ, ∑' k : ℕ, selbergLogDerivTerm P w k := by
  rw [selbergLogDerivSeries]

private lemma norm_cpow_geodesic_eq {Γ : Subgroup PSL(2, ℝ)} (P : PrimitiveGeodesic Γ) (z : ℂ) :
    (P.norm : ℂ) ^ z = Complex.exp (z * (P.length : ℂ)) := by
  rw [PrimitiveGeodesic.norm_def,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    Complex.ofReal_exp,
    Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), mul_comm]

private lemma norm_geodesic_cpow_lt_one {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (P : PrimitiveGeodesic Γ) {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    ‖(P.norm : ℂ) ^ (-w - (n : ℂ))‖ < 1 := by
  rw [norm_cpow_geodesic_eq, Complex.norm_exp]
  have hre : ((-w - (n : ℂ)) * (P.length : ℂ)).re = -(w.re + (n : ℝ)) * P.length := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [hre, Real.exp_lt_one_iff]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [P.length_pos]

private lemma two_mul_sinh_ge_exp_sub {δ l : ℝ} (hδ : 0 < δ) (hl : δ ≤ l) (k : ℕ) :
    (1 - Real.exp (-δ)) * Real.exp (((k + 1 : ℝ) * l) / 2) ≤
      2 * Real.sinh (((k + 1 : ℝ) * l) / 2) := by
  have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsub : 1 - Real.exp (-δ) ≤ 1 - Real.exp (-((k + 1 : ℝ) * l)) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1
  have hexp_eq :
      (1 - Real.exp (-((k + 1 : ℝ) * l))) * Real.exp (((k + 1 : ℝ) * l) / 2) =
        2 * Real.sinh (((k + 1 : ℝ) * l) / 2) := by
    rw [Real.sinh_eq, sub_mul, one_mul, ← Real.exp_add]
    have harg : -((k + 1 : ℝ) * l) + ((k + 1 : ℝ) * l) / 2 = -(((k + 1 : ℝ) * l) / 2) := by ring
    rw [harg]
    ring
  calc (1 - Real.exp (-δ)) * Real.exp (((k + 1 : ℝ) * l) / 2)
      ≤ (1 - Real.exp (-((k + 1 : ℝ) * l))) * Real.exp (((k + 1 : ℝ) * l) / 2) :=
        mul_le_mul_of_nonneg_right hsub (Real.exp_pos _).le
    _ = 2 * Real.sinh (((k + 1 : ℝ) * l) / 2) := hexp_eq

private lemma inv_two_mul_sinh_le {δ l : ℝ} (hδ : 0 < δ) (hl : δ ≤ l) (k : ℕ) :
    (2 * Real.sinh (((k + 1 : ℝ) * l) / 2))⁻¹ ≤
      (1 - Real.exp (-δ))⁻¹ * (Real.exp (((k + 1 : ℝ) * l) / 2))⁻¹ := by
  have h1 : 0 < 1 - Real.exp (-δ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
  rw [mul_comm (1 - Real.exp (-δ))⁻¹ _, ← mul_inv]
  exact inv_anti₀ (mul_pos (Real.exp_pos _) h1) (by
    rw [mul_comm]; exact two_mul_sinh_ge_exp_sub hδ hl k)

private lemma norm_cexp_shift_half (w : ℂ) (l : ℝ) (k : ℕ) :
    ‖Complex.exp (-((k + 1 : ℂ) * (w - 1 / 2) * (l : ℂ)))‖ =
      Real.exp (-((k + 1 : ℝ) * w.re * l)) * Real.exp (((k + 1 : ℝ) * l) / 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [Complex.neg_re, Complex.mul_re, Complex.sub_re, Complex.add_re,
    Complex.natCast_re, Complex.one_re, Complex.div_ofNat_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.natCast_im, Complex.one_im, Complex.add_im,
    Complex.div_ofNat_im, Complex.sub_im, mul_zero, sub_zero]
  ring

private lemma summable_exp_neg_div_two_sinh {l κ : ℝ} (hl : 0 < l) (hκ : 0 < κ) :
    Summable fun k : ℕ ↦
      (l : ℂ) * Complex.exp (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ))) /
        ((2 * Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ) := by
  have h1 : 0 < 1 - Real.exp (-l) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
  have hgeom : Summable fun k : ℕ ↦
      l * (1 - Real.exp (-l))⁻¹ * Real.exp (-(l * κ)) * (Real.exp (-(l * κ))) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hl hκ)))).mul_left _
  refine (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm
  have hsinh_pos : 0 < Real.sinh (((k + 1 : ℝ) * l) / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hre : (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ))).re = -((k + 1 : ℝ) * (l * κ)) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]; ring
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le, Complex.norm_exp,
    Complex.norm_real, Real.norm_of_nonneg (by positivity :
      0 ≤ 2 * Real.sinh (((k + 1 : ℝ) * l) / 2)), hre]
  have hexp_le : Real.exp (-((k + 1 : ℝ) * (l * κ))) =
      Real.exp (-(l * κ)) * (Real.exp (-(l * κ))) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hinv_exp : (Real.exp (((k + 1 : ℝ) * l) / 2))⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; exact Or.inr (Real.one_le_exp (by positivity))
  calc l * Real.exp (-((k + 1 : ℝ) * (l * κ))) / (2 * Real.sinh (((k + 1 : ℝ) * l) / 2))
      = l * Real.exp (-((k + 1 : ℝ) * (l * κ))) *
          (2 * Real.sinh (((k + 1 : ℝ) * l) / 2))⁻¹ := by ring
    _ ≤ l * Real.exp (-((k + 1 : ℝ) * (l * κ))) *
          ((1 - Real.exp (-l))⁻¹ * (Real.exp (((k + 1 : ℝ) * l) / 2))⁻¹) :=
        mul_le_mul_of_nonneg_left (inv_two_mul_sinh_le hl le_rfl k) (by positivity)
    _ ≤ l * Real.exp (-((k + 1 : ℝ) * (l * κ))) * ((1 - Real.exp (-l))⁻¹ * 1) := by gcongr
    _ = l * (1 - Real.exp (-l))⁻¹ * Real.exp (-(l * κ)) * (Real.exp (-(l * κ))) ^ k := by
        rw [mul_one, hexp_le]; ring

private lemma prod_summable_norm_selbergLog {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (P : PrimitiveGeodesic Γ) {w : ℂ} (hw : 0 < w.re) :
    Summable fun p : ℕ × ℕ ↦
      ‖((P.norm : ℂ) ^ (-w - (p.2 : ℂ))) ^ (p.1 + 1) / (p.1 + 1 : ℂ)‖ := by
  rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
  have hterm : ∀ k n : ℕ,
      ‖((P.norm : ℂ) ^ (-w - (n : ℂ))) ^ (k + 1) / (k + 1 : ℂ)‖ =
        Real.exp (-((k + 1 : ℝ) * w.re * P.length)) / (k + 1 : ℝ) *
          (Real.exp (-((k + 1 : ℝ) * P.length))) ^ n := fun k n ↦ by
    have hpow : ((P.norm : ℂ) ^ (-w - (n : ℂ))) ^ (k + 1) =
        Complex.exp (((k + 1 : ℂ) * (-w - (n : ℂ))) * (P.length : ℂ)) := by
      rw [norm_cpow_geodesic_eq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hk_norm : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
      rw [show (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hre : (((k + 1 : ℂ) * (-w - (n : ℂ))) * (P.length : ℂ)).re =
        -((k + 1 : ℝ) * w.re * P.length) + (n : ℝ) * (-((k + 1 : ℝ) * P.length)) := by
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.neg_re, Complex.neg_im, Complex.natCast_re, Complex.natCast_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]
      ring
    rw [norm_div, hpow, Complex.norm_exp, hk_norm, hre, Real.exp_add, Real.exp_nat_mul]; ring
  have hlen : 0 < P.length := P.length_pos
  have hrow_sum : ∀ k : ℕ,
      Summable fun n : ℕ ↦ ‖((P.norm : ℂ) ^ (-w - (n : ℂ))) ^ (k + 1) / (k + 1 : ℂ)‖ := fun k ↦ by
    simp_rw [hterm k]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by positivity) hlen)))).mul_left _
  refine ⟨hrow_sum, ?_⟩
  have hrow : ∀ k : ℕ,
      (∑' n : ℕ, ‖((P.norm : ℂ) ^ (-w - (n : ℂ))) ^ (k + 1) / (k + 1 : ℂ)‖) =
        Real.exp (-((k + 1 : ℝ) * w.re * P.length)) / (k + 1 : ℝ) *
          (1 - Real.exp (-((k + 1 : ℝ) * P.length)))⁻¹ := fun k ↦ by
    simp_rw [hterm k, tsum_mul_left]
    rw [tsum_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by positivity) hlen)))]
  simp_rw [hrow]
  have h1 : 0 < 1 - Real.exp (-P.length) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlen))
  have hgeom : Summable fun k : ℕ ↦
      (1 - Real.exp (-P.length))⁻¹ * (Real.exp (-(w.re * P.length))) ^ (k + 1) :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hw hlen)))).mul_left _).comp_injective
      Nat.succ_injective
  refine hgeom.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · have hden : 0 < 1 - Real.exp (-((k + 1 : ℝ) * P.length)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by positivity) hlen)))
    exact mul_nonneg (div_nonneg (Real.exp_pos _).le (by positivity)) (inv_nonneg.mpr hden.le)
  · have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsub_le : 1 - Real.exp (-P.length) ≤ 1 - Real.exp (-((k + 1 : ℝ) * P.length)) :=
      sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1
    have hinv_le := inv_anti₀ h1 hsub_le
    have hdiv_le := div_le_self (Real.exp_pos (-((k + 1 : ℝ) * w.re * P.length))).le hk1
    have hexp_pow : Real.exp (-((k + 1 : ℝ) * w.re * P.length)) =
        (Real.exp (-(w.re * P.length))) ^ (k + 1) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc Real.exp (-((k + 1 : ℝ) * w.re * P.length)) / (k + 1 : ℝ) *
            (1 - Real.exp (-((k + 1 : ℝ) * P.length)))⁻¹
        ≤ Real.exp (-((k + 1 : ℝ) * w.re * P.length)) * (1 - Real.exp (-P.length))⁻¹ :=
          mul_le_mul hdiv_le hinv_le (inv_nonneg.mpr (h1.trans_le hsub_le).le) (Real.exp_pos _).le
      _ = (1 - Real.exp (-P.length))⁻¹ * (Real.exp (-(w.re * P.length))) ^ (k + 1) := by
          rw [hexp_pow, mul_comm]

private lemma tsum_exp_sub_neg_eq_inv_two_sinh {x : ℝ} (hx : 0 < x) :
    (∑' n : ℕ, Complex.exp (-((n : ℂ) * (x : ℂ)))) * Complex.exp (-((x : ℂ) / 2)) =
      (((2 * Real.sinh (x / 2) : ℝ) : ℂ)⁻¹) := by
  have hnorm : ‖Complex.exp (-(x : ℂ))‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff]; linarith
  have hgeom : (∑' n : ℕ, Complex.exp (-((n : ℂ) * (x : ℂ)))) =
      (1 - Complex.exp (-(x : ℂ)))⁻¹ := by
    rw [← tsum_geometric_of_norm_lt_one hnorm]
    refine tsum_congr fun n ↦ ?_
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hden :
      (1 - Complex.exp (-(x : ℂ))) * Complex.exp ((x : ℂ) / 2) =
        ((2 * Real.sinh (x / 2) : ℝ) : ℂ) := by
    rw [sub_mul, one_mul, ← Complex.exp_add, show -(x : ℂ) + (x : ℂ) / 2 = -((x : ℂ) / 2) by ring,
      show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Real.sinh_eq]
    push_cast; ring
  rw [hgeom, show Complex.exp (-((x : ℂ) / 2)) = (Complex.exp ((x : ℂ) / 2))⁻¹ by
    rw [Complex.exp_neg], ← mul_inv, hden]

/-- For `Re(w) > 0`, the single-geodesic Selberg logarithm factor expands as the negative
exponential-hyperbolic-sine series
`selbergLogTerm P w = - ∑' k, exp(-(k+1)(w - 1/2) l(P)) / ((k+1) * 2 sinh((k+1) l(P) / 2))`. -/
theorem selbergLogTerm_eq_neg_tsum_exp_div_sinh {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] (P : PrimitiveGeodesic Γ) {w : ℂ} (hw : 0 < w.re) :
    selbergLogTerm P w =
      -∑' k : ℕ,
        Complex.exp (-((k + 1 : ℂ) * (w - 1 / 2) * (P.length : ℂ))) /
          ((k + 1 : ℂ) * ((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ)) := by
  let F : ℕ → ℕ → ℂ := fun k n ↦ ((P.norm : ℂ) ^ (-w - (n : ℂ))) ^ (k + 1) / (k + 1 : ℂ)
  have hprod : Summable (Function.uncurry F) := (prod_summable_norm_selbergLog P hw).of_norm
  have hcol : ∀ n : ℕ, Complex.log (1 - (P.norm : ℂ) ^ (-w - (n : ℂ))) = -∑' k : ℕ, F k n := by
    intro n
    have hsum := Complex.hasSum_taylorSeries_neg_log' (norm_geodesic_cpow_lt_one P hw n)
    have htsum : (∑' k : ℕ, F k n) = -Complex.log (1 - (P.norm : ℂ) ^ (-w - (n : ℂ))) := by
      simpa only [F] using hsum.tsum_eq
    rw [htsum, neg_neg]
  have hrow : ∀ k : ℕ,
      (∑' n : ℕ, F k n) =
        Complex.exp (-((k + 1 : ℂ) * (w - 1 / 2) * (P.length : ℂ))) /
          ((k + 1 : ℂ) * ((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ)) := by
    intro k
    have hF_eq : ∀ n : ℕ,
        F k n = (Complex.exp (-((k + 1 : ℂ) * w * (P.length : ℂ))) / (k + 1 : ℂ)) *
          Complex.exp (-((n : ℂ) * (((k + 1 : ℝ) * P.length : ℝ) : ℂ))) := fun n ↦ by
      dsimp only [F]
      have hpow : ((P.norm : ℂ) ^ (-w - (n : ℂ))) ^ (k + 1) =
          Complex.exp (-((k + 1 : ℂ) * w * (P.length : ℂ))) *
            Complex.exp (-((n : ℂ) * (((k + 1 : ℝ) * P.length : ℝ) : ℂ))) := by
        rw [norm_cpow_geodesic_eq, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hpow]; ring
    simp_rw [hF_eq, tsum_mul_left]
    have hsinh := tsum_exp_sub_neg_eq_inv_two_sinh
      (mul_pos (by positivity : (0 : ℝ) < (k + 1 : ℝ)) P.length_pos)
    have hsinh_eq :
        Complex.exp (-((k + 1 : ℂ) * w * (P.length : ℂ))) *
            (∑' n : ℕ, Complex.exp (-((n : ℂ) * (((k + 1 : ℝ) * P.length : ℝ) : ℂ)))) =
          Complex.exp (-((k + 1 : ℂ) * (w - 1 / 2) * (P.length : ℂ))) *
            ((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ)⁻¹ := by
      have hexp_split :
          Complex.exp (-((k + 1 : ℂ) * w * (P.length : ℂ))) =
            Complex.exp (-((k + 1 : ℂ) * (w - 1 / 2) * (P.length : ℂ))) *
              Complex.exp (-((((k + 1 : ℝ) * P.length : ℝ) : ℂ) / 2)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp_split, mul_assoc]; congr 1; rw [mul_comm]; exact hsinh
    calc (Complex.exp (-((k + 1 : ℂ) * w * (P.length : ℂ))) / (k + 1 : ℂ)) *
            ∑' n : ℕ, Complex.exp (-((n : ℂ) * (((k + 1 : ℝ) * P.length : ℝ) : ℂ)))
        = (Complex.exp (-((k + 1 : ℂ) * w * (P.length : ℂ))) *
            ∑' n : ℕ, Complex.exp (-((n : ℂ) * (((k + 1 : ℝ) * P.length : ℝ) : ℂ)))) /
            (k + 1 : ℂ) := by ring
      _ = Complex.exp (-((k + 1 : ℂ) * (w - 1 / 2) * (P.length : ℂ))) *
            ((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ)⁻¹ / (k + 1 : ℂ) := by
          rw [hsinh_eq]
      _ = Complex.exp (-((k + 1 : ℂ) * (w - 1 / 2) * (P.length : ℂ))) /
            ((k + 1 : ℂ) * ((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  rw [selbergLogTerm_apply]
  simp_rw [hcol, tsum_neg, hprod.tsum_comm, hrow]

private lemma summable_norm_log_inner {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (P : PrimitiveGeodesic Γ) {w : ℂ} :
    Summable fun n : ℕ ↦ ‖Complex.log (1 - (P.norm : ℂ) ^ (-w - (n : ℂ)))‖ := by
  have hsum_neg : Summable fun n : ℕ ↦ -(P.norm : ℂ) ^ (-w - (n : ℂ)) := by
    have hnorm : Summable fun n : ℕ ↦ ‖-(P.norm : ℂ) ^ (-w - (n : ℂ))‖ := by
      have heq : (fun n : ℕ ↦ ‖-(P.norm : ℂ) ^ (-w - (n : ℂ))‖) =
          fun n : ℕ ↦ Real.exp (-w.re * P.length) * (Real.exp (-P.length)) ^ n := funext fun n ↦ by
        have hre : ((-w - (n : ℂ)) * (P.length : ℂ)).re =
            -w.re * P.length + (n : ℝ) * (-P.length) := by
          simp only [Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.natCast_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          ring
        rw [norm_neg, norm_cpow_geodesic_eq, Complex.norm_exp, hre, Real.exp_add, Real.exp_nat_mul]
      rw [heq]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr P.length_pos))).mul_left _
    exact hnorm.of_norm
  simpa only [← sub_eq_add_neg] using (Complex.summable_log_one_add_of_summable hsum_neg).norm

private lemma norm_selbergLogDerivTerm_le {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (P : PrimitiveGeodesic Γ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) {w : ℂ} (hw : σ₀ ≤ w.re)
    {δ : ℝ} (hδ : 0 < δ) (hP : δ ≤ P.length) (k : ℕ) :
    ‖selbergLogDerivTerm P w k‖ ≤
      (1 - Real.exp (-δ))⁻¹ * P.length * Real.exp (-σ₀ * P.length) *
        (Real.exp (-(σ₀ * δ))) ^ k := by
  have h1 : 0 < 1 - Real.exp (-δ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
  have hsinh : 0 < Real.sinh (((k + 1 : ℝ) * P.length) / 2) :=
    Real.sinh_pos_iff.mpr (by positivity [P.length_pos])
  have hden_norm : ‖((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ)‖ =
      2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [selbergLogDerivTerm_apply, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg P.length_pos.le, norm_cexp_shift_half, hden_norm]
  have hinv_sinh := inv_two_mul_sinh_le hδ hP k
  have hexp_le :
      Real.exp (-((k + 1 : ℝ) * w.re * P.length)) ≤
        Real.exp (-σ₀ * P.length) * (Real.exp (-(σ₀ * δ))) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hk1 : σ₀ * P.length ≤ w.re * P.length := mul_le_mul_of_nonneg_right hw P.length_pos.le
    have hk2 : (k : ℝ) * (σ₀ * δ) ≤ (k : ℝ) * (w.re * P.length) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hw hP hδ.le (hσ₀.le.trans hw)) (Nat.cast_nonneg k)
    linarith
  have hexp_half_ne : Real.exp (((k + 1 : ℝ) * P.length) / 2) ≠ 0 := (Real.exp_pos _).ne'
  calc P.length * (Real.exp (-((k + 1 : ℝ) * w.re * P.length)) *
          Real.exp (((k + 1 : ℝ) * P.length) / 2)) / (2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2))
      = P.length * Real.exp (-((k + 1 : ℝ) * w.re * P.length)) *
          Real.exp (((k + 1 : ℝ) * P.length) / 2) *
          (2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2))⁻¹ := by ring
    _ ≤ P.length * Real.exp (-((k + 1 : ℝ) * w.re * P.length)) *
          Real.exp (((k + 1 : ℝ) * P.length) / 2) *
          ((1 - Real.exp (-δ))⁻¹ * (Real.exp (((k + 1 : ℝ) * P.length) / 2))⁻¹) :=
        mul_le_mul_of_nonneg_left hinv_sinh (by positivity [P.length_pos])
    _ = (1 - Real.exp (-δ))⁻¹ * P.length * Real.exp (-((k + 1 : ℝ) * w.re * P.length)) := by
        field_simp [hexp_half_ne]
    _ ≤ (1 - Real.exp (-δ))⁻¹ * P.length *
          (Real.exp (-σ₀ * P.length) * (Real.exp (-(σ₀ * δ))) ^ k) :=
        mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (inv_nonneg.mpr h1.le) P.length_pos.le)
    _ = (1 - Real.exp (-δ))⁻¹ * P.length * Real.exp (-σ₀ * P.length) *
          (Real.exp (-(σ₀ * δ))) ^ k := by ring

private lemma norm_selbergLogTerm_le {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (P : PrimitiveGeodesic Γ) {w : ℂ} (hw : 0 < w.re) {δ : ℝ} (hδ : 0 < δ) (hP : δ ≤ P.length) :
    ‖selbergLogTerm P w‖ ≤
      (1 - Real.exp (-δ))⁻¹ * Real.exp (-w.re * P.length) / (1 - Real.exp (-(w.re * δ))) := by
  have h1 : 0 < 1 - Real.exp (-δ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
  rw [selbergLogTerm_eq_neg_tsum_exp_div_sinh P hw, norm_neg]
  have hbound : ∀ k : ℕ,
      ‖Complex.exp (-((k + 1 : ℂ) * (w - 1 / 2) * (P.length : ℂ))) /
          ((k + 1 : ℂ) * ((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ))‖ ≤
        (1 - Real.exp (-δ))⁻¹ * Real.exp (-w.re * P.length) *
          (Real.exp (-(w.re * δ))) ^ k := fun k ↦ by
    have hk_norm : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
      rw [show (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hsinh : 0 < Real.sinh (((k + 1 : ℝ) * P.length) / 2) :=
      Real.sinh_pos_iff.mpr (by positivity [P.length_pos])
    have hden_norm : ‖(k + 1 : ℂ) * ((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ)‖ =
        (k + 1 : ℝ) * (2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2)) := by
      rw [norm_mul, hk_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hkinv : ((k + 1 : ℝ))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hexp_le : Real.exp (-((k + 1 : ℝ) * w.re * P.length)) ≤
        Real.exp (-w.re * P.length) * (Real.exp (-(w.re * δ))) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP hw.le) (Nat.cast_nonneg k)
      linarith
    have hinv_sinh := inv_two_mul_sinh_le hδ hP k
    have hexp_half_ne : Real.exp (((k + 1 : ℝ) * P.length) / 2) ≠ 0 := (Real.exp_pos _).ne'
    rw [norm_div, norm_cexp_shift_half, hden_norm]
    calc Real.exp (-((k + 1 : ℝ) * w.re * P.length)) *
            Real.exp (((k + 1 : ℝ) * P.length) / 2) /
            ((k + 1 : ℝ) * (2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2)))
        = Real.exp (-((k + 1 : ℝ) * w.re * P.length)) *
            Real.exp (((k + 1 : ℝ) * P.length) / 2) *
            (2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2))⁻¹ * (k + 1 : ℝ)⁻¹ := by
          rw [div_eq_mul_inv, mul_inv]; ring
      _ ≤ Real.exp (-((k + 1 : ℝ) * w.re * P.length)) *
            Real.exp (((k + 1 : ℝ) * P.length) / 2) *
            (2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hkinv (by positivity)
      _ ≤ Real.exp (-((k + 1 : ℝ) * w.re * P.length)) *
            Real.exp (((k + 1 : ℝ) * P.length) / 2) *
            ((1 - Real.exp (-δ))⁻¹ * (Real.exp (((k + 1 : ℝ) * P.length) / 2))⁻¹) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hinv_sinh (by positivity)
      _ = (1 - Real.exp (-δ))⁻¹ * Real.exp (-((k + 1 : ℝ) * w.re * P.length)) := by
          field_simp [hexp_half_ne]
      _ ≤ (1 - Real.exp (-δ))⁻¹ * (Real.exp (-w.re * P.length) * (Real.exp (-(w.re * δ))) ^ k) :=
          mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr h1.le)
      _ = (1 - Real.exp (-δ))⁻¹ * Real.exp (-w.re * P.length) * (Real.exp (-(w.re * δ))) ^ k := by
          ring
  have hgeom_sum : Summable fun k : ℕ ↦
      (1 - Real.exp (-δ))⁻¹ * Real.exp (-w.re * P.length) * (Real.exp (-(w.re * δ))) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hw hδ)))).mul_left _
  have hsumm : Summable fun k : ℕ ↦
      ‖Complex.exp (-((k + 1 : ℂ) * (w - 1 / 2) * (P.length : ℂ))) /
          ((k + 1 : ℂ) * ((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ))‖ :=
    hgeom_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  calc ‖∑' k : ℕ, _‖
      ≤ ∑' k : ℕ, ‖_‖ := norm_tsum_le_tsum_norm hsumm
    _ ≤ ∑' k : ℕ, _ := hsumm.tsum_le_tsum hbound hgeom_sum
    _ = (1 - Real.exp (-δ))⁻¹ * Real.exp (-w.re * P.length) / (1 - Real.exp (-(w.re * δ))) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hw hδ))), div_eq_mul_inv]

/-- Summability of `selbergLogTerm P w` over `PrimitiveGeodesic Γ` on `{w : ℂ | 1 < w.re}` given
`hsum : ∀ σ > 1, Summable (fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ))`. -/
theorem summable_selbergLogTerm_of_hsum {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ))
    {w : ℂ} (hw : 1 < w.re) :
    Summable fun P : PrimitiveGeodesic Γ ↦ selbergLogTerm P w := by
  obtain ⟨δ, hδ, hsyst⟩ := exists_pos_systole_primitiveGeodesic Γ
  have hnorm : Summable fun P : PrimitiveGeodesic Γ ↦ ‖selbergLogTerm P w‖ := by
    refine ((hsum w.re hw).mul_left
      ((1 - Real.exp (-δ))⁻¹ / (1 - Real.exp (-(w.re * δ))))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun P ↦ ?_
    refine (norm_selbergLogTerm_le P (by linarith) hδ (hsyst P)).trans_eq ?_
    rw [PrimitiveGeodesic.norm_def, ← Real.exp_mul, show P.length * (-w.re) = -w.re * P.length by
      ring]
    ring
  exact hnorm.of_norm

/-- Unconditional summability of `selbergLogTerm P w` over `PrimitiveGeodesic Γ` for `2 < w.re`,
via `summable_exp_neg_mul_length`. -/
theorem summable_selbergLogTerm {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    {w : ℂ} (hw : 2 < w.re) :
    Summable fun P : PrimitiveGeodesic Γ ↦ selbergLogTerm P w := by
  obtain ⟨δ, hδ, hsyst⟩ := exists_pos_systole_primitiveGeodesic Γ
  have hnorm : Summable fun P : PrimitiveGeodesic Γ ↦ ‖selbergLogTerm P w‖ := by
    refine ((summable_exp_neg_mul_length Γ hw).mul_left
      ((1 - Real.exp (-δ))⁻¹ / (1 - Real.exp (-(w.re * δ))))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun P ↦ ?_
    refine (norm_selbergLogTerm_le P (by linarith) hδ (hsyst P)).trans_eq ?_
    ring
  exact hnorm.of_norm

private lemma cexp_tsum_selbergLogTerm_of_summable {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] {w : ℂ} (hw0 : 0 < w.re)
    (hsumLog : Summable fun P : PrimitiveGeodesic Γ ↦ selbergLogTerm P w) :
    Complex.exp (∑' P : PrimitiveGeodesic Γ, selbergLogTerm P w) = selbergEulerProduct Γ w := by
  let innerProd : PrimitiveGeodesic Γ → ℂ := fun P ↦
    ∏' n : ℕ, (1 - (P.norm : ℂ) ^ (-w - (n : ℂ)))
  have hinner_eq : ∀ P : PrimitiveGeodesic Γ,
      Complex.exp (selbergLogTerm P w) = innerProd P := fun P ↦ by
    have hne : ∀ n : ℕ, (1 : ℂ) - (P.norm : ℂ) ^ (-w - (n : ℂ)) ≠ 0 := fun n h ↦ by
      have heq : (P.norm : ℂ) ^ (-w - (n : ℂ)) = 1 := by linear_combination -h
      have hlt := norm_geodesic_cpow_lt_one P hw0 n
      rw [heq, norm_one] at hlt; exact lt_irrefl 1 hlt
    rw [selbergLogTerm_apply]
    exact Complex.cexp_tsum_eq_tprod hne (summable_norm_log_inner P).of_norm
  have hHasProd :
      HasProd innerProd (Complex.exp (∑' P : PrimitiveGeodesic Γ, selbergLogTerm P w)) :=
    hsumLog.hasSum.cexp.congr fun s ↦ Finset.prod_congr rfl fun P _ ↦ by
      simp only [Function.comp_def, hinner_eq P]
  rw [selbergEulerProduct_def]
  exact hHasProd.tprod_eq.symm

/-- On `{w : ℂ | 1 < w.re}` (assuming `hsum`),
`exp (∑' P, selbergLogTerm P w) = selbergEulerProduct Γ w`. -/
theorem cexp_tsum_selbergLogTerm_eq_selbergEulerProduct_of_hsum {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ]
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ))
    {w : ℂ} (hw : 1 < w.re) :
    Complex.exp (∑' P : PrimitiveGeodesic Γ, selbergLogTerm P w) = selbergEulerProduct Γ w :=
  cexp_tsum_selbergLogTerm_of_summable (by linarith) (summable_selbergLogTerm_of_hsum hsum hw)

/-- Unconditionally on `{w : ℂ | 2 < w.re}`,
`exp (∑' P, selbergLogTerm P w) = selbergEulerProduct Γ w`. -/
theorem cexp_tsum_selbergLogTerm_eq_selbergEulerProduct {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] {w : ℂ} (hw : 2 < w.re) :
    Complex.exp (∑' P : PrimitiveGeodesic Γ, selbergLogTerm P w) = selbergEulerProduct Γ w :=
  cexp_tsum_selbergLogTerm_of_summable (by linarith) (summable_selbergLogTerm hw)

private lemma summable_selbergLogDerivTerm {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (P : PrimitiveGeodesic Γ) {w : ℂ} (hw : 0 < w.re) :
    Summable fun k : ℕ ↦ selbergLogDerivTerm P w k := by
  obtain ⟨δ, hδ, hsyst⟩ := exists_pos_systole_primitiveGeodesic Γ
  have hgeom : Summable fun k : ℕ ↦
      (1 - Real.exp (-δ))⁻¹ * P.length * Real.exp (-w.re * P.length) *
        (Real.exp (-(w.re * δ))) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hw hδ)))).mul_left _
  exact (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_selbergLogDerivTerm_le P hw le_rfl hδ (hsyst P) k)).of_norm

private lemma hasDerivAt_selbergLogTerm {Γ : Subgroup PSL(2, ℝ)} [IsCocompactTorsionFree Γ]
    (P : PrimitiveGeodesic Γ) {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (selbergLogTerm P) (∑' k : ℕ, selbergLogDerivTerm P w k) w := by
  obtain ⟨δ, hδ, hsyst⟩ := exists_pos_systole_primitiveGeodesic Γ
  set σ₀ : ℝ := w.re / 2
  have hσ₀ : 0 < σ₀ := half_pos hw
  let t : Set ℂ := {z : ℂ | σ₀ < z.re}
  have ht_open : IsOpen t := isOpen_lt continuous_const Complex.continuous_re
  have hw_mem : w ∈ t := by change σ₀ < w.re; dsimp [σ₀]; linarith
  let g : ℕ → ℂ → ℂ := fun k z ↦
    -(Complex.exp (-((k + 1 : ℂ) * (z - 1 / 2) * (P.length : ℂ))) /
      ((k + 1 : ℂ) * ((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ)))
  let u : ℕ → ℝ := fun k ↦
    (1 - Real.exp (-δ))⁻¹ * P.length * Real.exp (-σ₀ * P.length) * (Real.exp (-(σ₀ * δ))) ^ k
  have hu : Summable u :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hσ₀ hδ)))).mul_left _
  have hg : ∀ (k : ℕ) (z : ℂ), z ∈ t → HasDerivAt (g k) (selbergLogDerivTerm P z k) z := by
    intro k z _
    have hk_ne : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h1 : HasDerivAt (fun y : ℂ ↦ y - 1 / 2) 1 z := (hasDerivAt_id z).sub_const _
    have h2 : HasDerivAt (fun y : ℂ ↦ (k + 1 : ℂ) * (y - 1 / 2)) (k + 1 : ℂ) z := by
      simpa only [mul_one] using h1.const_mul (k + 1 : ℂ)
    have harg : HasDerivAt (fun y : ℂ ↦ -((k + 1 : ℂ) * (y - 1 / 2) * (P.length : ℂ)))
        (-((k + 1 : ℂ) * (P.length : ℂ))) z := (h2.mul_const (P.length : ℂ)).neg
    refine (harg.cexp.div_const
      ((k + 1 : ℂ) * ((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ))).neg.congr_deriv ?_
    rw [selbergLogDerivTerm_apply]; field_simp [hk_ne]
  have hg' : ∀ (k : ℕ) (z : ℂ), z ∈ t → ‖selbergLogDerivTerm P z k‖ ≤ u k := fun k z hz ↦
    norm_selbergLogDerivTerm_le P hσ₀ (le_of_lt hz) hδ (hsyst P) k
  have hg0 : Summable fun k : ℕ ↦ g k w := by
    refine ((hu.mul_left (1 / P.length)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_).of_norm
    have hlen : 0 < P.length := P.length_pos
    have hsinh : 0 < Real.sinh (((k + 1 : ℝ) * P.length) / 2) :=
      Real.sinh_pos_iff.mpr (by positivity)
    have hk_norm : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
      rw [show (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have hlen_norm : ‖(P.length : ℂ)‖ = P.length := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlen.le]
    have hden_norm : ‖((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ)‖ =
        2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hterm : ‖g k w‖ = (1 / ((k + 1 : ℝ) * P.length)) * ‖selbergLogDerivTerm P w k‖ := by
      dsimp only [g]
      rw [norm_neg, selbergLogDerivTerm_apply, norm_div, norm_div, norm_mul, norm_mul,
        hk_norm, hlen_norm, hden_norm]
      field_simp [hlen.ne', (by positivity : (k + 1 : ℝ) ≠ 0)]
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h1P : 1 / ((k + 1 : ℝ) * P.length) ≤ 1 / P.length := by
      gcongr; exact le_mul_of_one_le_left hlen.le hk1
    calc ‖g k w‖
        ≤ (1 / P.length) * ‖selbergLogDerivTerm P w k‖ := by
          rw [hterm]; exact mul_le_mul_of_nonneg_right h1P (norm_nonneg _)
      _ ≤ (1 / P.length) * u k := mul_le_mul_of_nonneg_left (hg' k w hw_mem) (by positivity)
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu ht_open
    (convex_halfSpace_re_gt σ₀).isPreconnected hg hg' hw_mem hg0 hw_mem
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [ht_open.mem_nhds hw_mem] with z hz
  rw [selbergLogTerm_eq_neg_tsum_exp_div_sinh P (hσ₀.trans hz), ← tsum_neg]

private lemma hasDerivAt_tsum_selbergLogTerm_of_majorant {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] {a : ℝ} (ha : 0 ≤ a) {w : ℂ} (hw : a < w.re)
    (hmaj : ∀ σ : ℝ, a < σ → Summable fun P : PrimitiveGeodesic Γ ↦ Real.exp (-σ * P.length))
    (hg0 : Summable fun P : PrimitiveGeodesic Γ ↦ selbergLogTerm P w) :
    HasDerivAt (fun z ↦ ∑' P : PrimitiveGeodesic Γ, selbergLogTerm P z)
      (selbergLogDerivSeries Γ w) w := by
  obtain ⟨δ, hδ, hsyst⟩ := exists_pos_systole_primitiveGeodesic Γ
  set σ₀ : ℝ := (a + w.re) / 2
  have hσ₀_lt : σ₀ < w.re := by dsimp [σ₀]; linarith
  have hσ₀_pos : 0 < σ₀ := by dsimp [σ₀]; linarith
  set σ₁ : ℝ := (a + σ₀) / 2
  have hσ₁_gt : a < σ₁ := by dsimp [σ₁, σ₀]; linarith
  set ε : ℝ := σ₀ - σ₁
  have hε : 0 < ε := by dsimp [ε, σ₁, σ₀]; linarith
  let t : Set ℂ := {z : ℂ | σ₀ < z.re}
  let C : ℝ := ((1 - Real.exp (-δ))⁻¹ / (1 - Real.exp (-(σ₀ * δ)))) * (1 / ε)
  let u : PrimitiveGeodesic Γ → ℝ := fun P ↦ C * Real.exp (-σ₁ * P.length)
  have hu : Summable u := (hmaj σ₁ hσ₁_gt).mul_left C
  have hg : ∀ (P : PrimitiveGeodesic Γ) (z : ℂ), z ∈ t →
      HasDerivAt (selbergLogTerm P) (∑' k : ℕ, selbergLogDerivTerm P z k) z := fun P z hz ↦
    hasDerivAt_selbergLogTerm P (lt_trans hσ₀_pos hz)
  have hg' : ∀ (P : PrimitiveGeodesic Γ) (z : ℂ), z ∈ t →
      ‖∑' k : ℕ, selbergLogDerivTerm P z k‖ ≤ u P := fun P z hz ↦ by
    have hsumm := summable_selbergLogDerivTerm P (lt_trans hσ₀_pos hz)
    have hgeom : Summable fun k : ℕ ↦
        (1 - Real.exp (-δ))⁻¹ * P.length * Real.exp (-σ₀ * P.length) *
          (Real.exp (-(σ₀ * δ))) ^ k :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hσ₀_pos hδ)))).mul_left _
    have h1 : ‖∑' k : ℕ, selbergLogDerivTerm P z k‖ ≤
        (1 - Real.exp (-δ))⁻¹ * P.length * Real.exp (-σ₀ * P.length) /
          (1 - Real.exp (-(σ₀ * δ))) := by
      calc ‖∑' k : ℕ, selbergLogDerivTerm P z k‖
          ≤ ∑' k : ℕ, ‖selbergLogDerivTerm P z k‖ := norm_tsum_le_tsum_norm hsumm.norm
        _ ≤ ∑' k : ℕ, _ := hsumm.norm.tsum_le_tsum
            (fun k ↦ norm_selbergLogDerivTerm_le P hσ₀_pos (le_of_lt hz) hδ (hsyst P) k) hgeom
        _ = _ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
              (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hσ₀_pos hδ))), div_eq_mul_inv]
    have hlen_exp : P.length ≤ (1 / ε) * Real.exp (ε * P.length) := by
      have hlin : ε * P.length ≤ Real.exp (ε * P.length) := by
        linarith [Real.add_one_le_exp (ε * P.length)]
      rw [one_div, mul_comm ε⁻¹ _, ← div_eq_mul_inv, le_div_iff₀ hε]; linarith
    have ha_pos : 0 < 1 - Real.exp (-δ) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ))
    have hb_pos : 0 < 1 - Real.exp (-(σ₀ * δ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hσ₀_pos hδ)))
    have hexp_comb : ((1 / ε) * Real.exp (ε * P.length)) * Real.exp (-σ₀ * P.length) =
        (1 / ε) * Real.exp (-σ₁ * P.length) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [ε]; ring
    calc ‖∑' k : ℕ, selbergLogDerivTerm P z k‖
        ≤ ((1 - Real.exp (-δ))⁻¹ / (1 - Real.exp (-(σ₀ * δ)))) *
            (P.length * Real.exp (-σ₀ * P.length)) := by
          refine h1.trans_eq ?_; ring
      _ ≤ ((1 - Real.exp (-δ))⁻¹ / (1 - Real.exp (-(σ₀ * δ)))) *
            (((1 / ε) * Real.exp (ε * P.length)) * Real.exp (-σ₀ * P.length)) := by gcongr
      _ = u P := by rw [hexp_comb]; dsimp [u, C]; ring
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu
    (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt σ₀).isPreconnected hg hg' hσ₀_lt hg0 hσ₀_lt
  simpa only [selbergLogDerivSeries_apply] using hderiv

/-- Conditional derivative of `selbergEulerProduct Γ` on `{w : ℂ | 1 < w.re}` given `hsum`. -/
theorem hasDerivAt_selbergEulerProduct_of_hsum {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ]
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ))
    {w : ℂ} (hw : 1 < w.re) :
    HasDerivAt (selbergEulerProduct Γ)
      (selbergEulerProduct Γ w * selbergLogDerivSeries Γ w) w := by
  have hmaj : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ Real.exp (-σ * P.length) :=
    fun σ hσ ↦ (hsum σ hσ).congr fun P ↦ by
      rw [PrimitiveGeodesic.norm_def, ← Real.exp_mul, mul_comm]
  have hcexp := (hasDerivAt_tsum_selbergLogTerm_of_majorant zero_le_one hw hmaj
    (summable_selbergLogTerm_of_hsum hsum hw)).cexp
  have hopen : IsOpen {z : ℂ | (1 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : selbergEulerProduct Γ =ᶠ[𝓝 w]
      fun z ↦ Complex.exp (∑' P : PrimitiveGeodesic Γ, selbergLogTerm P z) :=
    Filter.eventually_of_mem (hopen.mem_nhds hw) fun z hz ↦
      (cexp_tsum_selbergLogTerm_eq_selbergEulerProduct_of_hsum hsum hz).symm
  rw [cexp_tsum_selbergLogTerm_eq_selbergEulerProduct_of_hsum hsum hw] at hcexp
  exact hcexp.congr_of_eventuallyEq hev

/-- Unconditional derivative of `selbergEulerProduct Γ` on `{w : ℂ | 2 < w.re}`. -/
theorem hasDerivAt_selbergEulerProduct {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] {w : ℂ} (hw : 2 < w.re) :
    HasDerivAt (selbergEulerProduct Γ)
      (selbergEulerProduct Γ w * selbergLogDerivSeries Γ w) w := by
  have hcexp := (hasDerivAt_tsum_selbergLogTerm_of_majorant zero_le_two hw
    (fun _ hσ ↦ summable_exp_neg_mul_length Γ hσ) (summable_selbergLogTerm hw)).cexp
  have hopen : IsOpen {z : ℂ | (2 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : selbergEulerProduct Γ =ᶠ[𝓝 w]
      fun z ↦ Complex.exp (∑' P : PrimitiveGeodesic Γ, selbergLogTerm P z) :=
    Filter.eventually_of_mem (hopen.mem_nhds hw) fun z hz ↦
      (cexp_tsum_selbergLogTerm_eq_selbergEulerProduct hz).symm
  rw [cexp_tsum_selbergLogTerm_eq_selbergEulerProduct hw] at hcexp
  exact hcexp.congr_of_eventuallyEq hev

/-- Unconditional nonvanishing of `selbergEulerProduct Γ w` for `2 < w.re`. -/
theorem selbergEulerProduct_ne_zero_of_two_lt_re {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] {w : ℂ} (hw : 2 < w.re) :
    selbergEulerProduct Γ w ≠ 0 := by
  rw [← cexp_tsum_selbergLogTerm_eq_selbergEulerProduct hw]
  exact Complex.exp_ne_zero _

/-- Conditional logarithmic derivative formula on `{w : ℂ | 1 < w.re}` given `hsum`. -/
theorem logDeriv_selbergEulerProduct_of_hsum {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ]
    (hsum : ∀ σ : ℝ, 1 < σ → Summable fun P : PrimitiveGeodesic Γ ↦ P.norm ^ (-σ))
    {w : ℂ} (hw : 1 < w.re) :
    deriv (selbergEulerProduct Γ) w / selbergEulerProduct Γ w = selbergLogDerivSeries Γ w := by
  rw [(hasDerivAt_selbergEulerProduct_of_hsum hsum hw).deriv,
    mul_div_cancel_left₀ _ (selbergEulerProduct_ne_zero hsum hw)]

/-- Unconditional logarithmic derivative formula for `selbergEulerProduct Γ` on
`{w : ℂ | 2 < w.re}`:
`Z'(w) / Z(w) = ∑_P ∑_k l(P) exp(-(k+1)(w - 1/2) l(P)) / (2 sinh((k+1) l(P) / 2))`. -/
theorem logDeriv_selbergEulerProduct {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] {w : ℂ} (hw : 2 < w.re) :
    deriv (selbergEulerProduct Γ) w / selbergEulerProduct Γ w = selbergLogDerivSeries Γ w := by
  rw [(hasDerivAt_selbergEulerProduct hw).deriv,
    mul_div_cancel_left₀ _ (selbergEulerProduct_ne_zero_of_two_lt_re hw)]

/-- Specialization of the logarithmic derivative formula at `w = κ + 1/2` for `3/2 < κ.re`
(so `(κ + 1/2) - 1/2 = κ`), matching the `d log ζ_X(κ + 1/2)` differential in `(candv)`. -/
theorem logDeriv_selbergEulerProduct_shift_half {Γ : Subgroup PSL(2, ℝ)}
    [IsCocompactTorsionFree Γ] {κ : ℂ} (hκ : 3 / 2 < κ.re) :
    deriv (selbergEulerProduct Γ) (κ + 1 / 2) / selbergEulerProduct Γ (κ + 1 / 2) =
      ∑' P : PrimitiveGeodesic Γ, ∑' k : ℕ,
        (P.length : ℂ) * Complex.exp (-((k + 1 : ℂ) * κ * (P.length : ℂ))) /
          ((2 * Real.sinh (((k + 1 : ℝ) * P.length) / 2) : ℝ) : ℂ) := by
  have hw : 2 < (κ + 1 / 2 : ℂ).re := by
    rw [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]; norm_num; linarith
  rw [logDeriv_selbergEulerProduct hw, selbergLogDerivSeries_apply]
  refine tsum_congr fun P ↦ tsum_congr fun k ↦ ?_
  rw [selbergLogDerivTerm_apply, add_sub_cancel_right]

/-! ### 3. Termwise and Single-Geodesic Mellin Recovery in `(candv)` (Repaired `κ^(-2s)`) -/

/-- Single `(l, k)` term of the repaired Cartier–Voros integrand:
`κ^(-2s) * (l * exp(-((k+1) * l) * κ) / (2 sinh((k+1) l / 2)))`. -/
noncomputable def cartierVorosIntegrandTerm (s : ℂ) (l : ℝ) (k : ℕ) (κ : ℝ) : ℂ :=
  (κ : ℂ) ^ (-2 * s) *
    ((l : ℂ) * Complex.exp (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ))) /
      ((2 * Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ))

/-- Unapplied definitional equality for `cartierVorosIntegrandTerm`. -/
theorem cartierVorosIntegrandTerm_def (s : ℂ) (l : ℝ) (k : ℕ) :
    cartierVorosIntegrandTerm s l k = fun κ : ℝ ↦
      (κ : ℂ) ^ (-2 * s) *
        ((l : ℂ) * Complex.exp (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ))) /
          ((2 * Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ)) := by
  funext κ; rw [cartierVorosIntegrandTerm]

/-- Pointwise evaluation formula for `cartierVorosIntegrandTerm`. -/
@[simp]
theorem cartierVorosIntegrandTerm_apply (s : ℂ) (l : ℝ) (k : ℕ) (κ : ℝ) :
    cartierVorosIntegrandTerm s l k κ =
      (κ : ℂ) ^ (-2 * s) *
        ((l : ℂ) * Complex.exp (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ))) /
          ((2 * Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ)) := by
  rw [cartierVorosIntegrandTerm]

/-- Single-geodesic Cartier–Voros integrand (repaired with `κ^(-2s)`):
`κ^(-2s) * ∑' k, l * exp(-((k+1) * l) * κ) / (2 sinh((k+1) l / 2))`. -/
noncomputable def cartierVorosSingleGeodesicIntegrand (s : ℂ) (l : ℝ) (κ : ℝ) : ℂ :=
  (κ : ℂ) ^ (-2 * s) *
    ∑' k : ℕ,
      (l : ℂ) * Complex.exp (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ))) /
        ((2 * Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ)

/-- Unapplied definitional equality for `cartierVorosSingleGeodesicIntegrand`. -/
theorem cartierVorosSingleGeodesicIntegrand_def (s : ℂ) (l : ℝ) :
    cartierVorosSingleGeodesicIntegrand s l = fun κ : ℝ ↦
      (κ : ℂ) ^ (-2 * s) *
        ∑' k : ℕ,
          (l : ℂ) * Complex.exp (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ))) /
            ((2 * Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ) := by
  funext κ; rw [cartierVorosSingleGeodesicIntegrand]

/-- Pointwise evaluation formula for `cartierVorosSingleGeodesicIntegrand`. -/
@[simp]
theorem cartierVorosSingleGeodesicIntegrand_apply (s : ℂ) (l : ℝ) (κ : ℝ) :
    cartierVorosSingleGeodesicIntegrand s l κ =
      (κ : ℂ) ^ (-2 * s) *
        ∑' k : ℕ,
          (l : ℂ) * Complex.exp (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ))) /
            ((2 * Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ) := by
  rw [cartierVorosSingleGeodesicIntegrand]

/-- Exact Gamma–reflection–duplication identity linking `(sin(π s) / π) * Γ(1 - 2s)` with the
`(hypzet2)` prefactor `Γ(1/2 - s) / (2^(2s) √π Γ(s))` on `Re(s) < 1 / 2`. -/
theorem sin_pi_mul_Gamma_one_sub_two_mul {s : ℂ} (hs : s.re < 1 / 2) :
    (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) * Complex.Gamma (1 - 2 * s) =
      Complex.Gamma (1 / 2 - s) /
        ((2 : ℂ) ^ (2 * s) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma s) := by
  by_cases hneg : ∃ m : ℕ, s = -(m : ℂ)
  · obtain ⟨m, rfl⟩ := hneg
    have hsin : Complex.sin ((Real.pi : ℂ) * -(m : ℂ)) = 0 := by
      rw [mul_neg, Complex.sin_neg, mul_comm (Real.pi : ℂ), Complex.sin_nat_mul_pi, neg_zero]
    rw [hsin, zero_div, zero_mul, Complex.Gamma_neg_nat_eq_zero m, mul_zero, div_zero]
  · push Not at hneg
    have h1s_neg : ∀ m : ℕ, 1 - s ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm
      rw [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    have hGs_ne := Complex.Gamma_ne_zero hneg
    have hG1s_ne := Complex.Gamma_ne_zero h1s_neg
    have hrefl := Complex.Gamma_mul_Gamma_one_sub s
    have hdup := Complex.Gamma_mul_Gamma_add_half (1 / 2 - s)
    rw [show (1 / 2 - s) + 1 / 2 = 1 - s by ring,
      show 2 * (1 / 2 - s) = 1 - 2 * s by ring,
      show 1 - (1 - 2 * s) = 2 * s by ring] at hdup
    have h2ne : (2 : ℂ) ^ (2 * s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
    have hsin_eq : Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ) =
        (Complex.Gamma s * Complex.Gamma (1 - s))⁻¹ := by rw [hrefl, inv_div]
    rw [hsin_eq, ← one_div, div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero hGs_ne hG1s_ne) (mul_ne_zero (mul_ne_zero h2ne hsqrt_ne) hGs_ne)]
    calc (1 : ℂ) * Complex.Gamma (1 - 2 * s) *
            ((2 : ℂ) ^ (2 * s) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma s)
        = (Complex.Gamma (1 - 2 * s) * (2 : ℂ) ^ (2 * s) * (Real.sqrt Real.pi : ℂ)) *
            Complex.Gamma s := by ring
      _ = (Complex.Gamma (1 / 2 - s) * Complex.Gamma (1 - s)) * Complex.Gamma s := by rw [hdup]
      _ = Complex.Gamma (1 / 2 - s) * (Complex.Gamma s * Complex.Gamma (1 - s)) := by ring

/-- Termwise integrability on `(0, ∞)` of `cartierVorosIntegrandTerm s l k` for `0 < l` and
`s.re < 1 / 2`. -/
theorem integrableOn_cartierVorosIntegrandTerm {l : ℝ} (hl : 0 < l) {s : ℂ} (hs : s.re < 1 / 2)
    (k : ℕ) :
    IntegrableOn (cartierVorosIntegrandTerm s l k) (Ioi 0) := by
  have hbase : IntegrableOn
      (fun κ : ℝ ↦ κ ^ ((1 - 2 * s.re) - 1) * Real.exp (-(((k + 1 : ℝ) * l) * κ))) (Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) (by positivity)
  have hsinh : 0 < Real.sinh (((k + 1 : ℝ) * l) / 2) := Real.sinh_pos_iff.mpr (by positivity)
  let C : ℝ := l / (2 * Real.sinh (((k + 1 : ℝ) * l) / 2))
  have hcont : ContinuousOn (cartierVorosIntegrandTerm s l k) (Ioi 0) := by
    have hfun : cartierVorosIntegrandTerm s l k = fun κ : ℝ ↦
        ((l : ℂ) / ((2 * Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ)) *
          ((κ : ℂ) ^ (-2 * s) * Complex.exp (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ)))) := by
      funext κ; rw [cartierVorosIntegrandTerm_apply]; ring
    rw [hfun]
    refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
    · exact ContinuousOn.cpow_const continuous_ofReal.continuousOn fun κ (hκ : 0 < κ) ↦
        Or.inl (Complex.ofReal_re κ ▸ hκ)
    · exact Complex.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul continuous_ofReal.continuousOn).neg)
  refine (hbase.const_mul C).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ (hκ : 0 < κ)
  have hre1 : (-2 * s).re = (1 - 2 * s.re) - 1 := by
    rw [show -2 * s = ((-2 : ℝ) : ℂ) * s by norm_num, Complex.re_ofReal_mul]; ring
  have hre2 : (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ))).re = -(((k + 1 : ℝ) * l) * κ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]
  rw [cartierVorosIntegrandTerm_apply, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hκ,
    norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le, Complex.norm_exp,
    Complex.norm_real, Real.norm_of_nonneg (by positivity :
      0 ≤ 2 * Real.sinh (((k + 1 : ℝ) * l) / 2)), hre1, hre2]
  dsimp [C]; ring_nf; exact le_rfl

private lemma cartierVorosIntegrandTerm_norm_integral_eq {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs : s.re < 1 / 2) (k : ℕ) :
    ∫ κ in Ioi (0 : ℝ), ‖cartierVorosIntegrandTerm s l k κ‖ =
      Real.Gamma (1 - 2 * s.re) *
        (l ^ (2 * s.re) / (2 * Real.sinh (((k + 1 : ℝ) * l) / 2) *
          (k + 1 : ℝ) ^ (1 - 2 * s.re))) := by
  have ha : 0 < 1 - 2 * s.re := by linarith
  have hsinh : 0 < Real.sinh (((k + 1 : ℝ) * l) / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hint :
      (∫ κ in Ioi (0 : ℝ), ‖cartierVorosIntegrandTerm s l k κ‖) =
        (l / (2 * Real.sinh (((k + 1 : ℝ) * l) / 2))) *
          ∫ κ in Ioi (0 : ℝ), κ ^ ((1 - 2 * s.re) - 1) * Real.exp (-(((k + 1 : ℝ) * l) * κ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun κ (hκ : 0 < κ) ↦ ?_
    have hre1 : (-2 * s).re = (1 - 2 * s.re) - 1 := by
      rw [show -2 * s = ((-2 : ℝ) : ℂ) * s by norm_num, Complex.re_ofReal_mul]; ring
    have hre2 : (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ))).re = -(((k + 1 : ℝ) * l) * κ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]
    rw [cartierVorosIntegrandTerm_apply, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hκ,
      norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg (by positivity :
        0 ≤ 2 * Real.sinh (((k + 1 : ℝ) * l) / 2)), hre1, hre2]
    ring
  rw [hint, Real.integral_rpow_mul_exp_neg_mul_Ioi ha (by positivity)]
  have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hrpow_inv : (1 / ((k + 1 : ℝ) * l)) ^ (1 - 2 * s.re) =
      ((k + 1 : ℝ) ^ (1 - 2 * s.re))⁻¹ * l ^ (2 * s.re - 1) := by
    rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow hk_pos.le hl.le, mul_inv,
      ← Real.rpow_neg hl.le, show -(1 - 2 * s.re) = 2 * s.re - 1 by ring]
  have hl_comb : l * l ^ (2 * s.re - 1) = l ^ (2 * s.re) := by
    nth_rewrite 1 [← Real.rpow_one l]; rw [← Real.rpow_add hl]; congr 1; ring
  rw [hrpow_inv]
  calc (l / (2 * Real.sinh (((k + 1 : ℝ) * l) / 2))) *
          (((k + 1 : ℝ) ^ (1 - 2 * s.re))⁻¹ * l ^ (2 * s.re - 1) * Real.Gamma (1 - 2 * s.re))
      = Real.Gamma (1 - 2 * s.re) * ((l * l ^ (2 * s.re - 1)) /
          (2 * Real.sinh (((k + 1 : ℝ) * l) / 2) * (k + 1 : ℝ) ^ (1 - 2 * s.re))) := by ring
    _ = _ := by rw [hl_comb]

/-- Termwise Mellin recovery in `(candv)` (repaired with `κ^(-2s)`): for `0 < l`, `k : ℕ`, and
`s.re < 1 / 2`,
`(sin(π s) / π) * ∫ κ in Ioi 0, cartierVorosIntegrandTerm s l k κ =
  hyperbolicGammaPrefactor s * l^(2s) * hyperbolicCschTerm s l k`. -/
theorem cartierVorosIntegrandTerm_integral_eq {l : ℝ} (hl : 0 < l) {s : ℂ} (hs : s.re < 1 / 2)
    (k : ℕ) :
    (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
        (∫ κ in Ioi (0 : ℝ), cartierVorosIntegrandTerm s l k κ) =
      hyperbolicGammaPrefactor s * (l : ℂ) ^ (2 * s) * hyperbolicCschTerm s l k := by
  have ha : 0 < (1 - 2 * s).re := by
    rw [Complex.sub_re, Complex.one_re, show (2 : ℂ) * s = ((2 : ℝ) : ℂ) * s by norm_num,
      Complex.re_ofReal_mul]; linarith
  have hint_c :
      (∫ κ in Ioi (0 : ℝ), cartierVorosIntegrandTerm s l k κ) =
        ((l : ℂ) / ((2 * Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ)) *
          ((1 / (((k + 1 : ℝ) * l : ℝ) : ℂ)) ^ (1 - 2 * s) * Complex.Gamma (1 - 2 * s)) := by
    have hfun : cartierVorosIntegrandTerm s l k = fun κ : ℝ ↦
        ((l : ℂ) / ((2 * Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ)) *
          ((κ : ℂ) ^ ((1 - 2 * s) - 1) *
            Complex.exp (-((((k + 1 : ℝ) * l : ℝ) : ℂ) * (κ : ℂ)))) := by
      funext κ
      rw [cartierVorosIntegrandTerm_apply, show -2 * s = (1 - 2 * s) - 1 by ring]
      push_cast; ring
    rw [hfun, integral_const_mul,
      ← Complex.integral_cpow_mul_exp_neg_mul_Ioi ha (by positivity : 0 < (k + 1 : ℝ) * l)]
  have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hcpow_split :
      (1 / (((k + 1 : ℝ) * l : ℝ) : ℂ)) ^ (1 - 2 * s) =
        ((k + 1 : ℂ) ^ (1 - 2 * s))⁻¹ * (l : ℂ) ^ (2 * s - 1) := by
    have hkl : (1 / (((k + 1 : ℝ) * l : ℝ) : ℂ)) = (((k + 1 : ℝ)⁻¹ : ℝ) : ℂ) * ((l⁻¹ : ℝ) : ℂ) := by
      rw [one_div, Complex.ofReal_mul, mul_inv, Complex.ofReal_inv, Complex.ofReal_inv]
    rw [hkl, Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hk_pos.le) (inv_nonneg.mpr hl.le)]
    have hk_inv : (((k + 1 : ℝ)⁻¹ : ℝ) : ℂ) ^ (1 - 2 * s) = ((k + 1 : ℂ) ^ (1 - 2 * s))⁻¹ := by
      rw [Complex.ofReal_inv, Complex.inv_cpow ((k + 1 : ℝ) : ℂ) (1 - 2 * s) (by
        rw [Complex.arg_ofReal_of_nonneg hk_pos.le]; exact Real.pi_ne_zero.symm)]
      push_cast; rfl
    have hl_inv : ((l⁻¹ : ℝ) : ℂ) ^ (1 - 2 * s) = (l : ℂ) ^ (2 * s - 1) := by
      rw [Complex.ofReal_inv, Complex.inv_cpow (l : ℂ) (1 - 2 * s) (by
        rw [Complex.arg_ofReal_of_nonneg hl.le]; exact Real.pi_ne_zero.symm),
        ← Complex.cpow_neg, show -(1 - 2 * s) = 2 * s - 1 by ring]
    rw [hk_inv, hl_inv]
  have hl_ne : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hl_comb : (l : ℂ) * (l : ℂ) ^ (2 * s - 1) = (l : ℂ) ^ (2 * s) := by
    nth_rewrite 1 [← Complex.cpow_one (l : ℂ)]; rw [← Complex.cpow_add _ _ hl_ne]; congr 1; ring
  have h2_pow : (2 : ℂ) ^ (2 * s + 1) = 2 * (2 : ℂ) ^ (2 * s) := by
    rw [Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one, mul_comm]
  rw [hint_c, hcpow_split]
  calc (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
          ((l : ℂ) / ((2 * Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ) *
            (((k + 1 : ℂ) ^ (1 - 2 * s))⁻¹ * (l : ℂ) ^ (2 * s - 1) *
              Complex.Gamma (1 - 2 * s)))
      = ((Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) * Complex.Gamma (1 - 2 * s)) / 2 *
          ((l : ℂ) * (l : ℂ) ^ (2 * s - 1)) *
          (((Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ)⁻¹ / ((k + 1 : ℂ) ^ (1 - 2 * s))) := by
        push_cast; ring
    _ = (Complex.Gamma (1 / 2 - s) /
          ((2 : ℂ) ^ (2 * s) * (Real.sqrt Real.pi : ℂ) * Complex.Gamma s)) / 2 *
          (l : ℂ) ^ (2 * s) * hyperbolicCschTerm s l k := by
        rw [sin_pi_mul_Gamma_one_sub_two_mul hs, hl_comb, hyperbolicCschTerm_apply]
    _ = hyperbolicGammaPrefactor s * (l : ℂ) ^ (2 * s) * hyperbolicCschTerm s l k := by
        rw [hyperbolicGammaPrefactor_apply, h2_pow]; ring

private lemma summable_norm_integral_cartierVoros {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs : s.re < 1 / 2) :
    Summable fun k : ℕ ↦
      ∫ κ in Ioi (0 : ℝ), ‖cartierVorosIntegrandTerm s l k κ‖ := by
  have hcsch := (summable_norm_hyperbolicCschTerm hl s).mul_left
    (Real.Gamma (1 - 2 * s.re) * l ^ (2 * s.re) / 2)
  refine hcsch.congr fun k ↦ ?_
  have hn_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hsinh_pos : 0 < Real.sinh (((k + 1 : ℝ) * l) / 2) := Real.sinh_pos_iff.mpr (by positivity)
  have hcast : (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) := by push_cast; rfl
  have hre : (1 - 2 * s).re = 1 - 2 * s.re := by
    rw [Complex.sub_re, Complex.one_re, show (2 : ℂ) * s = ((2 : ℝ) : ℂ) * s by norm_num,
      Complex.re_ofReal_mul]
  rw [cartierVorosIntegrandTerm_norm_integral_eq hl hs k, hyperbolicCschTerm_apply, norm_div,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg hsinh_pos.le, hcast,
    Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, hre, div_eq_mul_inv]
  ring

/-- Integrability on `(0, ∞)` of `cartierVorosSingleGeodesicIntegrand s l` for `0 < l` and
`s.re < 1 / 2`. -/
theorem integrableOn_cartierVorosSingleGeodesicIntegrand {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs : s.re < 1 / 2) :
    IntegrableOn (cartierVorosSingleGeodesicIntegrand s l) (Ioi 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℂ := fun k κ ↦ cartierVorosIntegrandTerm s l k κ
  have hF_int : ∀ k : ℕ, Integrable (F k) μ :=
    fun k ↦ integrableOn_cartierVorosIntegrandTerm hl hs k
  have hF_sum : Summable fun k : ℕ ↦ ∫ κ, ‖F k κ‖ ∂μ :=
    summable_norm_integral_cartierVoros hl hs
  have htsum_enorm : (∑' k : ℕ, ∫⁻ κ, ‖F k κ‖ₑ ∂μ) ≠ ⊤ := by
    simp_rw [fun k ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF_int k)).symm]
    exact hF_sum.tsum_ofReal_ne_top
  have hlim_ae : ∀ᵐ κ ∂μ,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, F k κ) atTop
        (𝓝 (cartierVorosSingleGeodesicIntegrand s l κ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ (hκ : 0 < κ)
    have hsum_c := (summable_exp_neg_div_two_sinh hl hκ).hasSum.mul_left ((κ : ℂ) ^ (-2 * s))
    have heq : (fun k : ℕ ↦ (κ : ℂ) ^ (-2 * s) *
        ((l : ℂ) * Complex.exp (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ))) /
          ((2 * Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ))) = fun k : ℕ ↦ F k κ :=
      funext fun k ↦ (cartierVorosIntegrandTerm_apply s l k κ).symm
    rw [heq] at hsum_c
    simpa only [← cartierVorosSingleGeodesicIntegrand_apply] using hsum_c.tendsto_sum_nat
  have hmeas : AEStronglyMeasurable (cartierVorosSingleGeodesicIntegrand s l) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ by
        change AEStronglyMeasurable (fun κ ↦ ∑ k ∈ Finset.range N, F k κ) μ
        exact Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
          (hF_int k).aestronglyMeasurable)
      hlim_ae
  have hfin : HasFiniteIntegral (cartierVorosSingleGeodesicIntegrand s l) μ := by
    have hbound : ∀ᵐ (κ : ℝ) ∂μ,
        ‖cartierVorosSingleGeodesicIntegrand s l κ‖ₑ ≤ ∑' k : ℕ, ‖F k κ‖ₑ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with κ (hκ : 0 < κ)
      have hsum_c := (summable_exp_neg_div_two_sinh hl hκ).hasSum.mul_left ((κ : ℂ) ^ (-2 * s))
      have heq : cartierVorosSingleGeodesicIntegrand s l κ = ∑' k : ℕ, F k κ := by
        rw [cartierVorosSingleGeodesicIntegrand_apply]; exact hsum_c.tsum_eq.symm
      rw [heq]; exact eNorm_tsum_le_tsum_eNorm
    have hlin : (∫⁻ κ, ∑' k : ℕ, ‖F k κ‖ₑ ∂μ) < ⊤ := by
      rw [lintegral_tsum fun k ↦ (hF_int k).aestronglyMeasurable.eNorm]
      exact lt_top_iff_ne_top.mpr htsum_enorm
    exact lt_of_le_of_lt (lintegral_mono_ae hbound) hlin
  exact ⟨hmeas, hfin⟩

/-- **Single-geodesic Cartier–Voros integral recovery (`(candv)` → `(hypzet2)`)**:
for all `0 < l` and `s.re < 1 / 2`,
`(sin(π s) / π) * ∫ κ in Ioi 0, cartierVorosSingleGeodesicIntegrand s l κ =`
`hyperbolicZetaCsch s l`. -/
theorem cartierVorosSingleGeodesicIntegrand_integral_eq {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs : s.re < 1 / 2) :
    (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
        (∫ κ in Ioi (0 : ℝ), cartierVorosSingleGeodesicIntegrand s l κ) =
      hyperbolicZetaCsch s l := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℕ → ℝ → ℂ := fun k κ ↦ cartierVorosIntegrandTerm s l k κ
  have hF_int : ∀ k : ℕ, Integrable (F k) μ :=
    fun k ↦ integrableOn_cartierVorosIntegrandTerm hl hs k
  have hF_sum : Summable fun k : ℕ ↦ ∫ κ, ‖F k κ‖ ∂μ :=
    summable_norm_integral_cartierVoros hl hs
  have hswap := (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  have hint_eq :
      (∫ κ in Ioi (0 : ℝ), cartierVorosSingleGeodesicIntegrand s l κ) =
        ∫ κ, ∑' k : ℕ, F k κ ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun κ (hκ : 0 < κ) ↦ ?_
    have hsum_c := (summable_exp_neg_div_two_sinh hl hκ).hasSum.mul_left ((κ : ℂ) ^ (-2 * s))
    rw [cartierVorosSingleGeodesicIntegrand_apply]; exact hsum_c.tsum_eq.symm
  have hsum_int : Summable fun k : ℕ ↦ ∫ κ, F k κ ∂μ :=
    hF_sum.of_norm_bounded (fun k ↦ norm_integral_le_integral_norm _)
  have hmul_int :
      (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) * ∑' k : ℕ, ∫ κ, F k κ ∂μ =
        ∑' k : ℕ, (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) * ∫ κ, F k κ ∂μ :=
    (hsum_int.tsum_mul_left _).symm
  have hterm : (fun k : ℕ ↦ (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) * ∫ κ, F k κ ∂μ) =
      fun k : ℕ ↦ (hyperbolicGammaPrefactor s * (l : ℂ) ^ (2 * s)) * hyperbolicCschTerm s l k :=
    funext fun k ↦ cartierVorosIntegrandTerm_integral_eq hl hs k
  rw [hint_eq, hswap, hmul_int, hterm, (summable_hyperbolicCschTerm hl s).tsum_mul_left,
    ← hyperbolicCschSum_eq_tsum_term, hyperbolicZetaCsch_apply]

/-- **Single-geodesic Cartier–Voros integral recovery in polylog form (`(candv)` → `(hypzet)`)**:
for all `0 < l` and `s.re < 1 / 2`,
`(sin(π s) / π) * ∫ κ in Ioi 0, cartierVorosSingleGeodesicIntegrand s l κ =
  hyperbolicZetaPolylog s l`. -/
theorem cartierVorosSingleGeodesicIntegrand_integral_eq_polylog {l : ℝ} (hl : 0 < l) {s : ℂ}
    (hs : s.re < 1 / 2) :
    (Complex.sin ((Real.pi : ℂ) * s) / (Real.pi : ℂ)) *
        (∫ κ in Ioi (0 : ℝ), cartierVorosSingleGeodesicIntegrand s l κ) =
      hyperbolicZetaPolylog s l :=
  (cartierVorosSingleGeodesicIntegrand_integral_eq hl hs).trans
    (hyperbolicZetaCsch_eq_hyperbolicZetaPolylog s hl)

/-! ### 4. Section 5 Literal `κ^(2s)` Exponent Erratum & Counterexamples -/

/-- The literal integrand term `κ^(2s) * l * exp(-((k + 1) * l) * κ) / (2 sinh((k + 1) l / 2))`
printed in eq. `(candv)` (`main.tex` line 2489), with `+2s` in place
of `-2s`. -/
noncomputable def cartierVorosLiteralTerm (s : ℂ) (l : ℝ) (k : ℕ) (κ : ℝ) : ℂ :=
  (κ : ℂ) ^ (2 * s) *
    ((l : ℂ) * Complex.exp (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ))) /
      ((2 * Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ))

/-- Unapplied definitional equality for `cartierVorosLiteralTerm`. -/
theorem cartierVorosLiteralTerm_def (s : ℂ) (l : ℝ) (k : ℕ) :
    cartierVorosLiteralTerm s l k = fun κ : ℝ ↦
      (κ : ℂ) ^ (2 * s) *
        ((l : ℂ) * Complex.exp (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ))) /
          ((2 * Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ)) := by
  funext κ; rw [cartierVorosLiteralTerm]

/-- Pointwise evaluation formula for `cartierVorosLiteralTerm`. -/
@[simp]
theorem cartierVorosLiteralTerm_apply (s : ℂ) (l : ℝ) (k : ℕ) (κ : ℝ) :
    cartierVorosLiteralTerm s l k κ =
      (κ : ℂ) ^ (2 * s) *
        ((l : ℂ) * Complex.exp (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ))) /
          ((2 * Real.sinh (((k + 1 : ℝ) * l) / 2) : ℝ) : ℂ)) := by
  rw [cartierVorosLiteralTerm]

/-- **Erratum Counterexample 1 (divergence on `Re(s) < 0`)**: at the Casimir point `s = -1 / 2`
(inside Dowker's stated convergence half-plane `Re(s) < 0`), the literal `κ^(2s)` integrand fails
to be integrable on `(0, ∞)` for every `l > 0` and `k : ℕ`, because `κ^(2 * (-1/2)) = κ⁻¹` makes
the integrand behave as `c * κ⁻¹` (`c > 0`) near `κ = 0+`. -/
theorem not_integrableOn_cartierVorosLiteralTerm_neg_half {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ¬ IntegrableOn (cartierVorosLiteralTerm (-1 / 2) l k) (Ioi 0) := by
  intro hint
  have hinterval : IntervalIntegrable (cartierVorosLiteralTerm (-1 / 2) l k) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (hint.mono_set Ioc_subset_Ioi_self)
  have hsinh : 0 < Real.sinh (((k + 1 : ℝ) * l) / 2) := Real.sinh_pos_iff.mpr (by positivity)
  set c : ℝ := l * Real.exp (-((k + 1 : ℝ) * l)) / (2 * Real.sinh (((k + 1 : ℝ) * l) / 2))
  have hc : 0 < c := by dsimp [c]; positivity
  have hinv_int : IntervalIntegrable (fun κ : ℝ ↦ κ⁻¹) volume 0 1 := by
    refine (hinterval.norm.const_mul c⁻¹).mono_fun
      measurable_id.inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with κ hκ
    rw [Set.uIoc_of_le zero_le_one] at hκ
    have hκ_pos : 0 < κ := hκ.1
    have hκ_le : κ ≤ 1 := hκ.2
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hκ_pos.le),
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _))]
    have hre : (-(((k + 1 : ℝ) * l : ℝ) * (κ : ℂ))).re = -((k + 1 : ℝ) * l * κ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]
    have hnorm_eq :
        ‖cartierVorosLiteralTerm (-1 / 2) l k κ‖ =
          κ⁻¹ * (l * Real.exp (-((k + 1 : ℝ) * l * κ)) /
            (2 * Real.sinh (((k + 1 : ℝ) * l) / 2))) := by
      rw [cartierVorosLiteralTerm_apply, norm_mul,
        show (2 : ℂ) * (-1 / 2 : ℂ) = (-1 : ℂ) by norm_num,
        Complex.cpow_neg_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg hκ_pos.le,
        norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le, Complex.norm_exp,
        Complex.norm_real, Real.norm_of_nonneg (by positivity :
          0 ≤ 2 * Real.sinh (((k + 1 : ℝ) * l) / 2)), hre]
    have hexp_ge : Real.exp (-((k + 1 : ℝ) * l)) ≤ Real.exp (-((k + 1 : ℝ) * l * κ)) :=
      Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ (k + 1 : ℝ) * l by positivity])
    have hle : c * κ⁻¹ ≤ ‖cartierVorosLiteralTerm (-1 / 2) l k κ‖ := by
      rw [hnorm_eq]; dsimp [c]; rw [mul_comm _ κ⁻¹]; gcongr
    calc κ⁻¹ = c⁻¹ * (c * κ⁻¹) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ‖cartierVorosLiteralTerm (-1 / 2) l k κ‖ :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc.le)
  rw [intervalIntegrable_inv_iff] at hinv_int
  rcases hinv_int with h01 | hnot
  · norm_num at h01
  · exact hnot Set.left_mem_uIcc

/-- **Erratum Counterexample 2 (wrong value and scaling even where convergent)**: at
`s = -1 / 4` (inside `Re(s) < 0`, where `κ^(2 * (-1/4)) = κ^(-1/2)` is integrable on `(0, ∞)`),
for `l = 4` and `k = 0`, the literal `κ^(2s)` integral in `(candv)` strictly differs from the
`(hypzet2)` summand `hyperbolicGammaPrefactor (-1 / 4) * 4^(2 * (-1 / 4)) *
hyperbolicCschTerm (-1 / 4) 4 0`: replacing `κ^(-2s)` by `κ^(2s)` scales as `l^(1/2)` with a
mismatched Gamma ratio instead of `l^(-1/2)`. -/
theorem cartierVorosLiteralTerm_neg_fourth_ne_hypzet :
    IntegrableOn (cartierVorosLiteralTerm (-1 / 4) 4 0) (Ioi 0) ∧
      (Complex.sin ((Real.pi : ℂ) * (-1 / 4 : ℂ)) / (Real.pi : ℂ)) *
          (∫ κ in Ioi (0 : ℝ), cartierVorosLiteralTerm (-1 / 4) 4 0 κ) ≠
        hyperbolicGammaPrefactor (-1 / 4) * (4 : ℂ) ^ (2 * (-1 / 4 : ℂ)) *
          hyperbolicCschTerm (-1 / 4) 4 0 := by
  have hs_re : (1 / 4 : ℂ).re < 1 / 2 := by norm_num
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hmatch : ∀ κ : ℝ,
      cartierVorosLiteralTerm (-1 / 4) 4 0 κ = cartierVorosIntegrandTerm (1 / 4) 4 0 κ := fun κ ↦ by
    rw [cartierVorosLiteralTerm_apply, cartierVorosIntegrandTerm_apply]; congr 2; ring
  refine ⟨(integrableOn_cartierVorosIntegrandTerm h4 hs_re 0).congr_fun
    (fun κ _ ↦ (hmatch κ).symm) measurableSet_Ioi, ?_⟩
  have hint_eq :
      (∫ κ in Ioi (0 : ℝ), cartierVorosLiteralTerm (-1 / 4) 4 0 κ) =
        ∫ κ in Ioi (0 : ℝ), cartierVorosIntegrandTerm (1 / 4) 4 0 κ :=
    setIntegral_congr_fun measurableSet_Ioi fun κ _ ↦ hmatch κ
  have hsin_neg : Complex.sin ((Real.pi : ℂ) * (-1 / 4 : ℂ)) =
      -Complex.sin ((Real.pi : ℂ) * (1 / 4 : ℂ)) := by
    rw [show (Real.pi : ℂ) * (-1 / 4 : ℂ) = -((Real.pi : ℂ) * (1 / 4 : ℂ)) by ring, Complex.sin_neg]
  have hlit_val :
      (Complex.sin ((Real.pi : ℂ) * (-1 / 4 : ℂ)) / (Real.pi : ℂ)) *
          (∫ κ in Ioi (0 : ℝ), cartierVorosLiteralTerm (-1 / 4) 4 0 κ) =
        -(hyperbolicGammaPrefactor (1 / 4) * (4 : ℂ) ^ (2 * (1 / 4 : ℂ)) *
          hyperbolicCschTerm (1 / 4) 4 0) := by
    rw [hint_eq, hsin_neg, neg_div, neg_mul, cartierVorosIntegrandTerm_integral_eq h4 hs_re 0]
    norm_num
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hsqrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsinh2_ne : (Real.sinh 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (by norm_num)).ne'
  have hG14_ne : Complex.Gamma (1 / 4 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hGm14_ne : Complex.Gamma (-1 / 4 : ℂ) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congrArg Complex.re hm
    rw [show (-1 / 4 : ℂ).re = -1 / 4 by norm_num, Complex.neg_re, Complex.natCast_re] at hre
    have hm1 : 4 * m = 1 := by exact_mod_cast (by linarith : (4 : ℝ) * (m : ℝ) = 1)
    omega
  have h2half : (2 : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    rw [show (2 : ℂ) ^ (1 / 2 : ℂ) = (((2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) by
      rw [Complex.ofReal_cpow zero_le_two]; push_cast; rfl, ← Real.sqrt_eq_rpow]
  have h4half : (4 : ℂ) ^ (2 * (1 / 4 : ℂ)) = 2 := by
    rw [show (4 : ℂ) ^ (2 * (1 / 4 : ℂ)) = (((4 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) by
      rw [Complex.ofReal_cpow (by norm_num)]; push_cast; norm_num,
      ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num
  have h4neghalf : (4 : ℂ) ^ (2 * (-1 / 4 : ℂ)) = (1 / 2 : ℂ) := by
    rw [show 2 * (-1 / 4 : ℂ) = -(1 / 2 : ℂ) by ring, Complex.cpow_neg,
      show (4 : ℂ) ^ (1 / 2 : ℂ) = (4 : ℂ) ^ (2 * (1 / 4 : ℂ)) by ring, h4half]; norm_num
  have hcsch1 : hyperbolicCschTerm (1 / 4) 4 0 = (Real.sinh 2 : ℂ)⁻¹ := by
    rw [hyperbolicCschTerm_apply]; simp only [Nat.cast_zero, zero_add, one_mul]; norm_num
  have hcsch2 : hyperbolicCschTerm (-1 / 4) 4 0 = (Real.sinh 2 : ℂ)⁻¹ := by
    rw [hyperbolicCschTerm_apply]; simp only [Nat.cast_zero, zero_add, one_mul]; norm_num
  have hpref1 : hyperbolicGammaPrefactor (1 / 4) =
      1 / (2 * (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ)) := by
    rw [hyperbolicGammaPrefactor_apply, show (1 / 2 : ℂ) - (1 / 4 : ℂ) = 1 / 4 by norm_num,
      show 2 * (1 / 4 : ℂ) + 1 = 1 + 1 / 2 by ring,
      Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one, h2half]
    field_simp [hG14_ne]
  have hpref2 : hyperbolicGammaPrefactor (-1 / 4) =
      Complex.Gamma (3 / 4 : ℂ) / ((Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) *
        Complex.Gamma (-1 / 4 : ℂ)) := by
    rw [hyperbolicGammaPrefactor_apply, show (1 / 2 : ℂ) - (-1 / 4 : ℂ) = 3 / 4 by norm_num,
      show 2 * (-1 / 4 : ℂ) + 1 = 1 / 2 by ring, h2half]
  have hGrec : Complex.Gamma (3 / 4 : ℂ) = (-1 / 4 : ℂ) * Complex.Gamma (-1 / 4 : ℂ) := by
    simpa only [show (-1 / 4 : ℂ) + 1 = 3 / 4 by norm_num] using
      Complex.Gamma_add_one (-1 / 4 : ℂ) (by norm_num)
  intro heq
  rw [hlit_val, hpref1, h4half, hcsch1, hpref2, h4neghalf, hcsch2, hGrec] at heq
  have hmul := congrArg (· * (Real.sinh 2 : ℂ) * (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ)) heq
  rw [mul_div_mul_right _ _ hGm14_ne] at hmul
  field_simp [hsinh2_ne, hsqrt2_ne, hsqrt_ne] at hmul
  norm_num at hmul

/-! ### 5. Joint Non-Vacuity on the Explicit Genus-2 Surface Group `Γ₂` -/

/-- **Concrete intended-domain non-vacuity on `Γ₂ := hyperbolicSurfaceGroup (g := 2) le_rfl`**:
bundles genus extraction (`surfaceGenus Γ₂ = 2`), identity term match `(1 - 2) / cos(π s) * ζ_{S²}`,
nonvanishing and logarithmic-derivative formula for `selbergEulerProduct Γ₂` at `w = (3 : ℂ)`, and
existence of a genuine primitive geodesic `P : PrimitiveGeodesic Γ₂` satisfying the exact repaired
Cartier–Voros Mellin recovery for `hyperbolicZetaPolylog (-1 / 2) P.length`. -/
theorem genusTwoSurface_cartierVoros_nonvacuity :
    let Γ₂ := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl
    surfaceGenus Γ₂ = 2 ∧
      compactSurfaceIdZeta (surfaceGenus Γ₂) (-1 / 4 : ℂ) = candvIdentityTerm 2 (-1 / 4 : ℂ) ∧
      selbergEulerProduct Γ₂ (3 : ℂ) ≠ 0 ∧
      deriv (selbergEulerProduct Γ₂) (3 : ℂ) / selbergEulerProduct Γ₂ (3 : ℂ) =
        selbergLogDerivSeries Γ₂ (3 : ℂ) ∧
      ∃ P : PrimitiveGeodesic Γ₂,
        0 < P.length ∧
        (Complex.sin ((Real.pi : ℂ) * (-1 / 2 : ℂ)) / (Real.pi : ℂ)) *
            (∫ κ in Ioi (0 : ℝ), cartierVorosSingleGeodesicIntegrand (-1 / 2) P.length κ) =
          hyperbolicZetaPolylog (-1 / 2) P.length := by
  let Γ₂ := TauCeti.UpperHalfPlane.hyperbolicSurfaceGroup (g := 2) le_rfl
  have hno_neg : ∀ n : ℕ, (-1 / 4 : ℂ) ≠ -(n : ℂ) := fun n hm ↦ by
    have hre := congrArg Complex.re hm
    rw [show (-1 / 4 : ℂ).re = -1 / 4 by norm_num, Complex.neg_re, Complex.natCast_re] at hre
    have hn1 : 4 * n = 1 := by exact_mod_cast (by linarith : (4 : ℝ) * (n : ℝ) = 1)
    omega
  have hcos : Complex.cos ((Real.pi : ℂ) * (-1 / 4 : ℂ)) ≠ 0 := by
    rw [show (Real.pi : ℂ) * (-1 / 4 : ℂ) = ((-(Real.pi / 4) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi_div_four]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  obtain ⟨hgen, _, hcand⟩ :=
    hyperbolicSurfaceGroup_genus_and_candv (g := 2) le_rfl hno_neg hcos (by norm_num)
  have hw3 : (2 : ℝ) < (3 : ℂ).re := by norm_num
  obtain ⟨P⟩ := PrimitiveGeodesic.nonempty (Γ := Γ₂)
  refine ⟨hgen, hcand, selbergEulerProduct_ne_zero_of_two_lt_re hw3,
    logDeriv_selbergEulerProduct hw3, P, P.length_pos,
    cartierVorosSingleGeodesicIntegrand_integral_eq_polylog P.length_pos (by norm_num)⟩

end Papers.arxiv_2402_04107
