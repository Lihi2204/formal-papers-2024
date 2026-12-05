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

public import PaperLib.LinearAlgebra.Matrix.SpecialLinearConjugacy
public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2410_01302.Uniformisation
public import Papers.arxiv_2410_01302.VirasoroClassification
public import Papers.arxiv_2410_01302.VirasoroExoticOrbits

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Separation.Hausdorff

/-!
# Virasoro Zoo of Hyperbolic Geometries

Formalization of §4.1–§4.5 of Blau and Youmans (`arXiv:2410.01302v1`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`): **§4.2** degenerate `(0, n)`
uniformisation & `branchedDiscMetric`; **§4.3** elliptic `(α, n₀)` (`main.tex:2933` erratum,
`cayleyMat`, `ellipticDiscSetoid` `T2Space` trichotomy, `coneMetric`, excess/deficit cones);
**§4.4** hyperbolic `(ℓ, n)` (`annulusCoord` invariance/limits/`main.tex:3311`, `annulusMetric`,
`exoticHypBasis` & eqs. (4.73)/(4.82) errata); **§4.5** parabolic `(±, n)` (`cuspCoord`,
`cuspMetric`, `→ 0⁺` metric limits, `exoticParBasis` & eq. (4.105) erratum).
-/

public section

namespace Papers.arxiv_2410_01302

open Asymptotics Filter Function Matrix Set
open Matrix.SpecialLinearGroup (ellipticModel hyperbolicModel parabolicLowerModel swapConj)
open scoped ContDiff MatrixGroups Topology UpperHalfPlane

/-! ### Private Helpers -/

private noncomputable def conformalPullback (factor : ℂ → ℝ) (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ factor (ζ p) *
  ((match i with | 0 => partialRho ζ p | 1 => partialPhi ζ p) *
    starRingEnd ℂ (match j with | 0 => partialRho ζ p | 1 => partialPhi ζ p)).re
private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x :=
  Real.tanh_eq_sinh_div_cosh x ▸ div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)
private lemma norm_ofReal_mul_cexp_I {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
  simp [mul_comm Complex.I, abs_of_nonneg hr]
private lemma two_cos_sq_half (φ : ℝ) : 2 * Real.cos (φ / 2) ^ 2 = 1 + Real.cos φ := by
  have h := Real.cos_two_mul (φ / 2); rw [show 2 * (φ / 2) = φ by ring] at h; linarith
private lemma sin_eq_two_sin_cos_half (φ : ℝ) :
    Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
  simpa [two_mul] using Real.sin_two_mul (φ / 2)
private lemma cexp_pi_I_mul (x : ℝ) : Complex.exp (Real.pi * Complex.I * x) =
    (Real.cos (Real.pi * x) : ℂ) + Complex.I * (Real.sin (Real.pi * x) : ℂ) := by
  rw [show Real.pi * Complex.I * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_mul_I]; push_cast; ring
private lemma hasDerivAt_tanh_half (ρ : ℝ) :
    HasDerivAt (fun r ↦ Real.tanh (r / 2)) (1 / (2 * Real.cosh (ρ / 2) ^ 2)) ρ := by
  refine ((Real.hasDerivAt_tanh (ρ / 2)).comp ρ ((hasDerivAt_id' ρ).div_const 2)).congr_deriv ?_
  ring
private lemma two_arctan_exp_neg_le {ρ : ℝ} (hρ : 0 ≤ ρ) :
    2 * Real.arctan (Real.exp (-ρ)) ≤ Real.pi / 2 := by
  linarith [Real.arctan_one, mul_le_mul_of_nonneg_left
    (Real.arctan_mono (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hρ))) zero_le_two]
private lemma hasDerivAt_tan_half_mul (n : ℕ) {φ : ℝ} (hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0) :
    HasDerivAt (fun x ↦ Real.tan ((n : ℝ) * x / 2))
      ((n : ℝ) / (2 * Real.cos ((n : ℝ) * φ / 2) ^ 2)) φ := by
  refine ((Real.hasDerivAt_tan hcos).comp φ
    (((hasDerivAt_id' φ).const_mul (n : ℝ)).div_const 2)).congr_deriv ?_; simp; ring
private lemma tanh_half_eq (ρ : ℝ) : Real.tanh (ρ / 2) = (Real.exp ρ - 1) / (Real.exp ρ + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp [Real.exp_ne_zero (ρ / 2)]; simp_rw [sq, ← Real.exp_add, add_halves]; ring
private lemma coe_uniformisationMap_trig {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {c : ℝ} (hc : 0 < c)
    (h1 : Ψ.ψ₁ = fun φ ↦ Real.cos (c / 2 * φ) / Real.sqrt (c / 2))
    (h2 : Ψ.ψ₂ = fun φ ↦ Real.sin (c / 2 * φ) / Real.sqrt (c / 2)) (ρ₀ φ₀ : ℝ) :
    ((uniformisationMap Ψ (ρ₀ + Real.log (c / 2), φ₀) : UpperHalfPlane) : ℂ) =
      ((Real.exp ρ₀ : ℂ) * Real.sin (c * φ₀ / 2) + Complex.I * Real.cos (c * φ₀ / 2)) /
        ((Real.exp ρ₀ : ℂ) * Real.cos (c * φ₀ / 2) - Complex.I * Real.sin (c * φ₀ / 2)) := by
  let k : ℂ := ((c / 2 / Real.sqrt (c / 2) : ℝ) : ℂ)
  rw [coe_uniformisationMap, show deriv Ψ.ψ₁ φ₀ = -(c / 2) * Real.sin (c / 2 * φ₀) /
        Real.sqrt (c / 2) by
      rw [h1, (((hasDerivAt_id' φ₀).const_mul (c / 2)).cos.div_const _).deriv]; ring,
    show deriv Ψ.ψ₂ φ₀ = (c / 2) * Real.cos (c / 2 * φ₀) / Real.sqrt (c / 2) by
      rw [h2, (((hasDerivAt_id' φ₀).const_mul (c / 2)).sin.div_const _).deriv]; ring,
    h1, h2, Real.exp_add, Real.exp_log (by positivity), show c / 2 * φ₀ = c * φ₀ / 2 by ring]
  dsimp only; rw [show _ / _ = (k * ((Real.exp ρ₀ : ℂ) * Real.sin (c * φ₀ / 2) +
      Complex.I * Real.cos (c * φ₀ / 2))) / (k * ((Real.exp ρ₀ : ℂ) * Real.cos (c * φ₀ / 2) -
      Complex.I * Real.sin (c * φ₀ / 2))) by congr 1 <;> (dsimp [k]; push_cast; ring_nf)]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (by positivity))
private lemma coe_discUniformisationMap_trig {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {c : ℝ}
    (hc : 0 < c) (h1 : Ψ.ψ₁ = fun φ ↦ Real.cos (c / 2 * φ) / Real.sqrt (c / 2))
    (h2 : Ψ.ψ₂ = fun φ ↦ Real.sin (c / 2 * φ) / Real.sqrt (c / 2)) (ρ₀ φ₀ : ℝ) :
    (discUniformisationMap Ψ (ρ₀ + Real.log (c / 2), φ₀) : ℂ) = coneDiscMap c (ρ₀, φ₀) := by
  rw [discUniformisationMap_def, coe_cayleyToDisc, coe_uniformisationMap_trig Ψ hc h1 h2 ρ₀ φ₀,
    coneDiscMap_apply, tanh_half_eq]
  set E : ℂ := (Real.exp ρ₀ : ℂ); set C : ℂ := (Real.cos (c * φ₀ / 2) : ℂ)
  set S : ℂ := (Real.sin (c * φ₀ / 2) : ℂ)
  have hneg : Complex.exp (((-(c * φ₀ / 2) : ℝ) : ℂ) * Complex.I) = C - Complex.I * S := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    dsimp [C, S]; push_cast; ring
  have hD : E * C - Complex.I * S ≠ 0 := fun h0 ↦ by
    have him := (uniformisationMap Ψ (ρ₀ + Real.log (c / 2), φ₀)).im_pos
    rw [← UpperHalfPlane.coe_im, coe_uniformisationMap_trig Ψ hc h1 h2, h0, div_zero] at him
    exact lt_irrefl _ him
  rw [show Complex.I - (E * S + Complex.I * C) / (E * C - Complex.I * S) = Complex.I * (E - 1) *
      (C + Complex.I * S) / (E * C - Complex.I * S) by
      field_simp [hD]; ring_nf; simp [Complex.I_sq]; ring,
    show Complex.I + (E * S + Complex.I * C) / (E * C - Complex.I * S) = Complex.I * (E + 1) *
      (C - Complex.I * S) / (E * C - Complex.I * S) by
      field_simp [hD]; ring_nf; simp [Complex.I_sq]; ring, div_div_div_cancel_right₀ hD,
    ← show (C + Complex.I * S) / (C - Complex.I * S) = Complex.exp (Complex.I * c * φ₀) by
      rw [show Complex.I * (c : ℂ) * (φ₀ : ℂ) = ((c * φ₀ / 2 : ℝ) : ℂ) * Complex.I -
        ((-(c * φ₀ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_sub, hneg,
        Complex.exp_mul_I]; dsimp [C, S]; push_cast; ring]
  simp only [E, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
  field_simp [show (Real.exp ρ₀ : ℂ) + 1 ≠ 0 by
    exact_mod_cast (by positivity : 0 < Real.exp ρ₀ + 1).ne',
    hneg ▸ Complex.exp_ne_zero _, Complex.I_ne_zero]
private lemma coneDiscMap_surj_on_punctured_of_one_le {γ : ℝ} (hγ : 1 ≤ γ)
    {w : Complex.UnitDisc} (hw : w ≠ 0) : ∃ (ρ₀ φ₀ : ℝ), 0 < ρ₀ ∧
      φ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ coneDiscMap γ (ρ₀, φ₀) = (w : ℂ) := by
  let r : ℝ := ‖(w : ℂ)‖; have hr0 : 0 < r := norm_pos_iff.mpr fun h ↦ hw (Subtype.ext h)
  have hr1 : r < 1 := w.norm_lt_one; let θ₀ : ℝ := Complex.arg (w : ℂ)
  let θ : ℝ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
  refine ⟨Real.log ((1 + r) / (1 - r)), θ / γ,
    Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith),
    ⟨div_nonneg (by dsimp [θ]; split_ifs <;> linarith [Complex.neg_pi_lt_arg (w : ℂ)])
      (by linarith), (div_lt_iff₀ (by linarith)).mpr (by
        dsimp [θ]; split_ifs <;> nlinarith [Complex.arg_le_pi (w : ℂ), Real.pi_pos])⟩, ?_⟩
  rw [coneDiscMap_apply, tanh_half_eq, Real.exp_log (div_pos (by linarith) (by linarith)),
    show ((1 + r) / (1 - r) - 1) / ((1 + r) / (1 - r) + 1) = r by
      field_simp [(by linarith : 1 - r ≠ 0)]; ring,
    show Complex.I * (γ : ℂ) * ((θ / γ : ℝ) : ℂ) = (θ : ℂ) * Complex.I by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr (by linarith : γ ≠ 0)],
    show Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((θ₀ : ℂ) * Complex.I) by
      dsimp [θ]; split_ifs <;> [rfl; rw [Complex.ofReal_add, add_mul, Complex.exp_add,
        show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_two_pi_mul_I, mul_one]]]
  simp [r, θ₀, Complex.norm_mul_exp_arg_mul_I]
private lemma eq_of_isBigO_linear_sq {f : ℝ → ℝ} {a c d : ℝ}
    (hc : (fun x ↦ f x - (a + c * x)) =O[𝓝 0] (fun x ↦ x ^ 2))
    (hd : (fun x ↦ f x - (a + d * x)) =O[𝓝 0] (fun x ↦ x ^ 2)) : c = d := by
  have hd0 : HasDerivAt (fun x ↦ (d - c) * x) 0 0 := hasDerivAt_iff_isLittleO_nhds_zero.mpr <| by
    simpa using ((hc.sub hd).congr' (Eventually.of_forall fun x ↦ by dsimp only; ring)
      (Eventually.of_forall fun _ ↦ rfl)).trans_isLittleO (isLittleO_pow_id one_lt_two)
  linarith [hd0.unique (by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (d - c) :
    HasDerivAt (fun x ↦ (d - c) * x) (d - c) 0)]
private lemma conformalPullback_radial_eq {factor : ℂ → ℝ} {ζ : ℝ × ℝ → ℂ} {r : ℝ → ℝ}
    {ρ₀ φ₀ r' gφφ : ℝ} (hζ : ∀ p, ζ p = (r p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)))
    (hr : HasDerivAt r r' ρ₀) (h1 : factor (ζ (ρ₀, φ₀)) * r' ^ 2 = 1)
    (h2 : factor (ζ (ρ₀, φ₀)) * r ρ₀ ^ 2 = gφφ) :
    conformalPullback factor ζ (ρ₀, φ₀) = !![1, 0; 0, gφφ] := by
  let e : ℂ := Complex.exp (Complex.I * (φ₀ : ℂ))
  have hre (a b : ℂ) : (a * e * (b * starRingEnd ℂ e)).re = (a * b).re := by
    have he1 : e * starRingEnd ℂ e = 1 :=
      by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖e‖ = 1 by simp [e]]; norm_num
    rw [show a * e * (b * starRingEnd ℂ e) = a * b * (e * starRingEnd ℂ e) by ring, he1, mul_one]
  have hrho : partialRho ζ (ρ₀, φ₀) = (r' : ℂ) * e :=
    by rw [partialRho_def, funext hζ]; exact (hr.ofReal_comp.mul_const e).deriv
  have hphi : partialPhi ζ (ρ₀, φ₀) = (Complex.I * (r ρ₀ : ℂ)) * e := by
    rw [partialPhi_def, funext hζ]; exact ((((hasDerivAt_id' φ₀).ofReal_comp.const_mul
      Complex.I).cexp.const_mul (r ρ₀ : ℂ)).congr_deriv (by simp; ring)).deriv
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, conformalPullback,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hrho, hphi, map_mul,
    Complex.conj_I, Complex.conj_ofReal, hre] <;>
    first | (rw [← Complex.ofReal_mul, Complex.ofReal_re, ← sq, h1]) |
      (rw [show Complex.I * (r ρ₀ : ℂ) * (-Complex.I * (r ρ₀ : ℂ)) = ((r ρ₀ ^ 2 : ℝ) : ℂ) by
        push_cast; ring_nf; simp [Complex.I_sq], Complex.ofReal_re, h2]) | simp [Complex.mul_re]
private lemma deriv_isBigO_div_one_add {f num : ℝ → ℝ} {a b c d : ℝ}
    (hf : ∀ x, f x = num x / (1 + c * x)) (hcont : ContDiff ℝ 2 num) (h0 : num 0 = a)
    (hnum : HasDerivAt num b 0) (hd : b - a * c = d) :
    HasDerivAt f d 0 ∧ (fun x ↦ f x - (a + d * x)) =O[𝓝 0] (fun x ↦ x ^ 2) := by
  let g : ℝ → ℝ := fun x ↦ num x / (1 + c * x); let r : ℝ := 1 / (2 * (|c| + 1))
  let s := Icc (-r) r; have hr : 0 < r := by positivity
  have hmem : s ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.mpr hr) hr
  have hdv : HasDerivAt g d 0 := (hnum.div ((by simpa using
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add ((hasDerivAt_id' (0 : ℝ)).const_mul c)) :
      HasDerivAt (fun x : ℝ ↦ 1 + c * x) c 0) (by simp)).congr_deriv (by simp [h0, hd])
  have hcd : ContDiffOn ℝ 2 g s := hcont.contDiffOn.div
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn fun x hx _ ↦ by
      have hcx : |c * x| < 1 := by
        rw [abs_mul]; refine (mul_le_mul_of_nonneg_left (abs_le.mpr hx)
          (abs_nonneg c)).trans_lt ?_
        dsimp [r]; rw [mul_one_div, div_lt_one (by positivity)]; linarith [abs_nonneg c]
      linarith [(abs_lt.mp hcx).1]
  have htay : (fun x ↦ g x - taylorWithinEval g 2 s 0 x) =o[𝓝 0] (fun x ↦ x ^ 2) := by
    simpa [s, nhdsWithin_eq_nhds.mpr hmem] using
      taylor_isLittleO (convex_Icc (-r) r) ⟨(neg_lt_zero.mpr hr).le, hr.le⟩ hcd
  rw [funext hf]; refine ⟨hdv, (htay.isBigO.add ((Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ 2)
    (𝓝 0)).const_mul_left ((1 / 2 : ℝ) * iteratedDerivWithin 2 g s 0))).congr'
    (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)⟩
  dsimp only; rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [Nat.cast_one, Nat.factorial_zero, Nat.cast_zero, Nat.factorial_one, zero_add,
    iteratedDerivWithin_one, sub_zero, smul_eq_mul, show g 0 = a by simp [g, h0],
    derivWithin_of_mem_nhds hmem, hdv.deriv]; norm_num; ring
private lemma deriv_isBigO_lin_div_lin {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : ∀ x, f x = (a + b * x) / (1 + c * x)) (hd : b - a * c = d) :
    HasDerivAt f d 0 ∧ (fun x ↦ f x - (a + d * x)) =O[𝓝 0] (fun x ↦ x ^ 2) :=
  deriv_isBigO_div_one_add hf (by fun_prop) (by simp)
    (((hasDerivAt_const 0 a).fun_add ((hasDerivAt_id' 0).const_mul b)).congr_deriv (by simp)) hd
private lemma swapConj_neg_one_pow_mul_smul (n : ℕ) (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (z : UpperHalfPlane) : swapConj ((-1) ^ n * M) • z = swapConj M • z := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul]
    apply UpperHalfPlane.ext; simp only [coe_swapConj_smul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.neg_apply, Complex.ofReal_neg, neg_mul]; rw [← neg_add, ← neg_add, neg_div_neg_eq]
private lemma uniformisationMap_add_two_pi_of_div {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {n : ℕ}
    (hn : 1 ≤ n) (hdiv : Function.Periodic L (2 * Real.pi / n))
    {M : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hM : Ψ.monodromyMatrix (2 * Real.pi) = (-1) ^ n * M) (ρ φ : ℝ) :
    uniformisationMap Ψ (ρ, φ + 2 * Real.pi) = swapConj M • uniformisationMap Ψ (ρ, φ) := by
  rw [uniformisationMap_add_period Ψ
      (by simpa [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)] using
        hdiv.nat_mul n) (ρ, φ),
    hM, swapConj_neg_one_pow_mul_smul]
private lemma coe_swapConj_parabolicLowerModel_smul (c : ℝ) (z : UpperHalfPlane) :
    ((swapConj (parabolicLowerModel c) • z : UpperHalfPlane) : ℂ) = (z : ℂ) + c := by
  rw [coe_swapConj_smul]; simp; ring
private lemma tendsto_slope_nhdsWithin_zero {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0)
    (hf0 : f 0 = 0) : Tendsto (fun x : ℝ ↦ f x / x) (𝓝[>] 0) (𝓝 f') := by
  simpa [div_eq_inv_mul, hf0] using (hasDerivAt_iff_tendsto_slope_zero.mp hf).mono_left
    (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Ioi 0) ↦ (Set.mem_Ioi.mp hx).ne')

/-! ### 1. Degenerate Monodromy `(0, n)` (§4.2) -/

/-- Elliptic bilinear stabiliser of `degBasis 1 le_rfl` equals $v_0 = 1$ (eq. (4.10)). -/
theorem vElliptic_degBasis_one (φ : ℝ) :
    vElliptic (degBasis 1 le_rfl) φ = 1 := by simpa using vElliptic_degBasis 1 le_rfl φ
/-- Hyperbolic bilinear stabiliser of `degBasis 1 le_rfl` equals $\sin \varphi$ (eq. (4.10)). -/
theorem vHyperbolic_degBasis_one (φ : ℝ) : vHyperbolic (degBasis 1 le_rfl) φ = Real.sin φ := by
  simp only [vHyperbolic_apply, degBasis_ψ₁, degBasis_ψ₂, Nat.cast_one, one_div]
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num),
    show (2 : ℝ)⁻¹ * φ = φ / 2 by ring, sin_eq_two_sin_cos_half φ]; ring
/-- Parabolic bilinear stabiliser of `degBasis 1 le_rfl` equals $1 + \cos \varphi$
(eq. (4.10)). -/
theorem vParabolic_degBasis_one (φ : ℝ) : vParabolic (degBasis 1 le_rfl) φ = 1 + Real.cos φ := by
  simp only [vParabolic_apply, degBasis_ψ₁, Nat.cast_one, one_div, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  rw [show (2 : ℝ)⁻¹ * φ = φ / 2 by ring, ← two_cos_sq_half φ]; ring
/-- Explicit upper half-plane uniformisation map for `degBasis n hn` (eq. (4.15)). -/
theorem coe_uniformisationMap_degBasis (n : ℕ) (hn : 1 ≤ n) (ρ₀ φ₀ : ℝ) :
    ((uniformisationMap (degBasis n hn) (ρ₀ + Real.log ((n : ℝ) / 2), φ₀) :
      UpperHalfPlane) : ℂ) = ((Real.exp ρ₀ : ℂ) * Real.sin ((n : ℝ) * φ₀ / 2) +
        Complex.I * Real.cos ((n : ℝ) * φ₀ / 2)) / ((Real.exp ρ₀ : ℂ) *
      Real.cos ((n : ℝ) * φ₀ / 2) - Complex.I * Real.sin ((n : ℝ) * φ₀ / 2)) :=
  coe_uniformisationMap_trig (degBasis n hn) (Nat.cast_pos.mpr hn)
    (funext (degBasis_ψ₁ n hn)) (funext (degBasis_ψ₂ n hn)) ρ₀ φ₀
/-- Explicit Poincaré disc uniformisation map for `degBasis n hn` equals `coneDiscMap n`
(4.18). -/
theorem coe_discUniformisationMap_degBasis (n : ℕ) (hn : 1 ≤ n) (ρ₀ φ₀ : ℝ) :
    (discUniformisationMap (degBasis n hn) (ρ₀ + Real.log ((n : ℝ) / 2), φ₀) : ℂ) =
      coneDiscMap n (ρ₀, φ₀) :=
  coe_discUniformisationMap_trig (degBasis n hn) (Nat.cast_pos.mpr hn)
    (funext (degBasis_ψ₁ n hn)) (funext (degBasis_ψ₂ n hn)) ρ₀ φ₀
theorem discUniformisationMap_degBasis_zero_eq (n : ℕ) (hn : 1 ≤ n) (φ₀ : ℝ) :
    discUniformisationMap (degBasis n hn) (Real.log ((n : ℝ) / 2), φ₀) = 0 :=
  Complex.UnitDisc.coe_inj.mp <| by
    simpa [coneDiscMap_apply] using coe_discUniformisationMap_degBasis n hn 0 φ₀
theorem discUniformisationMap_degBasis_ne_zero_of_pos {n : ℕ} (hn : 1 ≤ n) {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (φ₀ : ℝ) :
    discUniformisationMap (degBasis n hn) (ρ₀ + Real.log ((n : ℝ) / 2), φ₀) ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun w : Complex.UnitDisc ↦ (w : ℂ)) h0
  rw [coe_discUniformisationMap_degBasis, coneDiscMap_apply, Complex.UnitDisc.coe_zero,
    mul_eq_zero, Complex.ofReal_eq_zero] at h
  exact h.elim (fun ht ↦ by linarith [tanh_pos_of_pos (half_pos hρ)]) (Complex.exp_ne_zero _)
/-- Image of $(0, \infty) \times [0, 2\pi)$ under `discUniformisationMap (degBasis n hn)` is
$\mathbb{D}^*$ (eq. (4.19)). -/
theorem range_discUniformisationMap_degBasis_pos (n : ℕ) (hn : 1 ≤ n) :
    {w : Complex.UnitDisc | ∃ ρ₀ φ₀ : ℝ, 0 < ρ₀ ∧ φ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      discUniformisationMap (degBasis n hn) (ρ₀ + Real.log ((n : ℝ) / 2), φ₀) = w} =
    {w : Complex.UnitDisc | w ≠ 0} := by
  ext w; refine ⟨fun ⟨_, _, hρ, _, hw⟩ ↦ hw ▸ discUniformisationMap_degBasis_ne_zero_of_pos hn
      hρ _, fun hw ↦ ?_⟩
  obtain ⟨ρ₀, φ₀, hρ, hφ, hc⟩ :=
    coneDiscMap_surj_on_punctured_of_one_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) hw
  exact ⟨ρ₀, φ₀, hρ, hφ, Complex.UnitDisc.coe_inj.mp
    ((coe_discUniformisationMap_degBasis n hn ρ₀ φ₀).trans hc)⟩
/-- Conformal factor $\frac{4 n^2 \|\zeta\|^{2n - 2}}{(1 - \|\zeta\|^{2n})^2}$ (eq. (4.20)). -/
noncomputable def branchedDiscMetricFactor (n : ℕ) (ζ : ℂ) : ℝ :=
  4 * (n : ℝ) ^ 2 * ‖ζ‖ ^ (2 * (n - 1)) / (1 - ‖ζ‖ ^ (2 * n)) ^ 2
theorem branchedDiscMetricFactor_def (n : ℕ) (ζ : ℂ) : branchedDiscMetricFactor n ζ =
    4 * (n : ℝ) ^ 2 * ‖ζ‖ ^ (2 * (n - 1)) / (1 - ‖ζ‖ ^ (2 * n)) ^ 2 := by rfl
@[simp, grind =] theorem branchedDiscMetricFactor_apply (n : ℕ) (ζ : ℂ) :
    branchedDiscMetricFactor n ζ =
      4 * (n : ℝ) ^ 2 * ‖ζ‖ ^ (2 * (n - 1)) / (1 - ‖ζ‖ ^ (2 * n)) ^ 2 := by rfl
/-- $n$-fold branched cover metric tensor on $\mathbb{D}$ at $\zeta \in \mathbb{C}$
(eq. (4.20)). -/
noncomputable def branchedDiscMetric (n : ℕ) (ζ : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  branchedDiscMetricFactor n ζ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
theorem branchedDiscMetric_def (n : ℕ) (ζ : ℂ) : branchedDiscMetric n ζ =
    branchedDiscMetricFactor n ζ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
@[simp, grind =] theorem branchedDiscMetric_apply (n : ℕ) (ζ : ℂ) (i j : Fin 2) :
    branchedDiscMetric n ζ i j = if i = j then
      (4 : ℝ) * (n : ℝ) ^ 2 * ‖ζ‖ ^ (2 * (n - 1)) / ((1 : ℝ) - ‖ζ‖ ^ (2 * n)) ^ 2 else 0 := by
  simp [branchedDiscMetric, branchedDiscMetricFactor, Matrix.one_apply]
/-- Pullback of the $n$-fold branched cover metric along $\zeta : \mathbb{R}^2 \to \mathbb{C}$. -/
noncomputable def branchedDiscPullbackMetric (n : ℕ) (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := conformalPullback (branchedDiscMetricFactor n) ζ p
theorem branchedDiscPullbackMetric_def (n : ℕ) (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    branchedDiscPullbackMetric n ζ p = Matrix.of fun i j : Fin 2 ↦
      branchedDiscMetricFactor n (ζ p) *
        ((match i with | 0 => partialRho ζ p | 1 => partialPhi ζ p) *
          starRingEnd ℂ (match j with | 0 => partialRho ζ p | 1 => partialPhi ζ p)).re := by rfl
@[simp, grind =] theorem branchedDiscPullbackMetric_apply (n : ℕ) (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (i j : Fin 2) : branchedDiscPullbackMetric n ζ p i j =
      ((4 : ℝ) * (n : ℝ) ^ 2 * ‖ζ p‖ ^ (2 * (n - 1)) / ((1 : ℝ) - ‖ζ p‖ ^ (2 * n)) ^ 2) *
        ((match i with | 0 => partialRho ζ p | 1 => partialPhi ζ p) *
          starRingEnd ℂ (match j with | 0 => partialRho ζ p | 1 => partialPhi ζ p)).re := by rfl
theorem branchedDiscPullbackMetric_one (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    branchedDiscPullbackMetric 1 ζ p = discPullbackMetric ζ p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
theorem coneDiscMap_one_mul (n : ℕ) (ρ₀ φ₀ : ℝ) :
    coneDiscMap 1 (ρ₀, (n : ℝ) * φ₀) = coneDiscMap n (ρ₀, φ₀) := by
  simp only [coneDiscMap_apply, Complex.ofReal_one, mul_one, Complex.ofReal_mul]; ring_nf
/-- Under $w = \zeta^n$ ($n \ge 1$), `discPullbackMetric` equals
`branchedDiscPullbackMetric n`. -/
theorem discPullbackMetric_pow_eq_branched {n : ℕ} (_hn : 1 ≤ n) {ζ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hρ : DifferentiableAt ℝ (fun r ↦ ζ (r, p.2)) p.1)
    (hφ : DifferentiableAt ℝ (fun φ ↦ ζ (p.1, φ)) p.2) :
    discPullbackMetric (fun q ↦ (ζ q) ^ n) p = branchedDiscPullbackMetric n ζ p := by
  set w : ℂ := (n : ℂ) * ζ p ^ (n - 1)
  have hc : HasDerivAt (fun z : ℂ ↦ z ^ n) w (ζ p) := by simpa [w] using hasDerivAt_pow n (ζ p)
  have hdr : partialRho (fun q ↦ (ζ q) ^ n) p = w * partialRho ζ p :=
    by rw [partialRho_def, partialRho_def]; exact (hc.comp p.1 hρ.hasDerivAt).deriv
  have hdp : partialPhi (fun q ↦ (ζ q) ^ n) p = w * partialPhi ζ p :=
    by rw [partialPhi_def, partialPhi_def]; exact (hc.comp p.2 hφ.hasDerivAt).deriv
  have hmul (u v : ℂ) : ((w * u) * starRingEnd ℂ (w * v)).re =
      (n : ℝ) ^ 2 * ‖ζ p‖ ^ (2 * (n - 1)) * (u * starRingEnd ℂ v).re := by
    have hzz : w * starRingEnd ℂ w = (((n : ℝ) ^ 2 * ‖ζ p‖ ^ (2 * (n - 1)) : ℝ) : ℂ) := by
      dsimp [w]; simp only [map_mul, map_pow, Complex.conj_natCast]
      rw [mul_mul_mul_comm, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_pow, ← pow_mul, mul_comm 2]; push_cast; ring
    rw [show (w * u) * starRingEnd ℂ (w * v) = (w * starRingEnd ℂ w) * (u * starRingEnd ℂ v) by
      rw [map_mul]; ring, hzz, Complex.re_ofReal_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    discPullbackMetric_00, discPullbackMetric_01, discPullbackMetric_10, discPullbackMetric_11,
    branchedDiscPullbackMetric_apply, hdr, hdp, norm_pow, ← pow_mul, mul_comm n 2, hmul] <;> ring
/-- Branched coordinate $\zeta_n(\rho_0, \varphi_0) = \tanh(\rho_0/2)^{1/n} e^{i\varphi_0}$. -/
noncomputable def branchedConeCoord (n : ℕ) (p : ℝ × ℝ) : ℂ :=
  ((Real.tanh (p.1 / 2) ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))
theorem branchedConeCoord_def (n : ℕ) (p : ℝ × ℝ) : branchedConeCoord n p =
    ((Real.tanh (p.1 / 2) ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by rfl
@[simp, grind =] theorem branchedConeCoord_apply (n : ℕ) (p : ℝ × ℝ) : branchedConeCoord n p =
    ((Real.tanh (p.1 / 2) ^ ((n : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by rfl
theorem branchedConeCoord_pow_eq_coneDiscMap {n : ℕ} (hn : 1 ≤ n) {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (φ₀ : ℝ) : branchedConeCoord n (ρ₀, φ₀) ^ n = coneDiscMap n (ρ₀, φ₀) := by
  have ht := tanh_pos_of_pos (half_pos hρ)
  rw [branchedConeCoord_apply, mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast _ n,
    ← Real.rpow_mul ht.le, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one,
    ← Complex.exp_nat_mul, coneDiscMap_apply]; congr 2; push_cast; ring
/-- Pullback of `branchedDiscMetricFactor n` along `branchedConeCoord n` gives the $n$-fold cone
metric $d\rho_0^2 + n^2 \sinh^2\rho_0\, d\varphi_0^2$ (eqs. (4.20)–(4.21)). -/
theorem branchedDiscPullbackMetric_branchedConeCoord {n : ℕ} (hn : 1 ≤ n) {ρ₀ : ℝ} (hρ : 0 < ρ₀)
    (φ₀ : ℝ) : branchedDiscPullbackMetric n (branchedConeCoord n) (ρ₀, φ₀) =
      !![1, 0; 0, standardConeMetricGφφ n ρ₀] := by
  have heq_r : (fun r ↦ branchedConeCoord n (r, φ₀) ^ n) =ᶠ[𝓝 ρ₀]
      fun r ↦ coneDiscMap n (r, φ₀) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hρ) fun r hr ↦
      branchedConeCoord_pow_eq_coneDiscMap hn hr φ₀
  have heq_p : (fun φ ↦ branchedConeCoord n (ρ₀, φ) ^ n) =ᶠ[𝓝 φ₀]
      fun φ ↦ coneDiscMap n (ρ₀, φ) :=
    Eventually.of_forall fun φ ↦ branchedConeCoord_pow_eq_coneDiscMap hn hρ φ
  rw [← discPullbackMetric_pow_eq_branched hn
      ((((hasDerivAt_tanh_half ρ₀).rpow_const (p := (n : ℝ)⁻¹)
        (Or.inl (tanh_pos_of_pos (half_pos hρ)).ne')).ofReal_comp.mul_const
          (Complex.exp (Complex.I * (φ₀ : ℂ)))).differentiableAt)
      (((((hasDerivAt_id' φ₀).ofReal_comp.const_mul Complex.I).cexp).const_mul
        ((Real.tanh (ρ₀ / 2) ^ ((n : ℝ)⁻¹) : ℝ) : ℂ)).differentiableAt),
    ← discPullbackMetric_coneDiscMap n (ρ₀, φ₀)]
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    discPullbackMetric_00, discPullbackMetric_01, discPullbackMetric_10, discPullbackMetric_11,
    partialRho_def, partialPhi_def, heq_r.deriv_eq, heq_p.deriv_eq,
    branchedConeCoord_pow_eq_coneDiscMap hn hρ φ₀]

/-! ### 2. Elliptic Monodromy `(α, n₀)` (§4.3) -/

/-- **Erratum counterexample (`main.tex:2933`)**: at $\alpha = 1/2$, $\rho = -\log(1/4)$,
$\varphi = 0$, literal `+ log (α / 2)` fails. -/
theorem erratum_eq_4_22_counterexample :
    fgMetricGφφ (fun _ ↦ (1 / 2 : ℝ) ^ 2 / 4) (-Real.log ((1 / 2 : ℝ) / 2)) 0 ≠
      standardConeMetricGφφ (1 / 2)
        (-Real.log ((1 / 2 : ℝ) / 2) + Real.log ((1 / 2 : ℝ) / 2)) := by
  rw [neg_add_cancel, standardConeMetricGφφ_def, Real.sinh_zero, zero_pow two_ne_zero, mul_zero,
    fgMetricGφφ_def, neg_neg, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
/-- Negation of the literal `main.tex:2933` claim $\rho_0 = \rho + \log(\alpha/2)$. -/
theorem not_fgMetricGφφ_elliptic_add_log_shift :
    ¬ ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ φ : ℝ, fgMetricGφφ (fun _ ↦ α ^ 2 / 4) ρ φ =
      standardConeMetricGφφ α (ρ + Real.log (α / 2)) :=
  fun h ↦ erratum_eq_4_22_counterexample
    (h (1 / 2) ⟨by norm_num, by norm_num⟩ (-Real.log ((1 / 2 : ℝ) / 2)) 0)
/-- **Sharp shift (`main.tex:2933`)**: $\rho = \rho_0 + \log((\alpha + n_0)/2)$. -/
theorem fgMetricGφφ_elliptic_sub_log_shift {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (n₀ : ℕ)
    (ρ₀ φ : ℝ) : fgMetricGφφ (fun _ ↦ (α + n₀) ^ 2 / 4) (ρ₀ + Real.log ((α + n₀) / 2)) φ =
      standardConeMetricGφφ (α + n₀) ρ₀ := fgMetricGφφ_shift_elliptic hα n₀ ρ₀ φ
/-- Explicit upper half-plane uniformisation map for `ellBasis α n₀ hc` (eq. (4.25)). -/
theorem coe_uniformisationMap_ellBasis (α : ℝ) (n₀ : ℕ) (hc : 0 < α + n₀) (ρ₀ φ₀ : ℝ) :
    ((uniformisationMap (ellBasis α n₀ hc) (ρ₀ + Real.log ((α + n₀) / 2), φ₀) :
      UpperHalfPlane) : ℂ) = ((Real.exp ρ₀ : ℂ) * Real.sin ((α + n₀) * φ₀ / 2) +
        Complex.I * Real.cos ((α + n₀) * φ₀ / 2)) / ((Real.exp ρ₀ : ℂ) *
      Real.cos ((α + n₀) * φ₀ / 2) - Complex.I * Real.sin ((α + n₀) * φ₀ / 2)) :=
  coe_uniformisationMap_trig (ellBasis α n₀ hc) hc
    (funext (ellBasis_ψ₁ α n₀ hc)) (funext (ellBasis_ψ₂ α n₀ hc)) ρ₀ φ₀
/-- Explicit Poincaré disc uniformisation map for `ellBasis α n₀ hc` (eq. (4.28)). -/
theorem coe_discUniformisationMap_ellBasis (α : ℝ) (n₀ : ℕ) (hc : 0 < α + n₀) (ρ₀ φ₀ : ℝ) :
    (discUniformisationMap (ellBasis α n₀ hc) (ρ₀ + Real.log ((α + n₀) / 2), φ₀) : ℂ) =
      coneDiscMap (α + n₀) (ρ₀, φ₀) :=
  coe_discUniformisationMap_trig (ellBasis α n₀ hc) hc
    (funext (ellBasis_ψ₁ α n₀ hc)) (funext (ellBasis_ψ₂ α n₀ hc)) ρ₀ φ₀
/-- Complex Cayley matrix $C = \begin{pmatrix} i & 1 \\ i & -1 \end{pmatrix}$ (eq. (4.27)). -/
noncomputable def cayleyMat : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 1; Complex.I, -1]
theorem cayleyMat_def : cayleyMat = !![Complex.I, 1; Complex.I, -1] := by rfl
@[simp, grind =] theorem cayleyMat_apply (i j : Fin 2) : cayleyMat i j =
    match i, j with | 0, 0 => Complex.I | 0, 1 => 1 | 1, 0 => Complex.I | 1, 1 => -1 := by
  fin_cases i <;> fin_cases j <;> rfl
/-- Inverse Cayley matrix
$C^{-1} = \frac{1}{2}\begin{pmatrix} -i & -i \\ 1 & -1 \end{pmatrix}$. -/
noncomputable def cayleyMatInv : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(Complex.I / 2), -(Complex.I / 2); 1 / 2, -1 / 2]
theorem cayleyMatInv_def :
    cayleyMatInv = !![-(Complex.I / 2), -(Complex.I / 2); 1 / 2, -1 / 2] := by rfl
@[simp, grind =] theorem cayleyMatInv_apply (i j : Fin 2) : cayleyMatInv i j = match i, j with
    | 0, 0 => -(Complex.I / 2) | 0, 1 => -(Complex.I / 2) | 1, 0 => 1 / 2 | 1, 1 => -1 / 2 := by
  fin_cases i <;> fin_cases j <;> rfl
theorem cayleyMat_mul_cayleyMatInv : cayleyMat * cayleyMatInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num
theorem cayleyMatInv_mul_cayleyMat : cayleyMatInv * cayleyMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf; simp [Complex.I_sq]
/-- Cayley conjugation $C M_\alpha C^{-1} = \mathrm{diag}(e^{-i\pi\alpha}, e^{i\pi\alpha})$
(eq. (4.30)). -/
theorem cayleyMat_mul_ellipticModel_mul_inv (α : ℝ) :
    cayleyMat * (ellipticModel α : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom *
      cayleyMatInv = Matrix.diagonal ![Complex.exp (-(Real.pi * Complex.I * α)),
        Complex.exp (Real.pi * Complex.I * α)] := by
  have h1 : Complex.exp (-(Real.pi * Complex.I * α)) = (Real.cos (Real.pi * α) : ℂ) -
      Complex.I * (Real.sin (Real.pi * α) : ℂ) := by
    simpa [Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using cexp_pi_I_mul (-α)
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1,
    cexp_pi_I_mul α] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
/-- Conjugated action $\mathrm{cayleyToDisc}(\mathrm{swapConj}(M_\alpha)\cdot z) =
e^{2\pi i\alpha}\mathrm{cayleyToDisc}(z)$ (eqs. (4.29)–(4.30)). -/
theorem cayleyToDisc_swapConj_ellipticModel_smul (α : ℝ) (z : UpperHalfPlane) :
    (cayleyToDisc (swapConj (ellipticModel α) • z) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * α) * (cayleyToDisc z : ℂ) := by
  let c : ℂ := (Real.cos (Real.pi * α) : ℂ); let s : ℂ := (Real.sin (Real.pi * α) : ℂ)
  have hsm : ((swapConj (ellipticModel α) • z : UpperHalfPlane) : ℂ) =
      (s + c * (z : ℂ)) / (c + -s * (z : ℂ)) := by rw [coe_swapConj_smul]; simp [c, s]
  have hden0 : c + -s * (z : ℂ) ≠ 0 := fun h0 ↦ by
    have him := (swapConj (ellipticModel α) • z).im_pos
    rw [← UpperHalfPlane.coe_im, hsm, h0, div_zero] at him; exact lt_irrefl _ him
  have hexp : Complex.exp (2 * Real.pi * Complex.I * α) =
      (c + Complex.I * s) / (c - Complex.I * s) := by
    have hd : Complex.exp (-(Real.pi * Complex.I * α)) = c - Complex.I * s := by
      simpa [c, s, Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using cexp_pi_I_mul (-α)
    rw [← cexp_pi_I_mul α, ← hd, ← Complex.exp_sub]; congr 1; ring
  rw [coe_cayleyToDisc, coe_cayleyToDisc, hsm,
    show Complex.I - (s + c * (z : ℂ)) / (c + -s * (z : ℂ)) =
        ((c + Complex.I * s) * (Complex.I - (z : ℂ))) / (c + -s * (z : ℂ)) by
      rw [eq_div_iff hden0, sub_mul, div_mul_cancel₀ _ hden0]; ring_nf; simp [Complex.I_sq]; ring,
    show Complex.I + (s + c * (z : ℂ)) / (c + -s * (z : ℂ)) =
        ((c - Complex.I * s) * (Complex.I + (z : ℂ))) / (c + -s * (z : ℂ)) by
      rw [eq_div_iff hden0, add_mul, div_mul_cancel₀ _ hden0]; ring_nf; simp [Complex.I_sq]; ring,
    div_div_div_cancel_right₀ hden0, hexp, mul_div_mul_comm]
/-- Angular monodromy $w(\rho_0, \varphi_0 + 2\pi) = e^{2\pi i\alpha} w(\rho_0, \varphi_0)$
(eq. (4.31)). -/
theorem discUniformisationMap_ellBasis_add_two_pi (α : ℝ) (n₀ : ℕ) (hc : 0 < α + n₀) (ρ₀ φ₀ : ℝ) :
    (discUniformisationMap (ellBasis α n₀ hc) (ρ₀, φ₀ + 2 * Real.pi) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I * α) *
        (discUniformisationMap (ellBasis α n₀ hc) (ρ₀, φ₀) : ℂ) := by
  simp_rw [discUniformisationMap_def]
  rw [uniformisationMap_add_period _ (fun _ ↦ rfl) (ρ₀, φ₀), monodromyMatrix_ellBasis,
    swapConj_neg_one_pow_mul_smul, cayleyToDisc_swapConj_ellipticModel_smul]
/-- Monodromy rotation equivalence relation on $\mathbb{D}^*$ under
$w \sim e^{2\pi i\alpha k}w$. -/
def ellipticDiscSetoid (α : ℝ) : Setoid {w : ℂ // 0 < ‖w‖ ∧ ‖w‖ < 1} where
  r x y := ∃ k : ℤ, (y : ℂ) = Complex.exp (2 * Real.pi * Complex.I * α * k) * (x : ℂ)
  iseqv := ⟨fun x ↦ ⟨0, by simp⟩,
    fun ⟨k, hk⟩ ↦ ⟨-k, by rw [hk, ← mul_assoc, ← Complex.exp_add, ← mul_add]; simp⟩,
    fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, by
      rw [hk₂, hk₁, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring⟩⟩
@[simp] theorem ellipticDiscSetoid_iff (α : ℝ) (x y : {w : ℂ // 0 < ‖w‖ ∧ ‖w‖ < 1}) :
    ellipticDiscSetoid α x y ↔
      ∃ k : ℤ, (y : ℂ) = Complex.exp (2 * Real.pi * Complex.I * α * k) * (x : ℂ) := Iff.rfl
private lemma norm_exp_two_pi_I_mul (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]
private noncomputable def discRotHomeo (r : ℝ) :
    {w : ℂ // 0 < ‖w‖ ∧ ‖w‖ < 1} ≃ₜ {w : ℂ // 0 < ‖w‖ ∧ ‖w‖ < 1} where
  toFun x := ⟨Complex.exp (2 * Real.pi * Complex.I * r) * x.1,
    by rw [norm_mul, norm_exp_two_pi_I_mul r, one_mul]; exact x.2⟩
  invFun x := ⟨Complex.exp (2 * Real.pi * Complex.I * ((-r : ℝ) : ℂ)) * x.1,
    by rw [norm_mul, norm_exp_two_pi_I_mul (-r), one_mul]; exact x.2⟩
  left_inv x := Subtype.ext <| by dsimp; rw [← mul_assoc, ← Complex.exp_add, ← mul_add]; simp
  right_inv x := Subtype.ext <| by dsimp; rw [← mul_assoc, ← Complex.exp_add, ← mul_add]; simp
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
theorem isOpenQuotientMap_mk_ellipticDiscSetoid (α : ℝ) :
    IsOpenQuotientMap (Quotient.mk (ellipticDiscSetoid α)) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU ↦ ?_⟩
  rw [isOpen_coinduced]; change IsOpen (Quotient.mk (ellipticDiscSetoid α) ⁻¹' _)
  convert isOpen_iUnion fun k : ℤ ↦ (discRotHomeo (α * k)).isOpenMap U hU using 1
  ext y; simp only [mem_preimage, mem_image, mem_iUnion, Quotient.eq, ellipticDiscSetoid_iff]
  refine ⟨fun ⟨x, hx, k, hk⟩ ↦ ⟨k, x, hx, Subtype.ext <| by
      dsimp [discRotHomeo]; rw [hk, Complex.ofReal_mul, Complex.ofReal_intCast]; congr 2; ring⟩,
    fun ⟨k, x, hx, hxy⟩ ↦ ⟨x, hx, k, by
      have hv := congrArg Subtype.val hxy; dsimp [discRotHomeo] at hv
      rw [← hv, Complex.ofReal_mul, Complex.ofReal_intCast]; congr 2; ring⟩⟩
/-- **Quotient Hausdorff trichotomy (`main.tex:3034–3041`)**: the punctured-disc quotient under
$w \sim e^{2\pi i \alpha k} w$ is Hausdorff (`T2Space`) iff $\alpha \in \mathbb{Q}$. -/
theorem t2Space_quotient_ellipticDiscSetoid_iff (α : ℝ) :
    T2Space (Quotient (ellipticDiscSetoid α)) ↔ ¬ Irrational α := by
  rw [t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_mk_ellipticDiscSetoid α)]
  refine ⟨fun hcl hirr ↦ ?_, fun hnotirr ↦ ?_⟩
  · let x₀ : {w : ℂ // 0 < ‖w‖ ∧ ‖w‖ < 1} := ⟨1 / 2, by norm_num, by norm_num⟩
    let liftMap : AddCircle (1 : ℝ) → {w : ℂ // 0 < ‖w‖ ∧ ‖w‖ < 1} := Quotient.lift
      (fun t : ℝ ↦ ⟨Complex.exp (2 * Real.pi * Complex.I * t) * (1 / 2), by
        rw [norm_mul, norm_exp_two_pi_I_mul t, one_mul]; simp; norm_num⟩)
      fun a b hab ↦ Subtype.ext <| by
        dsimp only; obtain ⟨k, hk⟩ := QuotientAddGroup.leftRel_apply.mp hab
        rw [show (b : ℂ) = a + k by exact_mod_cast (by
            linarith [show (k : ℝ) = -a + b by simpa [zsmul_eq_mul] using hk] : (b : ℝ) = a + k),
          mul_add, Complex.exp_add, mul_comm (2 * Real.pi * Complex.I) (k : ℂ),
          Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow, mul_one]
    have hpre : IsClosed (liftMap ⁻¹' {y | ellipticDiscSetoid α x₀ y}) := by
      refine IsClosed.preimage (Continuous.quotient_lift (((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const).subtype_mk _)
          _) ?_
      convert hcl.preimage (Continuous.prodMk (continuous_const (y := x₀)) continuous_id)
        using 1; ext y; simp [Quotient.eq]
    have hcl_sub := closure_mono (show range (fun k : ℤ ↦ k • (α : AddCircle (1 : ℝ))) ⊆
        liftMap ⁻¹' {y | ellipticDiscSetoid α x₀ y} by
      rintro _ ⟨k, rfl⟩; change ellipticDiscSetoid α x₀ (liftMap (k • (α : AddCircle (1 : ℝ))))
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul]; refine ⟨k, by
        dsimp [liftMap, x₀]; rw [Complex.ofReal_mul, Complex.ofReal_intCast]; ring_nf⟩)
    rw [(AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hirr)).closure_range,
      hpre.closure_eq] at hcl_sub
    obtain ⟨k, hk⟩ := hcl_sub (mem_univ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
    dsimp [liftMap, x₀] at hk
    rw [show 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I] at hk
    have hk' : Complex.exp (2 * Real.pi * Complex.I * α * k) = -1 :=
      (mul_right_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) hk).symm
    have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0] at hk'; norm_num at hk'
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp
        (2 * Real.pi * Complex.I * α * k + 2 * Real.pi * Complex.I * α * k) = 1 by
      rw [Complex.exp_add, hk']; norm_num)
    have hmR : 2 * α * k = m := Complex.ofReal_inj.mp <| mul_right_cancel₀
      (by simp [Complex.I_ne_zero] : (2 * Real.pi * Complex.I : ℂ) ≠ 0)
      (by push_cast; linear_combination hm)
    exact hirr ⟨(m : ℤ) / (2 * k : ℤ), by
      push_cast; field_simp [Int.cast_ne_zero.mpr hk0]; linarith [hmR]⟩
  · obtain ⟨r, rfl⟩ := not_not.mp hnotirr; let q : ℕ := r.den
    have hq : (0 : ℤ) < q := Int.natCast_pos.mpr r.den_pos
    let S (j : Fin q) : Set ({w : ℂ // 0 < ‖w‖ ∧ ‖w‖ < 1} × {w : ℂ // 0 < ‖w‖ ∧ ‖w‖ < 1}) :=
      {p | (p.2 : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (r : ℝ) * (j : ℕ)) * (p.1 : ℂ)}
    convert isClosed_iUnion_of_finite (s := S) fun j ↦ isClosed_eq
      (continuous_subtype_val.comp continuous_snd)
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)) using 1
    ext p; simp only [Quotient.eq, ellipticDiscSetoid_iff, mem_ofPred_eq, mem_iUnion, S]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨⟨(k % q).toNat, (Int.toNat_lt (Int.emod_nonneg k hq.ne')).mpr
      (Int.emod_lt_of_pos k hq)⟩, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj⟩⟩
    have h1 : ((r : ℝ) : ℂ) * (q : ℂ) = (r.num : ℂ) := by
      exact_mod_cast Rat.mul_den_eq_num (q := r)
    have h2 : (k : ℂ) = (q : ℂ) * ((k / q : ℤ) : ℂ) + (((k % q).toNat : ℕ) : ℂ) := by
      exact_mod_cast (Int.mul_ediv_add_emod k q).symm.trans
        (by rw [Int.toNat_of_nonneg (Int.emod_nonneg k hq.ne')])
    rw [hk, h2, mul_add, Complex.exp_add, show 2 * Real.pi * Complex.I * ((r : ℝ) : ℂ) *
        ((q : ℂ) * ((k / q : ℤ) : ℂ)) = ((r.num * (k / q) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
      by push_cast; linear_combination (2 * Real.pi * Complex.I * ((k / q : ℤ) : ℂ)) * h1,
      Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow, one_mul]
/-- Conformal factor $\frac{4\alpha^2 \|\zeta\|^{2\alpha - 2}}{(1 - \|\zeta\|^{2\alpha})^2}$ of
$ds^2_{\mathbb{D}^*_\alpha}$ (eq. (4.35)). -/
noncomputable def coneMetricFactor (α : ℝ) (ζ : ℂ) : ℝ :=
  4 * α ^ 2 * ‖ζ‖ ^ (2 * α - 2) / (1 - ‖ζ‖ ^ (2 * α)) ^ 2
theorem coneMetricFactor_def (α : ℝ) (ζ : ℂ) :
    coneMetricFactor α ζ = 4 * α ^ 2 * ‖ζ‖ ^ (2 * α - 2) / (1 - ‖ζ‖ ^ (2 * α)) ^ 2 := by rfl
@[simp, grind =] theorem coneMetricFactor_apply (α : ℝ) (ζ : ℂ) :
    coneMetricFactor α ζ = 4 * α ^ 2 * ‖ζ‖ ^ (2 * α - 2) / (1 - ‖ζ‖ ^ (2 * α)) ^ 2 := by rfl
/-- Pullback of the cone metric $ds^2_{\mathbb{D}^*_\alpha}$ along $\zeta$ (eq. (4.35)). -/
noncomputable def coneMetricPullback (α : ℝ) (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := conformalPullback (coneMetricFactor α) ζ p
theorem coneMetricPullback_def (α : ℝ) (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    coneMetricPullback α ζ p = Matrix.of fun i j : Fin 2 ↦ coneMetricFactor α (ζ p) *
      ((match i with | 0 => partialRho ζ p | 1 => partialPhi ζ p) *
        starRingEnd ℂ (match j with | 0 => partialRho ζ p | 1 => partialPhi ζ p)).re := by rfl
@[simp, grind =] theorem coneMetricPullback_apply (α : ℝ) (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (i j : Fin 2) : coneMetricPullback α ζ p i j =
      ((4 : ℝ) * α ^ 2 * ‖ζ p‖ ^ (2 * α - 2) / ((1 : ℝ) - ‖ζ p‖ ^ (2 * α)) ^ 2) *
        ((match i with | 0 => partialRho ζ p | 1 => partialPhi ζ p) *
          starRingEnd ℂ (match j with | 0 => partialRho ζ p | 1 => partialPhi ζ p)).re := by rfl
/-- Uniformisation coordinate $\zeta_\alpha(\rho_0, \varphi_0) = \tanh(\rho_0/2)^{1/\alpha}
e^{i\varphi_0}$ for $\rho_0 > 0$ and $\alpha > 0$ (eq. (4.35)). -/
noncomputable def coneUniformCoord (α : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((Real.tanh (p.1 / 2) ^ (α⁻¹) : ℝ) : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))
theorem coneUniformCoord_def (α : ℝ) (p : ℝ × ℝ) : coneUniformCoord α p =
    ((Real.tanh (p.1 / 2) ^ (α⁻¹) : ℝ) : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by rfl
@[simp, grind =] theorem coneUniformCoord_apply (α : ℝ) (p : ℝ × ℝ) : coneUniformCoord α p =
    ((Real.tanh (p.1 / 2) ^ (α⁻¹) : ℝ) : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by rfl
/-- Pullback of `coneMetricFactor α` along `coneUniformCoord α` recovers the cone metric
(4.35). -/
theorem coneMetricPullback_coneUniformCoord {α : ℝ} (hα : 0 < α) {ρ₀ : ℝ} (hρ : 0 < ρ₀) (φ₀ : ℝ) :
    coneMetricPullback α (coneUniformCoord α) (ρ₀, φ₀) =
      !![1, 0; 0, standardConeMetricGφφ α ρ₀] := by
  let t : ℝ := Real.tanh (ρ₀ / 2); have ht : 0 < t := tanh_pos_of_pos (half_pos hρ)
  let rFn : ℝ → ℝ := fun ρ ↦ Real.tanh (ρ / 2) ^ α⁻¹; let r : ℝ := rFn ρ₀
  have hr : 0 < r := Real.rpow_pos_of_pos ht α⁻¹
  have hc_ne : Real.cosh (ρ₀ / 2) ≠ 0 := (Real.cosh_pos (ρ₀ / 2)).ne'
  let cρ : ℝ := α⁻¹ * (r / t) / (2 * Real.cosh (ρ₀ / 2) ^ 2)
  have hdr : HasDerivAt rFn cρ ρ₀ := ((hasDerivAt_tanh_half ρ₀).rpow_const
    (Or.inl ht.ne')).congr_deriv <| by
      dsimp [cρ, r, rFn, t]; rw [Real.rpow_sub ht, Real.rpow_one]; ring
  have hfac : coneMetricFactor α (coneUniformCoord α (ρ₀, φ₀)) =
      4 * α ^ 2 * (t ^ 2 / r ^ 2) * Real.cosh (ρ₀ / 2) ^ 4 := by
    have hpow : r ^ (2 * α) = t ^ 2 := by
      dsimp [r, rFn, t]; rw [← Real.rpow_mul ht.le, show α⁻¹ * (2 * α) = 2 by
        field_simp [hα.ne'], Real.rpow_two]
    have hcosh : 1 - t ^ 2 = (Real.cosh (ρ₀ / 2) ^ 2)⁻¹ := by
      dsimp [t]; rw [Real.tanh_eq_sinh_div_cosh]
      have := Real.cosh_sq_sub_sinh_sq (ρ₀ / 2); field_simp [hc_ne]; linarith
    rw [coneMetricFactor_apply, coneUniformCoord_apply, norm_ofReal_mul_cexp_I hr.le φ₀,
      Real.rpow_sub hr, hpow, Real.rpow_two, hcosh]; field_simp [hr.ne', hc_ne]
  refine conformalPullback_radial_eq (fun p ↦ coneUniformCoord_apply α p) hdr
    (by rw [hfac]; dsimp [cρ]; field_simp [hα.ne', ht.ne', hr.ne', hc_ne]; ring) ?_
  rw [hfac, standardConeMetricGφφ_def, show Real.sinh ρ₀ = 2 * Real.sinh (ρ₀ / 2) *
      Real.cosh (ρ₀ / 2) by simpa [two_mul] using Real.sinh_two_mul (ρ₀ / 2)]
  dsimp [t]; rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc_ne, hr.ne']; ring
theorem hillPrepotentialReal_ellBasis_excess (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (hc : 0 < α + n)
    (hc' : 0 < α / n + 1) (φ : ℝ) : hillPrepotentialReal (ellBasis α n hc) φ =
      hillPrepotentialReal (ellBasis (α / n) 1 (by simpa using hc')) ((n : ℝ) * φ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [hillPrepotentialReal_def, ellBasis_ψ₁, ellBasis_ψ₂, Nat.cast_one]
  rw [div_div_div_cancel_right₀ (Real.sqrt_ne_zero'.mpr (by positivity)),
    div_div_div_cancel_right₀ (Real.sqrt_ne_zero'.mpr (by positivity)),
    show (α / (n : ℝ) + 1) / 2 * ((n : ℝ) * φ) = (α + n) / 2 * φ by field_simp [hn0]]
/-- Excess cone covering relation $z_{L_{\alpha, n}}(\rho, \varphi) =
z_{L_{\alpha/n, 1}}(\rho - \log n, n\varphi)$ (eq. (4.41)). -/
theorem uniformisationMap_ellBasis_excess (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (hc : 0 < α + n)
    (hc' : 0 < α / n + 1) (ρ φ : ℝ) : uniformisationMap (ellBasis α n hc) (ρ, φ) =
      uniformisationMap (ellBasis (α / n) 1 (by simpa using hc'))
        (ρ - Real.log n, (n : ℝ) * φ) := by
  apply UpperHalfPlane.ext; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := coe_uniformisationMap_ellBasis α n hc (ρ - Real.log ((α + n) / 2)) φ
  have h2 := coe_uniformisationMap_ellBasis (α / n) 1 (by simpa using hc')
    (ρ - Real.log ((α + n) / 2)) ((n : ℝ) * φ)
  rw [sub_add_cancel] at h1
  rw [show ρ - Real.log ((α + n) / 2) + Real.log ((α / n + ((1 : ℕ) : ℝ)) / 2) = ρ - Real.log n
    by rw [Nat.cast_one, show (α / (n : ℝ) + 1) / 2 = ((α + n) / 2) / n by field_simp [hn0],
      Real.log_div (by positivity) hn0]; ring] at h2
  rw [h1, h2]; simp only [Nat.cast_one,
    show (α / (n : ℝ) + 1) * ((n : ℝ) * φ) / 2 = (α + n) * φ / 2 by field_simp [hn0]]
theorem discUniformisationMap_ellBasis_excess (α : ℝ) {n : ℕ} (hn : 1 ≤ n) (hc : 0 < α + n)
    (ρ₀ φ₀ : ℝ) :
    (discUniformisationMap (ellBasis α n hc) (ρ₀ + Real.log ((α + n) / 2), φ₀) : ℂ) =
        coneDiscMap (α + n) (ρ₀, φ₀) ∧
      coneDiscMap (α + n) (ρ₀, φ₀) = coneDiscMap (α / n + 1) (ρ₀, (n : ℝ) * φ₀) := by
  refine ⟨coe_discUniformisationMap_ellBasis α n hc ρ₀ φ₀, ?_⟩
  simp only [coneDiscMap_apply, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_one, Complex.ofReal_mul]
  congr 2; field_simp [(by exact_mod_cast Nat.cast_ne_zero.mpr (by omega) : (n : ℂ) ≠ 0)]
/-- For excess cones ($\alpha > 0$, $n \ge 1$), the uniformisation map covers $\mathbb{D}$
(`main.tex:3162`). -/
theorem range_discUniformisationMap_ellBasis_excess_nonneg {α : ℝ} (hα : 0 < α) {n : ℕ}
    (hn : 1 ≤ n) :
    {w : Complex.UnitDisc | ∃ ρ₀ φ₀ : ℝ, 0 ≤ ρ₀ ∧ φ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      discUniformisationMap (ellBasis α n (by positivity))
        (ρ₀ + Real.log ((α + n) / 2), φ₀) = w} = Set.univ := by
  ext w; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  by_cases hw : w = 0
  · refine ⟨0, 0, le_rfl, ⟨le_rfl, Real.two_pi_pos⟩, Complex.UnitDisc.coe_inj.mp ?_⟩
    rw [coe_discUniformisationMap_ellBasis, coneDiscMap_apply, hw]; simp
  · have hge : (1 : ℝ) ≤ α + n := by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
    obtain ⟨ρ₀, φ₀, hρ, hφ, hc⟩ := coneDiscMap_surj_on_punctured_of_one_le hge hw
    exact ⟨ρ₀, φ₀, hρ.le, hφ, Complex.UnitDisc.coe_inj.mp
      ((coe_discUniformisationMap_ellBasis α n (by positivity) ρ₀ φ₀).trans hc)⟩
/-- Contrast for deficit cones ($n_0 = 0$, $\alpha \in (0, 1)$): the image omits
$\frac{1}{2} e^{i\pi(1+\alpha)} \in \mathbb{D}^*$. -/
theorem deficit_cone_not_surj {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let w₀ : ℂ := (1 / 2 : ℂ) * Complex.exp (Complex.I * (Real.pi * (1 + α)))
    ‖w₀‖ < 1 ∧ ¬ ∃ ρ₀ φ₀ : ℝ, 0 ≤ ρ₀ ∧ φ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      (discUniformisationMap (ellBasis α 0 (by simpa using hα.1))
        (ρ₀ + Real.log (α / 2), φ₀) : ℂ) = w₀ := by
  intro w₀; have hnorm : ‖w₀‖ = 1 / 2 :=
    by simpa [w₀] using norm_ofReal_mul_cexp_I (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.pi * (1 + α))
  refine ⟨by linarith, ?_⟩; rintro ⟨ρ₀, φ₀, hρ, ⟨hφ0, hφ2⟩, h⟩
  have hnn : 0 ≤ Real.tanh (ρ₀ / 2) := Real.tanh_eq_sinh_div_cosh _ ▸
    div_nonneg (Real.sinh_nonneg_iff.mpr (div_nonneg hρ zero_le_two)) (Real.cosh_pos _).le
  rw [show (discUniformisationMap (ellBasis α 0 (by simpa using hα.1))
      (ρ₀ + Real.log (α / 2), φ₀) : ℂ) = coneDiscMap α (ρ₀, φ₀) by
      simpa using coe_discUniformisationMap_ellBasis α 0 (by simpa using hα.1) ρ₀ φ₀,
    coneDiscMap_apply] at h
  have hre : Real.tanh (ρ₀ / 2) = 1 / 2 := by
    have hn := congrArg norm h
    rwa [hnorm, show Complex.I * (α : ℂ) * (φ₀ : ℂ) = Complex.I * ((α * φ₀ : ℝ) : ℂ) by
      push_cast; ring, norm_ofReal_mul_cexp_I hnn] at hn
  rw [hre, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) h)
  have hpi : Real.pi * (2 * (k : ℝ) + 1 + α) = α * φ₀ := by
    linarith [Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero (by
      push_cast; linear_combination hk : Complex.I * ((α * φ₀ : ℝ) : ℂ) =
        Complex.I * ((Real.pi * (1 + α) + k * (2 * Real.pi) : ℝ) : ℂ)))]
  have : (-2 : ℤ) < 2 * k ∧ 2 * k < 0 :=
    ⟨by exact_mod_cast (by nlinarith [Real.pi_pos, hα.1, hα.2, hφ0] : (-2 : ℝ) < 2 * k),
      by exact_mod_cast (by nlinarith [Real.pi_pos, hα.1, hα.2, hφ2] : (2 * (k : ℝ)) < 0)⟩
  omega

/-! ### 3. Hyperbolic Monodromy `(ℓ, n)` (§4.4) -/

/-- Explicit UHP uniformisation map for `hypStdBasis ℓ hℓ` equals `funnelUHPMap ℓ`. -/
theorem coe_uniformisationMap_hypStdBasis {ℓ : ℝ} (hℓ : 0 < ℓ) (ρ₀ φ₀ : ℝ) :
    ((uniformisationMap (hypStdBasis ℓ hℓ) (ρ₀ + Real.log (ℓ / 2), φ₀) :
      UpperHalfPlane) : ℂ) = funnelUHPMap ℓ (ρ₀, φ₀) := by
  let k : ℂ := ((ℓ / 2 / Real.sqrt ℓ * Real.exp (-(ℓ / 2 * φ₀)) : ℝ) : ℂ)
  rw [coe_uniformisationMap, show deriv (hypStdBasis ℓ hℓ).ψ₁ φ₀ = -(ℓ / 2) *
      Real.exp (-(ℓ / 2 * φ₀)) / Real.sqrt ℓ by
      rw [funext (hypStdBasis_ψ₁ ℓ hℓ),
        (((hasDerivAt_id' φ₀).const_mul (ℓ / 2)).fun_neg.exp.div_const _).deriv]; ring,
    show deriv (hypStdBasis ℓ hℓ).ψ₂ φ₀ = (ℓ / 2) * Real.exp (ℓ / 2 * φ₀) / Real.sqrt ℓ by
      rw [funext (hypStdBasis_ψ₂ ℓ hℓ),
        (((hasDerivAt_id' φ₀).const_mul (ℓ / 2)).exp.div_const _).deriv]; ring,
    hypStdBasis_ψ₁, hypStdBasis_ψ₂, Real.exp_add, Real.exp_log (by positivity),
    show Real.exp (ℓ / 2 * φ₀) = Real.exp (ℓ * φ₀) * Real.exp (-(ℓ / 2 * φ₀)) by
      rw [← Real.exp_add]; congr 1; ring, funnelUHPMap_apply, mul_div_assoc]
  dsimp only; rw [show _ / _ = (k * ((Real.exp ρ₀ : ℂ) * Real.exp (ℓ * φ₀) +
      Complex.I * Real.exp (ℓ * φ₀))) / (k * ((Real.exp ρ₀ : ℂ) - Complex.I)) by
      congr 1 <;> (dsimp [k]; push_cast; ring),
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (by positivity))]; ring
theorem funnelUHPMap_zero (ℓ φ₀ : ℝ) :
    funnelUHPMap ℓ (0, φ₀) = Complex.I * Real.exp (ℓ * φ₀) := by
  rw [funnelUHPMap_apply, Real.exp_zero, Complex.ofReal_one,
    show ((1 : ℂ) + Complex.I) / (1 - Complex.I) = Complex.I by
      rw [div_eq_iff (fun h ↦ by simpa using congrArg Complex.im h)]
      ring_nf; simp [Complex.I_sq]; ring, mul_comm]
theorem uniformisationMap_hypStdBasis_add_two_pi {ℓ : ℝ} (hℓ : 0 < ℓ) (ρ φ : ℝ) :
    uniformisationMap (hypStdBasis ℓ hℓ) (ρ, φ + 2 * Real.pi) =
      swapConj (hyperbolicModel ℓ) • uniformisationMap (hypStdBasis ℓ hℓ) (ρ, φ) := by
  rw [uniformisationMap_add_period _ (fun _ ↦ rfl) (ρ, φ), monodromyMatrix_hypStdBasis]
private lemma funnelUHPMap_eq_cexp (ℓ ρ₀ φ₀ : ℝ) :
    let θ : ℝ := 2 * Real.arctan (Real.exp (-ρ₀))
    0 < θ ∧ θ < Real.pi ∧
      funnelUHPMap ℓ (ρ₀, φ₀) = Complex.exp ((ℓ * φ₀ : ℂ) + (θ : ℂ) * Complex.I) := by
  intro θ; have hden : 1 + Real.exp (-ρ₀) ^ 2 ≠ 0 := by positivity
  have hcos : Real.cos θ = Real.tanh ρ₀ := by
    dsimp [θ]; rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt
      (by positivity), Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    field_simp [hden, Real.exp_ne_zero ρ₀]; ring
  have hsin : Real.sin θ = (Real.cosh ρ₀)⁻¹ := by
    dsimp [θ]; rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, mul_assoc,
      div_mul_div_comm, mul_one, Real.mul_self_sqrt (by positivity), Real.cosh_eq, Real.exp_neg]
    field_simp [hden, Real.exp_ne_zero ρ₀]
  refine ⟨mul_pos two_pos (Real.arctan_pos.mpr (Real.exp_pos _)),
    by dsimp [θ]; linarith [Real.arctan_lt_pi_div_two (Real.exp (-ρ₀))], ?_⟩
  rw [funnelUHPMap_eq]; dsimp only; rw [Complex.exp_add, Complex.ofReal_exp, ← Complex.ofReal_exp,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]; push_cast; ring
theorem funnelUHPMap_range_bounds {ℓ : ℝ} (hℓ : 0 < ℓ) {ρ₀ φ₀ : ℝ}
    (hφ : φ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    1 ≤ ‖funnelUHPMap ℓ (ρ₀, φ₀)‖ ∧ ‖funnelUHPMap ℓ (ρ₀, φ₀)‖ < Real.exp (2 * Real.pi * ℓ) ∧
      0 < Complex.arg (funnelUHPMap ℓ (ρ₀, φ₀)) ∧
      Complex.arg (funnelUHPMap ℓ (ρ₀, φ₀)) < Real.pi ∧
      (0 ≤ ρ₀ → Complex.arg (funnelUHPMap ℓ (ρ₀, φ₀)) ≤ Real.pi / 2) := by
  obtain ⟨hθ0, hθpi, hcexp⟩ := funnelUHPMap_eq_cexp ℓ ρ₀ φ₀
  have harg : Complex.arg (funnelUHPMap ℓ (ρ₀, φ₀)) = 2 * Real.arctan (Real.exp (-ρ₀)) := by
    rw [← Complex.log_im, hcexp, Complex.log_exp (by simp; linarith) (by simp; linarith)]; simp
  have hnorm : ‖funnelUHPMap ℓ (ρ₀, φ₀)‖ = Real.exp (ℓ * φ₀) := by
    rw [hcexp, Complex.norm_exp]; simp
  refine ⟨hnorm ▸ Real.one_le_exp_iff.mpr (mul_nonneg hℓ.le hφ.1), hnorm ▸ Real.exp_lt_exp.mpr
    (by nlinarith [hℓ, hφ.2]), harg ▸ hθ0, harg ▸ hθpi, fun hρ ↦ harg ▸ two_arctan_exp_neg_le hρ⟩
/-- Annular invariant coordinate $\zeta_\ell(z) = e^{i \log z / \ell}$ on $\mathbb{H}$ (4.57). -/
noncomputable def annulusCoord (ℓ : ℝ) (z : UpperHalfPlane) : ℂ :=
  Complex.exp (Complex.I * Complex.log (z : ℂ) / (ℓ : ℂ))
theorem annulusCoord_def (ℓ : ℝ) (z : UpperHalfPlane) :
    annulusCoord ℓ z = Complex.exp (Complex.I * Complex.log (z : ℂ) / (ℓ : ℂ)) := by rfl
@[simp, grind =] theorem annulusCoord_apply (ℓ : ℝ) (z : UpperHalfPlane) :
    annulusCoord ℓ z = Complex.exp (Complex.I * Complex.log (z : ℂ) / (ℓ : ℂ)) := by rfl
theorem norm_annulusCoord_eq (ℓ : ℝ) (z : UpperHalfPlane) :
    ‖annulusCoord ℓ z‖ = Real.exp (-(Complex.arg (z : ℂ) / ℓ)) := by
  rw [annulusCoord_apply, Complex.norm_exp, Complex.div_ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, Complex.log_im, neg_div]
/-- Image of $\mathbb{H}$ under `annulusCoord ℓ` lies in $e^{-\pi/\ell} < \|\zeta_\ell\| < 1$
(eq. (4.58)). -/
theorem norm_annulusCoord_bounds {ℓ : ℝ} (hℓ : 0 < ℓ) (z : UpperHalfPlane) :
    Real.exp (-Real.pi / ℓ) < ‖annulusCoord ℓ z‖ ∧ ‖annulusCoord ℓ z‖ < 1 := by
  rw [norm_annulusCoord_eq]
  have harg0 : 0 < (z : ℂ).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr z.im_pos.le)
    fun h0 ↦ by have hs := Complex.sin_arg (z : ℂ); rw [← h0, Real.sin_zero] at hs
                exact (div_pos z.im_pos (norm_pos_iff.mpr z.ne_zero)).ne' hs.symm
  refine ⟨Real.exp_strictMono (by
    rw [neg_div, neg_lt_neg_iff]
    exact div_lt_div_of_pos_right (Complex.arg_lt_pi_iff.mpr (Or.inr z.im_pos.ne')) hℓ),
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos harg0 hℓ))⟩
/-- `annulusCoord ℓ` is invariant under $M_\ell \colon z \mapsto e^{2\pi \ell} z$. -/
theorem annulusCoord_swapConj_hyperbolicModel {ℓ : ℝ} (hℓ : 0 < ℓ) (z : UpperHalfPlane) :
    annulusCoord ℓ (swapConj (hyperbolicModel ℓ) • z) = annulusCoord ℓ z := by
  have hsm : ((swapConj (hyperbolicModel ℓ) • z : UpperHalfPlane) : ℂ) =
      (Real.exp (2 * Real.pi * ℓ) : ℂ) * (z : ℂ) := by
    rw [coe_swapConj_smul]
    simp only [Matrix.SpecialLinearGroup.hyperbolicModel_apply_one_zero, Complex.ofReal_zero,
      Matrix.SpecialLinearGroup.hyperbolicModel_apply_one_one,
      Matrix.SpecialLinearGroup.hyperbolicModel_apply_zero_zero,
      Matrix.SpecialLinearGroup.hyperbolicModel_apply_zero_one, zero_mul, zero_add, add_zero]
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg,
      mul_comm _ (z : ℂ), mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      ← two_mul, ← mul_assoc, mul_comm (z : ℂ)]
  have hℓc : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ.ne'
  rw [annulusCoord_apply, annulusCoord_apply, hsm,
    Complex.log_ofReal_mul (Real.exp_pos _) z.ne_zero, Real.log_exp,
    show Complex.I * (((2 * Real.pi * ℓ : ℝ) : ℂ) + Complex.log (z : ℂ)) / (ℓ : ℂ) =
      2 * Real.pi * Complex.I + Complex.I * Complex.log (z : ℂ) / (ℓ : ℂ) by
      push_cast; field_simp [hℓc], Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
theorem annulusCoord_hypStdBasis_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (ρ₀ φ₀ : ℝ) :
    annulusCoord ℓ (uniformisationMap (hypStdBasis ℓ hℓ) (ρ₀ + Real.log (ℓ / 2), φ₀)) =
      (Real.exp (-(2 * Real.arctan (Real.exp (-ρ₀)) / ℓ)) : ℂ) *
        Complex.exp (Complex.I * (φ₀ : ℂ)) := by
  have hℓc : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ.ne'
  obtain ⟨_, _, hcexp⟩ := funnelUHPMap_eq_cexp ℓ ρ₀ φ₀
  set θ : ℝ := 2 * Real.arctan (Real.exp (-ρ₀))
  rw [annulusCoord_apply, coe_uniformisationMap_hypStdBasis, hcexp,
    Complex.log_exp (by simp; linarith) (by simp; linarith),
    show Complex.I * ((ℓ * φ₀ : ℂ) + (θ : ℂ) * Complex.I) / (ℓ : ℂ) =
      ((-(θ / ℓ) : ℝ) : ℂ) + Complex.I * (φ₀ : ℂ) by
      push_cast; field_simp [hℓc]; ring_nf; simp [Complex.I_sq]; ring,
    Complex.exp_add, Complex.ofReal_exp]
private lemma norm_annulusCoord_hypStdBasis_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (ρ₀ φ₀ : ℝ) :
    ‖annulusCoord ℓ (uniformisationMap (hypStdBasis ℓ hℓ) (ρ₀ + Real.log (ℓ / 2), φ₀))‖ =
      Real.exp (-(2 * Real.arctan (Real.exp (-ρ₀)) / ℓ)) := by
  rw [annulusCoord_hypStdBasis_eq hℓ ρ₀ φ₀, norm_ofReal_mul_cexp_I (Real.exp_pos _).le φ₀]
/-- Ideal-boundary limit $\lim_{\rho_0 \to +\infty} \|\zeta_\ell\| = 1$ (eq. (4.59)). -/
theorem tendsto_norm_annulusCoord_hypStdBasis_atTop {ℓ : ℝ} (hℓ : 0 < ℓ) (φ₀ : ℝ) :
    Tendsto (fun ρ₀ ↦ ‖annulusCoord ℓ
      (uniformisationMap (hypStdBasis ℓ hℓ) (ρ₀ + Real.log (ℓ / 2), φ₀))‖) atTop (𝓝 1) := by
  simp_rw [norm_annulusCoord_hypStdBasis_eq hℓ _ φ₀]
  simpa [Function.comp_def, Real.arctan_zero] using Real.continuous_exp.continuousAt.tendsto.comp
    ((((Real.continuous_arctan.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp
      tendsto_neg_atTop_atBot)).const_mul 2).div_const ℓ).neg)
/-- Second boundary limit $\lim_{\rho_0 \to -\infty} \|\zeta_\ell\| = e^{-\pi/\ell}$ (4.60). -/
theorem tendsto_norm_annulusCoord_hypStdBasis_atBot {ℓ : ℝ} (hℓ : 0 < ℓ) (φ₀ : ℝ) :
    Tendsto (fun ρ₀ ↦ ‖annulusCoord ℓ
      (uniformisationMap (hypStdBasis ℓ hℓ) (ρ₀ + Real.log (ℓ / 2), φ₀))‖)
      atBot (𝓝 (Real.exp (-Real.pi / ℓ))) := by
  simp_rw [norm_annulusCoord_hypStdBasis_eq hℓ _ φ₀]
  simpa [Function.comp_def, show -(2 * (Real.pi / 2) / ℓ) = -Real.pi / ℓ by ring] using
    Real.continuous_exp.continuousAt.tendsto.comp ((((Real.tendsto_arctan_atTop.mono_right
      nhdsWithin_le_nhds).comp (Real.tendsto_exp_atTop.comp
        tendsto_neg_atBot_atTop)).const_mul 2).div_const ℓ).neg
/-- **Erratum (`main.tex:3311`)**: `main.tex:3311` prints $\rho_0 \to \infty$ instead of
$\rho_0 \to -\infty$. -/
theorem not_tendsto_norm_annulusCoord_hypStdBasis_atTop_exp_neg_pi_div {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ₀ : ℝ) : ¬ Tendsto (fun ρ₀ ↦ ‖annulusCoord ℓ
        (uniformisationMap (hypStdBasis ℓ hℓ) (ρ₀ + Real.log (ℓ / 2), φ₀))‖)
      atTop (𝓝 (Real.exp (-Real.pi / ℓ))) := fun h ↦ by
  have heq := tendsto_nhds_unique (tendsto_norm_annulusCoord_hypStdBasis_atTop hℓ φ₀) h
  linarith [Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hℓ)]
theorem norm_annulusCoord_hypStdBasis_funnel_bounds {ℓ : ℝ} (hℓ : 0 < ℓ) {ρ₀ : ℝ}
    (hρ : 0 ≤ ρ₀) (φ₀ : ℝ) : Real.exp (-Real.pi / (2 * ℓ)) ≤
      ‖annulusCoord ℓ (uniformisationMap (hypStdBasis ℓ hℓ) (ρ₀ + Real.log (ℓ / 2), φ₀))‖ ∧
      ‖annulusCoord ℓ (uniformisationMap (hypStdBasis ℓ hℓ)
        (ρ₀ + Real.log (ℓ / 2), φ₀))‖ < 1 := by
  rw [norm_annulusCoord_hypStdBasis_eq hℓ ρ₀ φ₀]
  refine ⟨Real.exp_le_exp.mpr (by
    rw [show -Real.pi / (2 * ℓ) = -(Real.pi / 2 / ℓ) by ring, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (two_arctan_exp_neg_le hρ) hℓ.le),
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (mul_pos two_pos
      (Real.arctan_pos.mpr (Real.exp_pos _))) hℓ))⟩
/-- Conformal factor $\frac{\ell^2}{\|\zeta\|^2 \sin^2(\ell \log \|\zeta\|)}$ (eq. (4.62)). -/
noncomputable def annulusMetricFactor (ℓ : ℝ) (ζ : ℂ) : ℝ :=
  ℓ ^ 2 / (‖ζ‖ ^ 2 * Real.sin (ℓ * Real.log ‖ζ‖) ^ 2)
theorem annulusMetricFactor_def (ℓ : ℝ) (ζ : ℂ) :
    annulusMetricFactor ℓ ζ = ℓ ^ 2 / (‖ζ‖ ^ 2 * Real.sin (ℓ * Real.log ‖ζ‖) ^ 2) := by rfl
@[simp, grind =] theorem annulusMetricFactor_apply (ℓ : ℝ) (ζ : ℂ) :
    annulusMetricFactor ℓ ζ = ℓ ^ 2 / (‖ζ‖ ^ 2 * Real.sin (ℓ * Real.log ‖ζ‖) ^ 2) := by rfl
/-- Pullback of the annulus metric $ds^2_{\mathcal{A}_\ell}$ along $\zeta$ (eq. (4.62)). -/
noncomputable def annulusMetricPullback (ℓ : ℝ) (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := conformalPullback (annulusMetricFactor ℓ) ζ p
theorem annulusMetricPullback_def (ℓ : ℝ) (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    annulusMetricPullback ℓ ζ p = Matrix.of fun i j : Fin 2 ↦ annulusMetricFactor ℓ (ζ p) *
      ((match i with | 0 => partialRho ζ p | 1 => partialPhi ζ p) *
        starRingEnd ℂ (match j with | 0 => partialRho ζ p | 1 => partialPhi ζ p)).re := by rfl
@[simp, grind =] theorem annulusMetricPullback_apply (ℓ : ℝ) (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (i j : Fin 2) : annulusMetricPullback ℓ ζ p i j =
      (ℓ ^ 2 / (‖ζ p‖ ^ 2 * Real.sin (ℓ * Real.log ‖ζ p‖) ^ 2)) *
        ((match i with | 0 => partialRho ζ p | 1 => partialPhi ζ p) *
          starRingEnd ℂ (match j with | 0 => partialRho ζ p | 1 => partialPhi ζ p)).re := by rfl
/-- Pullback of `annulusMetricFactor ℓ` along `annulusCoord ℓ` recovers the funnel metric
(4.62). -/
theorem annulusMetricPullback_funnel {ℓ : ℝ} (hℓ : 0 < ℓ) (ρ₀ φ₀ : ℝ) :
    annulusMetricPullback ℓ (fun p ↦ annulusCoord ℓ (uniformisationMap (hypStdBasis ℓ hℓ)
        (p.1 + Real.log (ℓ / 2), p.2))) (ρ₀, φ₀) = !![1, 0; 0, standardFunnelMetricGφφ ℓ ρ₀] := by
  let rFn : ℝ → ℝ := fun ρ ↦ Real.exp (-(2 * Real.arctan (Real.exp (-ρ)) / ℓ))
  have hdr : HasDerivAt rFn (rFn ρ₀ / (ℓ * Real.cosh ρ₀)) ρ₀ := by
    refine ((((Real.hasDerivAt_arctan _).comp ρ₀ (by
      simpa using (hasDerivAt_id' ρ₀).neg.exp)).const_mul 2).div_const ℓ).neg.exp.congr_deriv ?_
    dsimp [rFn]; rw [Real.cosh_eq, Real.exp_neg, show 1 + Real.exp (-ρ₀) ^ 2 =
        Real.exp (-ρ₀) * Real.exp ρ₀ + Real.exp (-ρ₀) ^ 2 by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]]
    field_simp [hℓ.ne', Real.exp_ne_zero ρ₀]
  have hsin : Real.sin (ℓ * Real.log (rFn ρ₀)) ^ 2 = (Real.cosh ρ₀)⁻¹ ^ 2 := by
    dsimp [rFn]; rw [Real.log_exp, mul_neg, mul_div_cancel₀ _ hℓ.ne', Real.sin_neg, neg_sq,
      Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan, Real.cosh_eq, Real.exp_neg, mul_assoc,
      div_mul_div_comm, mul_one, Real.mul_self_sqrt (by positivity)]
    field_simp [(by positivity : 1 + Real.exp (-ρ₀) ^ 2 ≠ 0), Real.exp_ne_zero ρ₀]
  have hfac : annulusMetricFactor ℓ (annulusCoord ℓ (uniformisationMap (hypStdBasis ℓ hℓ)
      (ρ₀ + Real.log (ℓ / 2), φ₀))) = ℓ ^ 2 * Real.cosh ρ₀ ^ 2 / rFn ρ₀ ^ 2 := by
    rw [annulusMetricFactor_apply, norm_annulusCoord_hypStdBasis_eq hℓ ρ₀ φ₀]
    dsimp [rFn] at hsin ⊢; rw [hsin]; field_simp [(Real.cosh_pos ρ₀).ne', Real.exp_ne_zero _]
  refine conformalPullback_radial_eq (fun p ↦ annulusCoord_hypStdBasis_eq hℓ p.1 p.2) hdr ?_ ?_
  · rw [hfac]; dsimp [rFn]; field_simp [hℓ.ne', (Real.cosh_pos ρ₀).ne', Real.exp_ne_zero _]
  · rw [hfac, standardFunnelMetricGφφ_def]; dsimp [rFn]; field_simp [Real.exp_ne_zero _]
theorem fgMetricGφφ_exoticHypPotPaper_periodic_div (ℓ : ℝ) {n : ℕ} (hn : 1 ≤ n) (ρ φ : ℝ) :
    fgMetricGφφ (exoticHypPotPaper ℓ n) ρ (φ + 2 * Real.pi / n) =
      fgMetricGφφ (exoticHypPotPaper ℓ n) ρ φ := by
  simp only [fgMetricGφφ_def, periodic_exoticHypPotPaper_div ℓ hn φ]
theorem fgMetricGφφ_smoothExoticHypPot_periodic_div {ℓ : ℝ} (hℓ : 0 < ℓ) {n : ℕ} (hn : 1 ≤ n)
    (ρ φ : ℝ) : fgMetricGφφ (smoothExoticHypPot ℓ n) ρ (φ + 2 * Real.pi / n) =
      fgMetricGφφ (smoothExoticHypPot ℓ n) ρ φ := by
  simp only [fgMetricGφφ_def, periodic_smoothExoticHypPot_div ℓ hn hℓ φ]
/-- Exotic funnel monodromy $z_{L_{\ell,n}}(\rho, \varphi + 2\pi) = M_\ell \cdot z_{L_{\ell,n}}$
(eq. (4.72)). -/
theorem uniformisationMap_exoticHypBasis_add_two_pi (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ)
    (hℓn : ℓ < n) (ρ φ : ℝ) :
    uniformisationMap (exoticHypBasis ℓ n hn hℓ hℓn) (ρ, φ + 2 * Real.pi) =
      swapConj (hyperbolicModel ℓ) • uniformisationMap (exoticHypBasis ℓ n hn hℓ hℓn) (ρ, φ) :=
  uniformisationMap_add_two_pi_of_div _ hn (periodic_exoticHypPotPaper_div ℓ hn)
    (monodromyMatrix_exoticHypBasis ℓ n hn hℓ hℓn) ρ φ
theorem hillPrepotentialReal_exoticHypBasis (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ)
    (hℓn : ℓ < n) (φ : ℝ) :
    hillPrepotentialReal (exoticHypBasis ℓ n hn hℓ hℓn) φ = exoticHypF ℓ n φ := by
  simp only [hillPrepotentialReal_def, exoticHypBasis_ψ₁, exoticHypBasis_ψ₂, exoticHypF_def]
  have hd : Real.sqrt (((n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ)) / 2) ≠ 0 := Real.sqrt_ne_zero'.mpr
    (by nlinarith [Real.neg_one_le_sin ((n : ℝ) * φ), show (0 : ℝ) < n from Nat.cast_pos.mpr hn])
  rw [div_div_div_cancel_right₀ hd, Real.tan_eq_sin_div_cos, mul_div_mul_comm, ← Real.exp_sub,
    show ℓ / 2 * φ - -(ℓ / 2 * φ) = ℓ * φ by ring]
/-- Boundary limit $\lim_{\rho \to \infty} z_{L_{\ell,n}}(\rho, \varphi) = F_{\ell,n}(\varphi)$
(eq. (4.76)). -/
theorem tendsto_uniformisationMap_exoticHypBasis_atTop (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ)
    (hℓn : ℓ < n) {φ : ℝ} (hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0) :
    Tendsto (fun ρ ↦ (uniformisationMap (exoticHypBasis ℓ n hn hℓ hℓn) (ρ, φ) : ℂ))
      atTop (𝓝 (exoticHypF ℓ n φ : ℂ)) := by
  simpa [hillPrepotentialReal_exoticHypBasis] using tendsto_uniformisationMap_atTop_of_ne_zero
    (exoticHypBasis ℓ n hn hℓ hℓn) ((exoticHypBasis_ψ₁_eq_zero_iff ℓ n hn hℓ hℓn φ).not.mpr hcos)
theorem deriv_exoticHypF (ℓ : ℝ) (n : ℕ) {φ : ℝ} (hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0) :
    deriv (exoticHypF ℓ n) φ = Real.exp (ℓ * φ) * (ℓ * Real.tan ((n : ℝ) * φ / 2) +
      (n : ℝ) / (2 * Real.cos ((n : ℝ) * φ / 2) ^ 2)) := by
  have hexp : HasDerivAt (fun x ↦ Real.exp (ℓ * x)) (ℓ * Real.exp (ℓ * φ)) φ :=
    ((hasDerivAt_id' φ).const_mul ℓ).exp.congr_deriv (by simp only [mul_one]; ring)
  rw [exoticHypF_def ℓ n]
  exact ((hexp.fun_mul (hasDerivAt_tan_half_mul n hcos)).congr_deriv (by ring)).deriv
/-- Sharp unshifted asymptotic coefficient $i F'_{\ell,n}(\varphi)$ as $\rho \to \infty$. -/
theorem tendsto_exp_mul_sub_exoticHypF (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) (hℓn : ℓ < n)
    {φ : ℝ} (hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0) :
    Tendsto (fun ρ ↦ (Real.exp ρ : ℂ) *
        ((uniformisationMap (exoticHypBasis ℓ n hn hℓ hℓn) (ρ, φ) : ℂ) - (exoticHypF ℓ n φ : ℂ)))
      atTop (𝓝 (Complex.I * Complex.ofReal (deriv (exoticHypF ℓ n) φ))) := by
  simpa [funext (hillPrepotentialReal_exoticHypBasis ℓ n hn hℓ hℓn)] using
    tendsto_exp_mul_sub_hillPrepotentialReal (exoticHypBasis ℓ n hn hℓ hℓn)
      ((exoticHypBasis_ψ₁_eq_zero_iff ℓ n hn hℓ hℓn φ).not.mpr hcos)
/-- Shifted coordinate asymptotic in $\rho_0 = \rho - \log(\ell/2)$, giving
$\frac{2i}{\ell} F'_{\ell,n}(\varphi)$. -/
theorem tendsto_exp_mul_sub_exoticHypF_shifted (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ)
    (hℓn : ℓ < n) {φ : ℝ} (hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0) :
    Tendsto (fun ρ₀ ↦ (Real.exp ρ₀ : ℂ) *
        ((uniformisationMap (exoticHypBasis ℓ n hn hℓ hℓn) (ρ₀ + Real.log (ℓ / 2), φ) : ℂ) -
          (exoticHypF ℓ n φ : ℂ)))
      atTop (𝓝 (2 * Complex.I / (ℓ : ℂ) * Complex.ofReal (deriv (exoticHypF ℓ n) φ))) := by
  refine (show (2 / (ℓ : ℂ)) * (Complex.I * Complex.ofReal (deriv (exoticHypF ℓ n) φ)) =
      2 * Complex.I / (ℓ : ℂ) * Complex.ofReal (deriv (exoticHypF ℓ n) φ) by ring) ▸
    (((tendsto_exp_mul_sub_exoticHypF ℓ n hn hℓ hℓn hcos).comp (tendsto_atTop_add_const_right
      atTop (Real.log (ℓ / 2)) tendsto_id)).const_mul (2 / (ℓ : ℂ))).congr'
    (Eventually.of_forall fun ρ₀ ↦ ?_)
  dsimp only [Function.comp_apply, id_eq]; rw [Real.exp_add, Real.exp_log (by positivity)]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hℓ.ne']
/-- **Erratum witness (`main.tex:3389`, eq. (4.73))**: at $\ell = 1$, $n = 2$, $\varphi = 0$,
$F'_{1,2}(0) = 1 \neq 0$ and $i F'_{1,2}(0) \neq 2i F'_{1,2}(0)$. -/
theorem erratum_eq_4_73_counterexample :
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 2 ∧ (1 : ℕ) ≤ 2 ∧ (1 : ℝ) < (2 : ℕ) ∧
      Real.cos ((2 : ℕ) * (0 : ℝ) / 2) ≠ 0 ∧ deriv (exoticHypF 1 2) 0 ≠ 0 ∧
      Complex.I * Complex.ofReal (deriv (exoticHypF 1 2) 0) ≠
        2 * Complex.I / ((1 : ℝ) : ℂ) * Complex.ofReal (deriv (exoticHypF 1 2) 0) := by
  have hd : deriv (exoticHypF 1 2) 0 = 1 := by rw [deriv_exoticHypF 1 2 (by norm_num)]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp [hd], ?_⟩
  rw [hd]; intro h; have him := congrArg Complex.im h; simp at him
/-- Negation of literal eq. (4.73) (`main.tex:3389`). -/
theorem not_eq_4_73_asymptotic {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ2 : ℓ ≠ 2) {n : ℕ} (hn : 1 ≤ n)
    (hℓn : ℓ < n) {φ : ℝ} (hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0)
    (hd : deriv (exoticHypF ℓ n) φ ≠ 0) : ¬ Tendsto (fun ρ ↦ (Real.exp ρ : ℂ) *
        ((uniformisationMap (exoticHypBasis ℓ n hn hℓ hℓn) (ρ, φ) : ℂ) -
          (exoticHypF ℓ n φ : ℂ))) atTop
      (𝓝 (2 * Complex.I / (ℓ : ℂ) * Complex.ofReal (deriv (exoticHypF ℓ n) φ))) := fun h ↦ by
  have h1 := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hd)
    (tendsto_nhds_unique (tendsto_exp_mul_sub_exoticHypF ℓ n hn hℓ hℓn hcos) h)
  have h2 : (1 : ℂ) = 2 / (ℓ : ℂ) := mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h1)
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hℓ.ne'), one_mul] at h2
  exact hℓ2 (by exact_mod_cast h2)
theorem tendsto_fgMetricGφφ_exoticHypPotPaper_zero {n : ℕ} (hn : 1 ≤ n) (ρ φ : ℝ) :
    Tendsto (fun ℓ ↦ fgMetricGφφ (exoticHypPotPaper ℓ n) ρ φ) (𝓝 0)
      (𝓝 (fgMetricGφφ (fun _ ↦ (n : ℝ) ^ 2 / 4) ρ φ)) := by
  simp only [fgMetricGφφ_def]; exact (tendsto_const_nhds.sub
    ((tendsto_exoticHypPotPaper_zero hn φ).mul tendsto_const_nhds)).pow 2
/-- 1-parameter $\ell$-family of deformed elliptic bilinears for $n = 1$ (`main.tex:3473`). -/
noncomputable def vEllHypDeform (ℓ φ : ℝ) : ℝ :=
  (Real.exp (-(ℓ * φ)) * Real.cos (φ / 2) ^ 2 + Real.exp (ℓ * φ) * Real.sin (φ / 2) ^ 2) /
    (1 + ℓ * Real.sin φ)
theorem vEllHypDeform_def (ℓ φ : ℝ) :
    vEllHypDeform ℓ φ = (Real.exp (-(ℓ * φ)) * Real.cos (φ / 2) ^ 2 +
      Real.exp (ℓ * φ) * Real.sin (φ / 2) ^ 2) / (1 + ℓ * Real.sin φ) := by rfl
@[simp, grind =] theorem vEllHypDeform_apply (ℓ φ : ℝ) :
    vEllHypDeform ℓ φ = (Real.exp (-(ℓ * φ)) * Real.cos (φ / 2) ^ 2 +
      Real.exp (ℓ * φ) * Real.sin (φ / 2) ^ 2) / (1 + ℓ * Real.sin φ) := by rfl
/-- 1-parameter $\ell$-family of deformed hyperbolic bilinears for $n = 1$ (`main.tex:3474`). -/
noncomputable def vHypHypDeform (ℓ φ : ℝ) : ℝ := Real.sin φ / (1 + ℓ * Real.sin φ)
theorem vHypHypDeform_def (ℓ φ : ℝ) :
    vHypHypDeform ℓ φ = Real.sin φ / (1 + ℓ * Real.sin φ) := by rfl
@[simp, grind =] theorem vHypHypDeform_apply (ℓ φ : ℝ) :
    vHypHypDeform ℓ φ = Real.sin φ / (1 + ℓ * Real.sin φ) := by rfl
/-- 1-parameter $\ell$-family of deformed parabolic bilinears for $n = 1$ (`main.tex:3475`). -/
noncomputable def vParHypDeform (ℓ φ : ℝ) : ℝ :=
  Real.exp (-(ℓ * φ)) * (1 + Real.cos φ) / (1 + ℓ * Real.sin φ)
theorem vParHypDeform_def (ℓ φ : ℝ) :
    vParHypDeform ℓ φ = Real.exp (-(ℓ * φ)) * (1 + Real.cos φ) / (1 + ℓ * Real.sin φ) := by rfl
@[simp, grind =] theorem vParHypDeform_apply (ℓ φ : ℝ) :
    vParHypDeform ℓ φ = Real.exp (-(ℓ * φ)) * (1 + Real.cos φ) / (1 + ℓ * Real.sin φ) := by rfl
theorem vEllHypDeform_eq_vElliptic {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ < 1) (φ : ℝ) :
    vEllHypDeform ℓ φ = vElliptic (exoticHypBasis ℓ 1 le_rfl hℓ (by simpa using hℓ1)) φ := by
  have hden : 0 < (1 + ℓ * Real.sin φ) / 2 := by nlinarith [Real.neg_one_le_sin φ, hℓ, hℓ1]
  simp only [vEllHypDeform_apply, vElliptic_apply, exoticHypBasis_ψ₁, exoticHypBasis_ψ₂,
    Nat.cast_one, one_mul, div_pow, Real.sq_sqrt hden.le, mul_pow]
  rw [show Real.exp (-(ℓ / 2 * φ)) ^ 2 = Real.exp (-(ℓ * φ)) by rw [sq, ← Real.exp_add]; ring_nf,
    show Real.exp (ℓ / 2 * φ) ^ 2 = Real.exp (ℓ * φ) by rw [sq, ← Real.exp_add]; ring_nf]
  field_simp [hden.ne']
theorem vHypHypDeform_eq_vHyperbolic {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ < 1) (φ : ℝ) :
    vHypHypDeform ℓ φ = vHyperbolic (exoticHypBasis ℓ 1 le_rfl hℓ (by simpa using hℓ1)) φ := by
  rw [vHypHypDeform_apply, ← exoticHypStabPaper_eq_vHyperbolic ℓ 1 le_rfl hℓ (by simpa using hℓ1)]
  simp [exoticHypStabPaper_apply]
theorem vParHypDeform_eq_vParabolic {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ < 1) (φ : ℝ) :
    vParHypDeform ℓ φ = vParabolic (exoticHypBasis ℓ 1 le_rfl hℓ (by simpa using hℓ1)) φ := by
  have hden : 0 < (1 + ℓ * Real.sin φ) / 2 := by nlinarith [Real.neg_one_le_sin φ, hℓ, hℓ1]
  simp only [vParHypDeform_apply, vParabolic_apply, exoticHypBasis_ψ₁, Nat.cast_one, one_mul,
    div_pow, mul_pow, Real.sq_sqrt hden.le]
  rw [show Real.exp (-(ℓ / 2 * φ)) ^ 2 = Real.exp (-(ℓ * φ)) by rw [sq, ← Real.exp_add]; ring_nf,
    ← two_cos_sq_half φ]; field_simp [hden.ne']
private lemma vEllHypDeform_aux (φ : ℝ) :
    HasDerivAt (fun ℓ ↦ vEllHypDeform ℓ φ) (-(Real.sin φ + φ * Real.cos φ)) 0 ∧
      (fun ℓ ↦ vEllHypDeform ℓ φ - (1 + -(Real.sin φ + φ * Real.cos φ) * ℓ)) =O[𝓝 0]
        (fun ℓ ↦ ℓ ^ 2) := by
  have hd1 : HasDerivAt (fun ℓ ↦ Real.exp (-(ℓ * φ))) (-φ) 0 :=
    by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const φ).neg.exp
  have hd2 : HasDerivAt (fun ℓ ↦ Real.exp (ℓ * φ)) φ 0 :=
    by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const φ).exp
  have hcos : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 :=
    by linarith [two_cos_sq_half φ, Real.cos_sq_add_sin_sq (φ / 2)]
  refine deriv_isBigO_div_one_add (num := fun ℓ ↦ Real.exp (-(ℓ * φ)) * Real.cos (φ / 2) ^ 2 +
      Real.exp (ℓ * φ) * Real.sin (φ / 2) ^ 2) (a := 1) (b := -(φ * Real.cos φ))
    (c := Real.sin φ) (fun ℓ ↦ by rw [vEllHypDeform_apply]; ring) (by fun_prop)
    (by simp [Real.cos_sq_add_sin_sq])
    (((hd1.mul_const _).add (hd2.mul_const _)).congr_deriv (by rw [hcos]; ring)) (by ring)
theorem hasDerivAt_vEllHypDeform_zero (φ : ℝ) :
    HasDerivAt (fun ℓ ↦ vEllHypDeform ℓ φ) (-(Real.sin φ + φ * Real.cos φ)) 0 :=
  (vEllHypDeform_aux φ).1
theorem isBigO_vEllHypDeform_zero (φ : ℝ) : (fun ℓ ↦ vEllHypDeform ℓ φ -
    (1 + -(Real.sin φ + φ * Real.cos φ) * ℓ)) =O[𝓝 0] (fun ℓ ↦ ℓ ^ 2) := (vEllHypDeform_aux φ).2
theorem hasDerivAt_vHypHypDeform_zero (φ : ℝ) :
    HasDerivAt (fun ℓ ↦ vHypHypDeform ℓ φ) (-(Real.sin φ ^ 2)) 0 :=
  (deriv_isBigO_lin_div_lin (a := Real.sin φ) (b := 0) (c := Real.sin φ)
    (fun ℓ ↦ by rw [vHypHypDeform_apply]; ring) (by ring)).1
theorem isBigO_vHypHypDeform_zero (φ : ℝ) : (fun ℓ ↦ vHypHypDeform ℓ φ -
    (Real.sin φ + -(Real.sin φ ^ 2) * ℓ)) =O[𝓝 0] (fun ℓ ↦ ℓ ^ 2) :=
  (deriv_isBigO_lin_div_lin (a := Real.sin φ) (b := 0) (c := Real.sin φ)
    (fun ℓ ↦ by rw [vHypHypDeform_apply]; ring) (by ring)).2
private lemma vParHypDeform_aux (φ : ℝ) :
    HasDerivAt (fun ℓ ↦ vParHypDeform ℓ φ) (-((1 + Real.cos φ) * (φ + Real.sin φ))) 0 ∧
      (fun ℓ ↦ vParHypDeform ℓ φ - (1 + Real.cos φ + -((1 + Real.cos φ) * (φ + Real.sin φ)) * ℓ))
        =O[𝓝 0] (fun ℓ ↦ ℓ ^ 2) := by
  have hd1 : HasDerivAt (fun ℓ ↦ Real.exp (-(ℓ * φ))) (-φ) 0 :=
    by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const φ).neg.exp
  refine deriv_isBigO_div_one_add (num := fun ℓ ↦ Real.exp (-(ℓ * φ)) * (1 + Real.cos φ))
    (a := 1 + Real.cos φ) (b := -(φ * (1 + Real.cos φ))) (c := Real.sin φ)
    (fun ℓ ↦ by rw [vParHypDeform_apply]; ring) (by fun_prop) (by simp)
    ((hd1.mul_const (1 + Real.cos φ)).congr_deriv (by ring)) (by ring)
theorem hasDerivAt_vParHypDeform_zero (φ : ℝ) :
    HasDerivAt (fun ℓ ↦ vParHypDeform ℓ φ) (-((1 + Real.cos φ) * (φ + Real.sin φ))) 0 :=
  (vParHypDeform_aux φ).1
theorem isBigO_vParHypDeform_zero (φ : ℝ) : (fun ℓ ↦ vParHypDeform ℓ φ -
    (1 + Real.cos φ + -((1 + Real.cos φ) * (φ + Real.sin φ)) * ℓ)) =O[𝓝 0] (fun ℓ ↦ ℓ ^ 2) :=
  (vParHypDeform_aux φ).2
/-- **Erratum (`main.tex:3473`, eq. (4.82))**: at $\varphi = \pi/2$, both the literal printed
expansion $1 + (\sin\varphi - \varphi\cos\varphi) + \mathcal{O}(\ell^2)$ and its $\ell$-scaled
form fail. -/
theorem erratum_eq_4_82_ell : ¬ ((fun ℓ ↦ vEllHypDeform ℓ (Real.pi / 2) -
        (1 + (Real.sin (Real.pi / 2) - Real.pi / 2 * Real.cos (Real.pi / 2)))) =O[𝓝 0]
      (fun ℓ ↦ ℓ ^ 2)) ∧ ¬ ((fun ℓ ↦ vEllHypDeform ℓ (Real.pi / 2) -
        (1 + ℓ * (Real.sin (Real.pi / 2) - Real.pi / 2 * Real.cos (Real.pi / 2)))) =O[𝓝 0]
      (fun ℓ ↦ ℓ ^ 2)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, hC⟩ := h.bound; have h0 := mem_of_mem_nhds hC
    simp [vEllHypDeform_apply] at h0; norm_num at h0
  · have heq := eq_of_isBigO_linear_sq (d := 1) (isBigO_vEllHypDeform_zero (Real.pi / 2))
      (h.congr' (Eventually.of_forall fun _ ↦ by dsimp only; simp)
        (Eventually.of_forall fun _ ↦ rfl))
    simp at heq; norm_num at heq
/-- **Erratum (`main.tex:3475`, eq. (4.82))**: at $\varphi = \pi/3$, the printed parabolic
expansion $1 + \cos\varphi - 2\ell\cos^2\!\left((\varphi + \sin\varphi)\frac{\varphi}{2}\right) +
\mathcal{O}(\ell^2)$ fails. -/
theorem erratum_eq_4_82_par :
    ¬ ((fun ℓ ↦ vParHypDeform ℓ (Real.pi / 3) - (1 + Real.cos (Real.pi / 3) -
          2 * ℓ * Real.cos ((Real.pi / 3 + Real.sin (Real.pi / 3)) * (Real.pi / 3) / 2) ^ 2))
        =O[𝓝 0] (fun ℓ ↦ ℓ ^ 2)) := fun h ↦ by
  let φ : ℝ := Real.pi / 3
  have heq := eq_of_isBigO_linear_sq (d := -2 * Real.cos ((φ + Real.sin φ) * φ / 2) ^ 2)
    (isBigO_vParHypDeform_zero φ) (h.congr' (Eventually.of_forall fun ℓ ↦ by dsimp only [φ]; ring)
      (Eventually.of_forall fun _ ↦ rfl))
  have hsqrt : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hcsq := Real.cos_sq_le_one ((φ + Real.sin φ) * φ / 2)
  have : -((1 + Real.cos φ) * (φ + Real.sin φ)) < -2 := by
    dsimp [φ]; rw [Real.cos_pi_div_three, Real.sin_pi_div_three]; nlinarith [Real.pi_gt_three]
  linarith

/-! ### 4. Parabolic Monodromy `(±, n)` (§4.5) -/

/-- Explicit UHP uniformisation map for `parStdBasis` equals `cuspUHPMap` (eq. (4.86)–(4.87)). -/
theorem coe_uniformisationMap_parStdBasis (ρ₀ φ₀ : ℝ) :
    ((uniformisationMap parStdBasis (ρ₀, φ₀) : UpperHalfPlane) : ℂ) = cuspUHPMap (ρ₀, φ₀) := by
  rw [coe_uniformisationMap, show deriv parStdBasis.ψ₁ φ₀ = 0 from by
      rw [funext parStdBasis_ψ₁, deriv_const'],
    show deriv parStdBasis.ψ₂ φ₀ = 1 / Real.sqrt (2 * Real.pi) from by
      rw [funext parStdBasis_ψ₂, ((hasDerivAt_id' φ₀).div_const _).deriv],
    parStdBasis_ψ₁, parStdBasis_ψ₂, cuspUHPMap_apply, Complex.ofReal_zero, mul_zero, add_zero,
    Real.exp_neg]; dsimp only; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.two_pi_pos),
    (by exact_mod_cast Real.two_pi_pos.ne' : (2 * (Real.pi : ℂ)) ≠ 0),
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero ρ₀)]
  rw [mul_assoc _ 2, ← (by exact_mod_cast Real.sq_sqrt Real.two_pi_pos.le :
    (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = 2 * (Real.pi : ℂ))]; ring
theorem uhpReflection_uniformisationMap_parStdBasis (ρ φ : ℝ) :
    uhpReflection (uniformisationMap parStdBasis (ρ, φ)) =
      uniformisationMap parStdBasis (ρ, -φ) := UpperHalfPlane.ext <| by
  simp only [uhpReflection_def, UpperHalfPlane.coe_J_smul, coe_uniformisationMap_parStdBasis,
    cuspUHPMap_apply, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring
theorem uniformisationMap_parStdBasis_add_two_pi (ρ φ : ℝ) :
    uniformisationMap parStdBasis (ρ, φ + 2 * Real.pi) =
        swapConj (parabolicLowerModel 1) • uniformisationMap parStdBasis (ρ, φ) ∧
      ((uniformisationMap parStdBasis (ρ, φ + 2 * Real.pi) : UpperHalfPlane) : ℂ) =
        ((uniformisationMap parStdBasis (ρ, φ) : UpperHalfPlane) : ℂ) + 1 :=
  let h1 := (uniformisationMap_add_period parStdBasis (fun _ ↦ rfl) (ρ, φ)).trans
    (by rw [monodromyMatrix_parStdBasis])
  ⟨h1, by rw [h1, coe_swapConj_parabolicLowerModel_smul, Complex.ofReal_one]⟩
theorem cuspUHPMap_range_bounds {ρ₀ φ₀ : ℝ} (hφ : φ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) :
    0 ≤ (cuspUHPMap (ρ₀, φ₀)).re ∧ (cuspUHPMap (ρ₀, φ₀)).re < 1 ∧
      0 < (cuspUHPMap (ρ₀, φ₀)).im ∧ Tendsto (fun ρ ↦ (cuspUHPMap (ρ, φ₀)).im) atBot atTop := by
  have hre : (cuspUHPMap (ρ₀, φ₀)).re = φ₀ / (2 * Real.pi) := by
    simp [cuspUHPMap_apply, -Complex.ofReal_exp]; ring
  have him (ρ : ℝ) : (cuspUHPMap (ρ, φ₀)).im = Real.exp (-ρ) / (2 * Real.pi) := by
    simp [cuspUHPMap_apply, -Complex.ofReal_exp]; ring
  refine ⟨hre ▸ div_nonneg hφ.1 Real.two_pi_pos.le, hre ▸ (div_lt_one Real.two_pi_pos).mpr hφ.2,
    (him ρ₀).symm ▸ div_pos (Real.exp_pos _) Real.two_pi_pos, ?_⟩
  simp_rw [him, div_eq_mul_inv]
  exact (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).atTop_mul_const
    (inv_pos.mpr Real.two_pi_pos)
/-- Punctured-disc invariant coordinate $\zeta_0(z) = e^{2\pi i z}$ on $\mathbb{H}$ (4.90). -/
noncomputable def cuspCoord (z : UpperHalfPlane) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))
theorem cuspCoord_def (z : UpperHalfPlane) :
    cuspCoord z = Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) := by rfl
@[simp, grind =] theorem cuspCoord_apply (z : UpperHalfPlane) :
    cuspCoord z = Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) := by rfl
theorem norm_cuspCoord_eq (z : UpperHalfPlane) :
    ‖cuspCoord z‖ = Real.exp (-(2 * Real.pi * (z : ℂ).im)) := by
  rw [cuspCoord_apply, Complex.norm_exp]; simp [mul_assoc]
theorem norm_cuspCoord_bounds (z : UpperHalfPlane) : 0 < ‖cuspCoord z‖ ∧ ‖cuspCoord z‖ < 1 :=
  norm_cuspCoord_eq z ▸ ⟨Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos Real.two_pi_pos z.im_pos))⟩
theorem cuspCoord_add_one (z : UpperHalfPlane) :
    cuspCoord (swapConj (parabolicLowerModel 1) • z) = cuspCoord z := by
  rw [cuspCoord_apply, cuspCoord_apply, coe_swapConj_parabolicLowerModel_smul, Complex.ofReal_one,
    mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
theorem cuspCoord_parStdBasis_eq (ρ₀ φ₀ : ℝ) :
    cuspCoord (uniformisationMap parStdBasis (ρ₀, φ₀)) =
      (Real.exp (-Real.exp (-ρ₀)) : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) := by
  rw [cuspCoord_apply, coe_uniformisationMap_parStdBasis, cuspUHPMap_apply, show 2 * Real.pi *
      Complex.I * (↑(2 * Real.pi)⁻¹ * (↑φ₀ + Complex.I * ↑(Real.exp (-ρ₀)))) =
      ((-Real.exp (-ρ₀) : ℝ) : ℂ) + Complex.I * (φ₀ : ℂ) by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne']
      ring_nf; simp [Complex.I_sq]; ring, Complex.exp_add, Complex.ofReal_exp]
theorem tendsto_cuspCoord_parStdBasis_atBot (φ₀ : ℝ) :
    Tendsto (fun ρ₀ ↦ cuspCoord (uniformisationMap parStdBasis (ρ₀, φ₀))) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]; simp_rw [cuspCoord_parStdBasis_eq,
    norm_ofReal_mul_cexp_I (Real.exp_pos _).le φ₀]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))
theorem tendsto_norm_cuspCoord_parStdBasis_atTop (φ₀ : ℝ) :
    Tendsto (fun ρ₀ ↦ ‖cuspCoord (uniformisationMap parStdBasis (ρ₀, φ₀))‖) atTop (𝓝 1) := by
  simp_rw [cuspCoord_parStdBasis_eq, norm_ofReal_mul_cexp_I (Real.exp_pos _).le φ₀]
  simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
/-- Conformal factor $\frac{1}{\|\zeta\|^2 (\log \|\zeta\|)^2}$ of the cusp metric (4.91). -/
noncomputable def cuspMetricFactor (ζ : ℂ) : ℝ := 1 / (‖ζ‖ ^ 2 * Real.log ‖ζ‖ ^ 2)
theorem cuspMetricFactor_def (ζ : ℂ) :
    cuspMetricFactor ζ = 1 / (‖ζ‖ ^ 2 * Real.log ‖ζ‖ ^ 2) := by rfl
@[simp, grind =] theorem cuspMetricFactor_apply (ζ : ℂ) :
    cuspMetricFactor ζ = 1 / (‖ζ‖ ^ 2 * Real.log ‖ζ‖ ^ 2) := by rfl
/-- Pullback of the cusp metric $ds^2_{\mathbb{D}^*_0}$ along $\zeta$ (eq. (4.91)). -/
noncomputable def cuspMetricPullback (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  conformalPullback cuspMetricFactor ζ p
theorem cuspMetricPullback_def (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    cuspMetricPullback ζ p = Matrix.of fun i j : Fin 2 ↦ cuspMetricFactor (ζ p) *
      ((match i with | 0 => partialRho ζ p | 1 => partialPhi ζ p) *
        starRingEnd ℂ (match j with | 0 => partialRho ζ p | 1 => partialPhi ζ p)).re := by rfl
@[simp, grind =] theorem cuspMetricPullback_apply (ζ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) (i j : Fin 2) :
    cuspMetricPullback ζ p i j = ((1 : ℝ) / (‖ζ p‖ ^ 2 * Real.log ‖ζ p‖ ^ 2)) *
      ((match i with | 0 => partialRho ζ p | 1 => partialPhi ζ p) *
        starRingEnd ℂ (match j with | 0 => partialRho ζ p | 1 => partialPhi ζ p)).re := by rfl
/-- Pullback of `cuspMetricFactor` along `cuspCoord` recovers the cusp metric (eq. (4.91)). -/
theorem cuspMetricPullback_cusp (ρ₀ φ₀ : ℝ) :
    cuspMetricPullback (fun p ↦ cuspCoord (uniformisationMap parStdBasis p)) (ρ₀, φ₀) =
      !![1, 0; 0, standardCuspMetricGφφ ρ₀] := by
  let rFn : ℝ → ℝ := fun ρ ↦ Real.exp (-Real.exp (-ρ))
  have hfac : cuspMetricFactor (cuspCoord (uniformisationMap parStdBasis (ρ₀, φ₀))) =
      1 / (rFn ρ₀ ^ 2 * Real.exp (-ρ₀) ^ 2) := by
    rw [cuspMetricFactor_apply, cuspCoord_parStdBasis_eq,
      norm_ofReal_mul_cexp_I (Real.exp_pos _).le φ₀]; dsimp [rFn]; rw [Real.log_exp, neg_sq]
  refine conformalPullback_radial_eq (fun p ↦ cuspCoord_parStdBasis_eq p.1 p.2)
    (((hasDerivAt_id' ρ₀).neg.exp.fun_neg).exp.congr_deriv (by dsimp [rFn]; ring) :
      HasDerivAt rFn (rFn ρ₀ * Real.exp (-ρ₀)) ρ₀)
    (by rw [hfac]; dsimp [rFn]; field_simp [Real.exp_ne_zero _])
    (by rw [hfac, standardCuspMetricGφφ_def, Real.exp_neg, two_mul, Real.exp_add, ← sq]
        dsimp [rFn]; field_simp [Real.exp_ne_zero _])
/-- Cone-to-cusp metric limit $\lim_{\alpha \to 0^+} ds^2_{\mathbb{D}^*_\alpha} =
ds^2_{\mathbb{D}^*_0}$ (`main.tex:3626`). -/
theorem tendsto_coneMetricFactor_nhdsWithin_zero {ζ : ℂ} (h0 : 0 < ‖ζ‖) (h1 : ‖ζ‖ < 1) :
    Tendsto (fun α ↦ coneMetricFactor α ζ) (𝓝[>] 0) (𝓝 (cuspMetricFactor ζ)) := by
  have hg : HasDerivAt (fun α : ℝ ↦ ‖ζ‖ ^ (2 * α)) (2 * Real.log ‖ζ‖) 0 := by
    rw [show (fun α : ℝ ↦ ‖ζ‖ ^ (2 * α)) = fun α ↦ Real.exp (2 * Real.log ‖ζ‖ * α) from
      funext fun α ↦ by rw [Real.rpow_def_of_pos h0]; ring_nf]
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * Real.log ‖ζ‖)).exp
  have hsl := tendsto_slope_nhdsWithin_zero (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
    hg).congr_deriv (by ring : 0 - 2 * Real.log ‖ζ‖ = -2 * Real.log ‖ζ‖)) (by simp)
  have hlog := (Real.log_neg h0 h1).ne
  refine (show Tendsto (fun α : ℝ ↦ 4 * ‖ζ‖ ^ (2 * α) /
      (‖ζ‖ ^ 2 * ((1 - ‖ζ‖ ^ (2 * α)) / α) ^ 2)) (𝓝[>] 0) (𝓝 (cuspMetricFactor ζ)) by
    rw [show cuspMetricFactor ζ = 4 * 1 / (‖ζ‖ ^ 2 * (-2 * Real.log ‖ζ‖) ^ 2) by
      rw [cuspMetricFactor_apply]; field_simp [h0.ne']; ring]
    exact (tendsto_const_nhds.mul
      (by simpa using hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).div
      (tendsto_const_nhds.mul (hsl.pow 2)) (by positivity)).congr'
    (eventually_of_mem self_mem_nhdsWithin fun α (hα : 0 < α) ↦ by
      dsimp only; rw [coneMetricFactor_apply, Real.rpow_sub h0, Real.rpow_two]
      field_simp [hα.ne', h0.ne'])
/-- Funnel-to-cusp metric limit $\lim_{\ell \to 0^+} ds^2_{\mathcal{A}_\ell} =
ds^2_{\mathbb{D}^*_0}$ (`main.tex:3627`). -/
theorem tendsto_annulusMetricFactor_nhdsWithin_zero {ζ : ℂ} (h0 : 0 < ‖ζ‖) (h1 : ‖ζ‖ < 1) :
    Tendsto (fun ℓ ↦ annulusMetricFactor ℓ ζ) (𝓝[>] 0) (𝓝 (cuspMetricFactor ζ)) := by
  have hsl := tendsto_slope_nhdsWithin_zero (by simpa using
    ((hasDerivAt_id' (0 : ℝ)).mul_const (Real.log ‖ζ‖)).sin :
    HasDerivAt (fun ℓ : ℝ ↦ Real.sin (ℓ * Real.log ‖ζ‖)) (Real.log ‖ζ‖) 0) (by simp)
  have hlog := (Real.log_neg h0 h1).ne
  refine (show Tendsto (fun ℓ : ℝ ↦ 1 / (‖ζ‖ ^ 2 * (Real.sin (ℓ * Real.log ‖ζ‖) / ℓ) ^ 2))
      (𝓝[>] 0) (𝓝 (cuspMetricFactor ζ)) by
    rw [cuspMetricFactor_apply]
    exact tendsto_const_nhds.div (tendsto_const_nhds.mul (hsl.pow 2)) (by positivity)).congr'
    (eventually_of_mem self_mem_nhdsWithin fun ℓ (hℓ : 0 < ℓ) ↦ by
      dsimp only; rw [annulusMetricFactor_apply]; field_simp [hℓ.ne'])
theorem fgMetricGφφ_exoticParPotDeformed_periodic_div (s t : ℝ) {n : ℕ} (hn : 1 ≤ n) (ρ φ : ℝ) :
    fgMetricGφφ (exoticParPotDeformed s t n) ρ (φ + 2 * Real.pi / n) =
      fgMetricGφφ (exoticParPotDeformed s t n) ρ φ := by
  simp only [fgMetricGφφ_def, periodic_exoticParPotDeformed_div s t hn φ]
/-- Exotic cusp monodromy $z_{L_{\pm,n}}(\rho, \varphi + 2\pi) = z + s t$ (eq. (4.98)). -/
theorem uniformisationMap_exoticParBasis_add_two_pi (s t : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hst : -(Real.pi * n) < s * t) (ρ φ : ℝ) :
    uniformisationMap (exoticParBasis s t n hn hst) (ρ, φ + 2 * Real.pi) =
        swapConj (parabolicLowerModel (s * t)) •
          uniformisationMap (exoticParBasis s t n hn hst) (ρ, φ) ∧
      ((uniformisationMap (exoticParBasis s t n hn hst) (ρ, φ + 2 * Real.pi) :
          UpperHalfPlane) : ℂ) =
        ((uniformisationMap (exoticParBasis s t n hn hst) (ρ, φ) : UpperHalfPlane) : ℂ) +
          (s * t : ℝ) :=
  let h1 := uniformisationMap_add_two_pi_of_div _ hn (periodic_exoticParPotDeformed_div s t hn)
    (monodromyMatrix_exoticParBasis s t n hn hst) ρ φ
  ⟨h1, by rw [h1, coe_swapConj_parabolicLowerModel_smul]⟩
private lemma exoticPar_denom_pos {s t : ℝ} {n : ℕ} (hn : 1 ≤ n) (hst : -(Real.pi * n) < s * t)
    (φ : ℝ) : 0 < (n : ℝ) / 2 + s * t / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases le_or_gt 0 (s * t) with h | h
  · positivity
  · have hlt : -(n : ℝ) / 2 < s * t / (2 * Real.pi) :=
      (lt_div_iff₀ Real.two_pi_pos).mpr (by linarith)
    linarith [mul_le_mul_of_nonpos_left (Real.cos_sq_le_one ((n : ℝ) * φ / 2))
      (div_nonpos_of_nonpos_of_nonneg h.le Real.two_pi_pos.le)]
private lemma exoticPar_denom_pos_one {s t : ℝ} (hst : -(Real.pi * (1 : ℕ)) < s * t) (φ : ℝ) :
    0 < 1 / 2 + s * t / (2 * Real.pi) * Real.cos (φ / 2) ^ 2 := by
  simpa using exoticPar_denom_pos le_rfl hst φ
theorem hillPrepotentialReal_exoticParBasis (s t : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hst : -(Real.pi * n) < s * t) {φ : ℝ} (hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0) :
    hillPrepotentialReal (exoticParBasis s t n hn hst) φ = exoticParFDeformed s t n φ := by
  simp only [hillPrepotentialReal_def, exoticParBasis_ψ₁, exoticParBasis_ψ₂,
    exoticParFDeformed_def]
  rw [div_div_div_cancel_right₀ (Real.sqrt_ne_zero'.mpr (exoticPar_denom_pos hn hst φ)),
    Real.tan_eq_sin_div_cos]; field_simp [hcos]
theorem tendsto_uniformisationMap_exoticParBasis_atTop (s t : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hst : -(Real.pi * n) < s * t) {φ : ℝ} (hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0) :
    Tendsto (fun ρ ↦ (uniformisationMap (exoticParBasis s t n hn hst) (ρ, φ) : ℂ))
      atTop (𝓝 (exoticParFDeformed s t n φ : ℂ)) := by
  simpa [hillPrepotentialReal_exoticParBasis s t n hn hst hcos] using
    tendsto_uniformisationMap_atTop_of_ne_zero (exoticParBasis s t n hn hst)
      ((exoticParBasis_ψ₁_eq_zero_iff s t n hn hst φ).not.mpr hcos)
theorem deriv_exoticParFDeformed (s t : ℝ) (n : ℕ) {φ : ℝ}
    (hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0) : deriv (exoticParFDeformed s t n) φ =
      s * t / (2 * Real.pi) + (n : ℝ) / (2 * Real.cos ((n : ℝ) * φ / 2) ^ 2) := by
  rw [exoticParFDeformed_def s t n]
  exact (((hasDerivAt_tan_half_mul n hcos).fun_add
    ((hasDerivAt_id' φ).const_mul (s * t / (2 * Real.pi)))).congr_deriv
    (by simp only [mul_one]; ring)).deriv
/-- Sharp asymptotic coefficient $i (F_{\pm,n}^{(t)})'(\varphi)$ (eq. (4.99)). -/
theorem tendsto_exp_mul_sub_exoticParFDeformed (s t : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hst : -(Real.pi * n) < s * t) {φ : ℝ} (hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0) :
    Tendsto (fun ρ ↦ (Real.exp ρ : ℂ) *
        ((uniformisationMap (exoticParBasis s t n hn hst) (ρ, φ) : ℂ) -
          (exoticParFDeformed s t n φ : ℂ)))
      atTop (𝓝 (Complex.I * Complex.ofReal (deriv (exoticParFDeformed s t n) φ))) := by
  have hhill : hillPrepotentialReal (exoticParBasis s t n hn hst) =ᶠ[𝓝 φ]
      exoticParFDeformed s t n := ((Real.continuous_cos.comp ((continuous_const.mul
    continuous_id).div_const 2)).continuousAt.eventually_ne hcos).mono
    fun _ hx ↦ hillPrepotentialReal_exoticParBasis s t n hn hst hx
  simpa [hhill.eq_of_nhds, hhill.deriv_eq] using tendsto_exp_mul_sub_hillPrepotentialReal
    (exoticParBasis s t n hn hst) ((exoticParBasis_ψ₁_eq_zero_iff s t n hn hst φ).not.mpr hcos)
theorem tendsto_fgMetricGφφ_exoticParPotDeformed_zero (s : ℝ) {n : ℕ} (hn : 1 ≤ n) (ρ φ : ℝ) :
    Tendsto (fun t ↦ fgMetricGφφ (exoticParPotDeformed s t n) ρ φ) (𝓝 0)
      (𝓝 (fgMetricGφφ (fun _ ↦ (n : ℝ) ^ 2 / 4) ρ φ)) := by
  simp only [fgMetricGφφ_def]; exact (tendsto_const_nhds.sub
    ((tendsto_exoticParPotDeformed_zero s hn φ).mul tendsto_const_nhds)).pow 2
/-- 1-parameter $t$-family of deformed elliptic bilinears for $n = 1$ (`main.tex:3770`). -/
noncomputable def vEllParDeform (s t φ : ℝ) : ℝ :=
  (Real.cos (φ / 2) ^ 2 + (Real.sin (φ / 2) + s * t / (2 * Real.pi) * φ * Real.cos (φ / 2)) ^ 2) /
    (1 + (s / Real.pi * Real.cos (φ / 2) ^ 2) * t)
theorem vEllParDeform_def (s t φ : ℝ) : vEllParDeform s t φ = (Real.cos (φ / 2) ^ 2 +
    (Real.sin (φ / 2) + s * t / (2 * Real.pi) * φ * Real.cos (φ / 2)) ^ 2) /
    (1 + (s / Real.pi * Real.cos (φ / 2) ^ 2) * t) := by rfl
@[simp, grind =] theorem vEllParDeform_apply (s t φ : ℝ) : vEllParDeform s t φ =
    (Real.cos (φ / 2) ^ 2 + (Real.sin (φ / 2) + s * t / (2 * Real.pi) * φ *
      Real.cos (φ / 2)) ^ 2) / (1 + (s / Real.pi * Real.cos (φ / 2) ^ 2) * t) := by rfl
/-- 1-parameter $t$-family of deformed hyperbolic bilinears for $n = 1$ (`main.tex:3771`). -/
noncomputable def vHypParDeform (s t φ : ℝ) : ℝ :=
  (Real.sin φ + (s / Real.pi * φ * Real.cos (φ / 2) ^ 2) * t) /
    (1 + (s / Real.pi * Real.cos (φ / 2) ^ 2) * t)
theorem vHypParDeform_def (s t φ : ℝ) : vHypParDeform s t φ = (Real.sin φ + (s / Real.pi * φ *
    Real.cos (φ / 2) ^ 2) * t) / (1 + (s / Real.pi * Real.cos (φ / 2) ^ 2) * t) := by rfl
@[simp, grind =] theorem vHypParDeform_apply (s t φ : ℝ) : vHypParDeform s t φ = (Real.sin φ +
    (s / Real.pi * φ * Real.cos (φ / 2) ^ 2) * t) /
    (1 + (s / Real.pi * Real.cos (φ / 2) ^ 2) * t) := by rfl
/-- 1-parameter $t$-family of deformed parabolic bilinears for $n = 1$ (`main.tex:3772`). -/
noncomputable def vParParDeform (s t φ : ℝ) : ℝ :=
  (1 + Real.cos φ) / (1 + (s / Real.pi * Real.cos (φ / 2) ^ 2) * t)
theorem vParParDeform_def (s t φ : ℝ) : vParParDeform s t φ =
    (1 + Real.cos φ) / (1 + (s / Real.pi * Real.cos (φ / 2) ^ 2) * t) := by rfl
@[simp, grind =] theorem vParParDeform_apply (s t φ : ℝ) : vParParDeform s t φ =
    (1 + Real.cos φ) / (1 + (s / Real.pi * Real.cos (φ / 2) ^ 2) * t) := by rfl
theorem vEllParDeform_eq_vElliptic {s t : ℝ} (hst : -(Real.pi * (1 : ℕ)) < s * t) (φ : ℝ) :
    vEllParDeform s t φ = vElliptic (exoticParBasis s t 1 le_rfl hst) φ := by
  have hden := exoticPar_denom_pos_one hst φ
  simp only [vEllParDeform_apply, vElliptic_apply, exoticParBasis_ψ₁, exoticParBasis_ψ₂,
    Nat.cast_one, one_mul, div_pow, Real.sq_sqrt hden.le]; field_simp [hden.ne', Real.pi_ne_zero]
theorem vHypParDeform_eq_vHyperbolic {s t : ℝ} (hst : -(Real.pi * (1 : ℕ)) < s * t) (φ : ℝ) :
    vHypParDeform s t φ = vHyperbolic (exoticParBasis s t 1 le_rfl hst) φ := by
  have hden := exoticPar_denom_pos_one hst φ
  simp only [vHypParDeform_apply, vHyperbolic_apply, exoticParBasis_ψ₁, exoticParBasis_ψ₂,
    Nat.cast_one, one_mul, div_mul_div_comm, Real.mul_self_sqrt hden.le]
  rw [sin_eq_two_sin_cos_half φ]; field_simp [hden.ne', Real.pi_ne_zero]
theorem vParParDeform_eq_vParabolic {s t : ℝ} (hst : -(Real.pi * (1 : ℕ)) < s * t) (φ : ℝ) :
    vParParDeform s t φ = vParabolic (exoticParBasis s t 1 le_rfl hst) φ := by
  have hden := exoticPar_denom_pos_one hst φ
  simp only [vParParDeform_apply, vParabolic_apply, exoticParBasis_ψ₁, Nat.cast_one, one_mul,
    div_pow, Real.sq_sqrt hden.le]
  rw [← two_cos_sq_half φ]; field_simp [hden.ne', Real.pi_ne_zero]
private lemma vEllParDeform_aux (s φ : ℝ) :
    HasDerivAt (fun t ↦ vEllParDeform s t φ)
      (-(s / (2 * Real.pi)) * (1 + Real.cos φ - φ * Real.sin φ)) 0 ∧
      (fun t ↦ vEllParDeform s t φ - (1 + (-(s / (2 * Real.pi)) *
          (1 + Real.cos φ - φ * Real.sin φ)) * t)) =O[𝓝 0] (fun t ↦ t ^ 2) := by
  let k := s / (2 * Real.pi) * φ * Real.cos (φ / 2)
  have hsq : HasDerivAt (fun t ↦ (Real.sin (φ / 2) + s * t / (2 * Real.pi) * φ *
      Real.cos (φ / 2)) ^ 2) (2 * Real.sin (φ / 2) * k) 0 := by
    convert (((hasDerivAt_const 0 (Real.sin (φ / 2))).fun_add
      ((hasDerivAt_id' 0).const_mul k)).pow 2) using 1 <;> [ext t; simp]; dsimp [k]; ring
  refine deriv_isBigO_div_one_add (num := fun t ↦ Real.cos (φ / 2) ^ 2 + (Real.sin (φ / 2) +
      s * t / (2 * Real.pi) * φ * Real.cos (φ / 2)) ^ 2) (a := 1) (b := 2 * Real.sin (φ / 2) * k)
    (c := s / Real.pi * Real.cos (φ / 2) ^ 2) (fun t ↦ vEllParDeform_apply s t φ) (by fun_prop)
    (by simp [Real.cos_sq_add_sin_sq]) (((hasDerivAt_const 0 (Real.cos (φ / 2) ^ 2)).fun_add
      hsq).congr_deriv (by ring)) (by
      dsimp [k]; rw [sin_eq_two_sin_cos_half φ]
      field_simp [Real.pi_ne_zero]; rw [← two_cos_sq_half φ]; ring)
theorem hasDerivAt_vEllParDeform_zero (s φ : ℝ) :
    HasDerivAt (fun t ↦ vEllParDeform s t φ)
      (-(s / (2 * Real.pi)) * (1 + Real.cos φ - φ * Real.sin φ)) 0 := (vEllParDeform_aux s φ).1
theorem isBigO_vEllParDeform_zero (s φ : ℝ) : (fun t ↦ vEllParDeform s t φ -
    (1 + (-(s / (2 * Real.pi)) * (1 + Real.cos φ - φ * Real.sin φ)) * t)) =O[𝓝 0]
    (fun t ↦ t ^ 2) := (vEllParDeform_aux s φ).2
theorem hasDerivAt_vHypParDeform_zero (s φ : ℝ) :
    HasDerivAt (fun t ↦ vHypParDeform s t φ)
      (s / Real.pi * Real.cos (φ / 2) ^ 2 * (φ - Real.sin φ)) 0 :=
  (deriv_isBigO_lin_div_lin (fun t ↦ vHypParDeform_apply s t φ) (by ring)).1
theorem isBigO_vHypParDeform_zero (s φ : ℝ) : (fun t ↦ vHypParDeform s t φ -
    (Real.sin φ + (s / Real.pi * Real.cos (φ / 2) ^ 2 * (φ - Real.sin φ)) * t)) =O[𝓝 0]
    (fun t ↦ t ^ 2) := (deriv_isBigO_lin_div_lin (fun t ↦ vHypParDeform_apply s t φ) (by ring)).2
theorem hasDerivAt_vParParDeform_zero (s φ : ℝ) :
    HasDerivAt (fun t ↦ vParParDeform s t φ) (-(2 * s / Real.pi) * Real.cos (φ / 2) ^ 4) 0 :=
  (deriv_isBigO_lin_div_lin (a := 1 + Real.cos φ) (b := 0)
    (c := s / Real.pi * Real.cos (φ / 2) ^ 2) (fun t ↦ by rw [vParParDeform_apply]; ring)
    (by rw [← two_cos_sq_half φ]; ring)).1
theorem isBigO_vParParDeform_zero (s φ : ℝ) : (fun t ↦ vParParDeform s t φ -
    (1 + Real.cos φ + (-(2 * s / Real.pi) * Real.cos (φ / 2) ^ 4) * t)) =O[𝓝 0]
    (fun t ↦ t ^ 2) := (deriv_isBigO_lin_div_lin (a := 1 + Real.cos φ) (b := 0)
    (c := s / Real.pi * Real.cos (φ / 2) ^ 2) (fun t ↦ by rw [vParParDeform_apply]; ring)
    (by rw [← two_cos_sq_half φ]; ring)).2
/-- Sharp form of eq. (4.105): `vParabolic` carries the sign $s$ in the denominator. -/
theorem vParabolic_exoticParBasis_one {s t : ℝ} (hst : -(Real.pi * (1 : ℕ)) < s * t) (φ : ℝ) :
    vParabolic (exoticParBasis s t 1 le_rfl hst) φ =
      Real.cos (φ / 2) ^ 2 / (1 / 2 + s * t / (2 * Real.pi) * Real.cos (φ / 2) ^ 2) := by
  simp only [vParabolic_apply, exoticParBasis_ψ₁, Nat.cast_one, one_mul, div_pow,
    Real.sq_sqrt (exoticPar_denom_pos_one hst φ).le]
/-- **Erratum counterexample (`main.tex:3780`, eq. (4.105))**: for $s = -1$, $t = 1$,
$\varphi = 0$, `vParabolic` equals $\frac{1}{1/2 - 1/(2\pi)} \neq \frac{1}{1/2 + 1/(2\pi)}$. -/
theorem erratum_eq_4_105_counterexample :
    ∃ hst : -(Real.pi * (1 : ℕ)) < (-1 : ℝ) * 1,
      vParabolic (exoticParBasis (-1) 1 1 le_rfl hst) 0 ≠
        Real.cos (0 / 2) ^ 2 / (1 / 2 + (1 : ℝ) / (2 * Real.pi) * Real.cos (0 / 2) ^ 2) :=
  ⟨by simp; linarith [Real.pi_gt_three], fun h ↦ by
    rw [vParabolic_exoticParBasis_one] at h; norm_num at h; field_simp [Real.pi_ne_zero] at h
    linarith⟩
/-- Negation of literal eq. (4.105) (`main.tex:3780`) omitting $s = \pm 1$ in the denominator. -/
theorem not_eq_4_105_vParabolic :
    ¬ ∀ (s t : ℝ) (hst : -(Real.pi * (1 : ℕ)) < s * t), (s = 1 ∨ s = -1) → ∀ φ : ℝ,
      vParabolic (exoticParBasis s t 1 le_rfl hst) φ =
        Real.cos (φ / 2) ^ 2 / (1 / 2 + t / (2 * Real.pi) * Real.cos (φ / 2) ^ 2) :=
  fun h ↦ let ⟨hst, hne⟩ := erratum_eq_4_105_counterexample; hne (h (-1) 1 hst (Or.inr rfl) 0)

end Papers.arxiv_2410_01302
