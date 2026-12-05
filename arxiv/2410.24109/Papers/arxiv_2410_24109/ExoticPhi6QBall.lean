module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls through renormalization",
   arXiv:2410.24109 (v1), https://arxiv.org/abs/2410.24109v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24109.ExoticPhi6
public import Papers.arxiv_2410_24109.Lagrangian
public import Papers.arxiv_2410_24109.TwoQBall

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Quintic Exotic $\phi^6$ $Q$-Ball Soliton and RGPE Non-Vacuity Witnesses

Formalization of the exotic $\phi^6$ envelope-to-field equivalence with the quintic $Q$-ball PDE
$(\partial^2 + 1)\Psi = \Psi|\Psi|^4$, an explicit smooth quintic $Q$-ball soliton, and
non-degenerate Stokes-wave witnesses jointly inhabiting all hypotheses of both the universal
cubic-quartic RG theorems (`Renormalization`) and the quintic exotic $\phi^6$ RG theorems
(`ExoticPhi6`) from Section III of F. Blaschke, T. Romańczukiewicz, K. Sławińska, and A.
Wereszczyński, *Oscillons from $Q$-balls through renormalization* (`arXiv:2410.24109v1`), under
standard Lean axioms.

## Main declarations

* `exoticPhi6EnvelopeToField`, `kleinGordonOp_exoticPhi6EnvelopeToField_sub`,
  `kleinGordonOp_exoticPhi6EnvelopeToField_eq_iff`, `kleinGordonOp_exoticPhi6Model_eq_iff`:
  mapping from slow envelopes to the complex field $\Psi$ and exact equivalence with
  $(\partial^2 + 1)\Psi = \Psi|\Psi|^4$.
* `exoticPhi6QBall`, `exoticPhi6QBall_zero`, `norm_exoticPhi6QBall`,
  `norm_exoticPhi6QBall_pow_four`, `contDiff_exoticPhi6QBall`, `kleinGordonOp_exoticPhi6QBall`:
  exact smooth quintic $Q$-ball solution for $|\lambda| \le 1$.
* `rgFirstOrder_stokesWave_witness`, `exoticPhi6RG_stokesWave_witness`: intended-domain Stokes
  plane-wave non-vacuity witnesses for both universality classes.

## Source correspondence

* `RG_oscillon_short_v8.tex` Section III (`\label{sec:III}`,
  line 334): quintic $Q$-ball equation $(\partial^2 + 1)\Psi = \Psi|\Psi|^4$ for the exotic
  $\phi^6$ model $V = \phi^2/2 - \phi^6/6$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_24109

open Complex Filter Function Set Topology
open scoped ContDiff

/-! ### Helper Lemmas -/

section Helpers

private lemma abs_pow4_eq (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, show x ^ 4 = (x ^ 2) ^ 2 by ring, sq_abs]

private lemma contDiff_charPhase (Q m : ℝ) :
    ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦
      Complex.exp (Complex.I * (m : ℂ) * ((charCoord Q q).1 : ℂ))) :=
  (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp (contDiff_charCoord Q)))).cexp

private lemma exists_isOpen_contDiffOn_of_contDiffAt {X E : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {x : X} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) :
    ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ ContDiffOn ℝ n f U := by
  have h := (contDiffWithinAt_iff_contDiffOn_nhds (s := Set.univ)
    (by simp : (n : WithTop ℕ∞) ≠ ∞)).mp hf.contDiffWithinAt
  rcases h with ⟨u, hu_mem, hu_cd⟩
  rw [insert_eq_of_mem (mem_univ x), nhdsWithin_univ, mem_nhds_iff] at hu_mem
  rcases hu_mem with ⟨U, hU_sub, hU_open, hxU⟩
  exact ⟨U, hxU, hU_open, hu_cd.mono hU_sub⟩

private lemma isBigO_const_one {E : Type*} [NormedAddCommGroup E] {α : Type*} {l : Filter α}
    (c : E) : (fun _ : α ↦ c) =O[l] fun _ : α ↦ (1 : ℝ) :=
  Asymptotics.isBigO_const_const c one_ne_zero l

private lemma isBigO_ofReal_pow (n : ℕ) :
    (fun ε : ℝ ↦ (ε : ℂ) ^ n) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ n :=
  Asymptotics.isBigO_of_le (𝓝 0) fun ε ↦ by simp

end Helpers

/-! ### 1. Quintic Exotic $\phi^6$ $Q$-Ball PDE and Exact Quintic Soliton -/

section QuinticQBall

/-- Map from the slow envelope `A(θ, θ̄)` to the quintic complex field
`Ψ(t, x) = (10 * a₆) ^ (1 / 4) * ε * A(θ, θ̄) * exp (I * θ)`. -/
def exoticPhi6EnvelopeToField (Q a₆ ε : ℝ) (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (((10 * a₆) ^ (1 / 4 : ℝ) * ε : ℝ) : ℂ) * A (charCoord Q p) *
    Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))

/-- Definitional unfolding of `exoticPhi6EnvelopeToField`. -/
theorem exoticPhi6EnvelopeToField_def (Q a₆ ε : ℝ) (A : ℝ × ℝ → ℂ) :
    exoticPhi6EnvelopeToField Q a₆ ε A = fun p ↦
      (((10 * a₆) ^ (1 / 4 : ℝ) * ε : ℝ) : ℂ) * A (charCoord Q p) *
        Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) := by rfl

/-- Pointwise evaluation formula for `exoticPhi6EnvelopeToField`. -/
@[simp]
theorem exoticPhi6EnvelopeToField_apply (Q a₆ ε : ℝ) (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    exoticPhi6EnvelopeToField Q a₆ ε A p =
      (((10 * a₆) ^ (1 / 4 : ℝ) * ε : ℝ) : ℂ) * A (charCoord Q p) *
        Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) := by rfl

/-- Exact algebraic equivalence between the quintic $Q$-ball PDE residual
`(∂^2 + 1) Ψ - Ψ |Ψ|^4` and the characteristic envelope PDE residual
`2 * I * ∂_θ A + ∂_θ^2 A - ∂_{θ̄}^2 A - 10 * a₆ * ε ^ 4 * A |A|^4` whenever `0 ≤ a₆`. -/
theorem kleinGordonOp_exoticPhi6EnvelopeToField_sub (Q a₆ ε : ℝ) (ha₆ : 0 ≤ a₆)
    {A : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hA : ContDiffAt ℝ 2 A (charCoord Q p)) :
    kleinGordonOp (exoticPhi6EnvelopeToField Q a₆ ε A) p -
        exoticPhi6EnvelopeToField Q a₆ ε A p *
          ((‖exoticPhi6EnvelopeToField Q a₆ ε A p‖ ^ 4 : ℝ) : ℂ) =
      (((10 * a₆) ^ (1 / 4 : ℝ) * ε : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) *
        (2 * Complex.I * partialFst A (charCoord Q p) + waveOp A (charCoord Q p) -
          10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A (charCoord Q p) *
            ((‖A (charCoord Q p)‖ ^ 4 : ℝ) : ℂ)) := by
  obtain ⟨U, hU_mem, hU_open, hU_cd⟩ := exists_isOpen_contDiffOn_of_contDiffAt hA
  let V := charCoord Q ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage (contDiff_charCoord Q (n := 0)).continuous
  let φ : ℝ × ℝ → ℂ := fun q ↦
    A (charCoord Q q) * Complex.exp (Complex.I * ((charCoord Q q).1 : ℂ))
  have hφ_cd : ContDiffOn ℝ 2 φ V :=
    (hU_cd.comp (contDiff_charCoord Q).contDiffOn fun _ hq ↦ hq).mul
      (by simpa using (contDiff_charPhase Q 1).of_le le_top |>.contDiffOn)
  have h_env : exoticPhi6EnvelopeToField Q a₆ ε A =
      fun q ↦ (((10 * a₆) ^ (1 / 4 : ℝ) * ε : ℝ) : ℂ) * φ q :=
    funext fun q ↦ by simp [exoticPhi6EnvelopeToField_apply, φ, mul_assoc]
  have hkg : kleinGordonOp (exoticPhi6EnvelopeToField Q a₆ ε A) p =
      (((10 * a₆) ^ (1 / 4 : ℝ) * ε : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) *
          (2 * Complex.I * partialFst A (charCoord Q p) + waveOp A (charCoord Q p))) := by
    rw [h_env, kleinGordonOp_const_mul hV_open _ hφ_cd hU_mem,
      kleinGordonOp_comp_charCoord_mul_cexp Q hA]
  have hrpow4 : ((10 * a₆) ^ (1 / 4 : ℝ)) ^ 4 = 10 * a₆ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hnorm_exp : ‖Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))‖ = 1 := by simp
  have hnorm4 : ‖exoticPhi6EnvelopeToField Q a₆ ε A p‖ ^ 4 =
      (10 * a₆) * ε ^ 4 * ‖A (charCoord Q p)‖ ^ 4 := by
    rw [exoticPhi6EnvelopeToField_apply, norm_mul, norm_mul, hnorm_exp, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, mul_pow, mul_pow, abs_pow4_eq, abs_pow4_eq, hrpow4]
  rw [hkg, hnorm4, exoticPhi6EnvelopeToField_apply]; push_cast; ring

/-- Equivalence of quintic $Q$-ball PDE solutions: when `0 < a₆` and `ε ≠ 0`,
`Ψ = exoticPhi6EnvelopeToField Q a₆ ε A` solves `(∂^2 + 1) Ψ = Ψ |Ψ|^4` at `p` iff `A` solves
the exotic $\phi^6$ RG equation `2 * I * ∂_θ A + □A = 10 * a₆ * ε ^ 4 * A |A|^4` at
`charCoord Q p`. -/
theorem kleinGordonOp_exoticPhi6EnvelopeToField_eq_iff {Q a₆ ε : ℝ} (ha₆ : 0 < a₆) (hε : ε ≠ 0)
    {A : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hA : ContDiffAt ℝ 2 A (charCoord Q p)) :
    kleinGordonOp (exoticPhi6EnvelopeToField Q a₆ ε A) p =
        exoticPhi6EnvelopeToField Q a₆ ε A p *
          ((‖exoticPhi6EnvelopeToField Q a₆ ε A p‖ ^ 4 : ℝ) : ℂ) ↔
      2 * Complex.I * partialFst A (charCoord Q p) + waveOp A (charCoord Q p) =
        10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A (charCoord Q p) *
          ((‖A (charCoord Q p)‖ ^ 4 : ℝ) : ℂ) := by
  have hrpow_pos : 0 < (10 * a₆) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hc_ne : (((10 * a₆) ^ (1 / 4 : ℝ) * ε : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast mul_ne_zero hrpow_pos.ne' hε) (Complex.exp_ne_zero _)
  rw [← sub_eq_zero, kleinGordonOp_exoticPhi6EnvelopeToField_sub Q a₆ ε ha₆.le hA, mul_eq_zero,
    or_iff_right hc_ne, sub_eq_zero]

/-- Specialization to the canonical exotic $\phi^6$ model `V(φ) = φ ^ 2 / 2 - φ ^ 6 / 6`
(`a₆ = 1`): `(∂^2 + 1) Ψ = Ψ |Ψ|^4` iff `2 * I * ∂_θ A + □A = 10 * ε ^ 4 * A |A|^4`. -/
theorem kleinGordonOp_exoticPhi6Model_eq_iff {Q ε : ℝ} (hε : ε ≠ 0) {A : ℝ × ℝ → ℂ}
    {p : ℝ × ℝ} (hA : ContDiffAt ℝ 2 A (charCoord Q p)) :
    kleinGordonOp (exoticPhi6EnvelopeToField Q 1 ε A) p =
        exoticPhi6EnvelopeToField Q 1 ε A p *
          ((‖exoticPhi6EnvelopeToField Q 1 ε A p‖ ^ 4 : ℝ) : ℂ) ↔
      2 * Complex.I * partialFst A (charCoord Q p) + waveOp A (charCoord Q p) =
        10 * (ε : ℂ) ^ 4 * A (charCoord Q p) * ((‖A (charCoord Q p)‖ ^ 4 : ℝ) : ℂ) := by
  simpa using kleinGordonOp_exoticPhi6EnvelopeToField_eq_iff zero_lt_one hε hA

/-- Exact quintic $Q$-ball soliton solving `(∂^2 + 1) Ψ = Ψ |Ψ|^4` for `|lam| ≤ 1`:
`exoticPhi6QBall lam (t, x) = ((3 * lam ^ 2) ^ (1 / 4) / √(cosh (2 * lam * x))) *`
`exp (I * qBallFreq lam * t)`. -/
def exoticPhi6QBall (lam : ℝ) (p : ℝ × ℝ) : ℂ :=
  (((3 * lam ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt (Real.cosh (2 * lam * p.2)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((qBallFreq lam * p.1 : ℝ) : ℂ))

/-- Definitional unfolding of `exoticPhi6QBall`. -/
theorem exoticPhi6QBall_def (lam : ℝ) :
    exoticPhi6QBall lam = fun p : ℝ × ℝ ↦
      (((3 * lam ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt (Real.cosh (2 * lam * p.2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((qBallFreq lam * p.1 : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation formula for `exoticPhi6QBall`. -/
@[simp]
theorem exoticPhi6QBall_apply (lam : ℝ) (p : ℝ × ℝ) :
    exoticPhi6QBall lam p =
      (((3 * lam ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt (Real.cosh (2 * lam * p.2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((qBallFreq lam * p.1 : ℝ) : ℂ)) := by rfl

/-- Vanishing of `exoticPhi6QBall` at `lam = 0`. -/
theorem exoticPhi6QBall_zero (p : ℝ × ℝ) : exoticPhi6QBall 0 p = 0 := by
  simp [exoticPhi6QBall_apply]

/-- Exact modulus of `exoticPhi6QBall lam p`. -/
theorem norm_exoticPhi6QBall (lam : ℝ) (p : ℝ × ℝ) :
    ‖exoticPhi6QBall lam p‖ =
      (3 * lam ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt (Real.cosh (2 * lam * p.2)) := by
  have hnorm_exp : ‖Complex.exp (Complex.I * ((qBallFreq lam * p.1 : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  have hnonneg : 0 ≤ (3 * lam ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt (Real.cosh (2 * lam * p.2)) :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) (Real.sqrt_nonneg _)
  rw [exoticPhi6QBall_apply, norm_mul, hnorm_exp, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hnonneg]

/-- Exact fourth power of the modulus of `exoticPhi6QBall lam p`. -/
theorem norm_exoticPhi6QBall_pow_four (lam : ℝ) (p : ℝ × ℝ) :
    ‖exoticPhi6QBall lam p‖ ^ 4 = 3 * lam ^ 2 / Real.cosh (2 * lam * p.2) ^ 2 := by
  have hrpow4 : ((3 * lam ^ 2) ^ (1 / 4 : ℝ)) ^ 4 = 3 * lam ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsq : Real.sqrt (Real.cosh (2 * lam * p.2)) ^ 4 = Real.cosh (2 * lam * p.2) ^ 2 := by
    rw [show Real.sqrt (Real.cosh (2 * lam * p.2)) ^ 4 =
        (Real.sqrt (Real.cosh (2 * lam * p.2)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Real.cosh_pos _).le]
  rw [norm_exoticPhi6QBall, div_pow, hrpow4, hsq]

/-- Global `ContDiff ℝ ⊤` regularity of `exoticPhi6QBall lam` on `ℝ × ℝ`. -/
theorem contDiff_exoticPhi6QBall (lam : ℝ) : ContDiff ℝ ⊤ (exoticPhi6QBall lam) := by
  rw [exoticPhi6QBall_def]
  have hcosh : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.cosh (2 * lam * p.2)) :=
    (contDiff_const.mul contDiff_snd).cosh
  have hsqrt : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ Real.sqrt (Real.cosh (2 * lam * p.2))) :=
    hcosh.sqrt fun p ↦ (Real.cosh_pos _).ne'
  have hamp : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      (((3 * lam ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt (Real.cosh (2 * lam * p.2)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.div hsqrt fun p ↦ (Real.sqrt_pos.mpr (Real.cosh_pos _)).ne')
  have hphase : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * ((qBallFreq lam * p.1 : ℝ) : ℂ))) :=
    (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst))).cexp
  exact hamp.mul hphase

private lemma hasDerivAt_exoticPhi6_fst (lam : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ exoticPhi6QBall lam (t, p.2))
      (Complex.I * (qBallFreq lam : ℂ) * exoticPhi6QBall lam p) p.1 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * ((qBallFreq lam * t : ℝ) : ℂ))
      (Complex.I * (qBallFreq lam : ℂ)) p.1 := by
    have h1 := ((hasDerivAt_id p.1).const_mul (qBallFreq lam)).ofReal_comp.const_mul Complex.I
    simpa [mul_one] using h1
  have hfun : (fun t : ℝ ↦ exoticPhi6QBall lam (t, p.2)) = fun t : ℝ ↦
      (((3 * lam ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt (Real.cosh (2 * lam * p.2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((qBallFreq lam * t : ℝ) : ℂ)) :=
    funext fun t ↦ exoticPhi6QBall_apply lam (t, p.2)
  rw [hfun]
  convert hlin.cexp.const_mul _ using 1
  rw [exoticPhi6QBall_apply]; ring

private lemma hasDerivAt_inv_sqrt_cosh (lam x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Real.sqrt (Real.cosh (2 * lam * y)))⁻¹)
      (-(lam * Real.tanh (2 * lam * x)) * (Real.sqrt (Real.cosh (2 * lam * x)))⁻¹) x := by
  have hc_pos : 0 < Real.cosh (2 * lam * x) := Real.cosh_pos _
  have hs_pos : 0 < Real.sqrt (Real.cosh (2 * lam * x)) := Real.sqrt_pos.mpr hc_pos
  have hc : HasDerivAt (fun y : ℝ ↦ Real.cosh (2 * lam * y))
      (Real.sinh (2 * lam * x) * (2 * lam)) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_cosh (2 * lam * x)).comp x ((hasDerivAt_id x).const_mul (2 * lam))
  have hs : HasDerivAt (fun y : ℝ ↦ Real.sqrt (Real.cosh (2 * lam * y)))
      (Real.sinh (2 * lam * x) * (2 * lam) / (2 * Real.sqrt (Real.cosh (2 * lam * x)))) x :=
    hc.sqrt hc_pos.ne'
  refine (hs.inv hs_pos.ne').congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hs_pos.ne', hc_pos.ne']
  rw [Real.sq_sqrt hc_pos.le]

private lemma hasDerivAt_exoticPhi6_snd (lam : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun y : ℝ ↦ exoticPhi6QBall lam (p.1, y))
      (-((lam * Real.tanh (2 * lam * p.2) : ℝ) : ℂ) * exoticPhi6QBall lam p) p.2 := by
  have hamp : HasDerivAt
      (fun y : ℝ ↦ (3 * lam ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt (Real.cosh (2 * lam * y)))
      (-(lam * Real.tanh (2 * lam * p.2)) *
        ((3 * lam ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt (Real.cosh (2 * lam * p.2)))) p.2 := by
    have h := (hasDerivAt_inv_sqrt_cosh lam p.2).const_mul ((3 * lam ^ 2) ^ (1 / 4 : ℝ))
    simp_rw [← div_eq_mul_inv] at h
    refine h.congr_deriv ?_; ring
  have hfun : (fun y : ℝ ↦ exoticPhi6QBall lam (p.1, y)) = fun y : ℝ ↦
      (((3 * lam ^ 2) ^ (1 / 4 : ℝ) / Real.sqrt (Real.cosh (2 * lam * y)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((qBallFreq lam * p.1 : ℝ) : ℂ)) :=
    funext fun y ↦ exoticPhi6QBall_apply lam (p.1, y)
  rw [hfun]
  convert hamp.ofReal_comp.mul_const (Complex.exp (Complex.I * ((qBallFreq lam * p.1 : ℝ) : ℂ)))
    using 1
  rw [exoticPhi6QBall_apply]; push_cast; ring

/-- Exact quintic $Q$-ball PDE solution for `exoticPhi6QBall lam` whenever `|lam| ≤ 1`:
`(∂^2 + 1) Ψ = Ψ * |Ψ|^4` identically on `ℝ × ℝ`. -/
theorem kleinGordonOp_exoticPhi6QBall {lam : ℝ} (h : |lam| ≤ 1) (p : ℝ × ℝ) :
    kleinGordonOp (exoticPhi6QBall lam) p =
      exoticPhi6QBall lam p * ((‖exoticPhi6QBall lam p‖ ^ 4 : ℝ) : ℂ) := by
  have h11 : partialFst (partialFst (exoticPhi6QBall lam)) p =
      -((qBallFreq lam : ℂ) ^ 2) * exoticPhi6QBall lam p := by
    have hfn : partialFst (exoticPhi6QBall lam) =
        fun q ↦ Complex.I * (qBallFreq lam : ℂ) * exoticPhi6QBall lam q :=
      funext fun q ↦ (hasDerivAt_exoticPhi6_fst lam q).deriv
    rw [hfn, partialFst_def,
      ((hasDerivAt_exoticPhi6_fst lam p).const_mul (Complex.I * (qBallFreq lam : ℂ))).deriv]
    calc Complex.I * (qBallFreq lam : ℂ) * (Complex.I * (qBallFreq lam : ℂ) * exoticPhi6QBall lam p)
        = Complex.I ^ 2 * (qBallFreq lam : ℂ) ^ 2 * exoticPhi6QBall lam p := by ring
      _ = -((qBallFreq lam : ℂ) ^ 2) * exoticPhi6QBall lam p := by rw [Complex.I_sq]; ring
  have h22 : partialSnd (partialSnd (exoticPhi6QBall lam)) p =
      ((lam : ℂ) ^ 2 - ((‖exoticPhi6QBall lam p‖ ^ 4 : ℝ) : ℂ)) * exoticPhi6QBall lam p := by
    have hfn : partialSnd (exoticPhi6QBall lam) =
        fun q ↦ -((lam * Real.tanh (2 * lam * q.2) : ℝ) : ℂ) * exoticPhi6QBall lam q :=
      funext fun q ↦ (hasDerivAt_exoticPhi6_snd lam q).deriv
    have hth : HasDerivAt (fun y : ℝ ↦ lam * Real.tanh (2 * lam * y))
        (2 * lam ^ 2 / Real.cosh (2 * lam * p.2) ^ 2) p.2 := by
      simpa [Function.comp_def] using (((Real.hasDerivAt_tanh (2 * lam * p.2)).comp p.2
        ((hasDerivAt_id p.2).const_mul (2 * lam))).const_mul lam).congr_deriv (by ring)
    have hstep : HasDerivAt
        (fun y : ℝ ↦ -((lam * Real.tanh (2 * lam * y) : ℝ) : ℂ) * exoticPhi6QBall lam (p.1, y))
        (-((2 * lam ^ 2 / Real.cosh (2 * lam * p.2) ^ 2 : ℝ) : ℂ) * exoticPhi6QBall lam p +
          -((lam * Real.tanh (2 * lam * p.2) : ℝ) : ℂ) *
            (-((lam * Real.tanh (2 * lam * p.2) : ℝ) : ℂ) * exoticPhi6QBall lam p)) p.2 :=
      hth.ofReal_comp.neg.fun_mul (hasDerivAt_exoticPhi6_snd lam p)
    rw [hfn, partialSnd_def]
    dsimp only
    rw [hstep.deriv, norm_exoticPhi6QBall_pow_four]
    have hsq_tanh : Real.tanh (2 * lam * p.2) ^ 2 = 1 - 1 / Real.cosh (2 * lam * p.2) ^ 2 := by
      linarith [Real.one_sub_tanh_sq (2 * lam * p.2)]
    have hreal : -(2 * lam ^ 2 / Real.cosh (2 * lam * p.2) ^ 2) +
        (lam * Real.tanh (2 * lam * p.2)) ^ 2 =
        lam ^ 2 - 3 * lam ^ 2 / Real.cosh (2 * lam * p.2) ^ 2 := by
      rw [mul_pow, hsq_tanh]; ring
    have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
    push_cast at hcast ⊢
    linear_combination exoticPhi6QBall lam p * hcast
  have hw : ((qBallFreq lam : ℂ) ^ 2) = 1 - (lam : ℂ) ^ 2 := by
    exact_mod_cast qBallFreq_sq_abs h
  rw [kleinGordonOp_def, waveOp_def, h11, h22, hw]
  ring

end QuinticQBall

/-! ### 2. Intended-Domain Non-Vacuity Witnesses for Cubic-Quartic and Quintic RGPE -/

section StokesWaveWitnesses

private lemma partialFst_stokes (c : ℝ) (θ : ℝ × ℝ) :
    partialFst (fun q : ℝ × ℝ ↦ Complex.exp (-Complex.I * (c : ℂ) * (q.1 : ℂ))) θ =
      -Complex.I * (c : ℂ) * Complex.exp (-Complex.I * (c : ℂ) * (θ.1 : ℂ)) := by
  have hd := (((hasDerivAt_id θ.1).ofReal_comp).const_mul (-Complex.I * (c : ℂ))).cexp
  simpa [partialFst_def, mul_comm, mul_assoc] using hd.deriv

private lemma partialSnd_stokes (c : ℝ) (θ : ℝ × ℝ) :
    partialSnd (fun q : ℝ × ℝ ↦ Complex.exp (-Complex.I * (c : ℂ) * (q.1 : ℂ))) θ = 0 :=
  partialSnd_comp_fst (fun t : ℝ ↦ Complex.exp (-Complex.I * (c : ℂ) * (t : ℂ))) θ

private lemma norm_stokes (c : ℝ) (θ : ℝ × ℝ) :
    ‖Complex.exp (-Complex.I * (c : ℂ) * (θ.1 : ℂ))‖ = 1 := by
  rw [show -Complex.I * (c : ℂ) * (θ.1 : ℂ) = ((-(c * θ.1) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma partialFst_linear_secular (θ : ℝ × ℝ) :
    partialFst (fun q : ℝ × ℝ ↦ -(Complex.I / 2) * (q.1 : ℂ)) θ = -(Complex.I / 2) := by
  have hd := ((hasDerivAt_id θ.1).ofReal_comp).const_mul (-(Complex.I / 2))
  simpa [partialFst_def] using hd.deriv

private lemma partialSnd_linear_secular (θ : ℝ × ℝ) :
    partialSnd (fun q : ℝ × ℝ ↦ -(Complex.I / 2) * (q.1 : ℂ)) θ = 0 :=
  partialSnd_comp_fst (fun t : ℝ ↦ -(Complex.I / 2) * (t : ℂ)) θ

/-- **Non-vacuity Stokes-wave witness for the universal cubic-quartic RG theorems**: with
`S₁(θ, θ̄) = -(I / 2) θ` and the nonlinear frequency-shifted plane wave
`A(ε)(θ, θ̄) = exp (-I * (β * ε ^ 2 / 2) * θ)` (`β = betaCoeff a₃ a₄ ≥ 0`), all hypotheses of
`rgFirstOrder_eq_zero_residual`, `rgSecondOrderElimination`, `rgSecondOrderElimination_isBigO`,
and `kleinGordonOp_rgEnvelopeToField_sub` hold jointly, yielding `rgResidual = O(ε ^ 5)`. -/
theorem rgFirstOrder_stokesWave_witness (Q a₃ a₄ : ℝ) (hβ : 0 ≤ betaCoeff a₃ a₄)
    (θ₀ p : ℝ × ℝ) :
    let β := betaCoeff a₃ a₄
    let S₁ : ℝ × ℝ → ℂ := fun θ ↦ -(Complex.I / 2) * (θ.1 : ℂ)
    let A : ℝ → ℝ × ℝ → ℂ :=
      fun ε θ ↦ Complex.exp (-Complex.I * ((β * ε ^ 2 / 2 : ℝ) : ℂ) * (θ.1 : ℂ))
    IsSecularTerm Q S₁ ∧ (∀ ε θ, ‖A ε θ‖ = 1) ∧
      ((fun ε ↦ partialFst (fun θ ↦ renormBareTrunc Q a₃ a₄ ε S₁ S₁ (A ε) θ p) θ₀) =O[𝓝 (0 : ℝ)]
          (fun ε ↦ ε ^ 4) ∧
        (fun ε ↦ partialSnd (fun θ ↦ renormBareTrunc Q a₃ a₄ ε S₁ S₁ (A ε) θ p) θ₀) =O[𝓝 (0 : ℝ)]
          (fun ε ↦ ε ^ 4)) ∧
      (∀ ε θ, 2 * Complex.I * partialFst (A ε) θ + waveOp (A ε) θ =
        (β : ℂ) * (ε : ℂ) ^ 2 * A ε θ * ((‖A ε θ‖ ^ 2 : ℝ) : ℂ) +
          (β : ℂ) ^ 2 * (ε : ℂ) ^ 4 * A ε θ * ((‖A ε θ‖ ^ 4 : ℝ) : ℂ) *
            ((2 * partialFst S₁ θ + starRingEnd ℂ (partialFst S₁ θ)) * partialFst S₁ θ -
              (2 * partialSnd S₁ θ + starRingEnd ℂ (partialSnd S₁ θ)) * partialSnd S₁ θ)) ∧
      (fun ε ↦ 2 * Complex.I * partialFst (A ε) θ₀ + waveOp (A ε) θ₀ -
        (β : ℂ) * (ε : ℂ) ^ 2 * A ε θ₀ * ((‖A ε θ₀‖ ^ 2 : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)]
        (fun ε ↦ ε ^ 4) ∧
      (fun ε ↦ rgResidual (rgEnvelopeToField Q β ε (A ε)) p) =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 5) := by
  dsimp only
  let β := betaCoeff a₃ a₄
  let S₁ : ℝ × ℝ → ℂ := fun θ ↦ -(Complex.I / 2) * (θ.1 : ℂ)
  let A : ℝ → ℝ × ℝ → ℂ :=
    fun ε θ ↦ Complex.exp (-Complex.I * ((β * ε ^ 2 / 2 : ℝ) : ℂ) * (θ.1 : ℂ))
  have hsec : IsSecularTerm Q S₁ := secularTerm_linear_witness Q
  have hS₁_cd : ContDiff ℝ 2 S₁ :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).of_le le_top
  have hA_cd : ∀ ε, ContDiff ℝ 2 (A ε) := fun ε ↦
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).cexp.of_le le_top
  have hnorm : ∀ ε θ, ‖A ε θ‖ = 1 := fun ε θ ↦ norm_stokes _ θ
  have hRG₁ : ∀ ε θ, partialFst (A ε) θ =
      (β : ℂ) * (ε : ℂ) ^ 2 * A ε θ * ((‖A ε θ‖ ^ 2 : ℝ) : ℂ) * partialFst S₁ θ := by
    intro ε θ
    dsimp only [A]
    rw [partialFst_stokes, norm_stokes, partialFst_linear_secular]
    push_cast; ring
  have hRG₂ : ∀ ε θ, partialSnd (A ε) θ =
      (β : ℂ) * (ε : ℂ) ^ 2 * A ε θ * ((‖A ε θ‖ ^ 2 : ℝ) : ℂ) * partialSnd S₁ θ := by
    intro ε θ
    dsimp only [A]
    rw [partialSnd_stokes, partialSnd_linear_secular]
    ring
  have hA_bound : (fun ε ↦ A ε θ₀) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    Asymptotics.isBigO_of_le (𝓝 0) fun ε ↦ by simp [hnorm ε θ₀]
  have hA_bound_p : (fun ε ↦ A ε (charCoord Q p)) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    Asymptotics.isBigO_of_le (𝓝 0) fun ε ↦ by simp [hnorm ε (charCoord Q p)]
  have h1st := rgFirstOrder_eq_zero_residual Q a₃ a₄ S₁ S₁ θ₀ p A (fun _ ↦ 0) (fun _ ↦ 0)
    (Eventually.of_forall fun ε ↦ (hA_cd ε).of_le (by norm_num) |>.contDiffAt)
    (hS₁_cd.of_le (by norm_num) |>.contDiffAt)
    (Eventually.of_forall fun ε ↦ by simpa using hRG₁ ε θ₀)
    (Eventually.of_forall fun ε ↦ by simpa using hRG₂ ε θ₀)
    hA_bound (Asymptotics.isBigO_zero _ _) (Asymptotics.isBigO_zero _ _)
  have h2nd : ∀ ε θ, 2 * Complex.I * partialFst (A ε) θ + waveOp (A ε) θ =
      (β : ℂ) * (ε : ℂ) ^ 2 * A ε θ * ((‖A ε θ‖ ^ 2 : ℝ) : ℂ) +
        (β : ℂ) ^ 2 * (ε : ℂ) ^ 4 * A ε θ * ((‖A ε θ‖ ^ 4 : ℝ) : ℂ) *
          ((2 * partialFst S₁ θ + starRingEnd ℂ (partialFst S₁ θ)) * partialFst S₁ θ -
            (2 * partialSnd S₁ θ + starRingEnd ℂ (partialSnd S₁ θ)) * partialSnd S₁ θ) :=
    fun ε θ ↦ rgSecondOrderElimination Q β ε (hA_cd ε) hS₁_cd hsec (hRG₁ ε) (hRG₂ ε) θ
  have h2nd_O := rgSecondOrderElimination_isBigO Q β S₁ hS₁_cd hsec A θ₀
    (Eventually.of_forall hA_cd) (Eventually.of_forall hRG₁) (Eventually.of_forall hRG₂) hA_bound
  have h2nd_p := rgSecondOrderElimination_isBigO Q β S₁ hS₁_cd hsec A (charCoord Q p)
    (Eventually.of_forall hA_cd) (Eventually.of_forall hRG₁) (Eventually.of_forall hRG₂) hA_bound_p
  have hpre : (fun ε : ℝ ↦ ((Real.sqrt (β / 2) * ε : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε :=
    (((isBigO_ofReal_pow 1).const_mul_left (Real.sqrt (β / 2) : ℂ)).mul
      (isBigO_const_one (Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))))).congr
      (fun _ ↦ by push_cast; ring) (fun _ ↦ by simp)
  have hres : (fun ε ↦ rgResidual (rgEnvelopeToField Q β ε (A ε)) p) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 5 := by
    have heq : ∀ ε : ℝ, rgResidual (rgEnvelopeToField Q β ε (A ε)) p =
        ((Real.sqrt (β / 2) * ε : ℝ) : ℂ) * Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) *
          (2 * Complex.I * partialFst (A ε) (charCoord Q p) + waveOp (A ε) (charCoord Q p) -
            (β : ℂ) * (ε : ℂ) ^ 2 * A ε (charCoord Q p) *
              ((‖A ε (charCoord Q p)‖ ^ 2 : ℝ) : ℂ)) := fun ε ↦ by
      rw [rgResidual_def]
      exact kleinGordonOp_rgEnvelopeToField_sub Q β ε hβ ((hA_cd ε).contDiffAt)
    rw [funext heq]
    exact (hpre.mul h2nd_p).congr_right fun ε ↦ by ring
  exact ⟨hsec, hnorm, h1st, h2nd, h2nd_O, hres⟩

/-- **Non-vacuity Stokes-wave witness for the exotic $\phi^6$ RG theorems**: with
`S₁(θ, θ̄) = -(I / 2) θ` and `A₆(ε)(θ, θ̄) = exp (-I * (5 * a₆ * ε ^ 4) * θ)` (`0 < a₆`), all
hypotheses of `exoticPhi6RGFirstOrder_eq_zero_residual`, `exoticPhi6RGSecondOrderElimination`,
`exoticPhi6RGSecondOrderElimination_isBigO`, and `kleinGordonOp_exoticPhi6EnvelopeToField_sub` hold
jointly, giving a non-vanishing field (for `ε ≠ 0`) with quintic PDE residual `O(ε ^ 9)`. -/
theorem exoticPhi6RG_stokesWave_witness (Q a₆ : ℝ) (ha₆ : 0 < a₆) (θ₀ p : ℝ × ℝ) :
    let S₁ : ℝ × ℝ → ℂ := fun θ ↦ -(Complex.I / 2) * (θ.1 : ℂ)
    let A₆ : ℝ → ℝ × ℝ → ℂ :=
      fun ε θ ↦ Complex.exp (-Complex.I * ((5 * a₆ * ε ^ 4 : ℝ) : ℂ) * (θ.1 : ℂ))
    IsSecularTerm Q S₁ ∧ (∀ ε θ, ‖A₆ ε θ‖ = 1) ∧
      (∀ {ε : ℝ}, ε ≠ 0 → exoticPhi6EnvelopeToField Q a₆ ε (A₆ ε) p ≠ 0) ∧
      ((fun ε ↦ partialFst (fun θ ↦ exoticPhi6RenormBareTrunc Q a₆ ε S₁ S₁ (A₆ ε) θ p) θ₀)
          =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 9) ∧
        (fun ε ↦ partialSnd (fun θ ↦ exoticPhi6RenormBareTrunc Q a₆ ε S₁ S₁ (A₆ ε) θ p) θ₀)
          =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 9)) ∧
      (∀ ε θ, 2 * Complex.I * partialFst (A₆ ε) θ + waveOp (A₆ ε) θ =
        10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A₆ ε θ * ((‖A₆ ε θ‖ ^ 4 : ℝ) : ℂ) +
          (10 * (a₆ : ℂ)) ^ 2 * (ε : ℂ) ^ 8 * A₆ ε θ * ((‖A₆ ε θ‖ ^ 8 : ℝ) : ℂ) *
            ((3 * partialFst S₁ θ + 2 * starRingEnd ℂ (partialFst S₁ θ)) * partialFst S₁ θ -
              (3 * partialSnd S₁ θ + 2 * starRingEnd ℂ (partialSnd S₁ θ)) * partialSnd S₁ θ)) ∧
      (fun ε ↦ 2 * Complex.I * partialFst (A₆ ε) θ₀ + waveOp (A₆ ε) θ₀ -
        10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A₆ ε θ₀ * ((‖A₆ ε θ₀‖ ^ 4 : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)]
        (fun ε ↦ ε ^ 8) ∧
      (fun ε ↦ kleinGordonOp (exoticPhi6EnvelopeToField Q a₆ ε (A₆ ε)) p -
        exoticPhi6EnvelopeToField Q a₆ ε (A₆ ε) p *
          ((‖exoticPhi6EnvelopeToField Q a₆ ε (A₆ ε) p‖ ^ 4 : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)]
        (fun ε ↦ ε ^ 9) := by
  dsimp only
  let S₁ : ℝ × ℝ → ℂ := fun θ ↦ -(Complex.I / 2) * (θ.1 : ℂ)
  let A₆ : ℝ → ℝ × ℝ → ℂ :=
    fun ε θ ↦ Complex.exp (-Complex.I * ((5 * a₆ * ε ^ 4 : ℝ) : ℂ) * (θ.1 : ℂ))
  have hsec : IsSecularTerm Q S₁ := secularTerm_linear_witness Q
  have hS₁_cd : ContDiff ℝ 2 S₁ :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).of_le le_top
  have hA_cd : ∀ ε, ContDiff ℝ 2 (A₆ ε) := fun ε ↦
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).cexp.of_le le_top
  have hnorm : ∀ ε θ, ‖A₆ ε θ‖ = 1 := fun ε θ ↦ norm_stokes _ θ
  have hne0 : ∀ {ε : ℝ}, ε ≠ 0 → exoticPhi6EnvelopeToField Q a₆ ε (A₆ ε) p ≠ 0 := by
    intro ε hε
    rw [exoticPhi6EnvelopeToField_apply]
    have hrpow : 0 < (10 * a₆) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast mul_ne_zero hrpow.ne' hε)
      (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have hRG₁ : ∀ ε θ, partialFst (A₆ ε) θ =
      10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A₆ ε θ * ((‖A₆ ε θ‖ ^ 4 : ℝ) : ℂ) * partialFst S₁ θ := by
    intro ε θ
    dsimp only [A₆]
    rw [partialFst_stokes, norm_stokes, partialFst_linear_secular]
    push_cast; ring
  have hRG₂ : ∀ ε θ, partialSnd (A₆ ε) θ =
      10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A₆ ε θ * ((‖A₆ ε θ‖ ^ 4 : ℝ) : ℂ) * partialSnd S₁ θ := by
    intro ε θ
    dsimp only [A₆]
    rw [partialSnd_stokes, partialSnd_linear_secular]
    ring
  have hA_bound : (fun ε ↦ A₆ ε θ₀) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    Asymptotics.isBigO_of_le (𝓝 0) fun ε ↦ by simp [hnorm ε θ₀]
  have hA_bound_p : (fun ε ↦ A₆ ε (charCoord Q p)) =O[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) :=
    Asymptotics.isBigO_of_le (𝓝 0) fun ε ↦ by simp [hnorm ε (charCoord Q p)]
  have h1st := exoticPhi6RGFirstOrder_eq_zero_residual Q a₆ S₁ S₁ θ₀ p A₆ (fun _ ↦ 0) (fun _ ↦ 0)
    (Eventually.of_forall fun ε ↦ (hA_cd ε).of_le (by norm_num) |>.contDiffAt)
    (hS₁_cd.of_le (by norm_num) |>.contDiffAt)
    (Eventually.of_forall fun ε ↦ by simpa using hRG₁ ε θ₀)
    (Eventually.of_forall fun ε ↦ by simpa using hRG₂ ε θ₀)
    hA_bound (Asymptotics.isBigO_zero _ _) (Asymptotics.isBigO_zero _ _)
  have h2nd : ∀ ε θ, 2 * Complex.I * partialFst (A₆ ε) θ + waveOp (A₆ ε) θ =
      10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A₆ ε θ * ((‖A₆ ε θ‖ ^ 4 : ℝ) : ℂ) +
        (10 * (a₆ : ℂ)) ^ 2 * (ε : ℂ) ^ 8 * A₆ ε θ * ((‖A₆ ε θ‖ ^ 8 : ℝ) : ℂ) *
          ((3 * partialFst S₁ θ + 2 * starRingEnd ℂ (partialFst S₁ θ)) * partialFst S₁ θ -
            (3 * partialSnd S₁ θ + 2 * starRingEnd ℂ (partialSnd S₁ θ)) * partialSnd S₁ θ) :=
    fun ε θ ↦ exoticPhi6RGSecondOrderElimination Q a₆ ε (hA_cd ε) hS₁_cd hsec (hRG₁ ε) (hRG₂ ε) θ
  have h2nd_O := exoticPhi6RGSecondOrderElimination_isBigO Q a₆ S₁ hS₁_cd hsec A₆ θ₀
    (Eventually.of_forall hA_cd) (Eventually.of_forall hRG₁) (Eventually.of_forall hRG₂) hA_bound
  have h2nd_p := exoticPhi6RGSecondOrderElimination_isBigO Q a₆ S₁ hS₁_cd hsec A₆ (charCoord Q p)
    (Eventually.of_forall hA_cd) (Eventually.of_forall hRG₁) (Eventually.of_forall hRG₂) hA_bound_p
  have hpre : (fun ε : ℝ ↦ (((10 * a₆) ^ (1 / 4 : ℝ) * ε : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε :=
    (((isBigO_ofReal_pow 1).const_mul_left (((10 * a₆) ^ (1 / 4 : ℝ) : ℝ) : ℂ)).mul
      (isBigO_const_one (Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ))))).congr
      (fun _ ↦ by push_cast; ring) (fun _ ↦ by simp)
  have hres : (fun ε ↦ kleinGordonOp (exoticPhi6EnvelopeToField Q a₆ ε (A₆ ε)) p -
      exoticPhi6EnvelopeToField Q a₆ ε (A₆ ε) p *
        ((‖exoticPhi6EnvelopeToField Q a₆ ε (A₆ ε) p‖ ^ 4 : ℝ) : ℂ)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 9 := by
    have heq : ∀ ε : ℝ, kleinGordonOp (exoticPhi6EnvelopeToField Q a₆ ε (A₆ ε)) p -
        exoticPhi6EnvelopeToField Q a₆ ε (A₆ ε) p *
          ((‖exoticPhi6EnvelopeToField Q a₆ ε (A₆ ε) p‖ ^ 4 : ℝ) : ℂ) =
        (((10 * a₆) ^ (1 / 4 : ℝ) * ε : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((charCoord Q p).1 : ℂ)) *
          (2 * Complex.I * partialFst (A₆ ε) (charCoord Q p) + waveOp (A₆ ε) (charCoord Q p) -
            10 * (a₆ : ℂ) * (ε : ℂ) ^ 4 * A₆ ε (charCoord Q p) *
              ((‖A₆ ε (charCoord Q p)‖ ^ 4 : ℝ) : ℂ)) := fun ε ↦
      kleinGordonOp_exoticPhi6EnvelopeToField_sub Q a₆ ε ha₆.le ((hA_cd ε).contDiffAt)
    rw [funext heq]
    exact (hpre.mul h2nd_p).congr_right fun ε ↦ by ring
  exact ⟨hsec, hnorm, hne0, h1st, h2nd, h2nd_O, hres⟩

end StokesWaveWitnesses

end Papers.arxiv_2410_24109
