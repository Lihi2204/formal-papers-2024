module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Monteverdi, Elizabeth
   Winstanley, "Some addition theorems for spin-weighted spherical harmonics", arXiv:2410.23201
   (v1), https://arxiv.org/abs/2410.23201v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23201.WignerD

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spin-Raising and Spin-Lowering Operators for Spin-Weighted Spherical Harmonics

Formalizes the spin-raising operator `edth` ($\eth_s$) and spin-lowering operator `edthBar`
($\overline{\eth}_s$), coordinate derivatives and regularity of `swsh`
(${}_s Y_\ell^m(\theta, \phi)$), the Wigner small-$d$ derivative ladder relations, the raising and
lowering identities for `swsh`, the inversion formulas expressing $\partial_\theta$ and
$\partial_\phi$ in terms of `edth` and `edthBar`, their global smooth extensions across the poles
$\sin \theta = 0$, and the spin-weighted spherical harmonic differential equation, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2410_23201.edth`, `Papers.arxiv_2410_23201.edthBar`.
* `Papers.arxiv_2410_23201.hasDerivAt_swsh_phi`, `Papers.arxiv_2410_23201.deriv_phi_swsh`,
  `Papers.arxiv_2410_23201.hasDerivAt_swsh_theta`, `Papers.arxiv_2410_23201.deriv_theta_swsh`,
  `Papers.arxiv_2410_23201.deriv_star_swsh_theta`,
  `Papers.arxiv_2410_23201.deriv_star_swsh_phi`.
* `Papers.arxiv_2410_23201.deriv_wignerSmallD_raise`,
  `Papers.arxiv_2410_23201.deriv_wignerSmallD_lower`.
* `Papers.arxiv_2410_23201.edth_swsh`, `Papers.arxiv_2410_23201.edthBar_swsh`.
* `Papers.arxiv_2410_23201.deriv_theta_eq_edth`, `Papers.arxiv_2410_23201.deriv_phi_eq_edth`,
  `Papers.arxiv_2410_23201.deriv_theta_swsh_eq_ladder`,
  `Papers.arxiv_2410_23201.mul_swsh_eq_ladder`.
* `Papers.arxiv_2410_23201.swsh_differential_equation`.

## Source correspondence

* `swsh.tex` (`arXiv:2410.23201v1`, Sections III–IV):
  - `\label{def:edth}` (Definition 2, eqs. `(3.4a)`–`(3.4b)`): `edth`, `edthBar`.
  - Remark after `\label{def:edth}`: primed operators `${}_{s'}\eth'$` and
    `${}_{s'}\overline{\eth}'$` are `edth s'` and `edthBar s'` evaluated at $(\theta', \phi')$.
  - `\label{thm:raiselower}` (Proposition 3, eqs. `(3.5a)`–`(3.5b)`): `edth_swsh`, `edthBar_swsh`.
  - Lemma 4 (eqs. `(3.6a)`–`(3.6b)`): `deriv_theta_eq_edth`, `deriv_phi_eq_edth`,
    `deriv_theta_swsh_eq_edth`, `deriv_phi_swsh_eq_edth`, plus global extensions
    `deriv_theta_swsh_eq_ladder` and `mul_swsh_eq_ladder`.
  - Section IV Remark (`\label{eq:de}`, eq. `(4.2)`): `swsh_differential_equation` and
    `deriv_phi_swsh`.

## Formalization Notes

* In Section IV Remark (`\label{eq:de}`, eq. `(4.2)`), the Sturm–Liouville eigenvalue on the
  right-hand side is $-\ell(\ell + 1)$ rather than $+\ell(\ell + 1)$; `swsh_differential_equation`
  proves the $-\ell(\ell + 1)$ identity, and `erratum_eq_de_counterexample` (`Errata.lean`) refutes
  the $+\ell(\ell + 1)$ statement.
-/

noncomputable section

open scoped Real Topology

namespace Papers.arxiv_2410_23201

public section

-- ## Spin-raising and spin-lowering operators (edth and edthBar)

/-- Spin-raising operator ${}_s\eth$ acting on a spin-$s$ function $f(\theta, \phi)$ by
$-(\partial_\theta f + (i / \sin \theta) \partial_\phi f - s \cot \theta \, f)$.
The primed operator ${}_{s'}\eth'$ acting on the second coordinates $(\theta', \phi')$ is
`edth s'` evaluated at $(\theta', \phi')$. -/
def edth (s : SpinHalfInt) (f : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  -(deriv (fun t ↦ f t φ) θ +
    (Complex.I / (Real.sin θ : ℂ)) * deriv (fun p ↦ f θ p) φ -
    (s : ℂ) * (Real.cot θ : ℂ) * f θ φ)

lemma edth_def (s : SpinHalfInt) (f : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    edth s f θ φ =
      -(deriv (fun t ↦ f t φ) θ +
        (Complex.I / (Real.sin θ : ℂ)) * deriv (fun p ↦ f θ p) φ -
        (s : ℂ) * (Real.cot θ : ℂ) * f θ φ) := by rfl

/-- Spin-lowering operator ${}_s\overline{\eth}$ acting on a spin-$s$ function $f(\theta, \phi)$
by $-(\partial_\theta f - (i / \sin \theta) \partial_\phi f + s \cot \theta \, f)$.
The primed operator ${}_{s'}\overline{\eth}'$ acting on the second coordinates $(\theta', \phi')$
is `edthBar s'` evaluated at $(\theta', \phi')$. -/
def edthBar (s : SpinHalfInt) (f : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  -(deriv (fun t ↦ f t φ) θ -
    (Complex.I / (Real.sin θ : ℂ)) * deriv (fun p ↦ f θ p) φ +
    (s : ℂ) * (Real.cot θ : ℂ) * f θ φ)

lemma edthBar_def (s : SpinHalfInt) (f : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    edthBar s f θ φ =
      -(deriv (fun t ↦ f t φ) θ -
        (Complex.I / (Real.sin θ : ℂ)) * deriv (fun p ↦ f θ p) φ +
        (s : ℂ) * (Real.cot θ : ℂ) * f θ φ) := by rfl

-- ## Differentiability and coordinate derivatives of `wignerSmallD` and `swsh`

/-- `wignerSmallD ℓ m negS` is differentiable everywhere on `ℝ`. -/
theorem differentiableAt_wignerSmallD (ℓ m negS : SpinHalfInt) (θ : ℝ) :
    DifferentiableAt ℝ (wignerSmallD ℓ m negS) θ :=
  ((contDiff_wignerSmallD ℓ m negS).differentiable (by simp)).differentiableAt

/-- The derivative `deriv (wignerSmallD ℓ m negS)` is continuous on `ℝ`. -/
theorem continuous_deriv_wignerSmallD (ℓ m negS : SpinHalfInt) :
    Continuous (fun θ ↦ deriv (wignerSmallD ℓ m negS) θ) :=
  (contDiff_wignerSmallD ℓ m negS).continuous_deriv (by simp)

/-- Azimuthal derivative relation `HasDerivAt` for `swsh s ℓ m θ` at `φ`. -/
theorem hasDerivAt_swsh_phi (s ℓ m : SpinHalfInt) (θ φ : ℝ) :
    HasDerivAt (fun p ↦ swsh s ℓ m θ p) (Complex.I * (m : ℂ) * swsh s ℓ m θ φ) φ := by
  have hfn : (fun p : ℝ ↦ swsh s ℓ m θ p) = fun p : ℝ ↦
      negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        (wignerSmallD ℓ m (-s) θ : ℂ) * Complex.exp (Complex.I * (m : ℝ) * (p : ℂ)) := by
    ext p
    rw [swsh_eq_mul_wignerSmallD]
    ring
  rw [hfn]
  have hlin : HasDerivAt (fun z : ℂ ↦ Complex.I * (m : ℝ) * z) (Complex.I * (m : ℝ) * 1)
      (φ : ℂ) :=
    (hasDerivAt_id (φ : ℂ)).const_mul (Complex.I * (m : ℝ))
  have hexp : HasDerivAt (fun p : ℝ ↦ Complex.exp (Complex.I * (m : ℝ) * (p : ℂ)))
      (Complex.exp (Complex.I * (m : ℝ) * (φ : ℂ)) * (Complex.I * (m : ℝ) * 1)) φ :=
    ((Complex.hasDerivAt_exp (Complex.I * (m : ℝ) * (φ : ℂ))).comp (φ : ℂ) hlin).comp_ofReal
  refine (hexp.const_mul
    (negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
      (wignerSmallD ℓ m (-s) θ : ℂ))).congr_deriv ?_
  rw [swsh_eq_mul_wignerSmallD]
  ring

/-- Azimuthal partial derivative $\partial_\phi \, {}_s Y_\ell^m(\theta, \phi) =
i m \, {}_s Y_\ell^m(\theta, \phi)$. -/
theorem deriv_phi_swsh (s ℓ m : SpinHalfInt) (θ φ : ℝ) :
    deriv (fun p ↦ swsh s ℓ m θ p) φ = Complex.I * (m : ℂ) * swsh s ℓ m θ φ :=
  (hasDerivAt_swsh_phi s ℓ m θ φ).deriv

/-- Polar derivative relation `HasDerivAt` for `fun t ↦ swsh s ℓ m t φ` at `θ`. -/
theorem hasDerivAt_swsh_theta (s ℓ m : SpinHalfInt) (θ φ : ℝ) :
    HasDerivAt (fun t ↦ swsh s ℓ m t φ)
      (negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        Complex.exp (Complex.I * (m : ℝ) * φ) *
        ((deriv (wignerSmallD ℓ m (-s)) θ : ℝ) : ℂ)) θ := by
  have hfn : (fun t ↦ swsh s ℓ m t φ) = fun t ↦
      negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        Complex.exp (Complex.I * (m : ℝ) * φ) * (wignerSmallD ℓ m (-s) t : ℂ) := by
    ext t
    exact swsh_eq_mul_wignerSmallD s ℓ m t φ
  rw [hfn]
  exact ((differentiableAt_wignerSmallD ℓ m (-s) θ).hasDerivAt.ofReal_comp).const_mul _

/-- `fun t ↦ swsh s ℓ m t φ` is differentiable at every `θ : ℝ`. -/
theorem differentiableAt_swsh_theta (s ℓ m : SpinHalfInt) (θ φ : ℝ) :
    DifferentiableAt ℝ (fun t ↦ swsh s ℓ m t φ) θ :=
  (hasDerivAt_swsh_theta s ℓ m θ φ).differentiableAt

/-- Polar partial derivative $\partial_\theta \, {}_s Y_\ell^m(\theta, \phi)$ in terms of
`deriv (wignerSmallD ℓ m (-s)) θ`. -/
theorem deriv_theta_swsh (s ℓ m : SpinHalfInt) (θ φ : ℝ) :
    deriv (fun t ↦ swsh s ℓ m t φ) θ =
      negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        Complex.exp (Complex.I * (m : ℝ) * φ) *
        ((deriv (wignerSmallD ℓ m (-s)) θ : ℝ) : ℂ) :=
  (hasDerivAt_swsh_theta s ℓ m θ φ).deriv

/-- `fun θ ↦ swsh s ℓ m θ φ` is continuous on `ℝ`. -/
theorem continuous_swsh_theta (s ℓ m : SpinHalfInt) (φ : ℝ) :
    Continuous (fun θ ↦ swsh s ℓ m θ φ) := by
  have hfn : (fun θ ↦ swsh s ℓ m θ φ) = fun θ ↦
      negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        Complex.exp (Complex.I * (m : ℝ) * φ) * (wignerSmallD ℓ m (-s) θ : ℂ) := by
    ext θ
    exact swsh_eq_mul_wignerSmallD s ℓ m θ φ
  rw [hfn]
  exact continuous_const.mul
    (Complex.continuous_ofReal.comp (contDiff_wignerSmallD ℓ m (-s)).continuous)

/-- The polar derivative `fun θ ↦ deriv (fun t ↦ swsh s ℓ m t φ) θ` is continuous on `ℝ`. -/
theorem continuous_deriv_theta_swsh (s ℓ m : SpinHalfInt) (φ : ℝ) :
    Continuous (fun θ ↦ deriv (fun t ↦ swsh s ℓ m t φ) θ) := by
  have hfn : (fun θ ↦ deriv (fun t ↦ swsh s ℓ m t φ) θ) = fun θ ↦
      negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
        Complex.exp (Complex.I * (m : ℝ) * φ) *
        ((deriv (wignerSmallD ℓ m (-s)) θ : ℝ) : ℂ) := by
    ext θ
    exact deriv_theta_swsh s ℓ m θ φ
  rw [hfn]
  exact continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_deriv_wignerSmallD ℓ m (-s)))

private lemma hasDerivAt_star_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ star (f t)) (star f') x := by
  have hcomp := (Complex.conjCLE.hasFDerivAt (x := f x)).comp_hasDerivAt x hf
  convert hcomp.congr_deriv (show (Complex.conjCLE : ℂ →L[ℝ] ℂ) f' = star f' by rfl) using 1
  ext t
  simp

/-- Polar derivative commutes with complex conjugation on `swsh`. -/
theorem deriv_star_swsh_theta (s ℓ m : SpinHalfInt) (θ φ : ℝ) :
    deriv (fun t ↦ star (swsh s ℓ m t φ)) θ = star (deriv (fun t ↦ swsh s ℓ m t φ) θ) :=
  (hasDerivAt_star_of_hasDerivAt
    ((differentiableAt_swsh_theta s ℓ m θ φ).hasDerivAt)).deriv

/-- Azimuthal partial derivative of the conjugate
$\partial_\phi \, ({}_s Y_\ell^m(\theta, \phi))^* = -i m \, ({}_s Y_\ell^m(\theta, \phi))^*$. -/
theorem deriv_star_swsh_phi (s ℓ m : SpinHalfInt) (θ φ : ℝ) :
    deriv (fun p ↦ star (swsh s ℓ m θ p)) φ =
      -Complex.I * (m : ℂ) * star (swsh s ℓ m θ φ) := by
  rw [(hasDerivAt_star_of_hasDerivAt (hasDerivAt_swsh_phi s ℓ m θ φ)).deriv]
  simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]

-- ## Wigner small-d derivative ladder

private lemma nat_mul_pow_pred_div (x : ℝ) (hx : x ≠ 0) (p : ℕ) :
    (p : ℝ) * x ^ (p - 1) = (p : ℝ) * x ^ p / x := by
  cases p with
  | zero => simp
  | succ p =>
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp [hx]

private lemma hasDerivAt_sin_half_pow_mul_cos_half_pow (p q : ℕ) {θ : ℝ}
    (hs2 : Real.sin (θ / 2) ≠ 0) (hc2 : Real.cos (θ / 2) ≠ 0) :
    HasDerivAt (fun t ↦ (Real.sin (t / 2)) ^ p * (Real.cos (t / 2)) ^ q)
      (((p : ℝ) / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) -
          (q : ℝ) / 2 * (Real.sin (θ / 2) / Real.cos (θ / 2))) *
        ((Real.sin (θ / 2)) ^ p * (Real.cos (θ / 2)) ^ q)) θ := by
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := by
    have h := (hasDerivAt_id' θ).mul_const (1 / 2 : ℝ)
    convert h using 1
    · ext t; ring
    · ring
  have hsin : HasDerivAt (fun t ↦ Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ :=
    hhalf.sin
  have hcos : HasDerivAt (fun t ↦ Real.cos (t / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ :=
    hhalf.cos
  refine ((hsin.fun_pow p).mul (hcos.fun_pow q)).congr_deriv ?_
  rw [nat_mul_pow_pred_div (Real.sin (θ / 2)) hs2 p,
    nat_mul_pow_pred_div (Real.cos (θ / 2)) hc2 q]
  field_simp [hs2, hc2]
  ring

/-- Derivative raising identity for `wignerSmallD` away from the poles `sin θ = 0`. -/
theorem deriv_wignerSmallD_raise {ℓ m s : SpinHalfInt}
    (hm : SpinHalfInt.Admissible ℓ m) (hs : SpinHalfInt.Admissible ℓ s)
    {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    deriv (wignerSmallD ℓ m (-s)) θ -
        ((m : ℝ) + (s : ℝ) * Real.cos θ) / Real.sin θ * wignerSmallD ℓ m (-s) θ =
      Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) *
        wignerSmallD ℓ m (-(s + 1)) θ := by
  have hadm : SpinHalfInt.Admissible ℓ m ∧ SpinHalfInt.Admissible ℓ (-s) := ⟨hm, hs.neg⟩
  have hsin2_eq : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (θ / 2)
  have hs2 : Real.sin (θ / 2) ≠ 0 := by
    intro h0
    apply hsin
    rw [hsin2_eq, h0]
    ring
  have hc2 : Real.cos (θ / 2) ≠ 0 := by
    intro h0
    apply hsin
    rw [hsin2_eq, h0]
    ring
  have hcos2_eq : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  set n := (ℓ + m).natPart
  set nm := (ℓ - m).natPart
  set a := (ℓ - s).natPart
  set b := (ℓ + s).natPart
  have ha_eq : (ℓ + -s).natPart = a := by rw [← sub_eq_add_neg]
  have hb_eq : (ℓ - -s).natPart = b := by rw [sub_neg_eq_add]
  have hnR : (n : ℝ) = (ℓ : ℝ) + (m : ℝ) := by
    simpa [n, SpinHalfInt.coe_add] using SpinHalfInt.coe_natPart hm.add_nonneg hm.isInt_add
  have haR : (a : ℝ) = (ℓ : ℝ) - (s : ℝ) := by
    simpa [a, SpinHalfInt.coe_sub] using SpinHalfInt.coe_natPart hs.sub_nonneg hs.isInt_sub
  have hbR : (b : ℝ) = (ℓ : ℝ) + (s : ℝ) := by
    simpa [b, SpinHalfInt.coe_add] using SpinHalfInt.coe_natPart hs.add_nonneg hs.isInt_add
  have hmps : (m : ℝ) + (s : ℝ) = (n : ℝ) - (a : ℝ) := by linarith
  have hmms : (m : ℝ) - (s : ℝ) = (n : ℝ) - (b : ℝ) := by linarith
  set pre := Real.sqrt ((n.factorial : ℝ) * (nm.factorial : ℝ) *
    (a.factorial : ℝ) * (b.factorial : ℝ))
  let coeff : ℕ → ℝ := fun k ↦
    ((-1 : ℝ) ^ (n + k)) /
      ((k.factorial : ℝ) * ((n - k).factorial : ℝ) *
        ((a - k).factorial : ℝ) * ((b - (n - k)).factorial : ℝ))
  have hfn : wignerSmallD ℓ m (-s) = fun t ↦
      pre * ∑ k ∈ Finset.range (n + 1),
        if k ≤ a ∧ n - k ≤ b then
          coeff k * ((Real.sin (t / 2)) ^ ((a - k) + (n - k)) *
            (Real.cos (t / 2)) ^ (k + (b - (n - k))))
        else 0 := by
    ext t
    rw [wignerSmallD_def, ite_eq_left_iff.mpr (fun h ↦ absurd hadm h), ha_eq, hb_eq]
    dsimp only [pre, coeff]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hcond
    · ring
    · rfl
  have hterm_deriv : ∀ k ∈ Finset.range (n + 1), HasDerivAt
      (fun t ↦ if k ≤ a ∧ n - k ≤ b then
        coeff k * ((Real.sin (t / 2)) ^ ((a - k) + (n - k)) *
          (Real.cos (t / 2)) ^ (k + (b - (n - k))))
        else 0)
      (if k ≤ a ∧ n - k ≤ b then
        coeff k *
          (((((a - k) + (n - k) : ℕ) : ℝ) / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) -
            ((k + (b - (n - k)) : ℕ) : ℝ) / 2 * (Real.sin (θ / 2) / Real.cos (θ / 2))) *
          ((Real.sin (θ / 2)) ^ ((a - k) + (n - k)) *
            (Real.cos (θ / 2)) ^ (k + (b - (n - k)))))
        else 0) θ := by
    intro k _
    split_ifs with hcond
    · exact (hasDerivAt_sin_half_pow_mul_cos_half_pow
        ((a - k) + (n - k)) (k + (b - (n - k))) hs2 hc2).const_mul (coeff k)
    · exact hasDerivAt_const θ 0
  have hsum_deriv : HasDerivAt (wignerSmallD ℓ m (-s))
      (pre * ∑ k ∈ Finset.range (n + 1),
        if k ≤ a ∧ n - k ≤ b then
          coeff k *
            (((((a - k) + (n - k) : ℕ) : ℝ) / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) -
              ((k + (b - (n - k)) : ℕ) : ℝ) / 2 * (Real.sin (θ / 2) / Real.cos (θ / 2))) *
            ((Real.sin (θ / 2)) ^ ((a - k) + (n - k)) *
              (Real.cos (θ / 2)) ^ (k + (b - (n - k)))))
        else 0) θ := by
    rw [hfn]
    exact (HasDerivAt.fun_sum hterm_deriv).const_mul pre
  have htrig : ((m : ℝ) + (s : ℝ) * Real.cos θ) / Real.sin θ =
      ((n : ℝ) - (a : ℝ)) / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) +
        ((n : ℝ) - (b : ℝ)) / 2 * (Real.sin (θ / 2) / Real.cos (θ / 2)) := by
    rw [hsin2_eq, hcos2_eq, ← hmps, ← hmms]
    have h1 : (1 : ℝ) = Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 :=
      (Real.cos_sq_add_sin_sq (θ / 2)).symm
    calc ((m : ℝ) + (s : ℝ) * (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2)) /
          (2 * Real.sin (θ / 2) * Real.cos (θ / 2))
        = ((m : ℝ) * (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2) +
            (s : ℝ) * (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2)) /
            (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) := by
          rw [← h1, mul_one]
      _ = (((m : ℝ) + (s : ℝ)) / 2 * (Real.cos (θ / 2) / Real.sin (θ / 2)) +
            ((m : ℝ) - (s : ℝ)) / 2 * (Real.sin (θ / 2) / Real.cos (θ / 2))) := by
          field_simp [hs2, hc2]
          ring
  have hlhs_eq : deriv (wignerSmallD ℓ m (-s)) θ -
      ((m : ℝ) + (s : ℝ) * Real.cos θ) / Real.sin θ * wignerSmallD ℓ m (-s) θ =
      pre * ∑ k ∈ Finset.range (n + 1),
        if k ≤ a ∧ n - k ≤ b then
          coeff k * ((Real.sin (θ / 2)) ^ ((a - k) + (n - k)) *
            (Real.cos (θ / 2)) ^ (k + (b - (n - k)))) *
            (((a - k : ℕ) : ℝ) * (Real.cos (θ / 2) / Real.sin (θ / 2)) -
              (k : ℝ) * (Real.sin (θ / 2) / Real.cos (θ / 2)))
        else 0 := by
    rw [hsum_deriv.deriv, htrig, hfn]
    dsimp only
    rw [← mul_assoc, mul_comm (((n : ℝ) - (a : ℝ)) / 2 * _ + _) pre, mul_assoc, ← mul_sub]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    split_ifs with hcond
    · have hsub1 : (((a - k) + (n - k) : ℕ) : ℝ) =
          (a : ℝ) - (k : ℝ) + ((n : ℝ) - (k : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_sub hcond.1, Nat.cast_sub hk_le]
      have hsub2 : ((k + (b - (n - k)) : ℕ) : ℝ) =
          (k : ℝ) + ((b : ℝ) - ((n : ℝ) - (k : ℝ))) := by
        rw [Nat.cast_add, Nat.cast_sub hcond.2, Nat.cast_sub hk_le]
      have hakR : ((a - k : ℕ) : ℝ) = (a : ℝ) - (k : ℝ) := Nat.cast_sub hcond.1
      rw [hsub1, hsub2, hakR]
      ring
    · simp
  rw [hlhs_eq]
  by_cases ha0 : a = 0
  · have hls : (ℓ : ℝ) - (s : ℝ) = 0 := by rw [← haR, ha0, Nat.cast_zero]
    rw [hls, zero_mul, Real.sqrt_zero, zero_mul]
    have hsum0 : ∑ k ∈ Finset.range (n + 1),
        (if k ≤ a ∧ n - k ≤ b then
          coeff k * ((Real.sin (θ / 2)) ^ ((a - k) + (n - k)) *
            (Real.cos (θ / 2)) ^ (k + (b - (n - k)))) *
            (((a - k : ℕ) : ℝ) * (Real.cos (θ / 2) / Real.sin (θ / 2)) -
              (k : ℝ) * (Real.sin (θ / 2) / Real.cos (θ / 2)))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hcond
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [ha0]
        simp
      · rfl
    rw [hsum0, mul_zero]
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
    have hsl : s < ℓ := by
      have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
      have h2 : (0 : ℝ) < (ℓ : ℝ) - (s : ℝ) := by linarith
      rw [SpinHalfInt.lt_iff_twice]
      simp only [SpinHalfInt.toReal_def] at h2
      have h3 : (s.twice : ℝ) < (ℓ.twice : ℝ) := by linarith
      exact_mod_cast h3
    have hs1 : SpinHalfInt.Admissible ℓ (s + 1) := hs.add_one_of_lt hsl
    have hadm1 : SpinHalfInt.Admissible ℓ m ∧ SpinHalfInt.Admissible ℓ (-(s + 1)) :=
      ⟨hm, hs1.neg⟩
    have ha1_eq : (ℓ + -(s + 1)).natPart = a - 1 := by
      have h1 : ((ℓ + -(s + 1)).natPart : ℝ) = ((a - 1 : ℕ) : ℝ) := by
        rw [← sub_eq_add_neg]
        have hc := SpinHalfInt.coe_natPart hs1.sub_nonneg hs1.isInt_sub
        rw [SpinHalfInt.coe_sub, SpinHalfInt.coe_add, SpinHalfInt.coe_one] at hc
        rw [hc, Nat.cast_sub ha_pos, haR]
        ring
      exact Nat.cast_injective h1
    have hb1_eq : (ℓ - -(s + 1)).natPart = b + 1 := by
      have h1 : ((ℓ - -(s + 1)).natPart : ℝ) = ((b + 1 : ℕ) : ℝ) := by
        rw [sub_neg_eq_add]
        have hc := SpinHalfInt.coe_natPart hs1.add_nonneg hs1.isInt_add
        rw [SpinHalfInt.coe_add, SpinHalfInt.coe_add, SpinHalfInt.coe_one] at hc
        rw [hc, Nat.cast_add, Nat.cast_one, hbR]
        ring
      exact Nat.cast_injective h1
    let d' : ℕ → ℝ := fun j ↦
      ((-1 : ℝ) ^ (n + j)) /
        ((j.factorial : ℝ) * ((n - j).factorial : ℝ) *
          (((a - 1) - j).factorial : ℝ) * (((b + 1) - (n - j)).factorial : ℝ)) *
        (Real.sin (θ / 2)) ^ (((a - 1) - j) + (n - j)) *
        (Real.cos (θ / 2)) ^ (j + ((b + 1) - (n - j)))
    have hS1_eq : (∑ k ∈ Finset.range (n + 1),
        if k ≤ a ∧ n - k ≤ b then
          coeff k * ((Real.sin (θ / 2)) ^ ((a - k) + (n - k)) *
            (Real.cos (θ / 2)) ^ (k + (b - (n - k)))) *
            (((a - k : ℕ) : ℝ) * (Real.cos (θ / 2) / Real.sin (θ / 2)))
        else 0) =
        ∑ j ∈ Finset.range (n + 1),
          if j ≤ a - 1 ∧ n - j ≤ b + 1 then
            (((b + 1) - (n - j) : ℕ) : ℝ) * d' j
          else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h1 h2 h2
      · have hka : k < a := by omega
        have hfac_a : ((a - k).factorial : ℝ) =
            ((a - k : ℕ) : ℝ) * (((a - 1) - k).factorial : ℝ) := by
          have hpred : a - k = ((a - 1) - k) + 1 := by omega
          conv_lhs => rw [hpred, Nat.factorial_succ]
          push_cast
          rw [show (((a - 1) - k : ℕ) : ℝ) + 1 = ((a - k : ℕ) : ℝ) by exact_mod_cast hpred.symm]
        have hfac_b : (((b + 1) - (n - k)).factorial : ℝ) =
            (((b + 1) - (n - k) : ℕ) : ℝ) * ((b - (n - k)).factorial : ℝ) := by
          have hsucc : (b + 1) - (n - k) = (b - (n - k)) + 1 := by omega
          conv_lhs => rw [hsucc, Nat.factorial_succ]
          push_cast
          rw [show ((b - (n - k) : ℕ) : ℝ) + 1 = (((b + 1) - (n - k) : ℕ) : ℝ) by
            exact_mod_cast hsucc.symm]
        have hpow_s : (Real.sin (θ / 2)) ^ ((a - k) + (n - k)) =
            Real.sin (θ / 2) * (Real.sin (θ / 2)) ^ (((a - 1) - k) + (n - k)) := by
          rw [show (a - k) + (n - k) = (((a - 1) - k) + (n - k)) + 1 by omega, pow_succ']
        have hpow_c : Real.cos (θ / 2) * (Real.cos (θ / 2)) ^ (k + (b - (n - k))) =
            (Real.cos (θ / 2)) ^ (k + ((b + 1) - (n - k))) := by
          rw [show k + ((b + 1) - (n - k)) = (k + (b - (n - k))) + 1 by omega, pow_succ']
        have hak_ne : ((a - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hbnk_ne : (((b + 1) - (n - k) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hden1 : (k.factorial : ℝ) * ((n - k).factorial : ℝ) *
            (((a - 1) - k).factorial : ℝ) * ((b - (n - k)).factorial : ℝ) ≠ 0 := by
          positivity
        dsimp only [coeff, d']
        rw [hfac_a, hfac_b, hpow_s]
        calc ((-1 : ℝ) ^ (n + k) /
              ((k.factorial : ℝ) * ((n - k).factorial : ℝ) *
                (((a - k : ℕ) : ℝ) * (((a - 1) - k).factorial : ℝ)) *
                ((b - (n - k)).factorial : ℝ))) *
              (Real.sin (θ / 2) * (Real.sin (θ / 2)) ^ (((a - 1) - k) + (n - k)) *
                (Real.cos (θ / 2)) ^ (k + (b - (n - k)))) *
              (((a - k : ℕ) : ℝ) * (Real.cos (θ / 2) / Real.sin (θ / 2)))
            = ((-1 : ℝ) ^ (n + k) /
                ((k.factorial : ℝ) * ((n - k).factorial : ℝ) *
                  (((a - 1) - k).factorial : ℝ) * ((b - (n - k)).factorial : ℝ))) *
                (Real.sin (θ / 2)) ^ (((a - 1) - k) + (n - k)) *
                (Real.cos (θ / 2) * (Real.cos (θ / 2)) ^ (k + (b - (n - k)))) := by
              field_simp [hs2, hak_ne, hden1]
          _ = (((b + 1) - (n - k) : ℕ) : ℝ) *
                ((-1 : ℝ) ^ (n + k) /
                  ((k.factorial : ℝ) * ((n - k).factorial : ℝ) *
                    (((a - 1) - k).factorial : ℝ) *
                    ((((b + 1) - (n - k) : ℕ) : ℝ) * ((b - (n - k)).factorial : ℝ))) *
                  (Real.sin (θ / 2)) ^ (((a - 1) - k) + (n - k)) *
                  (Real.cos (θ / 2)) ^ (k + ((b + 1) - (n - k)))) := by
              rw [hpow_c]
              field_simp [hbnk_ne, hden1]
      · have hkeq : k = a := by omega
        simp [hkeq]
      · have hbnk : n - k = b + 1 := by omega
        simp [hbnk]
      · rfl
    have hS2_eq : -(∑ k ∈ Finset.range (n + 1),
        if k ≤ a ∧ n - k ≤ b then
          coeff k * ((Real.sin (θ / 2)) ^ ((a - k) + (n - k)) *
            (Real.cos (θ / 2)) ^ (k + (b - (n - k)))) *
            ((k : ℝ) * (Real.sin (θ / 2) / Real.cos (θ / 2)))
        else 0) =
        ∑ j ∈ Finset.range (n + 1),
          if j ≤ a - 1 ∧ n - j ≤ b + 1 then
            ((n - j : ℕ) : ℝ) * d' j
          else 0 := by
      rw [Finset.sum_range_succ' (n := n), Finset.sum_range_succ (n := n)]
      have h0 : (if 0 ≤ a ∧ n - 0 ≤ b then
          coeff 0 * ((Real.sin (θ / 2)) ^ ((a - 0) + (n - 0)) *
            (Real.cos (θ / 2)) ^ (0 + (b - (n - 0)))) *
            (((0 : ℕ) : ℝ) * (Real.sin (θ / 2) / Real.cos (θ / 2)))
        else 0) = 0 := by split_ifs <;> simp
      have hn0 : (if n ≤ a - 1 ∧ n - n ≤ b + 1 then
          ((n - n : ℕ) : ℝ) * d' n
        else 0) = 0 := by split_ifs <;> simp
      rw [h0, add_zero, hn0, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      split_ifs with h1 h2 h2
      · have hfac_j : (((j + 1).factorial : ℝ)) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        have hfac_n : ((n - j).factorial : ℝ) =
            ((n - j : ℕ) : ℝ) * ((n - (j + 1)).factorial : ℝ) := by
          have hsub : n - j = (n - (j + 1)) + 1 := by omega
          conv_lhs => rw [hsub, Nat.factorial_succ]
          push_cast
          rw [show ((n - (j + 1) : ℕ) : ℝ) + 1 = ((n - j : ℕ) : ℝ) by exact_mod_cast hsub.symm]
        have hidx_a : a - (j + 1) = (a - 1) - j := by omega
        have hidx_b : b - (n - (j + 1)) = (b + 1) - (n - j) := by omega
        have hpow_s : Real.sin (θ / 2) *
            (Real.sin (θ / 2)) ^ (((a - 1) - j) + (n - (j + 1))) =
            (Real.sin (θ / 2)) ^ (((a - 1) - j) + (n - j)) := by
          rw [show ((a - 1) - j) + (n - j) = (((a - 1) - j) + (n - (j + 1))) + 1 by omega,
            pow_succ']
        have hpow_c : (Real.cos (θ / 2)) ^ ((j + 1) + ((b + 1) - (n - j))) =
            Real.cos (θ / 2) * (Real.cos (θ / 2)) ^ (j + ((b + 1) - (n - j))) := by
          rw [show (j + 1) + ((b + 1) - (n - j)) = (j + ((b + 1) - (n - j))) + 1 by omega,
            pow_succ']
        have hsign : -((-1 : ℝ) ^ (n + (j + 1))) = (-1 : ℝ) ^ (n + j) := by
          rw [show n + (j + 1) = (n + j) + 1 by omega, pow_succ]
          ring
        have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hnj_ne : ((n - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hden2 : (j.factorial : ℝ) * ((n - (j + 1)).factorial : ℝ) *
            (((a - 1) - j).factorial : ℝ) * (((b + 1) - (n - j)).factorial : ℝ) ≠ 0 := by
          positivity
        dsimp only [coeff, d']
        rw [hfac_j, hidx_a, hidx_b, hpow_c]
        calc -((-1 : ℝ) ^ (n + (j + 1)) /
                (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) * ((n - (j + 1)).factorial : ℝ) *
                  (((a - 1) - j).factorial : ℝ) * (((b + 1) - (n - j)).factorial : ℝ)) *
                ((Real.sin (θ / 2)) ^ (((a - 1) - j) + (n - (j + 1))) *
                  (Real.cos (θ / 2) * (Real.cos (θ / 2)) ^ (j + ((b + 1) - (n - j))))) *
                (((j + 1 : ℕ) : ℝ) * (Real.sin (θ / 2) / Real.cos (θ / 2))))
            = ((-1 : ℝ) ^ (n + j) /
                ((j.factorial : ℝ) * ((n - (j + 1)).factorial : ℝ) *
                  (((a - 1) - j).factorial : ℝ) * (((b + 1) - (n - j)).factorial : ℝ))) *
                (Real.sin (θ / 2) *
                  (Real.sin (θ / 2)) ^ (((a - 1) - j) + (n - (j + 1)))) *
                (Real.cos (θ / 2)) ^ (j + ((b + 1) - (n - j))) := by
              rw [← hsign]
              field_simp [hc2, hj1_ne, hden2]
          _ = ((n - j : ℕ) : ℝ) *
                ((-1 : ℝ) ^ (n + j) /
                  ((j.factorial : ℝ) * (((n - j : ℕ) : ℝ) * ((n - (j + 1)).factorial : ℝ)) *
                    (((a - 1) - j).factorial : ℝ) * (((b + 1) - (n - j)).factorial : ℝ)) *
                  (Real.sin (θ / 2)) ^ (((a - 1) - j) + (n - j)) *
                  (Real.cos (θ / 2)) ^ (j + ((b + 1) - (n - j)))) := by
              rw [hpow_s]
              field_simp [hnj_ne, hden2]
          _ = ((n - j : ℕ) : ℝ) * d' j := by
              rw [← hfac_n]
      · omega
      · omega
      · simp
    have hsplit : (∑ k ∈ Finset.range (n + 1),
        if k ≤ a ∧ n - k ≤ b then
          coeff k * ((Real.sin (θ / 2)) ^ ((a - k) + (n - k)) *
            (Real.cos (θ / 2)) ^ (k + (b - (n - k)))) *
            (((a - k : ℕ) : ℝ) * (Real.cos (θ / 2) / Real.sin (θ / 2)) -
              (k : ℝ) * (Real.sin (θ / 2) / Real.cos (θ / 2)))
        else 0) =
        ((b + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (n + 1),
          if j ≤ a - 1 ∧ n - j ≤ b + 1 then d' j else 0 := by
      have hsub_sum : (∑ k ∈ Finset.range (n + 1),
          if k ≤ a ∧ n - k ≤ b then
            coeff k * ((Real.sin (θ / 2)) ^ ((a - k) + (n - k)) *
              (Real.cos (θ / 2)) ^ (k + (b - (n - k)))) *
              (((a - k : ℕ) : ℝ) * (Real.cos (θ / 2) / Real.sin (θ / 2)) -
                (k : ℝ) * (Real.sin (θ / 2) / Real.cos (θ / 2)))
          else 0) =
          (∑ k ∈ Finset.range (n + 1),
            if k ≤ a ∧ n - k ≤ b then
              coeff k * ((Real.sin (θ / 2)) ^ ((a - k) + (n - k)) *
                (Real.cos (θ / 2)) ^ (k + (b - (n - k)))) *
                (((a - k : ℕ) : ℝ) * (Real.cos (θ / 2) / Real.sin (θ / 2)))
            else 0) -
          (∑ k ∈ Finset.range (n + 1),
            if k ≤ a ∧ n - k ≤ b then
              coeff k * ((Real.sin (θ / 2)) ^ ((a - k) + (n - k)) *
                (Real.cos (θ / 2)) ^ (k + (b - (n - k)))) *
                ((k : ℝ) * (Real.sin (θ / 2) / Real.cos (θ / 2)))
            else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> ring
      rw [hsub_sum, sub_eq_add_neg, hS1_eq, hS2_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · have hsum_nat :
            (((b + 1) - (n - j) : ℕ) : ℝ) + ((n - j : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show ((b + 1) - (n - j)) + (n - j) = b + 1 by omega)
        rw [← add_mul, hsum_nat]
      · simp
    set pre' := Real.sqrt ((n.factorial : ℝ) * (nm.factorial : ℝ) *
      ((a - 1).factorial : ℝ) * ((b + 1).factorial : ℝ))
    have hpre_eq : pre * ((b + 1 : ℕ) : ℝ) =
        Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) * pre' := by
      rw [← haR, ← hbR]
      have hsq : (pre * ((b + 1 : ℕ) : ℝ)) ^ 2 =
          (Real.sqrt ((a : ℝ) * ((b : ℝ) + 1)) * pre') ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        have ha_fac : (a.factorial : ℝ) = (a : ℝ) * ((a - 1).factorial : ℝ) := by
          have := Nat.mul_factorial_pred ha0
          exact_mod_cast this.symm
        have hb_fac : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
          rw [Nat.factorial_succ]
          push_cast
          ring
        rw [ha_fac, hb_fac]
        push_cast
        ring
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
    rw [hsplit, ← mul_assoc, hpre_eq, mul_assoc]
    congr 1
    rw [wignerSmallD_def, ite_eq_left_iff.mpr (fun h ↦ absurd hadm1 h), ha1_eq, hb1_eq]

/-- Derivative lowering identity for `wignerSmallD` away from the poles `sin θ = 0`. -/
theorem deriv_wignerSmallD_lower {ℓ m s : SpinHalfInt}
    (hm : SpinHalfInt.Admissible ℓ m) (hs : SpinHalfInt.Admissible ℓ s)
    {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    deriv (wignerSmallD ℓ m (-s)) θ +
        ((m : ℝ) + (s : ℝ) * Real.cos θ) / Real.sin θ * wignerSmallD ℓ m (-s) θ =
      -Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) *
        wignerSmallD ℓ m (-(s - 1)) θ := by
  have hneg : (fun t ↦ wignerSmallD ℓ m (-s) t) = fun t ↦
      ((-1 : ℝ) ^ (m + s).intPart) * wignerSmallD ℓ (-m) (-(-s)) t := by
    ext t
    rw [wignerSmallD_neg hm hs.neg t, show m - (-s) = m + s from sub_neg_eq_add m s,
      ← mul_assoc, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_ofNat]
    norm_num
  have hd_eq : deriv (wignerSmallD ℓ m (-s)) θ =
      ((-1 : ℝ) ^ (m + s).intPart) * deriv (wignerSmallD ℓ (-m) (-(-s))) θ := by
    calc deriv (wignerSmallD ℓ m (-s)) θ
        = deriv (fun t ↦ ((-1 : ℝ) ^ (m + s).intPart) *
            wignerSmallD ℓ (-m) (-(-s)) t) θ := by
          rw [show wignerSmallD ℓ m (-s) = fun t ↦ _ from hneg]
      _ = _ := deriv_const_mul _ (differentiableAt_wignerSmallD ℓ (-m) (-(-s)) θ)
  have hraise := deriv_wignerSmallD_raise hm.neg hs.neg hsin
  have hmul := congrArg (fun r ↦ ((-1 : ℝ) ^ (m + s).intPart) * r) hraise
  have hval : wignerSmallD ℓ m (-s) θ =
      ((-1 : ℝ) ^ (m + s).intPart) * wignerSmallD ℓ (-m) (-(-s)) θ :=
    congrFun hneg θ
  have hlhs : ((-1 : ℝ) ^ (m + s).intPart) *
      (deriv (wignerSmallD ℓ (-m) (-(-s))) θ -
        (((-m : SpinHalfInt) : ℝ) + ((-s : SpinHalfInt) : ℝ) * Real.cos θ) / Real.sin θ *
          wignerSmallD ℓ (-m) (-(-s)) θ) =
      deriv (wignerSmallD ℓ m (-s)) θ +
        ((m : ℝ) + (s : ℝ) * Real.cos θ) / Real.sin θ * wignerSmallD ℓ m (-s) θ := by
    rw [SpinHalfInt.coe_neg, SpinHalfInt.coe_neg]
    calc ((-1 : ℝ) ^ (m + s).intPart) *
          (deriv (wignerSmallD ℓ (-m) (-(-s))) θ -
            (-(m : ℝ) + -(s : ℝ) * Real.cos θ) / Real.sin θ *
              wignerSmallD ℓ (-m) (-(-s)) θ)
        = ((-1 : ℝ) ^ (m + s).intPart) * deriv (wignerSmallD ℓ (-m) (-(-s))) θ +
            ((m : ℝ) + (s : ℝ) * Real.cos θ) / Real.sin θ *
              (((-1 : ℝ) ^ (m + s).intPart) * wignerSmallD ℓ (-m) (-(-s)) θ) := by ring
      _ = _ := by rw [← hd_eq, ← hval]
  rw [hlhs] at hmul
  rw [hmul]
  by_cases hsl : -ℓ < s
  · have hs1 : SpinHalfInt.Admissible ℓ (s - 1) := hs.sub_one_of_neg_lt hsl
    have hneg1 := wignerSmallD_neg hm hs1.neg θ
    have heq_arg : -(-(s - 1)) = -(-s + 1) := by
      ext; simp [SpinHalfInt.neg_twice, SpinHalfInt.sub_twice, SpinHalfInt.add_twice]; ring
    have heq_ms : (m - -(s - 1)).intPart = (m + s).intPart - 1 := by
      have hms_int : (m + s).IsInt := SpinHalfInt.isInt_add_of_admissible hm hs
      have h1 : (m - -(s - 1)).IsInt := by
        obtain ⟨k, hk⟩ := hms_int
        refine ⟨k - 1, ?_⟩
        simp only [SpinHalfInt.add_twice] at hk
        simp only [SpinHalfInt.sub_twice, SpinHalfInt.neg_twice, SpinHalfInt.one_twice]
        omega
      have h21 := SpinHalfInt.two_mul_intPart h1
      have h22 := SpinHalfInt.two_mul_intPart hms_int
      simp only [SpinHalfInt.sub_twice, SpinHalfInt.neg_twice, SpinHalfInt.add_twice,
        SpinHalfInt.one_twice] at h21 h22
      omega
    rw [← heq_arg, hneg1, heq_ms, SpinHalfInt.coe_neg,
      show (ℓ : ℝ) - -(s : ℝ) = (ℓ : ℝ) + (s : ℝ) by ring,
      show (ℓ : ℝ) + -(s : ℝ) + 1 = (ℓ : ℝ) - (s : ℝ) + 1 by ring]
    have hsign : ((-1 : ℝ) ^ (m + s).intPart) * ((-1 : ℝ) ^ ((m + s).intPart - 1)) = -1 := by
      have hadd : (m + s).intPart = ((m + s).intPart - 1) + 1 := by omega
      conv_lhs => lhs; rw [hadd, zpow_add₀ (by norm_num)]
      rw [mul_right_comm, ← zpow_add₀ (by norm_num), ← two_mul, zpow_mul, zpow_ofNat]
      norm_num
    calc ((-1 : ℝ) ^ (m + s).intPart) *
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) *
            ((-1 : ℝ) ^ ((m + s).intPart - 1) * wignerSmallD ℓ m (-(s - 1)) θ))
        = (((-1 : ℝ) ^ (m + s).intPart) * ((-1 : ℝ) ^ ((m + s).intPart - 1))) *
            (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) *
              wignerSmallD ℓ m (-(s - 1)) θ) := by ring
      _ = _ := by rw [hsign]; ring
  · have hle : -ℓ ≤ s := (SpinHalfInt.abs_le_iff.mp hs.abs_le).1
    have hseq : s = -ℓ := le_antisymm (not_lt.mp hsl) hle
    subst hseq
    simp

-- ## Raising and lowering identities for `swsh`

/-- Spin-raising identity ${}_s\eth \, {}_s Y_\ell^m(\theta, \phi) =
\sqrt{(\ell - s)(\ell + s + 1)} \, {}_{s+1} Y_\ell^m(\theta, \phi)$ away from the poles. -/
theorem edth_swsh {s ℓ m : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hm : SpinHalfInt.Admissible ℓ m)
    {θ : ℝ} (hsin : Real.sin θ ≠ 0) (φ : ℝ) :
    edth s (swsh s ℓ m) θ φ =
      swsh (s + 1) ℓ m θ φ *
        (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) := by
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [edth_def, deriv_theta_swsh, deriv_phi_swsh, swsh_eq_mul_wignerSmallD s,
    swsh_eq_mul_wignerSmallD (s + 1), negOnePow_add_one, Real.cot_eq_cos_div_sin,
    Complex.ofReal_div]
  have hraise := congrArg (fun r : ℝ ↦ (r : ℂ)) (deriv_wignerSmallD_raise hm hs hsin)
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_add] at hraise
  set P := negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
    Complex.exp (Complex.I * (m : ℝ) * φ)
  have hIterm : Complex.I / (Real.sin θ : ℂ) *
      (Complex.I * (m : ℂ) * (P * (wignerSmallD ℓ m (-s) θ : ℂ))) =
      -((m : ℂ) * P * (wignerSmallD ℓ m (-s) θ : ℂ) / (Real.sin θ : ℂ)) := by
    calc Complex.I / (Real.sin θ : ℂ) *
          (Complex.I * (m : ℂ) * (P * (wignerSmallD ℓ m (-s) θ : ℂ)))
        = (Complex.I * Complex.I) *
            ((m : ℂ) * P * (wignerSmallD ℓ m (-s) θ : ℂ) / (Real.sin θ : ℂ)) := by ring
      _ = -((m : ℂ) * P * (wignerSmallD ℓ m (-s) θ : ℂ) / (Real.sin θ : ℂ)) := by
          rw [Complex.I_mul_I]; ring
  calc -(P * ((deriv (wignerSmallD ℓ m (-s)) θ : ℝ) : ℂ) +
        Complex.I / (Real.sin θ : ℂ) *
          (Complex.I * (m : ℂ) * (P * (wignerSmallD ℓ m (-s) θ : ℂ))) -
        (s : ℂ) * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) *
          (P * (wignerSmallD ℓ m (-s) θ : ℂ)))
      = -P * (((deriv (wignerSmallD ℓ m (-s)) θ : ℝ) : ℂ) -
          (((m : ℝ) : ℂ) + ((s : ℝ) : ℂ) * (Real.cos θ : ℂ)) / (Real.sin θ : ℂ) *
            (wignerSmallD ℓ m (-s) θ : ℂ)) := by
        rw [hIterm]
        field_simp [hsinC]
        ring
    _ = -P * ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
          (wignerSmallD ℓ m (-(s + 1)) θ : ℂ)) := by rw [hraise]
    _ = -negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          Complex.exp (Complex.I * (m : ℝ) * φ) * (wignerSmallD ℓ m (-(s + 1)) θ : ℂ) *
          (Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) := by ring

/-- Spin-lowering identity ${}_s\overline{\eth} \, {}_s Y_\ell^m(\theta, \phi) =
-\sqrt{(\ell + s)(\ell - s + 1)} \, {}_{s-1} Y_\ell^m(\theta, \phi)$ away from the poles. -/
theorem edthBar_swsh {s ℓ m : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hm : SpinHalfInt.Admissible ℓ m)
    {θ : ℝ} (hsin : Real.sin θ ≠ 0) (φ : ℝ) :
    edthBar s (swsh s ℓ m) θ φ =
      -swsh (s - 1) ℓ m θ φ *
        (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) := by
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [edthBar_def, deriv_theta_swsh, deriv_phi_swsh, swsh_eq_mul_wignerSmallD s,
    swsh_eq_mul_wignerSmallD (s - 1), negOnePow_sub_one, Real.cot_eq_cos_div_sin,
    Complex.ofReal_div]
  have hlower := congrArg (fun r : ℝ ↦ (r : ℂ)) (deriv_wignerSmallD_lower hm hs hsin)
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_neg] at hlower
  set P := negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
    Complex.exp (Complex.I * (m : ℝ) * φ)
  have hIterm : Complex.I / (Real.sin θ : ℂ) *
      (Complex.I * (m : ℂ) * (P * (wignerSmallD ℓ m (-s) θ : ℂ))) =
      -((m : ℂ) * P * (wignerSmallD ℓ m (-s) θ : ℂ) / (Real.sin θ : ℂ)) := by
    calc Complex.I / (Real.sin θ : ℂ) *
          (Complex.I * (m : ℂ) * (P * (wignerSmallD ℓ m (-s) θ : ℂ)))
        = (Complex.I * Complex.I) *
            ((m : ℂ) * P * (wignerSmallD ℓ m (-s) θ : ℂ) / (Real.sin θ : ℂ)) := by ring
      _ = -((m : ℂ) * P * (wignerSmallD ℓ m (-s) θ : ℂ) / (Real.sin θ : ℂ)) := by
          rw [Complex.I_mul_I]; ring
  calc -(P * ((deriv (wignerSmallD ℓ m (-s)) θ : ℝ) : ℂ) -
        Complex.I / (Real.sin θ : ℂ) *
          (Complex.I * (m : ℂ) * (P * (wignerSmallD ℓ m (-s) θ : ℂ))) +
        (s : ℂ) * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) *
          (P * (wignerSmallD ℓ m (-s) θ : ℂ)))
      = -P * (((deriv (wignerSmallD ℓ m (-s)) θ : ℝ) : ℂ) +
          (((m : ℝ) : ℂ) + ((s : ℝ) : ℂ) * (Real.cos θ : ℂ)) / (Real.sin θ : ℂ) *
            (wignerSmallD ℓ m (-s) θ : ℂ)) := by
        rw [hIterm]
        field_simp [hsinC]
        ring
    _ = -P * (-(Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
          (wignerSmallD ℓ m (-(s - 1)) θ : ℂ)) := by rw [hlower]
    _ = -(-negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
          Complex.exp (Complex.I * (m : ℝ) * φ) * (wignerSmallD ℓ m (-(s - 1)) θ : ℂ)) *
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) := by ring

-- ## Coordinate derivatives via `edth`/`edthBar` and global smooth extension

/-- Polar derivative expressed in terms of `edth` and `edthBar` for any function
$f : \mathbb{R} \to \mathbb{R} \to \mathbb{C}$. -/
theorem deriv_theta_eq_edth (s : SpinHalfInt) (f : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    deriv (fun t ↦ f t φ) θ =
      -(1 / 2 : ℂ) * (edth s f θ φ + edthBar s f θ φ) := by
  rw [edth_def, edthBar_def]
  ring

/-- Azimuthal derivative expressed in terms of `edth` and `edthBar` away from
$\sin \theta = 0$. -/
theorem deriv_phi_eq_edth (s : SpinHalfInt) (f : ℝ → ℝ → ℂ)
    {θ : ℝ} (hsin : Real.sin θ ≠ 0) (φ : ℝ) :
    deriv (fun p ↦ f θ p) φ =
      (Complex.I / 2) * (Real.sin θ : ℂ) * (edth s f θ φ - edthBar s f θ φ) -
        Complex.I * (s : ℂ) * (Real.cos θ : ℂ) * f θ φ := by
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [edth_def, edthBar_def, Real.cot_eq_cos_div_sin, Complex.ofReal_div]
  calc deriv (fun p ↦ f θ p) φ
      = -(Complex.I * Complex.I) * deriv (fun p ↦ f θ p) φ := by
          rw [Complex.I_mul_I]; ring
    _ = _ := by
          field_simp [hsinC]
          ring

/-- Polar derivative of `swsh` in terms of `edth` and `edthBar`. -/
theorem deriv_theta_swsh_eq_edth (s ℓ m : SpinHalfInt) (θ φ : ℝ) :
    deriv (fun t ↦ swsh s ℓ m t φ) θ =
      -(1 / 2 : ℂ) * (edth s (swsh s ℓ m) θ φ + edthBar s (swsh s ℓ m) θ φ) :=
  deriv_theta_eq_edth s (swsh s ℓ m) θ φ

/-- Azimuthal derivative of `swsh` in terms of `edth` and `edthBar` away from
$\sin \theta = 0$. -/
theorem deriv_phi_swsh_eq_edth (s ℓ m : SpinHalfInt)
    {θ : ℝ} (hsin : Real.sin θ ≠ 0) (φ : ℝ) :
    deriv (fun p ↦ swsh s ℓ m θ p) φ =
      (Complex.I / 2) * (Real.sin θ : ℂ) *
          (edth s (swsh s ℓ m) θ φ - edthBar s (swsh s ℓ m) θ φ) -
        Complex.I * (s : ℂ) * (Real.cos θ : ℂ) * swsh s ℓ m θ φ :=
  deriv_phi_eq_edth s (swsh s ℓ m) hsin φ

/-- The set `{θ : ℝ | Real.sin θ ≠ 0}` is dense in `ℝ`. -/
theorem dense_sin_ne_zero : Dense {θ : ℝ | Real.sin θ ≠ 0} := by
  rw [Metric.dense_iff]
  intro x r hr
  by_cases hsin : Real.sin x = 0
  · set δ := min (r / 2) (Real.pi / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have hδ_lt_pi : δ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    have hsinδ : Real.sin δ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi).ne'
    have hcos_ne : Real.cos x ≠ 0 := by
      intro hc
      have h1 := Real.sin_sq_add_cos_sq x
      rw [hsin, hc] at h1
      norm_num at h1
    refine ⟨x + δ, ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (by linarith)
    · change Real.sin (x + δ) ≠ 0
      rw [Real.sin_add, hsin, zero_mul, zero_add]
      exact mul_ne_zero hcos_ne hsinδ
  · exact ⟨x, Metric.mem_ball_self hr, hsin⟩

/-- Global polar derivative ladder identity for `swsh`, valid for all
$\theta, \phi \in \mathbb{R}$ including at the poles $\sin \theta = 0$. -/
theorem deriv_theta_swsh_eq_ladder {s ℓ m : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hm : SpinHalfInt.Admissible ℓ m) (θ φ : ℝ) :
    deriv (fun t ↦ swsh s ℓ m t φ) θ =
      -(1 / 2 : ℂ) *
        ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
            swsh (s + 1) ℓ m θ φ -
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
            swsh (s - 1) ℓ m θ φ) := by
  have hc1 : Continuous (fun t ↦ deriv (fun u ↦ swsh s ℓ m u φ) t) :=
    continuous_deriv_theta_swsh s ℓ m φ
  have hc2 : Continuous (fun t ↦ -(1 / 2 : ℂ) *
      ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
          swsh (s + 1) ℓ m t φ -
        (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
          swsh (s - 1) ℓ m t φ)) :=
    continuous_const.mul ((continuous_const.mul (continuous_swsh_theta (s + 1) ℓ m φ)).sub
      (continuous_const.mul (continuous_swsh_theta (s - 1) ℓ m φ)))
  have heq_on : Set.EqOn
      (fun t ↦ deriv (fun u ↦ swsh s ℓ m u φ) t)
      (fun t ↦ -(1 / 2 : ℂ) *
        ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
            swsh (s + 1) ℓ m t φ -
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
            swsh (s - 1) ℓ m t φ))
      {t : ℝ | Real.sin t ≠ 0} := by
    intro t ht
    dsimp only
    rw [deriv_theta_swsh_eq_edth, edth_swsh hs hm ht φ, edthBar_swsh hs hm ht φ]
    ring
  refine (heq_on.closure hc1 hc2) ?_
  rw [dense_sin_ne_zero.closure_eq]
  trivial

/-- Global azimuthal ladder identity for $m \, {}_s Y_\ell^m(\theta, \phi)$, valid for all
$\theta, \phi \in \mathbb{R}$ including at the poles $\sin \theta = 0$. -/
theorem mul_swsh_eq_ladder {s ℓ m : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hm : SpinHalfInt.Admissible ℓ m) (θ φ : ℝ) :
    (m : ℂ) * swsh s ℓ m θ φ =
      (1 / 2 : ℂ) * (Real.sin θ : ℂ) *
          ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
              swsh (s + 1) ℓ m θ φ +
            (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
              swsh (s - 1) ℓ m θ φ) -
        (s : ℂ) * (Real.cos θ : ℂ) * swsh s ℓ m θ φ := by
  have hc1 : Continuous (fun t ↦ (m : ℂ) * swsh s ℓ m t φ) :=
    continuous_const.mul (continuous_swsh_theta s ℓ m φ)
  have hc2 : Continuous (fun t ↦ (1 / 2 : ℂ) * (Real.sin t : ℂ) *
      ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
          swsh (s + 1) ℓ m t φ +
        (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
          swsh (s - 1) ℓ m t φ) -
      (s : ℂ) * (Real.cos t : ℂ) * swsh s ℓ m t φ) :=
    ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_sin)).mul
      ((continuous_const.mul (continuous_swsh_theta (s + 1) ℓ m φ)).add
        (continuous_const.mul (continuous_swsh_theta (s - 1) ℓ m φ)))).sub
      ((continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos)).mul
        (continuous_swsh_theta s ℓ m φ))
  have heq_on : Set.EqOn
      (fun t ↦ (m : ℂ) * swsh s ℓ m t φ)
      (fun t ↦ (1 / 2 : ℂ) * (Real.sin t : ℂ) *
        ((Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1)) : ℂ) *
            swsh (s + 1) ℓ m t φ +
          (Real.sqrt (((ℓ : ℝ) + (s : ℝ)) * ((ℓ : ℝ) - (s : ℝ) + 1)) : ℂ) *
            swsh (s - 1) ℓ m t φ) -
        (s : ℂ) * (Real.cos t : ℂ) * swsh s ℓ m t φ)
      {t : ℝ | Real.sin t ≠ 0} := by
    intro t ht
    have hphi := deriv_phi_swsh_eq_edth s ℓ m ht φ
    rw [deriv_phi_swsh, edth_swsh hs hm ht φ, edthBar_swsh hs hm ht φ] at hphi
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    apply mul_left_cancel₀ hI
    linear_combination hphi
  refine (heq_on.closure hc1 hc2) ?_
  rw [dense_sin_ne_zero.closure_eq]
  trivial

-- ## Spin-weighted spherical harmonic differential equation

/-- Spin-weighted spherical harmonic Sturm–Liouville differential equation away from
$\sin \theta = 0$, with eigenvalue $-\ell(\ell + 1)$. -/
theorem swsh_differential_equation {s ℓ m : SpinHalfInt}
    (hs : SpinHalfInt.Admissible ℓ s) (hm : SpinHalfInt.Admissible ℓ m)
    {θ : ℝ} (hsin : Real.sin θ ≠ 0) (φ : ℝ) :
    (1 / (Real.sin θ : ℂ)) *
        deriv (fun t ↦ (Real.sin t : ℂ) * deriv (fun u ↦ swsh s ℓ m u φ) t) θ -
      (1 / ((Real.sin θ : ℂ) ^ 2)) *
        (((s : ℂ) ^ 2) * swsh s ℓ m θ φ -
          2 * Complex.I * (s : ℂ) * (Real.cos θ : ℂ) * deriv (fun p ↦ swsh s ℓ m θ p) φ -
          deriv (fun p ↦ deriv (fun q ↦ swsh s ℓ m θ q) p) φ) =
      -(((ℓ : ℝ) * ((ℓ : ℝ) + 1) : ℝ) : ℂ) * swsh s ℓ m θ φ := by
  set g : ℝ → ℝ := wignerSmallD ℓ m (-s)
  set h : ℝ → ℝ := wignerSmallD ℓ m (-(s + 1))
  set c₁ : ℝ := Real.sqrt (((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1))
  have hopen : IsOpen {t : ℝ | Real.sin t ≠ 0} :=
    Real.continuous_sin.isOpen_preimage {x : ℝ | x ≠ 0} isOpen_ne
  have hev : (fun t ↦ Real.sin t * deriv g t) =ᶠ[𝓝 θ]
      fun t ↦ ((m : ℝ) + (s : ℝ) * Real.cos t) * g t + c₁ * (Real.sin t * h t) := by
    filter_upwards [hopen.eventually_mem hsin] with t ht
    have hr := deriv_wignerSmallD_raise hm hs ht
    field_simp [ht] at hr ⊢
    linarith
  have hd_rhs : HasDerivAt
      (fun t ↦ ((m : ℝ) + (s : ℝ) * Real.cos t) * g t + c₁ * (Real.sin t * h t))
      ((-(s : ℝ) * Real.sin θ) * g θ + ((m : ℝ) + (s : ℝ) * Real.cos θ) * deriv g θ +
        c₁ * (Real.cos θ * h θ + Real.sin θ * deriv h θ)) θ := by
    have hg := (differentiableAt_wignerSmallD ℓ m (-s) θ).hasDerivAt
    have hh := (differentiableAt_wignerSmallD ℓ m (-(s + 1)) θ).hasDerivAt
    have hcoeff : HasDerivAt (fun t ↦ (m : ℝ) + (s : ℝ) * Real.cos t)
        (-(s : ℝ) * Real.sin θ) θ := by
      simpa using ((Real.hasDerivAt_cos θ).const_mul (s : ℝ)).const_add (m : ℝ)
    have hp1 := hcoeff.mul hg
    have hp2 := ((Real.hasDerivAt_sin θ).mul hh).const_mul c₁
    exact hp1.add hp2
  have hderiv_sin_g : deriv (fun t ↦ Real.sin t * deriv g t) θ =
      (-(s : ℝ) * Real.sin θ) * g θ + ((m : ℝ) + (s : ℝ) * Real.cos θ) * deriv g θ +
        c₁ * (Real.cos θ * h θ + Real.sin θ * deriv h θ) := by
    rw [hev.deriv_eq, hd_rhs.deriv]
  have hrθ := deriv_wignerSmallD_raise hm hs hsin
  have hreal_ode : (1 / Real.sin θ) * deriv (fun t ↦ Real.sin t * deriv g t) θ -
      (1 / Real.sin θ ^ 2) *
        ((s : ℝ) ^ 2 + 2 * (m : ℝ) * (s : ℝ) * Real.cos θ + (m : ℝ) ^ 2) * g θ =
      -((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * g θ := by
    have hsq_sum : (s : ℝ) ^ 2 + 2 * (m : ℝ) * (s : ℝ) * Real.cos θ + (m : ℝ) ^ 2 =
        ((m : ℝ) + (s : ℝ) * Real.cos θ) ^ 2 + (s : ℝ) ^ 2 * Real.sin θ ^ 2 := by
      linear_combination -(s : ℝ) ^ 2 * Real.sin_sq_add_cos_sq θ
    by_cases hsl : s < ℓ
    · have hs1 : SpinHalfInt.Admissible ℓ (s + 1) := hs.add_one_of_lt hsl
      have hlθ := deriv_wignerSmallD_lower hm hs1 hsin
      have harg_eq : ((ℓ : ℝ) + ((s + 1 : SpinHalfInt) : ℝ)) *
            ((ℓ : ℝ) - ((s + 1 : SpinHalfInt) : ℝ) + 1) =
          ((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) := by
        simp only [SpinHalfInt.coe_add, SpinHalfInt.coe_one]
        ring
      have hsub1_eq : -(s + 1 - 1) = -s := by
        ext; simp [SpinHalfInt.neg_twice]
      rw [harg_eq, hsub1_eq] at hlθ
      have hsin_dh : Real.sin θ * deriv h θ =
          -((m : ℝ) + ((s : ℝ) + 1) * Real.cos θ) * h θ - c₁ * Real.sin θ * g θ := by
        have hhl : deriv h θ +
            ((m : ℝ) + ((s : ℝ) + 1) * Real.cos θ) / Real.sin θ * h θ = -c₁ * g θ := by
          simpa [h, c₁, SpinHalfInt.coe_add, SpinHalfInt.coe_one] using hlθ
        field_simp [hsin] at hhl ⊢
        linarith
      have hc1_sq : c₁ ^ 2 = ((ℓ : ℝ) - (s : ℝ)) * ((ℓ : ℝ) + (s : ℝ) + 1) := by
        dsimp only [c₁]
        refine Real.sq_sqrt (mul_nonneg ?_ ?_)
        · linarith [hs.le_ofReal, abs_le.mp hs.le_ofReal]
        · linarith [hs.le_ofReal, abs_le.mp hs.le_ofReal]
      have hc1_h : c₁ * h θ =
          deriv g θ - ((m : ℝ) + (s : ℝ) * Real.cos θ) / Real.sin θ * g θ := by
        exact hrθ.symm
      rw [hderiv_sin_g, hsin_dh, hsq_sum]
      calc (1 / Real.sin θ) *
            ((-(s : ℝ) * Real.sin θ) * g θ + ((m : ℝ) + (s : ℝ) * Real.cos θ) * deriv g θ +
              c₁ * (Real.cos θ * h θ +
                (-((m : ℝ) + ((s : ℝ) + 1) * Real.cos θ) * h θ - c₁ * Real.sin θ * g θ))) -
          (1 / Real.sin θ ^ 2) *
            (((m : ℝ) + (s : ℝ) * Real.cos θ) ^ 2 + (s : ℝ) ^ 2 * Real.sin θ ^ 2) * g θ
          = -(s : ℝ) * g θ + ((m : ℝ) + (s : ℝ) * Real.cos θ) / Real.sin θ * deriv g θ -
              ((m : ℝ) + (s : ℝ) * Real.cos θ) / Real.sin θ * (c₁ * h θ) -
              c₁ ^ 2 * g θ -
              (((m : ℝ) + (s : ℝ) * Real.cos θ) ^ 2 / Real.sin θ ^ 2 + (s : ℝ) ^ 2) * g θ := by
            field_simp [hsin]
            ring
        _ = -((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * g θ := by
            rw [hc1_h, hc1_sq]
            field_simp [hsin]
            ring
    · have hle : s ≤ ℓ := (SpinHalfInt.abs_le_iff.mp hs.abs_le).2
      have hseq : s = ℓ := le_antisymm hle (not_lt.mp hsl)
      subst hseq
      have hc1_zero : c₁ = 0 := by simp [c₁]
      have hdg : deriv g θ = ((m : ℝ) + (s : ℝ) * Real.cos θ) / Real.sin θ * g θ := by
        have hr0 := hrθ
        simp only [sub_self, zero_mul, Real.sqrt_zero] at hr0
        linarith
      rw [hderiv_sin_g, hc1_zero, zero_mul, add_zero, hdg, hsq_sum]
      field_simp [hsin]
      ring
  have hphi1 : deriv (fun p ↦ swsh s ℓ m θ p) φ = Complex.I * (m : ℂ) * swsh s ℓ m θ φ :=
    deriv_phi_swsh s ℓ m θ φ
  have hphi2 : deriv (fun p ↦ deriv (fun q ↦ swsh s ℓ m θ q) p) φ =
      -((m : ℂ) ^ 2) * swsh s ℓ m θ φ := by
    have hfn : (fun p ↦ deriv (fun q ↦ swsh s ℓ m θ q) p) =
        fun p ↦ Complex.I * (m : ℂ) * swsh s ℓ m θ p := by
      ext p
      exact deriv_phi_swsh s ℓ m θ p
    rw [hfn, (hasDerivAt_swsh_phi s ℓ m θ φ |>.const_mul (Complex.I * (m : ℂ))).deriv]
    calc Complex.I * (m : ℂ) * (Complex.I * (m : ℂ) * swsh s ℓ m θ φ)
        = (Complex.I * Complex.I) * ((m : ℂ) ^ 2 * swsh s ℓ m θ φ) := by ring
      _ = -((m : ℂ) ^ 2) * swsh s ℓ m θ φ := by rw [Complex.I_mul_I]; ring
  set P := negOnePow s * (Real.sqrt ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) : ℂ) *
    Complex.exp (Complex.I * (m : ℝ) * φ)
  have htheta_deriv : deriv (fun t ↦ (Real.sin t : ℂ) * deriv (fun u ↦ swsh s ℓ m u φ) t) θ =
      P * ((deriv (fun t ↦ Real.sin t * deriv g t) θ : ℝ) : ℂ) := by
    have hfn : (fun t ↦ (Real.sin t : ℂ) * deriv (fun u ↦ swsh s ℓ m u φ) t) =
        fun t ↦ P * ((Real.sin t * deriv g t : ℝ) : ℂ) := by
      ext t
      rw [deriv_theta_swsh]
      simp only [Complex.ofReal_mul]
      ring
    rw [hfn]
    have hg_diff : DifferentiableAt ℝ (deriv g) θ := by
      have h1 : Differentiable ℝ (iteratedDeriv 1 g) :=
        (contDiff_wignerSmallD ℓ m (-s)).differentiable_iteratedDeriv 1 (by simp)
      rw [iteratedDeriv_one] at h1
      exact h1 θ
    have hdiff0 := (Real.hasDerivAt_sin θ).fun_mul hg_diff.hasDerivAt
    have hdiff : HasDerivAt (fun t ↦ Real.sin t * deriv g t)
        (deriv (fun t ↦ Real.sin t * deriv g t) θ) θ := by
      rw [hdiff0.deriv]
      exact hdiff0
    exact ((hdiff.ofReal_comp).const_mul P).deriv
  have hreal_c := congrArg (fun r : ℝ ↦ P * (r : ℂ)) hreal_ode
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_ofNat] at hreal_c
  rw [htheta_deriv, hphi1, hphi2, swsh_eq_mul_wignerSmallD]
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hIcos : 2 * Complex.I * (s : ℂ) * (Real.cos θ : ℂ) *
      (Complex.I * (m : ℂ) * (P * (g θ : ℂ))) =
      -(2 * (m : ℂ) * (s : ℂ) * (Real.cos θ : ℂ) * (P * (g θ : ℂ))) := by
    calc 2 * Complex.I * (s : ℂ) * (Real.cos θ : ℂ) *
          (Complex.I * (m : ℂ) * (P * (g θ : ℂ)))
        = (Complex.I * Complex.I) *
            (2 * (m : ℂ) * (s : ℂ) * (Real.cos θ : ℂ) * (P * (g θ : ℂ))) := by ring
      _ = -(2 * (m : ℂ) * (s : ℂ) * (Real.cos θ : ℂ) * (P * (g θ : ℂ))) := by
          rw [Complex.I_mul_I]; ring
  calc (1 / (Real.sin θ : ℂ)) * (P * ((deriv (fun t ↦ Real.sin t * deriv g t) θ : ℝ) : ℂ)) -
        (1 / ((Real.sin θ : ℂ) ^ 2)) *
          (((s : ℂ) ^ 2) * (P * (g θ : ℂ)) -
            2 * Complex.I * (s : ℂ) * (Real.cos θ : ℂ) *
              (Complex.I * (m : ℂ) * (P * (g θ : ℂ))) -
            -((m : ℂ) ^ 2) * (P * (g θ : ℂ)))
      = P * ((1 / (Real.sin θ : ℂ)) * ((deriv (fun t ↦ Real.sin t * deriv g t) θ : ℝ) : ℂ) -
          (1 / ((Real.sin θ : ℂ) ^ 2)) *
            ((s : ℂ) ^ 2 + 2 * (m : ℂ) * (s : ℂ) * (Real.cos θ : ℂ) + (m : ℂ) ^ 2) *
            (g θ : ℂ)) := by
        rw [hIcos]
        field_simp [hsinC]
        ring
    _ = P * (-(((ℓ : ℝ) * ((ℓ : ℝ) + 1) : ℝ) : ℂ) * (g θ : ℂ)) := by
        simpa [mul_sub, mul_assoc] using hreal_c
    _ = -(((ℓ : ℝ) * ((ℓ : ℝ) + 1) : ℝ) : ℂ) * (P * (g θ : ℂ)) := by ring

end

end Papers.arxiv_2410_23201
