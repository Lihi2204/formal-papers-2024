module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Alberto Reyes Peña, Olimpio Hiroshi
   Miyagaki, Rodrigo da Silva Rodrigues, "Nonexistence results for a degenerate Goursat type
   Problem", arXiv:2411.03970 (v1), https://arxiv.org/abs/2411.03970. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03970.Domains

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Green.Jordan
import TauCeti.Topology.JordanCurve.Interval

/-!
# Characteristic Derivatives and Pohožaev-Type Identities for `arXiv:2411.03970v1`

Formalizes the characteristic curve ODE checks, characteristic directional derivatives `∂₊ u` and
`∂₋ u`, boundary vanishing along zero-Dirichlet characteristics, Steps 1–3 of the Pohožaev
integration by parts, and the Pohožaev integral identities (`theorem1`, `theoremA`, `theorem2`,
`theorem3`) from `arXiv:2411.03970v1` under standard Lean axioms.

## Source correspondence

* Introduction (`L209–228`): `theoremA`.
* Section 3 (`\label{Sec3}`, `\eqref{CCC}`–`\eqref{PI3}`, `L442–814`): ODE checks, directional
  derivatives, Steps 1–3 (`\eqref{DOF}`, `\eqref{Df}`, `\eqref{uf}`), and `\label{T1,PI1}`–
  `\label{T3,PI3}`.

## Formalization notes

Equations `\eqref{P2}` (`L518`) and `\eqref{P3}` (`L560`) write `AC` for `AC'` and `AC''`;
`theorem2` and `theorem3` use the intended Dirichlet condition on `AC' ∪ σ₂` and `AC'' ∪ σ₃`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03970

open Complex Filter MeasureTheory Metric MixedTypePDE Set TauCeti TauCeti.Contour TauCeti.Green
open PaperLib.Green
open scoped Topology

/-! ### 1. Characteristic ODE Verification -/

section CharacteristicODE

private lemma rpow_two_div_pow_add_two {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (a ^ ((2 : ℝ) / (k + 2))) ^ (k + 2) = a ^ 2 := by
  rw [← Real.rpow_natCast _ (k + 2), ← Real.rpow_mul ha,
    show ((2 : ℝ) / (k + 2)) * ((k + 2 : ℕ) : ℝ) = (2 : ℕ) by
      push_cast; field_simp [(by positivity : ((k : ℝ) + 2) ≠ 0)], Real.rpow_natCast]

private lemma rpow_two_div_cancel_pos {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (a ^ ((2 : ℝ) / (k + 2))) ^ k * (a ^ ((2 : ℝ) / (k + 2) - 1)) ^ 2 = 1 := by
  rw [← Real.rpow_natCast _ k, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ha.le,
    ← Real.rpow_mul ha.le, ← Real.rpow_add ha,
    show ((2 : ℝ) / (k + 2)) * (k : ℕ) + ((2 : ℝ) / (k + 2) - 1) * (2 : ℕ) = 0 by
      push_cast; field_simp [(by positivity : ((k : ℝ) + 2) ≠ 0)]; ring, Real.rpow_zero]

private lemma rpow_half_pow_add_two (c : ℝ) (k : ℕ) :
    ((1 / 2 : ℝ) ^ ((2 : ℝ) / (k + 2)) * c) ^ (k + 2) = (1 / 4 : ℝ) * c ^ (k + 2) := by
  rw [mul_pow, rpow_two_div_pow_add_two (by norm_num) k]; ring

private lemma vertex_cross_pow {b : ℝ} (hb : 0 ≤ b) (k l : ℕ) :
    (((1 / 2 : ℝ) * (((k : ℝ) + 2) / ((l : ℝ) + 2)) *
      b ^ (((l : ℝ) + 2) / 2)) ^ ((2 : ℝ) / ((k : ℝ) + 2))) ^ (k + 2) =
      (1 / 4 : ℝ) * (((k : ℝ) + 2) / ((l : ℝ) + 2)) ^ 2 * b ^ (l + 2) := by
  rw [rpow_two_div_pow_add_two (by positivity) k, mul_pow, mul_pow,
    ← Real.rpow_natCast (b ^ (((l : ℝ) + 2) / 2)) 2, ← Real.rpow_mul hb,
    show (((l : ℝ) + 2) / 2) * (2 : ℕ) = ((l + 2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]; ring

private lemma vertex_neg_pow {k l : ℕ} {r b : ℝ} (hk : Odd k) (hb : 0 ≤ b)
    (hr : r = -(((1 / 2 : ℝ) * (((k : ℝ) + 2) / ((l : ℝ) + 2)) *
      b ^ (((l : ℝ) + 2) / 2)) ^ ((2 : ℝ) / ((k : ℝ) + 2)))) :
    -(r ^ (k + 2)) = (1 / 4 : ℝ) * (((k : ℝ) + 2) / ((l : ℝ) + 2)) ^ 2 * b ^ (l + 2) := by
  subst hr; rw [← (hk.add_even even_two).neg_pow, neg_neg]; exact vertex_cross_pow hb k l

private lemma vertexC3X_pow {m₁ m₂ : ℕ} {y₀ : ℝ} (hy₀ : y₀ < 0) :
    vertexC3X m₁ m₂ y₀ ^ (m₂ + 2) =
      (1 / 4 : ℝ) * (((m₂ : ℝ) + 2) / ((m₁ : ℝ) + 2)) ^ 2 * (-2 * y₀) ^ (m₁ + 2) := by
  rw [vertexC3X_def]; exact vertex_cross_pow (by linarith) m₂ m₁

private lemma hasDerivAt_half_rpow {k l : ℕ} {c du : ℝ} {u : ℝ → ℝ} {s : ℝ}
    (hu : HasDerivAt u du s) (hu0 : 0 ≤ u s) (hu1 : u s < 1) :
    HasDerivAt (fun r ↦ c * (1 - (1 / 2 : ℝ) * u r ^ (k + 2)) ^ ((2 : ℝ) / (l + 2)))
      (-c * (((k : ℝ) + 2) / ((l : ℝ) + 2)) * u s ^ (k + 1) * du *
        (1 - (1 / 2 : ℝ) * u s ^ (k + 2)) ^ ((2 : ℝ) / (l + 2) - 1)) s := by
  have hA : 0 < 1 - (1 / 2 : ℝ) * u s ^ (k + 2) := by
    linarith [pow_lt_one₀ hu0 hu1 (by omega : k + 2 ≠ 0)]
  have hpow : HasDerivAt (fun r ↦ u r ^ (k + 2)) (((k : ℝ) + 2) * u s ^ (k + 1) * du) s :=
    ((hasDerivAt_pow (k + 2) (u s)).comp s hu).congr_deriv (by push_cast; ring)
  have hbase : HasDerivAt (fun r : ℝ ↦ 1 - (1 / 2 : ℝ) * u r ^ (k + 2))
      (-(1 / 2 : ℝ) * (((k : ℝ) + 2) * u s ^ (k + 1) * du)) s :=
    ((hasDerivAt_const s (1 : ℝ)).fun_sub (hpow.const_mul (1 / 2 : ℝ))).congr_deriv (by ring)
  exact ((hbase.rpow_const (p := (2 : ℝ) / (l + 2)) (Or.inl hA.ne')).const_mul c).congr_deriv
    (by ring)

private lemma hasDerivAt_im_paramAC1 (m₁ m₂ : ℕ) (x₀ s : ℝ) :
    HasDerivAt (fun r ↦ (paramAC1 m₁ m₂ x₀ r).im) (2 * vertexC1Y m₁ m₂ x₀ * s) s :=
  (((hasDerivAt_pow 2 s).const_mul (vertexC1Y m₁ m₂ x₀)).congr_of_eventuallyEq
    (Eventually.of_forall fun r ↦ by simp [paramAC1_apply])).congr_deriv (by norm_num; ring)

private lemma isGellerstedtCharacteristic_half_re_arc {m₁ m₂ : ℕ} (a b : ℝ) {du : ℝ} {u : ℝ → ℝ}
    {Γ : ℝ → ℂ} {s : ℝ}
    (hΓ : ∀ r, Γ r = ⟨a * (1 - (1 / 2 : ℝ) * u r ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2)),
      b * u r ^ 2⟩)
    (hu : HasDerivAt u du s) (hu0 : 0 ≤ u s) (hu1 : u s < 1)
    (hb : -(b ^ (m₁ + 2)) = (1 / 4 : ℝ) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) ^ 2 * a ^ (m₂ + 2)) :
    IsGellerstedtCharacteristic m₁ m₂ Γ s := by
  have hA : 0 < 1 - (1 / 2 : ℝ) * u s ^ (m₁ + 2) := by
    linarith [pow_lt_one₀ hu0 hu1 (by omega : m₁ + 2 ≠ 0)]
  have hd_re : HasDerivAt (fun r ↦ (Γ r).re) _ s :=
    (hasDerivAt_half_rpow (k := m₁) (l := m₂) (c := a) hu hu0 hu1).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp [hΓ])
  have hd_im : HasDerivAt (fun r ↦ (Γ r).im) (2 * b * u s * du) s :=
    ((((hasDerivAt_pow 2 (u s)).comp s hu).const_mul b).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp [hΓ])).congr_deriv (by push_cast; ring)
  rw [isGellerstedtCharacteristic_iff, hd_re.deriv, hd_im.deriv, hΓ]; dsimp only
  calc _ = 4 * (-(b ^ (m₁ + 2))) * du ^ 2 * u s ^ (2 * m₁ + 2) -
        a ^ (m₂ + 2) * (((m₁ : ℝ) + 2) / ((m₂ : ℝ) + 2)) ^ 2 * du ^ 2 * (u s ^ (m₁ + 1)) ^ 2 *
          (((1 - (1 / 2 : ℝ) * u s ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2))) ^ m₂ *
            ((1 - (1 / 2 : ℝ) * u s ^ (m₁ + 2)) ^ ((2 : ℝ) / (m₂ + 2) - 1)) ^ 2) := by
        rw [mul_pow, mul_pow, ← pow_mul, pow_add b m₁ 2, pow_add a m₂ 2, pow_add (u s) (2 * m₁) 2]
        ring
    _ = 0 := by
        rw [rpow_two_div_cancel_pos hA m₂, mul_one,
          show (u s ^ (m₁ + 1)) ^ 2 = u s ^ (2 * m₁ + 2) by rw [← pow_mul]; ring_nf, hb]; ring

private lemma isGellerstedtCharacteristic_poly_arc {m₁ m₂ : ℕ} {xc yc du : ℝ} {u : ℝ → ℝ}
    {Γ : ℝ → ℂ} {t : ℝ} (hΓ : ∀ r, Γ r = ⟨xc * u r ^ (m₁ + 2), yc * u r ^ (m₂ + 2)⟩)
    (hu : HasDerivAt u du t)
    (hbal : -(((m₂ : ℝ) + 2) ^ 2 * yc ^ (m₁ + 2)) = ((m₁ : ℝ) + 2) ^ 2 * xc ^ (m₂ + 2)) :
    IsGellerstedtCharacteristic m₁ m₂ Γ t := by
  have hd_re : HasDerivAt (fun r ↦ (Γ r).re) (xc * ((m₁ : ℝ) + 2) * u t ^ (m₁ + 1) * du) t :=
    (((hasDerivAt_pow (m₁ + 2) (u t)).comp t hu).const_mul xc).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp [hΓ]) |>.congr_deriv (by push_cast; ring)
  have hd_im : HasDerivAt (fun r ↦ (Γ r).im) (yc * ((m₂ : ℝ) + 2) * u t ^ (m₂ + 1) * du) t :=
    (((hasDerivAt_pow (m₂ + 2) (u t)).comp t hu).const_mul yc).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp [hΓ]) |>.congr_deriv (by push_cast; ring)
  rw [isGellerstedtCharacteristic_iff, hd_re.deriv, hd_im.deriv, hΓ]; dsimp only
  calc _ = (-(((m₂ : ℝ) + 2) ^ 2 * (yc ^ m₁ * yc ^ 2)) *
            (u t ^ ((m₂ + 2) * m₁) * u t ^ ((m₂ + 1) * 2)) -
          ((m₁ : ℝ) + 2) ^ 2 * (xc ^ m₂ * xc ^ 2) *
            (u t ^ ((m₁ + 2) * m₂) * u t ^ ((m₁ + 1) * 2))) * du ^ 2 := by
        simp only [mul_pow, ← pow_mul]; ring
    _ = (-(((m₂ : ℝ) + 2) ^ 2 * yc ^ (m₁ + 2)) - ((m₁ : ℝ) + 2) ^ 2 * xc ^ (m₂ + 2)) *
          u t ^ ((m₁ + 2) * m₂ + (m₁ + 1) * 2) * du ^ 2 := by
        rw [← pow_add yc m₁ 2, ← pow_add xc m₂ 2, ← pow_add, ← pow_add,
          show (m₂ + 2) * m₁ + (m₂ + 1) * 2 = (m₁ + 2) * m₂ + (m₁ + 1) * 2 by ring]; ring
    _ = 0 := by rw [hbal]; ring

/-- `paramAC1` satisfies the Gellerstedt characteristic equation on `(0, 1)`. -/
theorem isGellerstedtCharacteristic_paramAC1 {m₁ m₂ : ℕ} {x₀ s : ℝ}
    (hm₁ : Odd m₁) (hm₂ : Even m₂) (hx₀ : x₀ < 0) (hs : s ∈ Ioo 0 1) :
    IsGellerstedtCharacteristic m₁ m₂ (paramAC1 m₁ m₂ x₀) s :=
  isGellerstedtCharacteristic_half_re_arc (2 * x₀) (vertexC1Y m₁ m₂ x₀)
    (paramAC1_apply m₁ m₂ x₀) (hasDerivAt_id s : HasDerivAt (fun r : ℝ ↦ r) 1 s) hs.1.le hs.2
    (by rw [vertex_neg_pow hm₁ (by linarith) (vertexC1Y_def m₁ m₂ x₀),
      show (-2 * x₀ : ℝ) = -(2 * x₀) by ring, (hm₂.add even_two).neg_pow])

/-- `paramBC1` satisfies the Gellerstedt characteristic equation. -/
theorem isGellerstedtCharacteristic_paramBC1 {m₁ m₂ : ℕ} {x₀ : ℝ}
    (hm₁ : Odd m₁) (hm₂ : Even m₂) (hx₀ : x₀ < 0) (t : ℝ) :
    IsGellerstedtCharacteristic m₁ m₂ (paramBC1 m₁ m₂ x₀) t := by
  refine isGellerstedtCharacteristic_poly_arc (paramBC1_apply m₁ m₂ x₀)
    ((hasDerivAt_id t).const_sub 1) ?_
  rw [← mul_neg, vertex_neg_pow hm₁ (by linarith) (vertexC1Y_def m₁ m₂ x₀),
    show (-2 * x₀ : ℝ) = -(2 * x₀) by ring, (hm₂.add even_two).neg_pow,
    vertexC1X_def, rpow_half_pow_add_two]
  field_simp [(by positivity : ((m₂ : ℝ) + 2) ≠ 0)]

/-- `paramBC2` satisfies the Gellerstedt characteristic equation. -/
theorem isGellerstedtCharacteristic_paramBC2 {m₁ m₂ : ℕ} {x₀ : ℝ}
    (hm₁ : Odd m₁) (hx₀ : 0 < x₀) (t : ℝ) :
    IsGellerstedtCharacteristic m₁ m₂ (paramBC2 m₁ m₂ x₀) t := by
  refine isGellerstedtCharacteristic_poly_arc (paramBC2_apply m₁ m₂ x₀) (hasDerivAt_id t) ?_
  rw [← mul_neg, vertex_neg_pow hm₁ (by linarith) (vertexC2Y_def m₁ m₂ x₀),
    vertexC2X_def, rpow_half_pow_add_two]
  field_simp [(by positivity : ((m₂ : ℝ) + 2) ≠ 0)]

/-- `paramAC2` satisfies the Gellerstedt characteristic equation on `(0, 1)`. -/
theorem isGellerstedtCharacteristic_paramAC2 {m₁ m₂ : ℕ} {x₀ s : ℝ}
    (hm₁ : Odd m₁) (hx₀ : 0 < x₀) (hs : s ∈ Ioo 0 1) :
    IsGellerstedtCharacteristic m₁ m₂ (paramAC2 m₁ m₂ x₀) s :=
  isGellerstedtCharacteristic_half_re_arc (2 * x₀) (vertexC2Y m₁ m₂ x₀)
    (paramAC2_apply m₁ m₂ x₀) ((hasDerivAt_id s).const_sub 1)
    (sub_nonneg.mpr hs.2.le) (sub_lt_self 1 hs.1)
    (vertex_neg_pow hm₁ (by linarith) (vertexC2Y_def m₁ m₂ x₀))

/-- `paramAC3` satisfies the Gellerstedt characteristic equation on `(0, 1)`. -/
theorem isGellerstedtCharacteristic_paramAC3 {m₁ m₂ : ℕ} {y₀ s : ℝ}
    (hm₁ : Odd m₁) (hy₀ : y₀ < 0) (hs : s ∈ Ioo 0 1) :
    IsGellerstedtCharacteristic m₁ m₂ (paramAC3 m₁ m₂ y₀) s := by
  have hsw := isGellerstedtCharacteristic_half_re_arc (m₁ := m₂) (m₂ := m₁) (2 * y₀)
    (vertexC3X m₁ m₂ y₀) (Γ := fun r ↦ ⟨(paramAC3 m₁ m₂ y₀ r).im, (paramAC3 m₁ m₂ y₀ r).re⟩)
    (fun r ↦ by simp [paramAC3_apply]) (hasDerivAt_id s : HasDerivAt (fun r : ℝ ↦ r) 1 s)
    hs.1.le hs.2 (by
      rw [vertexC3X_pow hy₀, show (2 * y₀) ^ (m₁ + 2) = -((-2 * y₀) ^ (m₁ + 2)) by
        rw [show (-2 * y₀ : ℝ) = -(2 * y₀) by ring, (hm₁.add_even even_two).neg_pow, neg_neg]]
      ring)
  rw [isGellerstedtCharacteristic_iff] at hsw ⊢; dsimp only at hsw; linear_combination hsw

/-- `paramBC3` satisfies the Gellerstedt characteristic equation. -/
theorem isGellerstedtCharacteristic_paramBC3 {m₁ m₂ : ℕ} {y₀ : ℝ}
    (hm₁ : Odd m₁) (hy₀ : y₀ < 0) (t : ℝ) :
    IsGellerstedtCharacteristic m₁ m₂ (paramBC3 m₁ m₂ y₀) t := by
  refine isGellerstedtCharacteristic_poly_arc (paramBC3_apply m₁ m₂ y₀)
    ((hasDerivAt_id t).const_sub 1) ?_
  have hyc : -(vertexC3Y m₁ y₀ ^ (m₁ + 2)) = (1 / 4 : ℝ) * (-2 * y₀) ^ (m₁ + 2) := by
    rw [← (hm₁.add_even even_two).neg_pow, vertexC3Y_def,
      show -((1 / 2 : ℝ) ^ ((2 : ℝ) / (m₁ + 2)) * (2 * y₀)) =
        (1 / 2 : ℝ) ^ ((2 : ℝ) / (m₁ + 2)) * (-2 * y₀) by ring, rpow_half_pow_add_two]
  rw [← mul_neg, hyc, vertexC3X_pow hy₀]
  field_simp [(by positivity : ((m₁ : ℝ) + 2) ≠ 0)]

end CharacteristicODE

/-! ### 2. Characteristic Directional Derivatives and Boundary Vanishing -/

section CharacteristicDerivatives

/-- Characteristic directional derivative
`∂₊ u = |x|^{-m₂/2} (|x|^{m₂/2} u_y + |y|^{m₁/2} u_x)`. -/
def charDerivPlus (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  |z.re| ^ (-(m₂ : ℝ) / 2) * (|z.re| ^ ((m₂ : ℝ) / 2) * fderiv ℝ u z Complex.I +
    |z.im| ^ ((m₁ : ℝ) / 2) * fderiv ℝ u z 1)

/-- Evaluation formula for `charDerivPlus`. -/
theorem charDerivPlus_apply (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    charDerivPlus m₁ m₂ u z = |z.re| ^ (-(m₂ : ℝ) / 2) * (|z.re| ^ ((m₂ : ℝ) / 2) *
      fderiv ℝ u z Complex.I + |z.im| ^ ((m₁ : ℝ) / 2) * fderiv ℝ u z 1) := by
  unfold charDerivPlus; rfl

/-- Characteristic directional derivative
`∂₋ u = |x|^{-m₂/2} (|x|^{m₂/2} u_y - |y|^{m₁/2} u_x)` along `AC`. -/
def charDerivMinus (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) : ℝ :=
  |z.re| ^ (-(m₂ : ℝ) / 2) * (|z.re| ^ ((m₂ : ℝ) / 2) * fderiv ℝ u z Complex.I -
    |z.im| ^ ((m₁ : ℝ) / 2) * fderiv ℝ u z 1)

/-- Evaluation formula for `charDerivMinus`. -/
theorem charDerivMinus_apply (m₁ m₂ : ℕ) (u : ℂ → ℝ) (z : ℂ) :
    charDerivMinus m₁ m₂ u z = |z.re| ^ (-(m₂ : ℝ) / 2) * (|z.re| ^ ((m₂ : ℝ) / 2) *
      fderiv ℝ u z Complex.I - |z.im| ^ ((m₁ : ℝ) / 2) * fderiv ℝ u z 1) := by
  unfold charDerivMinus; rfl

private lemma abs_rpow_half_sq (r : ℝ) (k : ℕ) : (|r| ^ ((k : ℝ) / 2)) ^ 2 = |r| ^ k := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]; norm_num [Real.rpow_natCast]

private lemma complex_deriv_re_im {Γ : ℝ → ℂ} {t : ℝ} (hΓ : DifferentiableAt ℝ Γ t) :
    (deriv Γ t).re = deriv (fun s ↦ (Γ s).re) t ∧
      (deriv Γ t).im = deriv (fun s ↦ (Γ s).im) t :=
  ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hΓ.hasDerivAt).deriv.symm,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hΓ.hasDerivAt).deriv.symm⟩

private lemma deriv_comp_complex_tan {u : ℂ → ℝ} {Γ : ℝ → ℂ} {t : ℝ}
    (hu : DifferentiableAt ℝ u (Γ t)) (hΓ : DifferentiableAt ℝ Γ t)
    (hdir : deriv (u ∘ Γ) t = 0) :
    deriv (fun s ↦ (Γ s).re) t * fderiv ℝ u (Γ t) 1 +
      deriv (fun s ↦ (Γ s).im) t * fderiv ℝ u (Γ t) Complex.I = 0 := by
  obtain ⟨hdx, hdy⟩ := complex_deriv_re_im hΓ
  have hbasis : deriv Γ t =
      deriv (fun s ↦ (Γ s).re) t • (1 : ℂ) + deriv (fun s ↦ (Γ s).im) t • Complex.I :=
    Complex.ext (by simp [hdx]) (by simp [hdy])
  rw [← hdir, (hu.hasFDerivAt.comp_hasDerivAt t hΓ.hasDerivAt).deriv, hbasis, map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul]

/-- Factorization `∂₊ u · ∂₋ u = |x|^{-m₂} (|x|^{m₂} u_y² + y^{m₁} u_x²)` for `Odd m₁`,
`z.im ≤ 0`, and `z.re ≠ 0`. -/
theorem charDerivPlus_mul_charDerivMinus {m₁ m₂ : ℕ} {u : ℂ → ℝ} {z : ℂ}
    (hm₁ : Odd m₁) (hy : z.im ≤ 0) (hx : z.re ≠ 0) :
    charDerivPlus m₁ m₂ u z * charDerivMinus m₁ m₂ u z =
      |z.re| ^ (-(m₂ : ℝ)) *
        (|z.re| ^ m₂ * (fderiv ℝ u z Complex.I) ^ 2 + z.im ^ m₁ * (fderiv ℝ u z 1) ^ 2) := by
  have hx_neg : |z.re| ^ (-(m₂ : ℝ) / 2) * |z.re| ^ (-(m₂ : ℝ) / 2) = |z.re| ^ (-(m₂ : ℝ)) := by
    rw [← Real.rpow_add (abs_pos.mpr hx)]; congr 1; ring
  have hy_sq : (|z.im| ^ ((m₁ : ℝ) / 2)) ^ 2 = -(z.im ^ m₁) := by
    rw [abs_rpow_half_sq, abs_of_nonpos hy, hm₁.neg_pow]
  rw [charDerivPlus_apply, charDerivMinus_apply]
  calc _ = (|z.re| ^ (-(m₂ : ℝ) / 2) * |z.re| ^ (-(m₂ : ℝ) / 2)) *
        ((|z.re| ^ ((m₂ : ℝ) / 2)) ^ 2 * (fderiv ℝ u z Complex.I) ^ 2 -
          (|z.im| ^ ((m₁ : ℝ) / 2)) ^ 2 * (fderiv ℝ u z 1) ^ 2) := by ring
    _ = _ := by rw [hx_neg, abs_rpow_half_sq, hy_sq]; ring

/-- Along `paramAC1`, vanishing of `deriv (u ∘ paramAC1)` implies `charDerivMinus m₁ m₂ u = 0`. -/
theorem charDerivMinus_eq_zero_of_paramAC1 {m₁ m₂ : ℕ} {x₀ s : ℝ} {u : ℂ → ℝ}
    (hm₁ : Odd m₁) (hm₂ : Even m₂) (hx₀ : x₀ < 0) (hs : s ∈ Ioo 0 1)
    (hu : DifferentiableAt ℝ u (paramAC1 m₁ m₂ x₀ s))
    (hdir : deriv (u ∘ paramAC1 m₁ m₂ x₀) s = 0) :
    charDerivMinus m₁ m₂ u (paramAC1 m₁ m₂ x₀ s) = 0 := by
  let Γ := paramAC1 m₁ m₂ x₀
  have hΓ := ((contDiff_paramAC1 m₁ m₂ x₀).differentiableOn one_ne_zero).differentiableAt
    (Icc_mem_nhds hs.1 hs.2)
  have htan := deriv_comp_complex_tan hu hΓ hdir
  have hchar := (isGellerstedtCharacteristic_iff m₁ m₂ Γ s).mp
    (isGellerstedtCharacteristic_paramAC1 hm₁ hm₂ hx₀ hs)
  have hre : HasDerivAt (fun r ↦ (Γ r).re) _ s :=
    (hasDerivAt_half_rpow (k := m₁) (l := m₂) (c := 2 * x₀) (hasDerivAt_id s)
      hs.1.le hs.2).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp [Γ, paramAC1_apply])
  have hdx : 0 ≤ deriv (fun r ↦ (Γ r).re) s := by
    rw [hre.deriv]; simp only [id_eq]
    have h1 : 0 ≤ -(2 * x₀) := by linarith
    have h3 : 0 ≤ s := hs.1.le
    have h2 : 0 ≤ 1 - (1 / 2 : ℝ) * s ^ (m₁ + 2) := by
      linarith [pow_lt_one₀ h3 hs.2 (by omega : m₁ + 2 ≠ 0)]
    positivity
  have hdy : deriv (fun r ↦ (Γ r).im) s < 0 := by
    rw [(hasDerivAt_im_paramAC1 m₁ m₂ x₀ s).deriv]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos (vertexC1Y_neg hx₀)) hs.1
  have hy : (Γ s).im ≤ 0 := by
    simpa [Γ, paramAC1_apply] using
      mul_nonpos_of_nonpos_of_nonneg (vertexC1Y_neg hx₀).le (sq_nonneg s)
  have hsq : (|(Γ s).im| ^ ((m₁ : ℝ) / 2) * -deriv (fun r ↦ (Γ r).im) s) ^ 2 =
      (|(Γ s).re| ^ ((m₂ : ℝ) / 2) * deriv (fun r ↦ (Γ r).re) s) ^ 2 := by
    rw [mul_pow, mul_pow, abs_rpow_half_sq, abs_rpow_half_sq, abs_of_nonpos hy,
      hm₁.neg_pow, hm₂.pow_abs]
    exact Eq.symm (by linear_combination -hchar)
  have heq := (sq_eq_sq₀ (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by linarith))
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hdx)).mp hsq
  have hinner : |(Γ s).re| ^ ((m₂ : ℝ) / 2) * fderiv ℝ u (Γ s) Complex.I -
      |(Γ s).im| ^ ((m₁ : ℝ) / 2) * fderiv ℝ u (Γ s) 1 = 0 :=
    mul_left_cancel₀ (show -deriv (fun r ↦ (Γ r).im) s ≠ 0 by linarith) (by
      linear_combination -|(Γ s).re| ^ ((m₂ : ℝ) / 2) * htan - fderiv ℝ u (Γ s) 1 * heq)
  rw [charDerivMinus_apply, hinner, mul_zero]

/-- Pure polynomial vanishing of `gellerstedtQuadraticForm` and the boundary flux of
`gellerstedtFlux` at any point where `Γ` is characteristic with nonzero velocity and `u ∘ Γ` has
zero derivative. -/
theorem gellerstedtQuadraticForm_and_flux_eq_zero_of_characteristic_zero
    {m₁ m₂ : ℕ} {u : ℂ → ℝ} {Γ : ℝ → ℂ} {t : ℝ}
    (hchar : IsGellerstedtCharacteristic m₁ m₂ Γ t)
    (hnz : deriv (fun s ↦ (Γ s).re) t ≠ 0 ∨ deriv (fun s ↦ (Γ s).im) t ≠ 0)
    (hu : DifferentiableAt ℝ u (Γ t)) (hΓ : DifferentiableAt ℝ Γ t)
    (hdir : deriv (u ∘ Γ) t = 0) :
    gellerstedtQuadraticForm m₁ m₂ u (Γ t) = 0 ∧
      fluxFun (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re)
        (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) Γ t = 0 := by
  let x := (Γ t).re; let y := (Γ t).im
  let dx := deriv (fun s ↦ (Γ s).re) t; let dy := deriv (fun s ↦ (Γ s).im) t
  let u₁ := fderiv ℝ u (Γ t) 1; let u₂ := fderiv ℝ u (Γ t) Complex.I
  obtain ⟨hdx, hdy⟩ := complex_deriv_re_im hΓ
  have htan : dx * u₁ + dy * u₂ = 0 := deriv_comp_complex_tan hu hΓ hdir
  rw [isGellerstedtCharacteristic_iff] at hchar
  change -(y ^ m₁) * dy ^ 2 - x ^ m₂ * dx ^ 2 = 0 at hchar
  rw [gellerstedtQuadraticForm_apply, fluxFun_apply, gellerstedtFlux_re, gellerstedtFlux_im,
    hdx, hdy]
  change y ^ m₁ * u₁ ^ 2 + x ^ m₂ * u₂ ^ 2 = 0 ∧ (-(y ^ m₁) * u₁) * dy - (-(x ^ m₂) * u₂) * dx = 0
  rcases hnz with hdx0 | hdy0
  · refine ⟨mul_left_cancel₀ (pow_ne_zero 2 hdx0) ?_, mul_left_cancel₀ hdx0 ?_⟩
    · linear_combination (y ^ m₁ * (dx * u₁ - dy * u₂)) * htan - u₂ ^ 2 * hchar
    · linear_combination -(y ^ m₁ * dy) * htan - u₂ * hchar
  · refine ⟨mul_left_cancel₀ (pow_ne_zero 2 hdy0) ?_, mul_left_cancel₀ hdy0 ?_⟩
    · linear_combination (x ^ m₂ * (dy * u₂ - dx * u₁)) * htan - u₁ ^ 2 * hchar
    · linear_combination (x ^ m₂ * dx) * htan + u₁ * hchar

end CharacteristicDerivatives

/-! ### 3. Pohožaev Weights, Boundary Vanishing, and Integration by Parts -/

section PohozaevSteps

/-- Second Pohožaev boundary flux field
`ω₂ = -2 F(u) (-(m₁ + 2) x, -(m₂ + 2) y) - (m₁ + m₂ + m₁ m₂) u (-y^{m₁} u_x, -x^{m₂} u_y)`. -/
def pohozaevFlux2 (m₁ m₂ : ℕ) (u : ℂ → ℝ) (F : ℝ → ℝ) (z : ℂ) : ℂ :=
  -(2 * F (u z)) • ⟨-((m₁ + 2 : ℝ) * z.re), -((m₂ + 2 : ℝ) * z.im)⟩ -
    (((m₁ : ℝ) + m₂ + m₁ * m₂) * u z) • gellerstedtFlux m₁ m₂ u z

/-- Evaluation formula for `pohozaevFlux2`. -/
theorem pohozaevFlux2_apply (m₁ m₂ : ℕ) (u : ℂ → ℝ) (F : ℝ → ℝ) (z : ℂ) :
    pohozaevFlux2 m₁ m₂ u F z = -(2 * F (u z)) • ⟨-((m₁ + 2 : ℝ) * z.re), -((m₂ + 2 : ℝ) * z.im)⟩
      - (((m₁ : ℝ) + m₂ + m₁ * m₂) * u z) • gellerstedtFlux m₁ m₂ u z := by
  unfold pohozaevFlux2; rfl

/-- Outward boundary flux integrand of `gellerstedtPohozaevFlux m₁ m₂ u` along `γ`. -/
def pohozaevIntegrand1 (m₁ m₂ : ℕ) (u : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  fluxFun (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).re)
    (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).im) γ t

/-- Evaluation formula for `pohozaevIntegrand1`. -/
theorem pohozaevIntegrand1_apply (m₁ m₂ : ℕ) (u : ℂ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    pohozaevIntegrand1 m₁ m₂ u γ t = fluxFun (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).re)
      (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).im) γ t := by
  unfold pohozaevIntegrand1; rfl

/-- Outward boundary flux integrand of `pohozaevFlux2 m₁ m₂ u F` along `γ`. -/
def pohozaevIntegrand2 (m₁ m₂ : ℕ) (u : ℂ → ℝ) (F : ℝ → ℝ) (γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  fluxFun (fun w ↦ (pohozaevFlux2 m₁ m₂ u F w).re)
    (fun w ↦ (pohozaevFlux2 m₁ m₂ u F w).im) γ t

/-- Evaluation formula for `pohozaevIntegrand2`. -/
theorem pohozaevIntegrand2_apply (m₁ m₂ : ℕ) (u : ℂ → ℝ) (F : ℝ → ℝ) (γ : ℝ → ℂ) (t : ℝ) :
    pohozaevIntegrand2 m₁ m₂ u F γ t = fluxFun (fun w ↦ (pohozaevFlux2 m₁ m₂ u F w).re)
      (fun w ↦ (pohozaevFlux2 m₁ m₂ u F w).im) γ t := by
  unfold pohozaevIntegrand2; rfl

/-- Pointwise vanishing of `pohozaevIntegrand2` when `u (γ t) = 0` and `F 0 = 0`. -/
theorem pohozaevIntegrand2_eq_zero_of_zero {m₁ m₂ : ℕ} {u : ℂ → ℝ} {F : ℝ → ℝ}
    {γ : ℝ → ℂ} {t : ℝ} (hu : u (γ t) = 0) (hF0 : F 0 = 0) :
    pohozaevIntegrand2 m₁ m₂ u F γ t = 0 := by
  rw [pohozaevIntegrand2_apply, fluxFun_apply, pohozaevFlux2_apply, hu, hF0]; simp

/-- Pointwise vanishing of `pohozaevIntegrand1` along a zero-Dirichlet characteristic curve. -/
theorem pohozaevIntegrand1_eq_zero_of_characteristic_zero
    {m₁ m₂ : ℕ} {u : ℂ → ℝ} {Γ : ℝ → ℂ} {t : ℝ}
    (hchar : IsGellerstedtCharacteristic m₁ m₂ Γ t)
    (hnz : deriv (fun s ↦ (Γ s).re) t ≠ 0 ∨ deriv (fun s ↦ (Γ s).im) t ≠ 0)
    (hu : DifferentiableAt ℝ u (Γ t)) (hΓ : DifferentiableAt ℝ Γ t)
    (hdir : deriv (u ∘ Γ) t = 0) :
    pohozaevIntegrand1 m₁ m₂ u Γ t = 0 := by
  obtain ⟨hQ, hF⟩ := gellerstedtQuadraticForm_and_flux_eq_zero_of_characteristic_zero
    hchar hnz hu hΓ hdir
  rw [pohozaevIntegrand1_apply, fluxFun_apply, gellerstedtPohozaevFlux_re,
    gellerstedtPohozaevFlux_im]
  rw [fluxFun_apply] at hF
  linear_combination 2 * gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u (Γ t) * hF -
    (((m₁ + 2 : ℝ) * (Γ t).re) * (deriv Γ t).im -
      ((m₂ + 2 : ℝ) * (Γ t).im) * (deriv Γ t).re) * hQ

/-- Interval-integral vanishing of `pohozaevIntegrand2` where `u ∘ γ = 0` and `F 0 = 0`. -/
theorem intervalIntegral_pohozaevIntegrand2_eq_zero {m₁ m₂ : ℕ} {u : ℂ → ℝ} {F : ℝ → ℝ}
    {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hu : ∀ t ∈ Icc a b, u (γ t) = 0) (hF0 : F 0 = 0) :
    ∫ t in a..b, pohozaevIntegrand2 m₁ m₂ u F γ t = 0 := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
    pohozaevIntegrand2_eq_zero_of_zero (hu t (Ioc_subset_Icc_self ht)) hF0

private lemma filledHull_eq_closure_of_piecewiseC1 {γ : ℝ → ℂ} {Ω : Set ℂ}
    (hΩ : Ω = filledHull (γ '' uIcc 0 3) \ (γ '' uIcc 0 3))
    (hC1 : IsPiecewiseC1On γ 0 3) (hclosed : γ 0 = γ 3) (hinj : InjOn γ (Ico 0 3)) :
    filledHull (γ '' uIcc 0 3) = closure Ω := by
  have hC : IsJordanCurve (γ '' uIcc 0 3) := by
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)]
    exact isJordanCurve_image_Icc (by norm_num)
      (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ hC1.continuousOn) hclosed hinj
  exact (hΩ ▸ hC.closure_filledHull_sdiff).symm

private lemma intervalIntegral_pohozaevIntegrand1_arc_zero
    {m₁ m₂ : ℕ} {U Ω : Set ℂ} {u : ℂ → ℝ} {γ Γ : ℝ → ℂ} (c : ℝ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2)
    (hΩ : Ω = filledHull (γ '' uIcc 0 3) \ (γ '' uIcc 0 3))
    (hC1 : IsPiecewiseC1On γ 0 3) (hclosed : γ 0 = γ 3) (hinj : InjOn γ (Ico 0 3))
    (hU : IsOpen U) (hregion : closure Ω ⊆ U) (hu : ContDiffOn ℝ 2 u U)
    (hΓ : ContDiffOn ℝ 1 Γ (Icc 0 1)) (heq : EqOn γ (fun t ↦ Γ (t - c)) (Ioo c (c + 1)))
    (hchar : ∀ s ∈ Ioo (0 : ℝ) 1, IsGellerstedtCharacteristic m₁ m₂ Γ s)
    (hnz : ∀ s ∈ Ioo (0 : ℝ) 1,
      deriv (fun r ↦ (Γ r).re) s ≠ 0 ∨ deriv (fun r ↦ (Γ r).im) s ≠ 0)
    (huz : ∀ t ∈ Icc c (c + 1), u (γ t) = 0) :
    ∫ t in c..(c + 1), pohozaevIntegrand1 m₁ m₂ u γ t = 0 := by
  have hcl := filledHull_eq_closure_of_piecewiseC1 hΩ hC1 hclosed hinj
  rw [intervalIntegral.integral_of_le (by linarith), ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
  have hs : t - c ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.1, sub_lt_iff_lt_add'.mpr ht.2⟩
  have hΓ_d := (hΓ.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hs.1 hs.2)
  have hγ_h : HasDerivAt γ (deriv Γ (t - c)) t :=
    ((hΓ_d.hasDerivAt.scomp t ((hasDerivAt_id t).sub_const c)).congr_deriv
      (one_smul _ _)).congr_of_eventuallyEq
      (eventuallyEq_iff_exists_mem.mpr ⟨Ioo c (c + 1), isOpen_Ioo.mem_nhds ht, heq⟩)
  have hre : deriv (fun r ↦ (γ r).re) t = deriv (fun r ↦ (Γ r).re) (t - c) := by
    rw [← (complex_deriv_re_im hγ_h.differentiableAt).1, hγ_h.deriv, (complex_deriv_re_im hΓ_d).1]
  have him : deriv (fun r ↦ (γ r).im) t = deriv (fun r ↦ (Γ r).im) (t - c) := by
    rw [← (complex_deriv_re_im hγ_h.differentiableAt).2, hγ_h.deriv, (complex_deriv_re_im hΓ_d).2]
  have hmem_t : γ t ∈ U := hregion (hcl ▸ subset_filledHull ⟨t,
    uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩)
  have hev_z : u ∘ γ =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := eventuallyEq_iff_exists_mem.mpr
    ⟨Ioo c (c + 1), isOpen_Ioo.mem_nhds ht, fun r hr ↦ huz r (Ioo_subset_Icc_self hr)⟩
  exact pohozaevIntegrand1_eq_zero_of_characteristic_zero
    (by have hc := hchar (t - c) hs
        rw [isGellerstedtCharacteristic_iff] at hc ⊢; rw [hre, him, heq ht]; exact hc)
    (by rw [hre, him]; exact hnz (t - c) hs)
    (((hu _ hmem_t).contDiffAt (hU.mem_nhds hmem_t)).differentiableAt (by norm_num))
    hγ_h.differentiableAt (by rw [hev_z.deriv_eq, deriv_const'])

private lemma contDiffOn_gellerstedt_fields {m₁ m₂ : ℕ} {U : Set ℂ} {u : ℂ → ℝ}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    ContDiffOn ℝ 1 (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re) U ∧
      ContDiffOn ℝ 1 (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) U ∧
      ContDiffOn ℝ 1 (gellerstedtQuadraticForm m₁ m₂ u) U ∧
      ContDiffOn ℝ 1 (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).re) U ∧
      ContDiffOn ℝ 1 (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).im) U := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu.fderiv_of_isOpen hU (by norm_num)
  have hu1 := (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd
  have huI := (ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd
  have hre : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.re) U := Complex.reCLM.contDiff.contDiffOn
  have him : ContDiffOn ℝ 1 (fun w : ℂ ↦ w.im) U := Complex.imCLM.contDiff.contDiffOn
  have hFx : ContDiffOn ℝ 1 (fun w ↦ (gellerstedtFlux m₁ m₂ u w).re) U :=
    (funext (gellerstedtFlux_re m₁ m₂ u)).symm ▸ ((him.pow m₁).neg).mul hu1
  have hFy : ContDiffOn ℝ 1 (fun w ↦ (gellerstedtFlux m₁ m₂ u w).im) U :=
    (funext (gellerstedtFlux_im m₁ m₂ u)).symm ▸ ((hre.pow m₂).neg).mul huI
  have hQ : ContDiffOn ℝ 1 (gellerstedtQuadraticForm m₁ m₂ u) U :=
    (funext (gellerstedtQuadraticForm_apply m₁ m₂ u)).symm ▸
      ((him.pow m₁).mul (hu1.pow 2)).add ((hre.pow m₂).mul (huI.pow 2))
  have hDu : ContDiffOn ℝ 1 (gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u) U :=
    (funext (gellerstedtEulerDeriv_apply (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u)).symm ▸
      ((contDiffOn_const.mul hre).mul hu1).sub ((contDiffOn_const.mul him).mul huI)
  refine ⟨hFx, hFy, hQ, ?_, ?_⟩
  · exact (funext (gellerstedtPohozaevFlux_re m₁ m₂ u)).symm ▸
      ((contDiffOn_const.mul hDu).mul hFx).sub (hQ.mul (contDiffOn_const.mul hre))
  · exact (funext (gellerstedtPohozaevFlux_im m₁ m₂ u)).symm ▸
      ((contDiffOn_const.mul hDu).mul hFy).sub (hQ.mul (contDiffOn_const.mul him))

private lemma integrableOn_of_contDiffOn_domain1 {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain1 m₁ m₂ x₀) (hx₀ : x₀ < 0) {U : Set ℂ}
    (hregion : closure D.domain ⊆ U) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    IntegrableOn f D.domain := by
  have hcl := filledHull_eq_closure_of_piecewiseC1 D.domain_def D.boundaryLoop_isPiecewiseC1On
    (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) (D.boundaryLoop_injOn hx₀)
  have hC := isCompact_uIcc.image_of_continuousOn
    D.boundaryLoop_isPiecewiseC1On.absolutelyContinuousOnInterval.continuousOn
  have hK : IsCompact (filledHull (D.boundaryLoop '' uIcc 0 3)) :=
    Metric.isCompact_of_isClosed_isBounded (IsClosed.isClosed_filledHull hC.isClosed)
      (isBounded_filledHull.mpr hC.isBounded)
  exact D.domain_def ▸ ((hf.continuousOn.mono (hcl ▸ hregion)).integrableOn_compact hK).mono_set
    sdiff_subset

private lemma green_flux_domain1 {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain1 m₁ m₂ x₀) (hx₀ : x₀ < 0) {U : Set ℂ} (hU : IsOpen U)
    (hregion : closure D.domain ⊆ U) (X Y g : ℂ → ℝ)
    (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U)
    (hdiv : EqOn (fun z ↦ fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I) g D.domain) :
    IntervalIntegrable (fluxFun X Y D.boundaryLoop) volume 0 3 ∧
      IntegrableOn g D.domain ∧
      ∫ t in (0 : ℝ)..3, fluxFun X Y D.boundaryLoop t = ∫ z in D.domain, g z := by
  have hcl := filledHull_eq_closure_of_piecewiseC1 D.domain_def D.boundaryLoop_isPiecewiseC1On
    (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) (D.boundaryLoop_injOn hx₀)
  have hAC := D.boundaryLoop_isPiecewiseC1On.absolutelyContinuousOnInterval
  have hG := green_ac_flux_jordan (by norm_num) hAC
    (by rw [D.boundaryLoop_zero, D.boundaryLoop_three]) (D.boundaryLoop_injOn hx₀) hU
    (hcl ▸ hregion) hX hY
  have hΩ_meas : MeasurableSet D.domain := D.domain_def ▸ (IsClosed.isOpen_filledHull_sdiff
    (isCompact_uIcc.image_of_continuousOn hAC.continuousOn).isClosed).measurableSet
  have hflux_eq := funext (fluxFun_apply X Y D.boundaryLoop)
  refine ⟨hflux_eq ▸ hG.1, (D.domain_def ▸ hG.2.1).congr_fun hdiv hΩ_meas, ?_⟩
  rw [hflux_eq, hG.2.2, D.jordanSign_boundaryLoop_eq_one hx₀, Int.cast_one, one_mul,
    ← D.domain_def, setIntegral_congr_fun hΩ_meas hdiv]

private lemma intervalIntegrable_sub_03 {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 3)
    (a b : ℝ) (ha : a ∈ Icc (0 : ℝ) 3) (hb : b ∈ Icc (0 : ℝ) 3) :
    IntervalIntegrable f volume a b :=
  h.mono_set (uIcc_subset_uIcc
    (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ ha)
    (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3) ▸ hb))

private lemma intervalIntegral_split_03 {f : ℝ → ℝ} (hi : IntervalIntegrable f volume 0 3) :
    ∫ t in (0 : ℝ)..3, f t =
      (∫ t in (0 : ℝ)..1, f t) + (∫ t in (1 : ℝ)..2, f t) + (∫ t in (2 : ℝ)..3, f t) := by
  have h01 := intervalIntegrable_sub_03 hi 0 1 (by norm_num) (by norm_num)
  have h12 := intervalIntegrable_sub_03 hi 1 2 (by norm_num) (by norm_num)
  have h23 := intervalIntegrable_sub_03 hi 2 3 (by norm_num) (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h01.trans h12) h23,
    ← intervalIntegral.integral_add_adjacent_intervals h01 h12]

private lemma domain1_green_split_vanish_02 {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain1 m₁ m₂ x₀) (hx₀ : x₀ < 0) {U : Set ℂ} (hU : IsOpen U)
    (hregion : closure D.domain ⊆ U) (X Y A B : ℂ → ℝ)
    (hX : ContDiffOn ℝ 1 X U) (hY : ContDiffOn ℝ 1 Y U) (hB : IntegrableOn B D.domain)
    (hdiv : EqOn (fun z ↦ fderiv ℝ X z 1 + fderiv ℝ Y z Complex.I) (fun z ↦ A z - B z) D.domain)
    (h02 : ∀ t ∈ Icc (0 : ℝ) 2, fluxFun X Y D.boundaryLoop t = 0) :
    IntegrableOn A D.domain ∧ IntervalIntegrable (fluxFun X Y D.boundaryLoop) volume 0 3 ∧
      ∫ z in D.domain, A z =
        (∫ z in D.domain, B z) + ∫ t in (2 : ℝ)..3, fluxFun X Y D.boundaryLoop t := by
  obtain ⟨hi, hint_g, hG⟩ :=
    green_flux_domain1 D hx₀ hU hregion X Y (fun z ↦ A z - B z) hX hY hdiv
  have hint_A : IntegrableOn A D.domain :=
    (show A = fun z ↦ (A z - B z) + B z from funext fun z ↦ by ring) ▸ hint_g.add hB
  have h02_zero : ∫ t in (0 : ℝ)..2, fluxFun X Y D.boundaryLoop t = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ h02 t (Ioc_subset_Icc_self ht)
  have hsplit : ∫ t in (0 : ℝ)..3, fluxFun X Y D.boundaryLoop t =
      ∫ t in (2 : ℝ)..3, fluxFun X Y D.boundaryLoop t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_03 hi 0 2 (by norm_num) (by norm_num))
      (intervalIntegrable_sub_03 hi 2 3 (by norm_num) (by norm_num)), h02_zero, zero_add]
  rw [hsplit, integral_sub hint_A hB] at hG; exact ⟨hint_A, hi, by linarith⟩

private lemma integral_boundaryLoop1_AC_zero {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain1 m₁ m₂ x₀) (hx₀ : x₀ < 0) (hm₁ : Odd m₁) (hm₂ : Even m₂)
    {U : Set ℂ} {u : ℂ → ℝ} (hU : IsOpen U) (hregion : closure D.domain ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hu_AC : ∀ t ∈ Icc (1 : ℝ) 2, u (D.boundaryLoop t) = 0) :
    ∫ t in (1 : ℝ)..2, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t = 0 := by
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
    intervalIntegral_pohozaevIntegrand1_arc_zero 1 (by norm_num) (by norm_num) D.domain_def
      D.boundaryLoop_isPiecewiseC1On (by rw [D.boundaryLoop_zero, D.boundaryLoop_three])
      (D.boundaryLoop_injOn hx₀) hU hregion hu (contDiff_paramAC1 m₁ m₂ x₀)
      (fun t ht ↦ by simp only [D.boundaryLoop_def, show ¬(t ≤ 1) by linarith [ht.1],
        show t ≤ 2 by linarith [ht.2], ↓reduceIte])
      (fun s hs ↦ isGellerstedtCharacteristic_paramAC1 hm₁ hm₂ hx₀ hs)
      (fun s hs ↦ Or.inr (by
        rw [(hasDerivAt_im_paramAC1 m₁ m₂ x₀ s).deriv]
        exact mul_ne_zero (mul_ne_zero two_ne_zero (vertexC1Y_neg hx₀).ne) hs.1.ne'))
      (by simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hu_AC)

/-- Pohožaev multiplier integration by parts for `Du · 𝒪(u)` on `Ω₁` when `u = 0` on `AC`. -/
theorem pohozaev_step1_euler_op {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain1 m₁ m₂ x₀) (hx₀ : x₀ < 0) (hm₁ : Odd m₁) (hm₂ : Even m₂)
    {U : Set ℂ} {u : ℂ → ℝ} (hU : IsOpen U) (hregion : closure D.domain ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hu_AC : ∀ t ∈ Icc (1 : ℝ) 2, u (D.boundaryLoop t) = 0) :
    IntegrableOn (fun z ↦ gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z *
        gellerstedtOp m₁ m₂ u z) D.domain ∧
      IntegrableOn (gellerstedtQuadraticForm m₁ m₂ u) D.domain ∧
      IntervalIntegrable (pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop) volume 0 3 ∧
      (∫ z in D.domain, gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z *
          gellerstedtOp m₁ m₂ u z) =
        ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2 *
            (∫ z in D.domain, gellerstedtQuadraticForm m₁ m₂ u z) +
          (1 / 2 : ℝ) *
            ((∫ t in (0 : ℝ)..1, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t) +
              (∫ t in (2 : ℝ)..3, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t)) := by
  let c : ℝ := (m₁ : ℝ) + m₂ + m₁ * m₂
  let g : ℂ → ℝ := fun z ↦ 2 * (gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z *
      gellerstedtOp m₁ m₂ u z) - c * gellerstedtQuadraticForm m₁ m₂ u z
  obtain ⟨_, _, hQ, hω₁x, hω₁y⟩ := contDiffOn_gellerstedt_fields (m₁ := m₁) (m₂ := m₂) hU hu
  obtain ⟨hi, hint_g, hG⟩ := green_flux_domain1 D hx₀ hU hregion _ _ g hω₁x hω₁y fun z hz ↦ by
    have hzU := hregion (subset_closure hz); dsimp only
    rw [← planarDiv_apply, pohozaev_div_identity ((hu z hzU).contDiffAt (hU.mem_nhds hzU))]
    dsimp [g, c]; ring
  have hint_Q := integrableOn_of_contDiffOn_domain1 D hx₀ hregion hQ
  have hint_DuO : IntegrableOn (fun z ↦ gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z *
      gellerstedtOp m₁ m₂ u z) D.domain :=
    (show (fun z ↦ gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z *
        gellerstedtOp m₁ m₂ u z) = fun z ↦ (1 / 2 : ℝ) *
        (g z + c * gellerstedtQuadraticForm m₁ m₂ u z) from
      funext fun z ↦ by dsimp [g]; ring).symm ▸ (hint_g.add (hint_Q.const_mul c)).const_mul _
  have hi1_eq := funext (pohozaevIntegrand1_apply m₁ m₂ u D.boundaryLoop)
  have hi1 : IntervalIntegrable (pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop) volume 0 3 :=
    hi1_eq ▸ hi
  refine ⟨hint_DuO, hint_Q, hi1, ?_⟩
  have hsplit := intervalIntegral_split_03 hi1
  rw [integral_boundaryLoop1_AC_zero D hx₀ hm₁ hm₂ hU hregion hu hu_AC, add_zero] at hsplit
  have hbdry : ∫ t in (0 : ℝ)..3, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t =
      2 * (∫ z in D.domain, gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z *
          gellerstedtOp m₁ m₂ u z) - c * ∫ z in D.domain, gellerstedtQuadraticForm m₁ m₂ u z := by
    rw [hi1_eq, hG]; change ∫ z in D.domain, (_ - _) = _
    rw [integral_sub (hint_DuO.const_mul 2) (hint_Q.const_mul c), integral_const_mul,
      integral_const_mul]
  linarith [hsplit, hbdry]

/-- Euler multiplier identity for `Du · f(u)` on `Ω₁` when `u = 0` on `σ₁ ∪ AC` and `F 0 = 0`. -/
theorem pohozaev_step2_euler_rhs {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain1 m₁ m₂ x₀) (hx₀ : x₀ < 0)
    {U : Set ℂ} {u : ℂ → ℝ} {F f : ℝ → ℝ}
    (hU : IsOpen U) (hregion : closure D.domain ⊆ U) (hu : ContDiffOn ℝ 2 u U)
    (hF : ContDiff ℝ 1 F) (hF' : ∀ r : ℝ, deriv F r = f r) (hF0 : F 0 = 0)
    (hu_bdry : ∀ t ∈ Icc (0 : ℝ) 2, u (D.boundaryLoop t) = 0) :
    IntegrableOn (fun z ↦ gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z * f (u z))
        D.domain ∧
      IntegrableOn (fun z ↦ F (u z)) D.domain ∧
      IntervalIntegrable (fluxFun (fun w ↦ F (u w) * (-(m₁ + 2 : ℝ) * w.re))
        (fun w ↦ F (u w) * (-(m₂ + 2 : ℝ) * w.im)) D.boundaryLoop) volume 0 3 ∧
      (∫ z in D.domain, gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z * f (u z)) =
        ((m₁ : ℝ) + m₂ + 4) * (∫ z in D.domain, F (u z)) +
          ∫ t in (2 : ℝ)..3, fluxFun (fun w ↦ F (u w) * (-(m₁ + 2 : ℝ) * w.re))
            (fun w ↦ F (u w) * (-(m₂ + 2 : ℝ) * w.im)) D.boundaryLoop t := by
  have hFu : ContDiffOn ℝ 1 (fun w ↦ F (u w)) U := hF.comp_contDiffOn (hu.of_le (by norm_num))
  have hint_Fu := integrableOn_of_contDiffOn_domain1 D hx₀ hregion hFu
  obtain ⟨h1, hi, hid⟩ := domain1_green_split_vanish_02 D hx₀ hU hregion
    (fun w ↦ F (u w) * (-(m₁ + 2 : ℝ) * w.re)) (fun w ↦ F (u w) * (-(m₂ + 2 : ℝ) * w.im))
    (fun z ↦ gellerstedtEulerDeriv (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) u z * f (u z))
    (fun z ↦ ((m₁ : ℝ) + m₂ + 4) * F (u z))
    (hFu.mul (contDiffOn_const.mul Complex.reCLM.contDiff.contDiffOn))
    (hFu.mul (contDiffOn_const.mul Complex.imCLM.contDiff.contDiffOn))
    (hint_Fu.const_mul ((m₁ : ℝ) + m₂ + 4))
    (fun z hz ↦ by
      have hzU := hregion (subset_closure hz)
      have huz_d := ((hu z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt (by norm_num)
      have hFz_d := (hF.contDiffAt (x := u z)).differentiableAt one_ne_zero
      have hFu_d : HasFDerivAt (fun w ↦ F (u w)) (f (u z) • fderiv ℝ u z) z := by
        have hc := hFz_d.hasDerivAt.comp_hasFDerivAt z huz_d.hasFDerivAt
        rwa [hFz_d.hasDerivAt.deriv, hF' (u z)] at hc
      have h1 : HasFDerivAt (fun w ↦ F (u w) * (-(m₁ + 2 : ℝ) * w.re)) _ z :=
        hFu_d.mul (Complex.reCLM.hasFDerivAt.const_mul _)
      have h2 : HasFDerivAt (fun w ↦ F (u w) * (-(m₂ + 2 : ℝ) * w.im)) _ z :=
        hFu_d.mul (Complex.imCLM.hasFDerivAt.const_mul _)
      dsimp only; rw [h1.fderiv, h2.fderiv]
      simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, one_re, I_im,
        smul_eq_mul, mul_one, gellerstedtEulerDeriv_apply]; ring)
    (fun t ht ↦ by simp only [fluxFun_apply, hu_bdry t ht, hF0, zero_mul, sub_self])
  rw [integral_const_mul] at hid; exact ⟨h1, hint_Fu, hi, hid⟩

/-- Testing the PDE against `u` on `Ω₁` when `u = 0` on `σ₁ ∪ AC`. -/
theorem pohozaev_step3_sol_rhs {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain1 m₁ m₂ x₀) (hx₀ : x₀ < 0)
    {U : Set ℂ} {u : ℂ → ℝ} {f : ℝ → ℝ}
    (hU : IsOpen U) (hregion : closure D.domain ⊆ U) (hu : ContDiffOn ℝ 2 u U)
    (hpde : ∀ z ∈ D.domain, gellerstedtOp m₁ m₂ u z = f (u z))
    (hu_bdry : ∀ t ∈ Icc (0 : ℝ) 2, u (D.boundaryLoop t) = 0) :
    IntegrableOn (fun z ↦ u z * f (u z)) D.domain ∧
      IntegrableOn (gellerstedtQuadraticForm m₁ m₂ u) D.domain ∧
      IntervalIntegrable (fluxFun (fun w ↦ u w * (gellerstedtFlux m₁ m₂ u w).re)
        (fun w ↦ u w * (gellerstedtFlux m₁ m₂ u w).im) D.boundaryLoop) volume 0 3 ∧
      (∫ z in D.domain, u z * f (u z)) =
        (∫ z in D.domain, gellerstedtQuadraticForm m₁ m₂ u z) +
          ∫ t in (2 : ℝ)..3, fluxFun (fun w ↦ u w * (gellerstedtFlux m₁ m₂ u w).re)
            (fun w ↦ u w * (gellerstedtFlux m₁ m₂ u w).im) D.boundaryLoop t := by
  obtain ⟨hFx, hFy, hQ, _, _⟩ := contDiffOn_gellerstedt_fields (m₁ := m₁) (m₂ := m₂) hU hu
  have hint_Q := integrableOn_of_contDiffOn_domain1 D hx₀ hregion hQ
  obtain ⟨h1, hi, hid⟩ := domain1_green_split_vanish_02 D hx₀ hU hregion
    (fun w ↦ u w * (gellerstedtFlux m₁ m₂ u w).re)
    (fun w ↦ u w * (gellerstedtFlux m₁ m₂ u w).im)
    (fun z ↦ u z * f (u z)) (gellerstedtQuadraticForm m₁ m₂ u)
    ((hu.of_le (by norm_num)).mul hFx) ((hu.of_le (by norm_num)).mul hFy) hint_Q
    (fun z hz ↦ by
      have hzU := hregion (subset_closure hz)
      have huz := (hu z hzU).contDiffAt (hU.mem_nhds hzU)
      have hFx_d := ((hFx z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
      have hFy_d := ((hFy z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
      dsimp only
      rw [← planarDiv_apply, planarDiv_mul_left (huz.differentiableAt (by norm_num)) hFx_d hFy_d,
        planarDiv_gellerstedtFlux_eq_gellerstedtOp huz, hpde z hz,
        gellerstedtFlux_re, gellerstedtFlux_im, gellerstedtQuadraticForm_apply]; ring)
    (fun t ht ↦ by simp only [fluxFun_apply, hu_bdry t ht, zero_mul, sub_self])
  exact ⟨h1, hint_Q, hi, hid⟩

end PohozaevSteps

/-! ### 4. Main Pohožaev Integral Identity Theorems -/

section MainTheorems

private lemma pohozaev_jordan_core {m₁ m₂ : ℕ} {γ : ℝ → ℂ} {Ω U : Set ℂ}
    {u : ℂ → ℝ} {F f : ℝ → ℝ}
    (hΩ : Ω = filledHull (γ '' uIcc 0 3) \ (γ '' uIcc 0 3))
    (hC1 : IsPiecewiseC1On γ 0 3) (hclosed : γ 0 = γ 3) (hinj : InjOn γ (Ico 0 3))
    (hσ : jordanSign γ 0 3 = 1) (hU : IsOpen U) (hregion : closure Ω ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hF : ContDiff ℝ 1 F) (hF' : ∀ r : ℝ, deriv F r = f r)
    (hpde : ∀ z ∈ Ω, gellerstedtOp m₁ m₂ u z = f (u z)) :
    IntegrableOn (fun z ↦ F (u z)) Ω ∧ IntegrableOn (fun z ↦ u z * f (u z)) Ω ∧
      IntervalIntegrable (pohozaevIntegrand1 m₁ m₂ u γ) volume 0 3 ∧
      IntervalIntegrable (pohozaevIntegrand2 m₁ m₂ u F γ) volume 0 3 ∧
      ((m₁ : ℝ) + m₂ + 4) * (∫ z in Ω, F (u z)) -
          ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2 * ∫ z in Ω, u z * f (u z) =
        (1 / 2 : ℝ) *
          ((∫ t in (0 : ℝ)..1, pohozaevIntegrand1 m₁ m₂ u γ t) +
            (∫ t in (1 : ℝ)..2, pohozaevIntegrand1 m₁ m₂ u γ t) +
            (∫ t in (2 : ℝ)..3, pohozaevIntegrand1 m₁ m₂ u γ t) +
            ((∫ t in (0 : ℝ)..1, pohozaevIntegrand2 m₁ m₂ u F γ t) +
              (∫ t in (1 : ℝ)..2, pohozaevIntegrand2 m₁ m₂ u F γ t) +
              (∫ t in (2 : ℝ)..3, pohozaevIntegrand2 m₁ m₂ u F γ t))) := by
  have hcl := filledHull_eq_closure_of_piecewiseC1 hΩ hC1 hclosed hinj
  have hp := pohozaev_integral_identity_jordan (by norm_num) hC1.absolutelyContinuousOnInterval
    hclosed hinj hU (hcl ▸ hregion) hu hF hF' fun z hz ↦ hpde z (hΩ ▸ hz)
  dsimp only at hp
  simp only [← pohozaevFlux2_apply, ← hΩ, hσ, Int.cast_one, mul_one] at hp
  rw [show fluxFun (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).re)
      (fun w ↦ (gellerstedtPohozaevFlux m₁ m₂ u w).im) γ = pohozaevIntegrand1 m₁ m₂ u γ by
        ext t; rw [pohozaevIntegrand1_apply],
    show fluxFun (fun w ↦ (pohozaevFlux2 m₁ m₂ u F w).re)
      (fun w ↦ (pohozaevFlux2 m₁ m₂ u F w).im) γ = pohozaevIntegrand2 m₁ m₂ u F γ by
        ext t; rw [pohozaevIntegrand2_apply]] at hp
  rcases hp with ⟨h1, h2, hi1, hi2, hid⟩
  refine ⟨h1, h2, hi1, hi2, ?_⟩
  rw [hid, intervalIntegral.integral_add hi1 hi2, intervalIntegral_split_03 hi1,
    intervalIntegral_split_03 hi2]

/-- Pohožaev-type integral identity on `Ω₁` (`x₀ < 0`) for `Odd m₁` and `Even m₂`, with Dirichlet
boundary condition `u = 0` on `σ₁` (`Icc 0 1`) and `AC` (`Icc 1 2`). -/
theorem theorem1 {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain1 m₁ m₂ x₀) (hx₀ : x₀ < 0) (hm₁ : Odd m₁) (hm₂ : Even m₂)
    {U : Set ℂ} {u : ℂ → ℝ} {F f : ℝ → ℝ}
    (hU : IsOpen U) (hregion : closure D.domain ⊆ U) (hu : ContDiffOn ℝ 2 u U)
    (hF : ContDiff ℝ 1 F) (hF' : ∀ r : ℝ, deriv F r = f r) (hF0 : F 0 = 0)
    (hpde : ∀ z ∈ D.domain, gellerstedtOp m₁ m₂ u z = f (u z))
    (hu_sigma : ∀ t ∈ Icc (0 : ℝ) 1, u (D.boundaryLoop t) = 0)
    (hu_AC : ∀ t ∈ Icc (1 : ℝ) 2, u (D.boundaryLoop t) = 0) :
    IntegrableOn (fun z ↦ F (u z)) D.domain ∧
      IntegrableOn (fun z ↦ u z * f (u z)) D.domain ∧
      IntervalIntegrable (pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop) volume 0 3 ∧
      IntervalIntegrable (pohozaevIntegrand2 m₁ m₂ u F D.boundaryLoop) volume 0 3 ∧
      ((m₁ : ℝ) + m₂ + 4) * (∫ z in D.domain, F (u z)) -
          ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2 * ∫ z in D.domain, u z * f (u z) =
        (1 / 2 : ℝ) *
          ((∫ t in (0 : ℝ)..1, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t) +
            (∫ t in (2 : ℝ)..3, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t) +
            (∫ t in (2 : ℝ)..3, pohozaevIntegrand2 m₁ m₂ u F D.boundaryLoop t)) := by
  obtain ⟨h1, h2, hi1, hi2, hid⟩ := pohozaev_jordan_core D.domain_def
    D.boundaryLoop_isPiecewiseC1On (by rw [D.boundaryLoop_zero, D.boundaryLoop_three])
    (D.boundaryLoop_injOn hx₀) (D.jordanSign_boundaryLoop_eq_one hx₀) hU hregion hu hF hF' hpde
  refine ⟨h1, h2, hi1, hi2, ?_⟩
  rw [hid, integral_boundaryLoop1_AC_zero D hx₀ hm₁ hm₂ hU hregion hu hu_AC,
    intervalIntegral_pohozaevIntegrand2_eq_zero (by norm_num) hu_sigma hF0,
    intervalIntegral_pohozaevIntegrand2_eq_zero (by norm_num) hu_AC hF0]; ring

/-- Introductory Pohožaev-type integral identity on `Ω₁` (`x₀ < 0`) for `Odd m₁` and `4 ∣ m₂`,
with `u = 0` on `σ₁ ∪ arcAC1`. -/
theorem theoremA {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain1 m₁ m₂ x₀) (hx₀ : x₀ < 0) (hm₁ : Odd m₁) (hm₂ : 4 ∣ m₂)
    {U : Set ℂ} {u : ℂ → ℝ} {F f : ℝ → ℝ}
    (hU : IsOpen U) (hregion : closure D.domain ⊆ U) (hu : ContDiffOn ℝ 2 u U)
    (hF : ContDiff ℝ 1 F) (hF' : ∀ r : ℝ, deriv F r = f r) (hF0 : F 0 = 0)
    (hpde : ∀ z ∈ D.domain, gellerstedtOp m₁ m₂ u z = f (u z))
    (hu_bdry : ∀ z ∈ D.upperArc '' Icc 0 1 ∪ arcAC1 m₁ m₂ x₀, u z = 0) :
    IntegrableOn (fun z ↦ F (u z)) D.domain ∧
      IntegrableOn (fun z ↦ u z * f (u z)) D.domain ∧
      IntervalIntegrable (pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop) volume 0 3 ∧
      IntervalIntegrable (pohozaevIntegrand2 m₁ m₂ u F D.boundaryLoop) volume 0 3 ∧
      ((m₁ : ℝ) + m₂ + 4) * (∫ z in D.domain, F (u z)) -
          ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2 * ∫ z in D.domain, u z * f (u z) =
        (1 / 2 : ℝ) *
          ((∫ t in (0 : ℝ)..1, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t) +
            (∫ t in (2 : ℝ)..3, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t) +
            (∫ t in (2 : ℝ)..3, pohozaevIntegrand2 m₁ m₂ u F D.boundaryLoop t)) := by
  have hm₂_even : Even m₂ := by rcases hm₂ with ⟨k, rfl⟩; exact ⟨2 * k, by ring⟩
  refine theorem1 D hx₀ hm₁ hm₂_even hU hregion hu hF hF' hF0 hpde (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · exact hu_bdry _ (Or.inl ⟨t, ht, by simp [D.boundaryLoop_def, ht.2]⟩)
  · refine hu_bdry _ (Or.inr ?_)
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp only [D.boundaryLoop_def, le_rfl, ↓reduceIte, D.upperArc_one, ← paramAC1_zero m₁ m₂ x₀]
      exact paramAC1_mem_arcAC1 hm₂ hx₀ le_rfl zero_le_one
    · simp only [D.boundaryLoop_def, show ¬(t ≤ 1) by linarith, ht.2, ↓reduceIte]
      exact paramAC1_mem_arcAC1 hm₂ hx₀ (sub_nonneg.mpr hlt.le) (by linarith [ht.2])

/-- Pohožaev-type integral identity on `Ω₂` (`0 < x₀`) for `Odd m₁` and arbitrary `m₂ : ℕ`, with
Dirichlet condition `u = 0` on `σ₂` (`Icc 0 1`) and `AC'` (`Icc 2 3`). -/
theorem theorem2 {m₁ m₂ : ℕ} {x₀ : ℝ}
    (D : TricomiDomain2 m₁ m₂ x₀) (hx₀ : 0 < x₀) (hm₁ : Odd m₁)
    {U : Set ℂ} {u : ℂ → ℝ} {F f : ℝ → ℝ}
    (hU : IsOpen U) (hregion : closure D.domain ⊆ U) (hu : ContDiffOn ℝ 2 u U)
    (hF : ContDiff ℝ 1 F) (hF' : ∀ r : ℝ, deriv F r = f r) (hF0 : F 0 = 0)
    (hpde : ∀ z ∈ D.domain, gellerstedtOp m₁ m₂ u z = f (u z))
    (hu_sigma : ∀ t ∈ Icc (0 : ℝ) 1, u (D.boundaryLoop t) = 0)
    (hu_AC : ∀ t ∈ Icc (2 : ℝ) 3, u (D.boundaryLoop t) = 0) :
    IntegrableOn (fun z ↦ F (u z)) D.domain ∧
      IntegrableOn (fun z ↦ u z * f (u z)) D.domain ∧
      IntervalIntegrable (pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop) volume 0 3 ∧
      IntervalIntegrable (pohozaevIntegrand2 m₁ m₂ u F D.boundaryLoop) volume 0 3 ∧
      ((m₁ : ℝ) + m₂ + 4) * (∫ z in D.domain, F (u z)) -
          ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2 * ∫ z in D.domain, u z * f (u z) =
        (1 / 2 : ℝ) *
          ((∫ t in (0 : ℝ)..1, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t) +
            (∫ t in (1 : ℝ)..2, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t) +
            (∫ t in (1 : ℝ)..2, pohozaevIntegrand2 m₁ m₂ u F D.boundaryLoop t)) := by
  obtain ⟨h1, h2, hi1, hi2, hid⟩ := pohozaev_jordan_core D.domain_def
    D.boundaryLoop_isPiecewiseC1On (by rw [D.boundaryLoop_zero, D.boundaryLoop_three])
    (D.boundaryLoop_injOn hx₀) (D.jordanSign_boundaryLoop_eq_one hx₀) hU hregion hu hF hF' hpde
  refine ⟨h1, h2, hi1, hi2, ?_⟩
  have hAC1 : ∫ t in (2 : ℝ)..3, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t = 0 := by
    simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using
      intervalIntegral_pohozaevIntegrand1_arc_zero 2 (by norm_num) (by norm_num) D.domain_def
        D.boundaryLoop_isPiecewiseC1On (by rw [D.boundaryLoop_zero, D.boundaryLoop_three])
        (D.boundaryLoop_injOn hx₀) hU hregion hu (contDiff_paramAC2 m₁ m₂ x₀)
        (fun t ht ↦ by simp only [D.boundaryLoop_def, show ¬(t ≤ 1) by linarith [ht.1],
          show ¬(t ≤ 2) by linarith [ht.1], ↓reduceIte])
        (fun s hs ↦ isGellerstedtCharacteristic_paramAC2 hm₁ hx₀ hs)
        (fun s hs ↦ Or.inr (by
          have hdim : HasDerivAt (fun r ↦ (paramAC2 m₁ m₂ x₀ r).im)
              (-2 * vertexC2Y m₁ m₂ x₀ * (1 - s)) s :=
            ((((hasDerivAt_pow 2 (1 - s)).comp s ((hasDerivAt_id s).const_sub 1)).const_mul
              (vertexC2Y m₁ m₂ x₀)).congr_of_eventuallyEq
              (Eventually.of_forall fun r ↦ by simp [paramAC2_apply])).congr_deriv
              (by norm_num; ring)
          rw [hdim.deriv]
          exact mul_ne_zero (mul_ne_zero (by norm_num) (vertexC2Y_neg hx₀).ne)
            (by linarith [hs.2])))
        (by simpa only [show (2 : ℝ) + 1 = 3 by norm_num] using hu_AC)
  rw [hid, hAC1, intervalIntegral_pohozaevIntegrand2_eq_zero (by norm_num) hu_sigma hF0,
    intervalIntegral_pohozaevIntegrand2_eq_zero (by norm_num) hu_AC hF0]; ring

/-- Pohožaev-type integral identity on `Ω₃` (`y₀ < 0`, including `Ω₄`) for `Odd m₁` and arbitrary
`m₂ : ℕ`, with Dirichlet condition `u = 0` on `σ₃` (`Icc 0 1`) and `AC''` (`Icc 1 2`). -/
theorem theorem3 {m₁ m₂ : ℕ} {y₀ : ℝ}
    (D : TricomiDomain3 m₁ m₂ y₀) (hy₀ : y₀ < 0) (hm₁ : Odd m₁)
    {U : Set ℂ} {u : ℂ → ℝ} {F f : ℝ → ℝ}
    (hU : IsOpen U) (hregion : closure D.domain ⊆ U) (hu : ContDiffOn ℝ 2 u U)
    (hF : ContDiff ℝ 1 F) (hF' : ∀ r : ℝ, deriv F r = f r) (hF0 : F 0 = 0)
    (hpde : ∀ z ∈ D.domain, gellerstedtOp m₁ m₂ u z = f (u z))
    (hu_sigma : ∀ t ∈ Icc (0 : ℝ) 1, u (D.boundaryLoop t) = 0)
    (hu_AC : ∀ t ∈ Icc (1 : ℝ) 2, u (D.boundaryLoop t) = 0) :
    IntegrableOn (fun z ↦ F (u z)) D.domain ∧
      IntegrableOn (fun z ↦ u z * f (u z)) D.domain ∧
      IntervalIntegrable (pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop) volume 0 3 ∧
      IntervalIntegrable (pohozaevIntegrand2 m₁ m₂ u F D.boundaryLoop) volume 0 3 ∧
      ((m₁ : ℝ) + m₂ + 4) * (∫ z in D.domain, F (u z)) -
          ((m₁ : ℝ) + m₂ + m₁ * m₂) / 2 * ∫ z in D.domain, u z * f (u z) =
        (1 / 2 : ℝ) *
          ((∫ t in (0 : ℝ)..1, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t) +
            (∫ t in (2 : ℝ)..3, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t) +
            (∫ t in (2 : ℝ)..3, pohozaevIntegrand2 m₁ m₂ u F D.boundaryLoop t)) := by
  obtain ⟨h1, h2, hi1, hi2, hid⟩ := pohozaev_jordan_core D.domain_def
    D.boundaryLoop_isPiecewiseC1On (by rw [D.boundaryLoop_zero, D.boundaryLoop_three])
    (D.boundaryLoop_injOn hy₀) (D.jordanSign_boundaryLoop_eq_one hy₀) hU hregion hu hF hF' hpde
  refine ⟨h1, h2, hi1, hi2, ?_⟩
  have hAC1 : ∫ t in (1 : ℝ)..2, pohozaevIntegrand1 m₁ m₂ u D.boundaryLoop t = 0 := by
    simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
      intervalIntegral_pohozaevIntegrand1_arc_zero 1 (by norm_num) (by norm_num) D.domain_def
        D.boundaryLoop_isPiecewiseC1On (by rw [D.boundaryLoop_zero, D.boundaryLoop_three])
        (D.boundaryLoop_injOn hy₀) hU hregion hu (contDiff_paramAC3 m₁ m₂ y₀)
        (fun t ht ↦ by simp only [D.boundaryLoop_def, show ¬(t ≤ 1) by linarith [ht.1],
          show t ≤ 2 by linarith [ht.2], ↓reduceIte])
        (fun s hs ↦ isGellerstedtCharacteristic_paramAC3 hm₁ hy₀ hs)
        (fun s hs ↦ Or.inl (by
          have hdre : HasDerivAt (fun r ↦ (paramAC3 m₁ m₂ y₀ r).re)
              (2 * vertexC3X m₁ m₂ y₀ * s) s :=
            (((hasDerivAt_pow 2 s).const_mul (vertexC3X m₁ m₂ y₀)).congr_of_eventuallyEq
              (Eventually.of_forall fun r ↦ by simp [paramAC3_apply])).congr_deriv
              (by norm_num; ring)
          rw [hdre.deriv]
          exact mul_ne_zero (mul_ne_zero two_ne_zero (vertexC3X_pos hy₀).ne') hs.1.ne'))
        (by simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using hu_AC)
  rw [hid, hAC1, intervalIntegral_pohozaevIntegrand2_eq_zero (by norm_num) hu_sigma hF0,
    intervalIntegral_pohozaevIntegrand2_eq_zero (by norm_num) hu_AC hF0]; ring

end MainTheorems

end Papers.arxiv_2411_03970
