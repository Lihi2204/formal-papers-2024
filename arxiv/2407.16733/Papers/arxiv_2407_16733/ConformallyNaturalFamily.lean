module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, Marijan Markovic,
   "Conformally Natural Families of Probability Distributions on Hyperbolic Disc with a View on
   Geometric Deep Learning", arXiv:2407.16733 (v1), https://arxiv.org/abs/2407.16733. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Complex.Conformal.Area
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
public import TauCeti.Analysis.Complex.Conformal.SchwarzPick.AutomorphismIsometry
public import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Isometry
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Group
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Conformally Natural Family of Probability Distributions on the Hyperbolic Disc

This module formalizes the first half of Section 3 (lines 154–231) of
`Conf-Nat.tex` (`arXiv:2407.16733v1`):

1. **Involutive Möbius transformation on the unit disc** (`\label{Mobius}`, Eq. 2.2, lines 121–125,
   156–162): the scalar map `involutiveMoebius a z = (a - z) / (1 - conj a * z)`, its bundled
   equivalence `unitDiscInvolutiveMoebiusEquiv` on `Complex.UnitDisc`, membership in
   `TauCeti.unitDiscAut`, involution properties `g_a(0) = a`, `g_a(a) = 0`, `g_a(g_a(z)) = z`, and
   the Poincaré defect identity
   `1 - ‖involutiveMoebius a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj a * z‖ ^ 2`.
2. **Hyperbolic area density and Proposition 3.1** (lines 169–188): the hyperbolic area density
   `hyperbolicAreaDensity z = 1 / (1 - ‖z‖ ^ 2) ^ 2`, hyperbolic area functional `hypArea`,
   hyperbolic area measure `hyperbolicAreaMeasure`, and the invariance of integrals with respect to
   `hyperbolicAreaDensity z` under arbitrary holomorphic automorphisms of the unit disc (in Bochner,
   scalar, Lebesgue `lintegral`, bundled `TauCeti.unitDiscAut`, and involutive Möbius forms).
3. **Normalizing constant and Eq. 3.1** (`\label{normalize}`, lines 166–168, 192–198): the
   normalizing constant `confNatNormalizingConst α = (α - 1) / π`, evaluation of the radial integral
   `∫ r in 0..1, (1 - r ^ 2) ^ (α - 2) * r = 1 / (2 * (α - 1))`, and polar-coordinate evaluation of
   `∫ w in ball 0 1, (1 - ‖w‖ ^ 2) ^ α * hyperbolicAreaDensity w = π / (α - 1)` for `1 < α`.
4. **Conformally natural density and probability measure** (`\label{conf_nat_hyp_dens}`, Eq. 3.2,
   lines 158–162, 199–205): `confNatDensity α a z`, equivalence of the four algebraic expressions in
   lines 158–162, strict positivity on the open unit disc, unit normalization
   `∫ z in ball 0 1, confNatDensity α a z * hyperbolicAreaDensity z = 1`, and the probability
   measure `confNatMeasure α a`.
5. **Boundary limit to the Poisson kernel (Remark 3.2, lines 206–215)**: as `a → e^{i φ}` from
   within the open unit disc, the rescaled density
   `c_α⁻¹ * (1 - ‖a‖ ^ 2) ^ (-α) * confNatDensity α a (r e^{i θ})` converges to the `α`-th power
   `unitDiscPoissonKernel r (θ - φ) ^ α` of the Poisson kernel `P(r, Θ)` (so its `(1 / α)`-th power
   converges to `P(|z|, θ - φ)`). The displayed equation in Remark 3.2 of `arXiv:2407.16733v1` omits
   the outer exponent `α` on the right-hand side; we formalize both the exact limit
   `unitDiscPoissonKernel r (θ - φ) ^ α`, the `(1 / α)`-power limit, and a concrete counterexample
   at `α = 2`, `r = 1 / 2`, `θ = φ = 0` (`9 ≠ 3`).
6. **Möbius invariance and Proposition 3.3 (Transitivity, lines 219–230)**: conformal invariance
   `confNatDensity α (g a) (g z) = confNatDensity α a z`, pushforward invariance
   `Measure.map g (confNatMeasure α a) = confNatMeasure α (g a)`, and transitivity of the Möbius
   group on the subfamily for fixed `1 < α₀` via `g = involutiveMoebius w ∘ involutiveMoebius v`.
-/

public section

namespace Papers.arxiv_2407_16733

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Real Topology

/-! ### 1. Involutive Möbius Transformation on the Unit Disc -/

/-- The involutive Möbius transformation `g_a(z) = (a - z) / (1 - conj a * z)` on `ℂ`. -/
noncomputable def involutiveMoebius (a z : ℂ) : ℂ := (a - z) / (1 - starRingEnd ℂ a * z)

/-- Defining formula for the involutive Möbius transformation `involutiveMoebius`. -/
theorem involutiveMoebius_def (a z : ℂ) :
    involutiveMoebius a z = (a - z) / (1 - starRingEnd ℂ a * z) := by rfl

/-- The involutive Möbius transformation is the negation of `(z - a) / (1 - conj a * z)`. -/
theorem involutiveMoebius_eq_neg_div (a z : ℂ) :
    involutiveMoebius a z = -((z - a) / (1 - starRingEnd ℂ a * z)) := by
  rw [involutiveMoebius_def, ← neg_div, neg_sub]

/-- The involutive Möbius transformation as a standard disc automorphism with rotation `-1`. -/
theorem involutiveMoebius_eq_neg_one_mul_div (a z : ℂ) :
    involutiveMoebius a z = ((-1 : Circle) : ℂ) * ((z - a) / (1 - starRingEnd ℂ a * z)) := by
  rw [Circle.coe_neg, Circle.coe_one, neg_one_mul, involutiveMoebius_eq_neg_div]

/-- The norm of `involutiveMoebius a z` is the pseudo-hyperbolic expression between `z` and `a`. -/
theorem norm_involutiveMoebius (a z : ℂ) :
    ‖involutiveMoebius a z‖ = TauCeti.pseudoHyperbolicExpr z a := by
  rw [involutiveMoebius_eq_neg_div, norm_neg, TauCeti.pseudoHyperbolicExpr_def]

/-- The involutive Möbius transformation `g_a` sends the origin `0` to `a`. -/
@[simp]
theorem involutiveMoebius_zero_right (a : ℂ) : involutiveMoebius a 0 = a := by
  simp [involutiveMoebius_def]

/-- The involutive Möbius transformation `g_a` sends `a` to the origin `0`. -/
@[simp]
theorem involutiveMoebius_self (a : ℂ) : involutiveMoebius a a = 0 := by
  simp [involutiveMoebius_def]

/-- For `‖a‖ < 1`, the involutive Möbius transformation maps the open unit disc into itself. -/
theorem mapsTo_ball_involutiveMoebius {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo (involutiveMoebius a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun _ hz ↦ by
  rw [mem_ball_zero_iff, norm_involutiveMoebius]
  exact TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one (mem_ball_zero_iff.mp hz) ha

/-- For `‖a‖ < 1`, the involutive Möbius transformation is holomorphic on the open unit disc. -/
theorem differentiableOn_involutiveMoebius {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (involutiveMoebius a) (ball (0 : ℂ) 1) :=
  (TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula_of_norm_lt_one
    ((-1 : Circle) : ℂ) ha).congr fun z _ ↦ involutiveMoebius_eq_neg_one_mul_div a z

/-- The involutive Möbius transformation is measurable on `ℂ`. -/
@[fun_prop]
theorem measurable_involutiveMoebius (a : ℂ) : Measurable (involutiveMoebius a) := by
  unfold involutiveMoebius; fun_prop

/-- Bundled equivalence of `Complex.UnitDisc` given by `z ↦ (a - z) / (1 - conj a * z)`. -/
noncomputable def unitDiscInvolutiveMoebiusEquiv (a : Complex.UnitDisc) :
    Complex.UnitDisc ≃ Complex.UnitDisc :=
  TauCeti.unitDiscStandardAutomorphismEquiv (-1) a

/-- Coercion to `ℂ` of `unitDiscInvolutiveMoebiusEquiv a z` agrees with `involutiveMoebius a z`. -/
@[simp, norm_cast]
theorem coe_unitDiscInvolutiveMoebiusEquiv_apply (a z : Complex.UnitDisc) :
    (unitDiscInvolutiveMoebiusEquiv a z : ℂ) = involutiveMoebius (a : ℂ) (z : ℂ) := by
  rw [unitDiscInvolutiveMoebiusEquiv, TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply,
    ← involutiveMoebius_eq_neg_one_mul_div]

/-- The bundled involutive Möbius equivalence belongs to `TauCeti.unitDiscAut`. -/
theorem unitDiscInvolutiveMoebiusEquiv_mem_unitDiscAut (a : Complex.UnitDisc) :
    unitDiscInvolutiveMoebiusEquiv a ∈ TauCeti.unitDiscAut :=
  TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut (-1) a

/-- The bundled involutive Möbius equivalence sends `0` to `a`. -/
@[simp]
theorem unitDiscInvolutiveMoebiusEquiv_zero (a : Complex.UnitDisc) :
    unitDiscInvolutiveMoebiusEquiv a 0 = a := by
  ext; simp [coe_unitDiscInvolutiveMoebiusEquiv_apply]

/-- The bundled involutive Möbius equivalence sends `a` to `0`. -/
@[simp]
theorem unitDiscInvolutiveMoebiusEquiv_self (a : Complex.UnitDisc) :
    unitDiscInvolutiveMoebiusEquiv a a = 0 :=
  TauCeti.unitDiscStandardAutomorphismEquiv_self (-1) a

/-- The inverse of `unitDiscInvolutiveMoebiusEquiv a` is `unitDiscInvolutiveMoebiusEquiv a`. -/
@[simp]
theorem unitDiscInvolutiveMoebiusEquiv_symm (a : Complex.UnitDisc) :
    (unitDiscInvolutiveMoebiusEquiv a).symm = unitDiscInvolutiveMoebiusEquiv a := by
  rw [unitDiscInvolutiveMoebiusEquiv, TauCeti.unitDiscStandardAutomorphismEquiv_symm_eq]
  congr 1 <;> { ext; simp }

/-- The bundled involutive Möbius equivalence is an involution on `Complex.UnitDisc`. -/
@[simp]
theorem unitDiscInvolutiveMoebiusEquiv_involutive (a z : Complex.UnitDisc) :
    unitDiscInvolutiveMoebiusEquiv a (unitDiscInvolutiveMoebiusEquiv a z) = z := by
  have h := (unitDiscInvolutiveMoebiusEquiv a).symm_apply_apply z
  rwa [unitDiscInvolutiveMoebiusEquiv_symm] at h

/-- On the open unit disc, the scalar involutive Möbius transformation satisfies
`g_a(g_a(z)) = z`. -/
theorem involutiveMoebius_involutive {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    involutiveMoebius a (involutiveMoebius a z) = z := by
  let A : Complex.UnitDisc := Complex.UnitDisc.mk a ha
  let Z : Complex.UnitDisc := Complex.UnitDisc.mk z hz
  have h := congrArg (fun w : Complex.UnitDisc ↦ (w : ℂ))
    (unitDiscInvolutiveMoebiusEquiv_involutive A Z)
  simpa only [coe_unitDiscInvolutiveMoebiusEquiv_apply, A, Z, Complex.UnitDisc.coe_mk] using h

/-- **Poincaré defect identity for the involutive Möbius transformation.** For `‖a‖ < 1` and
`‖z‖ < 1`,
`1 - ‖involutiveMoebius a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj a * z‖ ^ 2`. -/
theorem one_sub_norm_involutiveMoebius_sq {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖involutiveMoebius a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by
  rw [norm_involutiveMoebius, TauCeti.one_sub_pseudoHyperbolicExpr_sq hz ha,
    mul_comm (1 - ‖z‖ ^ 2) (1 - ‖a‖ ^ 2)]

/-! ### 2. Hyperbolic Area Density and Automorphism Invariance -/

/-- The hyperbolic area density `τ(z) = 1 / (1 - ‖z‖ ^ 2) ^ 2` on the unit disc. -/
noncomputable def hyperbolicAreaDensity (z : ℂ) : ℝ := 1 / (1 - ‖z‖ ^ 2) ^ 2

/-- Defining formula for `hyperbolicAreaDensity`. -/
theorem hyperbolicAreaDensity_def (z : ℂ) :
    hyperbolicAreaDensity z = 1 / (1 - ‖z‖ ^ 2) ^ 2 := by rfl

/-- The hyperbolic area density is strictly positive at every point of the open unit disc. -/
theorem hyperbolicAreaDensity_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < hyperbolicAreaDensity z := by
  rw [hyperbolicAreaDensity_def]
  have h : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz
  positivity

/-- The hyperbolic area density is everywhere nonnegative. -/
theorem hyperbolicAreaDensity_nonneg (z : ℂ) : 0 ≤ hyperbolicAreaDensity z := by
  rw [hyperbolicAreaDensity_def]; positivity

/-- The hyperbolic area density is measurable. -/
@[fun_prop]
theorem measurable_hyperbolicAreaDensity : Measurable hyperbolicAreaDensity := by
  unfold hyperbolicAreaDensity; fun_prop

/-- The hyperbolic area `hypArea U = ∫ z in U, τ(z) dA(z)` of a subset `U ⊆ ℂ`. -/
noncomputable def hypArea (U : Set ℂ) : ℝ := ∫ z in U, hyperbolicAreaDensity z

/-- Defining formula for `hypArea`. -/
theorem hypArea_def (U : Set ℂ) : hypArea U = ∫ z in U, hyperbolicAreaDensity z := by rfl

/-- The hyperbolic area measure `dτ(z) = τ(z) dA(z)` on the open unit disc `ball (0 : ℂ) 1`. -/
noncomputable def hyperbolicAreaMeasure : Measure ℂ :=
  (volume.restrict (ball (0 : ℂ) 1)).withDensity
    (fun z ↦ ENNReal.ofReal (hyperbolicAreaDensity z))

/-- Defining formula for `hyperbolicAreaMeasure`. -/
theorem hyperbolicAreaMeasure_def :
    hyperbolicAreaMeasure =
      (volume.restrict (ball (0 : ℂ) 1)).withDensity
        (fun z ↦ ENNReal.ofReal (hyperbolicAreaDensity z)) := by rfl

/-- **Jacobian transformation law for the hyperbolic area density.** Under any standard disc
automorphism `g(z) = u * ((z - a) / (1 - conj a * z))` with `‖u‖ = 1` and `‖a‖ < 1`,
`‖deriv g z‖ ^ 2 * hyperbolicAreaDensity (g z) = hyperbolicAreaDensity z` for all `‖z‖ < 1`. -/
theorem norm_deriv_sq_mul_hyperbolicAreaDensity_aut {u : ℂ} (hu : ‖u‖ = 1) {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖deriv (fun ξ : ℂ ↦ u * ((ξ - a) / (1 - starRingEnd ℂ a * ξ))) z‖ ^ 2 *
        hyperbolicAreaDensity (u * ((z - a) / (1 - starRingEnd ℂ a * z))) =
      hyperbolicAreaDensity z := by
  have hiso :=
    TauCeti.norm_deriv_div_one_sub_norm_sq_unitDiscStandardAutomorphismFormula_of_norm_lt_one
      hu ha hz
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hiso
  simp only [div_pow, one_pow] at hsq
  rw [hyperbolicAreaDensity_def, hyperbolicAreaDensity_def, mul_one_div, hsq]

private theorem differentiableAt_autFormula (u : Circle) (a : Complex.UnitDisc) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℂ
      (fun ξ : ℂ ↦ (u : ℂ) * ((ξ - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * ξ))) z :=
  (TauCeti.differentiableOn_unitDiscStandardAutomorphismFormula u a).differentiableAt
    (isOpen_ball.mem_nhds hz)

private theorem injOn_ball_autFormula (u : Circle) (a : Complex.UnitDisc) :
    InjOn (fun ξ : ℂ ↦ (u : ℂ) * ((ξ - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * ξ)))
      (ball (0 : ℂ) 1) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  let Z₁ : Complex.UnitDisc := Complex.UnitDisc.mk z₁ (mem_ball_zero_iff.mp hz₁)
  let Z₂ : Complex.UnitDisc := Complex.UnitDisc.mk z₂ (mem_ball_zero_iff.mp hz₂)
  have hcoe : (TauCeti.unitDiscStandardAutomorphismEquiv u a Z₁ : ℂ) =
      (TauCeti.unitDiscStandardAutomorphismEquiv u a Z₂ : ℂ) := by
    simpa [Z₁, Z₂, TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] using hEq
  exact congrArg (fun w : Complex.UnitDisc ↦ (w : ℂ))
    ((TauCeti.unitDiscStandardAutomorphismEquiv u a).injective
      (Complex.UnitDisc.coe_injective hcoe))

private theorem image_ball_autFormula (u : Circle) (a : Complex.UnitDisc) :
    (fun ξ : ℂ ↦ (u : ℂ) * ((ξ - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * ξ))) ''
        ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
  ext w; constructor
  · rintro ⟨z, hz, rfl⟩; dsimp only
    let Z : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
    have hcoe : (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z)) =
        (TauCeti.unitDiscStandardAutomorphismEquiv u a Z : ℂ) := by
      rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, Complex.UnitDisc.coe_mk]
    rw [hcoe, mem_ball_zero_iff]
    exact (TauCeti.unitDiscStandardAutomorphismEquiv u a Z).norm_lt_one
  · intro hw
    let W : Complex.UnitDisc := Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw)
    let Z : Complex.UnitDisc := (TauCeti.unitDiscStandardAutomorphismEquiv u a).symm W
    refine ⟨(Z : ℂ), mem_ball_zero_iff.mpr Z.norm_lt_one, ?_⟩
    have happly : TauCeti.unitDiscStandardAutomorphismEquiv u a Z = W :=
      (TauCeti.unitDiscStandardAutomorphismEquiv u a).apply_symm_apply W
    have hcoe := congrArg (fun x : Complex.UnitDisc ↦ (x : ℂ)) happly
    simpa [W, TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] using hcoe

/-- **Automorphism invariance of the hyperbolic area integral (Bochner vector form).** -/
theorem integral_hyperbolicArea_comp_aut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Circle) (a : Complex.UnitDisc) (h : ℂ → E) :
    (∫ z in ball (0 : ℂ) 1,
        hyperbolicAreaDensity z •
          h ((u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z)))) =
      ∫ w in ball (0 : ℂ) 1, hyperbolicAreaDensity w • h w := by
  let g : ℂ → ℂ := fun ξ ↦ (u : ℂ) * ((ξ - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * ξ))
  have hcov := TauCeti.integral_image_eq_integral_norm_deriv_sq_smul (f := g) (s := ball (0 : ℂ) 1)
    (fun z hz ↦ differentiableAt_autFormula u a hz) measurableSet_ball
    (injOn_ball_autFormula u a) (fun w ↦ hyperbolicAreaDensity w • h w)
  rw [image_ball_autFormula u a] at hcov; rw [hcov]
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  dsimp only [g]
  rw [smul_smul, norm_deriv_sq_mul_hyperbolicAreaDensity_aut (Circle.norm_coe u) a.norm_lt_one
    (mem_ball_zero_iff.mp hz)]

/-- **Automorphism invariance of the hyperbolic area integral (real scalar form).** -/
theorem integral_mul_hyperbolicArea_comp_aut (u : Circle) (a : Complex.UnitDisc) (h : ℂ → ℝ) :
    (∫ z in ball (0 : ℂ) 1,
        h ((u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))) *
          hyperbolicAreaDensity z) =
      ∫ w in ball (0 : ℂ) 1, h w * hyperbolicAreaDensity w := by
  simpa only [smul_eq_mul, mul_comm (hyperbolicAreaDensity _)] using
    integral_hyperbolicArea_comp_aut u a h

/-- **Automorphism invariance of the hyperbolic area integral (Lebesgue `lintegral` form).** -/
theorem lintegral_hyperbolicArea_comp_aut (u : Circle) (a : Complex.UnitDisc) (h : ℂ → ℝ≥0∞) :
    (∫⁻ z in ball (0 : ℂ) 1,
        h ((u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))) *
          ENNReal.ofReal (hyperbolicAreaDensity z)) =
      ∫⁻ w in ball (0 : ℂ) 1, h w * ENNReal.ofReal (hyperbolicAreaDensity w) := by
  let g : ℂ → ℂ := fun ξ ↦ (u : ℂ) * ((ξ - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * ξ))
  have hcov := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
    (f := g) (s := ball (0 : ℂ) 1) (fun z hz ↦ differentiableAt_autFormula u a hz)
    measurableSet_ball (injOn_ball_autFormula u a)
    (fun w ↦ h w * ENNReal.ofReal (hyperbolicAreaDensity w))
  rw [image_ball_autFormula u a] at hcov; rw [hcov]
  refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  dsimp only [g]
  have hjac := norm_deriv_sq_mul_hyperbolicAreaDensity_aut (Circle.norm_coe u) a.norm_lt_one
    (mem_ball_zero_iff.mp hz)
  have hen : ‖deriv g z‖ₑ ^ 2 = ENNReal.ofReal (‖deriv g z‖ ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  change h (g z) * ENNReal.ofReal (hyperbolicAreaDensity z) =
    ‖deriv g z‖ₑ ^ 2 * (h (g z) * ENNReal.ofReal (hyperbolicAreaDensity (g z)))
  rw [hen, ← mul_left_comm (h (g z)), ← ENNReal.ofReal_mul (sq_nonneg _)]
  dsimp only [g] at hjac ⊢; rw [hjac]

/-- **Automorphism invariance of the hyperbolic area integral (bundled `TauCeti.unitDiscAut`).** -/
theorem integral_hyperbolicArea_comp_unitDiscAut {e : Equiv.Perm Complex.UnitDisc}
    (he : e ∈ TauCeti.unitDiscAut) {g : ℂ → ℂ}
    (hg : ∀ z : Complex.UnitDisc, g (z : ℂ) = (e z : ℂ)) (h : ℂ → ℝ) :
    (∫ z in ball (0 : ℂ) 1, h (g z) * hyperbolicAreaDensity z) =
      ∫ w in ball (0 : ℂ) 1, h w * hyperbolicAreaDensity w := by
  obtain ⟨u, a, rfl⟩ := TauCeti.mem_unitDiscAut_iff.mp he
  rw [← integral_mul_hyperbolicArea_comp_aut u a h]
  refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  let Z : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
  have hgz : g z = (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z)) := by
    simpa [Z, TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] using hg Z
  rw [hgz]

/-- **Invariance of the hyperbolic area integral under `involutiveMoebius`.** -/
theorem integral_hyperbolicArea_comp_involutiveMoebius {a : ℂ} (ha : ‖a‖ < 1) (h : ℂ → ℝ) :
    (∫ z in ball (0 : ℂ) 1, h (involutiveMoebius a z) * hyperbolicAreaDensity z) =
      ∫ w in ball (0 : ℂ) 1, h w * hyperbolicAreaDensity w := by
  let A : Complex.UnitDisc := Complex.UnitDisc.mk a ha
  rw [← integral_mul_hyperbolicArea_comp_aut (-1) A h]
  refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
  simp only [A, Complex.UnitDisc.coe_mk, ← involutiveMoebius_eq_neg_one_mul_div]

/-- **Lebesgue `lintegral` invariance of the hyperbolic area integral under
`involutiveMoebius`.** -/
theorem lintegral_hyperbolicArea_comp_involutiveMoebius {a : ℂ} (ha : ‖a‖ < 1) (h : ℂ → ℝ≥0∞) :
    (∫⁻ z in ball (0 : ℂ) 1,
        h (involutiveMoebius a z) * ENNReal.ofReal (hyperbolicAreaDensity z)) =
      ∫⁻ w in ball (0 : ℂ) 1, h w * ENNReal.ofReal (hyperbolicAreaDensity w) := by
  let A : Complex.UnitDisc := Complex.UnitDisc.mk a ha
  rw [← lintegral_hyperbolicArea_comp_aut (-1) A h]
  refine setLIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
  simp only [A, Complex.UnitDisc.coe_mk, ← involutiveMoebius_eq_neg_one_mul_div]

/-! ### 3. Normalizing Constant `c_α = (α - 1) / π` and Normalization Integral -/

/-- The normalizing constant `c_α = (α - 1) / π` of the conformally natural family for `1 < α`. -/
noncomputable def confNatNormalizingConst (α : ℝ) : ℝ := (α - 1) / Real.pi

/-- Defining formula for `confNatNormalizingConst`. -/
theorem confNatNormalizingConst_def (α : ℝ) :
    confNatNormalizingConst α = (α - 1) / Real.pi := by rfl

/-- For `1 < α`, the normalizing constant `c_α = (α - 1) / π` is strictly positive. -/
theorem confNatNormalizingConst_pos {α : ℝ} (hα : 1 < α) : 0 < confNatNormalizingConst α :=
  div_pos (sub_pos.mpr hα) Real.pi_pos

private theorem continuousOn_antideriv_one_sub_sq_rpow {α : ℝ} (hα : 1 < α) :
    ContinuousOn (fun r : ℝ ↦ -(1 - r ^ 2) ^ (α - 1) / (2 * (α - 1))) (Icc 0 1) := by
  refine (Continuous.div_const (Continuous.neg ?_) _).continuousOn
  exact (continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr (sub_pos.mpr hα).le

private theorem hasDerivAt_antideriv_one_sub_sq_rpow {α r : ℝ} (hα : 1 < α) (hr : r ∈ Ioo 0 1) :
    HasDerivAt (fun x : ℝ ↦ -(1 - x ^ 2) ^ (α - 1) / (2 * (α - 1)))
      ((1 - r ^ 2) ^ (α - 2) * r) r := by
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have hd_inner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * r)) r := by
    simpa using (hasDerivAt_pow 2 r).const_sub (1 : ℝ)
  have hd := ((hd_inner.rpow_const (p := α - 1) (Or.inl h1r.ne')).neg).div_const (2 * (α - 1))
  convert hd using 1
  have hexp : α - 1 - 1 = α - 2 := by ring
  rw [hexp]; field_simp [hα1]

private theorem integrableOn_one_sub_sq_rpow_mul_self_Ioc {α : ℝ} (hα : 1 < α) :
    IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (α - 2) * r) (Ioc 0 1) volume :=
  _root_.intervalIntegral.integrableOn_deriv_of_nonneg
    (continuousOn_antideriv_one_sub_sq_rpow hα)
    (fun r hr ↦ hasDerivAt_antideriv_one_sub_sq_rpow hα hr)
    (fun r hr ↦ by
      have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have : 0 ≤ r := hr.1.le
      positivity)

/-- **Radial normalization integral.** For `1 < α`,
`∫ r in (0 : ℝ)..1, (1 - r ^ 2) ^ (α - 2) * r = 1 / (2 * (α - 1))`. -/
theorem integral_one_sub_sq_rpow_mul_self {α : ℝ} (hα : 1 < α) :
    (∫ r in (0 : ℝ)..1, (1 - r ^ 2) ^ (α - 2) * r) = 1 / (2 * (α - 1)) := by
  have hftc := TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg
    (a := (0 : ℝ)) (b := 1) zero_le_one (continuousOn_antideriv_one_sub_sq_rpow hα)
    (fun r hr ↦ hasDerivAt_antideriv_one_sub_sq_rpow hα hr)
    (fun r hr ↦ by
      have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have : 0 ≤ r := hr.1.le
      positivity)
  rw [hftc, one_pow, sub_self, Real.zero_rpow (sub_pos.mpr hα).ne', sq, mul_zero, sub_zero,
    Real.one_rpow]
  ring

/-- **Euclidean disc integral of `(1 - ‖w‖ ^ 2) ^ (α - 2)`.** For `1 < α`, passing to polar
coordinates evaluates `∫ w in ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) ^ (α - 2) = π / (α - 1)`. -/
theorem integral_ball_one_sub_norm_sq_rpow_sub_two {α : ℝ} (hα : 1 < α) :
    (∫ w in ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) ^ (α - 2)) = Real.pi / (α - 1) := by
  let f : ℂ → ℝ := fun w ↦ (1 - ‖w‖ ^ 2) ^ (α - 2)
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  have hEq : EqOn (fun p : ℝ × ℝ ↦ p.1 • (ball (0 : ℂ) 1).indicator f (Complex.polarCoord.symm p))
      ((Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi).indicator
        (fun p : ℝ × ℝ ↦ ((1 - p.1 ^ 2) ^ (α - 2) * p.1) * (1 : ℝ)))
      _root_.polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hrpos : 0 < r := hr
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hrpos]
    have hmem1 : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) 1 ↔ r < 1 := by
      rw [mem_ball_zero_iff, hnorm]
    have hmem2 : (r, θ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi ↔ r < 1 := by
      simp [hrpos, hθ.1, hθ.2]
    dsimp only
    by_cases hr1 : r < 1
    · rw [indicator_of_mem (hmem1.mpr hr1), indicator_of_mem (hmem2.mpr hr1)]
      simp only [f, hnorm, smul_eq_mul, mul_one, mul_comm r]
    · rw [indicator_of_notMem (mt hmem1.mp hr1), indicator_of_notMem (mt hmem2.mp hr1), smul_zero]
  rw [setIntegral_congr_fun _root_.polarCoord.open_target.measurableSet hEq,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hinter : _root_.polarCoord.target ∩ (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) =
      Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
    ext ⟨r, θ⟩; simp only [_root_.polarCoord_target, mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo]
    tauto
  rw [hinter, Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (fun r : ℝ ↦ (1 - r ^ 2) ^ (α - 2) * r) (fun _ : ℝ ↦ (1 : ℝ))
      (Ioo (0 : ℝ) 1) (Ioo (-Real.pi) Real.pi)]
  have hrad : (∫ r in Ioo (0 : ℝ) 1, (1 - r ^ 2) ^ (α - 2) * r) = 1 / (2 * (α - 1)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_one_sub_sq_rpow_mul_self hα]
  have hang : (∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul, mul_one]; ring
  rw [hrad, hang]
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  field_simp [hα1]

/-- **Lebesgue `lintegral` of `(1 - ‖w‖ ^ 2) ^ (α - 2)` on the unit disc.** For `1 < α`,
`∫⁻ w in ball 0 1, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (α - 2)) = ENNReal.ofReal (π / (α - 1))`. -/
theorem lintegral_ball_one_sub_norm_sq_rpow_sub_two {α : ℝ} (hα : 1 < α) :
    (∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (α - 2))) =
      ENNReal.ofReal (Real.pi / (α - 1)) := by
  let f : ℂ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (α - 2))
  rw [← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm]
  have hEq : EqOn (fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 • (ball (0 : ℂ) 1).indicator f (Complex.polarCoord.symm p))
      ((Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi).indicator
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((1 - p.1 ^ 2) ^ (α - 2) * p.1) * (1 : ℝ≥0∞)))
      _root_.polarCoord.target := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    have hrpos : 0 < r := hr
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hrpos]
    have hmem1 : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) 1 ↔ r < 1 := by
      rw [mem_ball_zero_iff, hnorm]
    have hmem2 : (r, θ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi ↔ r < 1 := by
      simp [hrpos, hθ.1, hθ.2]
    dsimp only
    by_cases hr1 : r < 1
    · rw [indicator_of_mem (hmem1.mpr hr1), indicator_of_mem (hmem2.mpr hr1)]
      simp only [f, hnorm, smul_eq_mul, mul_one, ← ENNReal.ofReal_mul hrpos.le, mul_comm r]
    · rw [indicator_of_notMem (mt hmem1.mp hr1), indicator_of_notMem (mt hmem2.mp hr1), smul_zero]
  rw [setLIntegral_congr_fun _root_.polarCoord.open_target.measurableSet hEq,
    setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
  have hinter : (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) ∩ _root_.polarCoord.target =
      Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := by
    ext ⟨r, θ⟩; simp only [_root_.polarCoord_target, mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo]
    tauto
  rw [hinter, Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.lintegral_prod_mul
      (f := fun r : ℝ ↦ ENNReal.ofReal ((1 - r ^ 2) ^ (α - 2) * r))
      (g := fun _ : ℝ ↦ (1 : ℝ≥0∞)) (by fun_prop) aemeasurable_const]
  have hrad : (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r ^ 2) ^ (α - 2) * r)) =
      ENNReal.ofReal (1 / (2 * (α - 1))) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_one_sub_sq_rpow_mul_self_Ioc hα).mono_set Ioo_subset_Ioc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
          have : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          have : 0 ≤ r := hr.1.le
          positivity),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_one_sub_sq_rpow_mul_self hα]
  have hang : (∫⁻ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ≥0∞)) = ENNReal.ofReal (2 * Real.pi) := by
    rw [setLIntegral_one, Real.volume_Ioo]; ring_nf
  rw [hrad, hang, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  field_simp [hα1]

/-- For `‖w‖ < 1`, `(1 - ‖w‖ ^ 2) ^ α * hyperbolicAreaDensity w = (1 - ‖w‖ ^ 2) ^ (α - 2)`. -/
theorem one_sub_norm_sq_rpow_mul_hyperbolicAreaDensity {w : ℂ} (hw : ‖w‖ < 1) (α : ℝ) :
    (1 - ‖w‖ ^ 2) ^ α * hyperbolicAreaDensity w = (1 - ‖w‖ ^ 2) ^ (α - 2) := by
  have hpos : 0 < 1 - ‖w‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw
  rw [hyperbolicAreaDensity_def, mul_one_div, ← Real.rpow_natCast (1 - ‖w‖ ^ 2) 2,
    ← Real.rpow_sub hpos]
  norm_num

/-- **Hyperbolic area integral of `(1 - ‖w‖ ^ 2) ^ α` centered at the origin.** For `1 < α`,
`∫ w in ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) ^ α * hyperbolicAreaDensity w = π / (α - 1)`. -/
theorem integral_ball_one_sub_norm_sq_rpow_hyperbolicArea {α : ℝ} (hα : 1 < α) :
    (∫ w in ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) ^ α * hyperbolicAreaDensity w) =
      Real.pi / (α - 1) := by
  rw [← integral_ball_one_sub_norm_sq_rpow_sub_two hα]
  exact setIntegral_congr_fun measurableSet_ball fun _ hw ↦
    one_sub_norm_sq_rpow_mul_hyperbolicAreaDensity (mem_ball_zero_iff.mp hw) α

/-- **Hyperbolic area integral of `(1 - ‖involutiveMoebius a z‖ ^ 2) ^ α`.** For `1 < α` and
`‖a‖ < 1`, `∫ z in ball 0 1, (1 - ‖involutiveMoebius a z‖ ^ 2) ^ α * τ(z) = π / (α - 1)`. -/
theorem integral_ball_one_sub_norm_involutiveMoebius_sq_rpow_hyperbolicArea {α : ℝ} (hα : 1 < α)
    {a : ℂ} (ha : ‖a‖ < 1) :
    (∫ z in ball (0 : ℂ) 1,
        (1 - ‖involutiveMoebius a z‖ ^ 2) ^ α * hyperbolicAreaDensity z) =
      Real.pi / (α - 1) := by
  rw [integral_hyperbolicArea_comp_involutiveMoebius ha (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ α),
    integral_ball_one_sub_norm_sq_rpow_hyperbolicArea hα]

/-! ### 4. Conformally Natural Density `p(z; α, a)` and Probability Measure -/

/-- The conformally natural probability density on the hyperbolic unit disc with respect to `dτ(z)`,
`p(z; α, a) = ((α - 1) / π) * (1 - ‖a‖ ^ 2) ^ α * ((1 - ‖z‖ ^ 2) / ‖1 - conj a * z‖ ^ 2) ^ α`. -/
noncomputable def confNatDensity (α : ℝ) (a z : ℂ) : ℝ :=
  ((α - 1) / Real.pi) * (1 - ‖a‖ ^ 2) ^ α *
    ((1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2) ^ α

/-- Defining formula for `confNatDensity`. -/
theorem confNatDensity_def (α : ℝ) (a z : ℂ) :
    confNatDensity α a z =
      ((α - 1) / Real.pi) * (1 - ‖a‖ ^ 2) ^ α *
        ((1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2) ^ α := by rfl

/-- The conformally natural density `confNatDensity α a` is measurable on `ℂ`. -/
@[fun_prop]
theorem measurable_confNatDensity (α : ℝ) (a : ℂ) : Measurable (confNatDensity α a) := by
  unfold confNatDensity; fun_prop

/-- **Combined quotient form of `confNatDensity`.** For `‖a‖ < 1` and `‖z‖ < 1`,
`confNatDensity α a z = c_α * ((1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj a * z‖ ^ 2) ^ α`. -/
theorem confNatDensity_eq_combined_quotient_rpow (α : ℝ) {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    confNatDensity α a z =
      confNatNormalizingConst α *
        ((1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2) ^ α := by
  have ha_pos : 0 ≤ 1 - ‖a‖ ^ 2 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha).le
  have hz_pos : 0 ≤ 1 - ‖z‖ ^ 2 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz).le
  have hq_pos : 0 ≤ (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ a * z‖ ^ 2 := by positivity
  rw [confNatDensity_def, confNatNormalizingConst_def, mul_div_assoc,
    Real.mul_rpow ha_pos hq_pos, mul_assoc]

/-- **Involutive Möbius form of `confNatDensity`.** For `‖a‖ < 1` and `‖z‖ < 1`,
`confNatDensity α a z = c_α * (1 - ‖involutiveMoebius a z‖ ^ 2) ^ α`. -/
theorem confNatDensity_eq_one_sub_norm_involutiveMoebius_sq_rpow (α : ℝ) {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    confNatDensity α a z =
      confNatNormalizingConst α * (1 - ‖involutiveMoebius a z‖ ^ 2) ^ α := by
  rw [confNatDensity_eq_combined_quotient_rpow α ha hz, one_sub_norm_involutiveMoebius_sq ha hz]

/-- **Explicit Möbius quotient form of `confNatDensity`.** For `‖a‖ < 1` and `‖z‖ < 1`,
`confNatDensity α a z = c_α * (1 - ‖(a - z) / (1 - conj a * z)‖ ^ 2) ^ α`. -/
theorem confNatDensity_eq_moebius_quotient_rpow (α : ℝ) {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    confNatDensity α a z =
      confNatNormalizingConst α * (1 - ‖(a - z) / (1 - starRingEnd ℂ a * z)‖ ^ 2) ^ α := by
  rw [confNatDensity_eq_one_sub_norm_involutiveMoebius_sq_rpow α ha hz, involutiveMoebius_def]

/-- For `1 < α`, `‖a‖ < 1`, and `‖z‖ < 1`, `confNatDensity α a z` is strictly positive. -/
theorem confNatDensity_pos {α : ℝ} (hα : 1 < α) {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    0 < confNatDensity α a z := by
  rw [confNatDensity_def]
  have hc : 0 < (α - 1) / Real.pi := div_pos (sub_pos.mpr hα) Real.pi_pos
  have ha_pos : 0 < 1 - ‖a‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz
  have hden_pos : 0 < ‖1 - starRingEnd ℂ a * z‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le ha
  positivity

/-- **Normalization of the conformally natural density with respect to hyperbolic area.** -/
theorem integral_confNatDensity_hyperbolicArea_eq_one {α : ℝ} (hα : 1 < α) {a : ℂ}
    (ha : ‖a‖ < 1) :
    (∫ z in ball (0 : ℂ) 1, confNatDensity α a z * hyperbolicAreaDensity z) = 1 := by
  have hEq : EqOn (fun z : ℂ ↦ confNatDensity α a z * hyperbolicAreaDensity z)
      (fun z : ℂ ↦ confNatNormalizingConst α *
        ((1 - ‖involutiveMoebius a z‖ ^ 2) ^ α * hyperbolicAreaDensity z)) (ball (0 : ℂ) 1) := by
    intro z hz; dsimp only
    rw [confNatDensity_eq_one_sub_norm_involutiveMoebius_sq_rpow α ha (mem_ball_zero_iff.mp hz),
      mul_assoc]
  rw [setIntegral_congr_fun measurableSet_ball hEq, MeasureTheory.integral_const_mul,
    integral_ball_one_sub_norm_involutiveMoebius_sq_rpow_hyperbolicArea hα ha,
    confNatNormalizingConst_def]
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hα1, hpi]

/-- **Lebesgue `lintegral` normalization of the conformally natural density.** -/
theorem lintegral_confNatDensity_hyperbolicArea_eq_one {α : ℝ} (hα : 1 < α) {a : ℂ}
    (ha : ‖a‖ < 1) :
    (∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (confNatDensity α a z) * ENNReal.ofReal (hyperbolicAreaDensity z)) = 1 := by
  have hc_nonneg : 0 ≤ confNatNormalizingConst α := (confNatNormalizingConst_pos hα).le
  have hEq : EqOn
      (fun z : ℂ ↦ ENNReal.ofReal (confNatDensity α a z) * ENNReal.ofReal (hyperbolicAreaDensity z))
      (fun z : ℂ ↦ ENNReal.ofReal (confNatNormalizingConst α) *
        (ENNReal.ofReal ((1 - ‖involutiveMoebius a z‖ ^ 2) ^ α) *
          ENNReal.ofReal (hyperbolicAreaDensity z))) (ball (0 : ℂ) 1) := by
    intro z hz; dsimp only
    rw [confNatDensity_eq_one_sub_norm_involutiveMoebius_sq_rpow α ha (mem_ball_zero_iff.mp hz),
      ENNReal.ofReal_mul hc_nonneg, mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_ball hEq, lintegral_const_mul _ (by fun_prop),
    lintegral_hyperbolicArea_comp_involutiveMoebius ha
      (fun w : ℂ ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α))]
  have hEq₂ : EqOn
      (fun w : ℂ ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ α) * ENNReal.ofReal (hyperbolicAreaDensity w))
      (fun w : ℂ ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (α - 2))) (ball (0 : ℂ) 1) := by
    intro w hw; dsimp only
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hpos : 0 ≤ (1 - ‖w‖ ^ 2) ^ α := by
      have : 0 ≤ 1 - ‖w‖ ^ 2 := (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw_lt).le
      positivity
    rw [← ENNReal.ofReal_mul hpos, one_sub_norm_sq_rpow_mul_hyperbolicAreaDensity hw_lt α]
  rw [setLIntegral_congr_fun measurableSet_ball hEq₂,
    lintegral_ball_one_sub_norm_sq_rpow_sub_two hα, ← ENNReal.ofReal_mul hc_nonneg,
    confNatNormalizingConst_def]
  have hα1 : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hprod : (α - 1) / Real.pi * (Real.pi / (α - 1)) = 1 := by field_simp [hα1, hpi]
  rw [hprod, ENNReal.ofReal_one]

/-- The conformally natural probability measure on `ℂ` (supported on `ball (0 : ℂ) 1`). -/
noncomputable def confNatMeasure (α : ℝ) (a : ℂ) : Measure ℂ :=
  hyperbolicAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal (confNatDensity α a z))

/-- Defining formula for `confNatMeasure`. -/
theorem confNatMeasure_def (α : ℝ) (a : ℂ) :
    confNatMeasure α a =
      hyperbolicAreaMeasure.withDensity (fun z ↦ ENNReal.ofReal (confNatDensity α a z)) := by rfl

/-- Evaluation of `confNatMeasure α a` on a measurable set `s ⊆ ℂ` as a Lebesgue integral. -/
theorem confNatMeasure_apply (α : ℝ) (a : ℂ) {s : Set ℂ} (hs : MeasurableSet s) :
    confNatMeasure α a s =
      ∫⁻ z in ball (0 : ℂ) 1,
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z *
          ENNReal.ofReal (confNatDensity α a z) * ENNReal.ofReal (hyperbolicAreaDensity z) := by
  rw [confNatMeasure_def, hyperbolicAreaMeasure_def, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (by fun_prop) hs,
    ← lintegral_indicator hs]
  refine setLIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
  by_cases hzs : z ∈ s <;> simp [hzs, mul_comm]

/-- For `1 < α` and `‖a‖ < 1`, `confNatMeasure α a` is a probability measure. -/
theorem isProbabilityMeasure_confNatMeasure {α : ℝ} (hα : 1 < α) {a : ℂ} (ha : ‖a‖ < 1) :
    IsProbabilityMeasure (confNatMeasure α a) := by
  refine ⟨?_⟩
  rw [confNatMeasure_apply α a MeasurableSet.univ]
  simp only [indicator_univ, one_mul]
  exact lintegral_confNatDensity_hyperbolicArea_eq_one hα ha

/-! ### 5. Boundary Limit to the Poisson Kernel Power (Remark 3.2) -/

/-- The Poisson kernel `P(r, Θ) = (1 - r ^ 2) / (1 - 2 * r * cos Θ + r ^ 2)` of the unit disc. -/
noncomputable def unitDiscPoissonKernel (r Θ : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos Θ + r ^ 2)

/-- Defining formula for `unitDiscPoissonKernel`. -/
theorem unitDiscPoissonKernel_def (r Θ : ℝ) :
    unitDiscPoissonKernel r Θ = (1 - r ^ 2) / (1 - 2 * r * Real.cos Θ + r ^ 2) := by rfl

/-- For `0 ≤ r < 1`, the denominator `1 - 2 * r * cos Θ + r ^ 2` of the Poisson kernel is strictly
positive. -/
theorem unitDiscPoissonKernel_denom_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (Θ : ℝ) :
    0 < 1 - 2 * r * Real.cos Θ + r ^ 2 := by
  have hcos : Real.cos Θ ≤ 1 := Real.cos_le_one Θ
  have h1 : 2 * r * Real.cos Θ ≤ 2 * r * 1 := by nlinarith
  have h2 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
  nlinarith

/-- For `0 ≤ r < 1`, the Poisson kernel `unitDiscPoissonKernel r Θ` is strictly positive. -/
theorem unitDiscPoissonKernel_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (Θ : ℝ) :
    0 < unitDiscPoissonKernel r Θ := by
  rw [unitDiscPoissonKernel_def]
  exact div_pos (by nlinarith) (unitDiscPoissonKernel_denom_pos hr0 hr1 Θ)

/-- For `a = e^{i φ}` and `z = r e^{i θ}`, `‖1 - conj a * z‖ ^ 2 = 1 - 2 r cos (θ - φ) + r ^ 2`. -/
theorem norm_sq_one_sub_conj_circleMap_mul_circleMap (r θ φ : ℝ) :
    ‖1 - starRingEnd ℂ (circleMap 0 1 φ) * circleMap 0 r θ‖ ^ 2 =
      1 - 2 * r * Real.cos (θ - φ) + r ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Real.cos_sub]
  have htrig := Real.sin_sq_add_cos_sq θ
  have htrigφ := Real.sin_sq_add_cos_sq φ
  linear_combination (r ^ 2 * Real.cos φ ^ 2 + r ^ 2 * Real.sin φ ^ 2) * htrig + r ^ 2 * htrigφ

/-- For `1 < α`, `‖a‖ < 1`, and `z = circleMap 0 r θ` (`0 ≤ r`), the rescaled density simplifies to
`((1 - r ^ 2) / ‖1 - conj a * z‖ ^ 2) ^ α`. -/
theorem rescaled_confNatDensity_circleMap_eq {α : ℝ} (hα : 1 < α) {a : ℂ} (ha : ‖a‖ < 1)
    {r : ℝ} (hr0 : 0 ≤ r) (θ : ℝ) :
    (confNatNormalizingConst α)⁻¹ * (1 - ‖a‖ ^ 2) ^ (-α) *
        confNatDensity α a (circleMap 0 r θ) =
      ((1 - r ^ 2) / ‖1 - starRingEnd ℂ a * circleMap 0 r θ‖ ^ 2) ^ α := by
  have hc_ne : confNatNormalizingConst α ≠ 0 := (confNatNormalizingConst_pos hα).ne'
  have ha_pos : 0 < 1 - ‖a‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha
  have hrpow : (1 - ‖a‖ ^ 2) ^ (-α) * (1 - ‖a‖ ^ 2) ^ α = 1 := by
    rw [← Real.rpow_add ha_pos, neg_add_cancel, Real.rpow_zero]
  have hnorm_z : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_nonneg hr0]
  rw [confNatDensity_def, ← confNatNormalizingConst_def, hnorm_z]
  calc
    (confNatNormalizingConst α)⁻¹ * (1 - ‖a‖ ^ 2) ^ (-α) *
        (confNatNormalizingConst α * (1 - ‖a‖ ^ 2) ^ α *
          ((1 - r ^ 2) / ‖1 - starRingEnd ℂ a * circleMap 0 r θ‖ ^ 2) ^ α)
      = ((confNatNormalizingConst α)⁻¹ * confNatNormalizingConst α) *
          ((1 - ‖a‖ ^ 2) ^ (-α) * (1 - ‖a‖ ^ 2) ^ α) *
          ((1 - r ^ 2) / ‖1 - starRingEnd ℂ a * circleMap 0 r θ‖ ^ 2) ^ α := by ring
    _ = ((1 - r ^ 2) / ‖1 - starRingEnd ℂ a * circleMap 0 r θ‖ ^ 2) ^ α := by
      rw [inv_mul_cancel₀ hc_ne, hrpow, one_mul, one_mul]

/-- **Boundary limit of the rescaled conformally natural density to the `α`-th power of the Poisson
kernel.** -/
theorem tendsto_rescaled_confNatDensity_boundary {α : ℝ} (hα : 1 < α) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (θ φ : ℝ) :
    Tendsto
      (fun a : ℂ ↦ (confNatNormalizingConst α)⁻¹ * (1 - ‖a‖ ^ 2) ^ (-α) *
        confNatDensity α a (circleMap 0 r θ))
      (𝓝[ball (0 : ℂ) 1] (circleMap 0 1 φ))
      (𝓝 (unitDiscPoissonKernel r (θ - φ) ^ α)) := by
  have hden_ne : ‖1 - starRingEnd ℂ (circleMap 0 1 φ) * circleMap 0 r θ‖ ^ 2 ≠ 0 := by
    rw [norm_sq_one_sub_conj_circleMap_mul_circleMap]
    exact (unitDiscPoissonKernel_denom_pos hr0 hr1 (θ - φ)).ne'
  have hcont : ContinuousAt
      (fun a : ℂ ↦ ((1 - r ^ 2) / ‖1 - starRingEnd ℂ a * circleMap 0 r θ‖ ^ 2) ^ α)
      (circleMap 0 1 φ) := by
    refine ContinuousAt.rpow_const ?_ (Or.inr (zero_lt_one.trans hα).le)
    refine continuousAt_const.div ?_ hden_ne
    exact ((continuous_const.sub (Complex.continuous_conj.mul continuous_const)).norm.pow 2
      ).continuousAt
  have hlim : Tendsto
      (fun a : ℂ ↦ ((1 - r ^ 2) / ‖1 - starRingEnd ℂ a * circleMap 0 r θ‖ ^ 2) ^ α)
      (𝓝[ball (0 : ℂ) 1] (circleMap 0 1 φ)) (𝓝 (unitDiscPoissonKernel r (θ - φ) ^ α)) := by
    have hval : ((1 - r ^ 2) /
          ‖1 - starRingEnd ℂ (circleMap 0 1 φ) * circleMap 0 r θ‖ ^ 2) ^ α =
        unitDiscPoissonKernel r (θ - φ) ^ α := by
      rw [norm_sq_one_sub_conj_circleMap_mul_circleMap, unitDiscPoissonKernel_def]
    rw [← hval]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (rescaled_confNatDensity_circleMap_eq hα (mem_ball_zero_iff.mp ha) hr0 θ).symm

/-- **Boundary limit of the `(1 / α)`-power of the rescaled density to the Poisson kernel.** -/
theorem tendsto_rescaled_confNatDensity_rpow_inv_boundary {α : ℝ} (hα : 1 < α) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (θ φ : ℝ) :
    Tendsto
      (fun a : ℂ ↦ ((confNatNormalizingConst α)⁻¹ * (1 - ‖a‖ ^ 2) ^ (-α) *
        confNatDensity α a (circleMap 0 r θ)) ^ (1 / α))
      (𝓝[ball (0 : ℂ) 1] (circleMap 0 1 φ))
      (𝓝 (unitDiscPoissonKernel r (θ - φ))) := by
  have hP_pos : 0 < unitDiscPoissonKernel r (θ - φ) := unitDiscPoissonKernel_pos hr0 hr1 (θ - φ)
  have hα_ne : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have hrpow : (unitDiscPoissonKernel r (θ - φ) ^ α) ^ (1 / α) =
      unitDiscPoissonKernel r (θ - φ) := by
    rw [← Real.rpow_mul hP_pos.le, mul_one_div_cancel hα_ne, Real.rpow_one]
  rw [← hrpow]
  exact ((tendsto_rescaled_confNatDensity_boundary hα hr0 hr1 θ φ).rpow_const
    (Or.inl (Real.rpow_pos_of_pos hP_pos α).ne'))

/-- **Concrete witness for the exponent-`α` discrepancy in the boundary limit.** At `α = 2`,
`r = 1 / 2`, and `θ = φ = 0`, `unitDiscPoissonKernel (1 / 2) 0 = 3`, whereas the actual boundary
limit of the rescaled density is `unitDiscPoissonKernel (1 / 2) 0 ^ 2 = 9 ≠ 3`. -/
theorem rescaled_confNatDensity_boundary_erratum_counterexample :
    unitDiscPoissonKernel (1 / 2) 0 = 3 ∧
      unitDiscPoissonKernel (1 / 2) 0 ^ (2 : ℝ) = 9 ∧
      unitDiscPoissonKernel (1 / 2) 0 ^ (2 : ℝ) ≠ unitDiscPoissonKernel (1 / 2) 0 ∧
      Tendsto
        (fun a : ℂ ↦ (confNatNormalizingConst 2)⁻¹ * (1 - ‖a‖ ^ 2) ^ (-(2 : ℝ)) *
          confNatDensity 2 a (circleMap 0 (1 / 2) 0))
        (𝓝[ball (0 : ℂ) 1] (circleMap 0 1 0))
        (𝓝 (unitDiscPoissonKernel (1 / 2) 0 ^ (2 : ℝ))) := by
  have hP : unitDiscPoissonKernel (1 / 2) 0 = 3 := by
    rw [unitDiscPoissonKernel_def, Real.cos_zero]; norm_num
  have hP2 : unitDiscPoissonKernel (1 / 2) 0 ^ (2 : ℝ) = 9 := by rw [hP]; norm_num
  refine ⟨hP, hP2, by linarith, ?_⟩
  simpa only [sub_self] using
    tendsto_rescaled_confNatDensity_boundary (α := 2) (by norm_num) (by norm_num) (by norm_num) 0 0

/-! ### 6. Möbius Invariance and Transitivity for Fixed `α` (Proposition 3.3) -/

/-- **Conformal invariance of the density `confNatDensity` under disc automorphisms.** -/
theorem confNatDensity_aut_apply_aut (α : ℝ) (u : Circle) (b a z : Complex.UnitDisc) :
    confNatDensity α (TauCeti.unitDiscStandardAutomorphismEquiv u b a : ℂ)
        (TauCeti.unitDiscStandardAutomorphismEquiv u b z : ℂ) =
      confNatDensity α (a : ℂ) (z : ℂ) := by
  let ga := TauCeti.unitDiscStandardAutomorphismEquiv u b a
  let gz := TauCeti.unitDiscStandardAutomorphismEquiv u b z
  rw [confNatDensity_eq_one_sub_norm_involutiveMoebius_sq_rpow α ga.norm_lt_one gz.norm_lt_one,
    confNatDensity_eq_one_sub_norm_involutiveMoebius_sq_rpow α a.norm_lt_one z.norm_lt_one,
    norm_involutiveMoebius, norm_involutiveMoebius,
    TauCeti.pseudoHyperbolicExpr_unitDiscStandardAutomorphismEquiv u b z a]

/-- **Invariance of the hyperbolic area measure under any standard disc automorphism.** -/
theorem map_hyperbolicAreaMeasure_aut (u : Circle) (b : Complex.UnitDisc) :
    Measure.map (fun z : ℂ ↦ (u : ℂ) * ((z - (b : ℂ)) / (1 - starRingEnd ℂ (b : ℂ) * z)))
        hyperbolicAreaMeasure = hyperbolicAreaMeasure := by
  let g : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (b : ℂ)) / (1 - starRingEnd ℂ (b : ℂ) * z))
  have hg_meas : Measurable g := by dsimp only [g]; fun_prop
  ext s hs
  rw [Measure.map_apply hg_meas hs, hyperbolicAreaMeasure_def,
    withDensity_apply _ (hg_meas hs), withDensity_apply _ hs,
    ← lintegral_indicator (hg_meas hs), ← lintegral_indicator hs]
  have hEq : EqOn
      (fun z : ℂ ↦ (g ⁻¹' s).indicator (fun z ↦ ENNReal.ofReal (hyperbolicAreaDensity z)) z)
      (fun z : ℂ ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g z) *
        ENNReal.ofReal (hyperbolicAreaDensity z)) (ball (0 : ℂ) 1) := fun z _ ↦ by
    by_cases hzs : g z ∈ s <;> simp [hzs]
  have hEq₂ : EqOn
      (fun w : ℂ ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) w * ENNReal.ofReal (hyperbolicAreaDensity w))
      (fun w : ℂ ↦ s.indicator (fun w ↦ ENNReal.ofReal (hyperbolicAreaDensity w)) w)
      (ball (0 : ℂ) 1) := fun w _ ↦ by
    by_cases hws : w ∈ s <;> simp [hws]
  rw [setLIntegral_congr_fun measurableSet_ball hEq,
    lintegral_hyperbolicArea_comp_aut u b (s.indicator fun _ ↦ (1 : ℝ≥0∞)),
    setLIntegral_congr_fun measurableSet_ball hEq₂]

/-- **Equivariance of `confNatMeasure` under any standard disc automorphism.** -/
theorem map_confNatMeasure_aut (α : ℝ) (u : Circle) (b a : Complex.UnitDisc) :
    Measure.map (fun z : ℂ ↦ (u : ℂ) * ((z - (b : ℂ)) / (1 - starRingEnd ℂ (b : ℂ) * z)))
        (confNatMeasure α (a : ℂ)) =
      confNatMeasure α ((TauCeti.unitDiscStandardAutomorphismEquiv u b a : ℂ)) := by
  let g : ℂ → ℂ := fun z ↦ (u : ℂ) * ((z - (b : ℂ)) / (1 - starRingEnd ℂ (b : ℂ) * z))
  have hg_meas : Measurable g := by dsimp only [g]; fun_prop
  ext s hs
  rw [Measure.map_apply hg_meas hs, confNatMeasure_apply α (a : ℂ) (hg_meas hs),
    confNatMeasure_apply α (TauCeti.unitDiscStandardAutomorphismEquiv u b a : ℂ) hs]
  have hEq : EqOn
      (fun z : ℂ ↦ (g ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) z *
        ENNReal.ofReal (confNatDensity α (a : ℂ) z) * ENNReal.ofReal (hyperbolicAreaDensity z))
      (fun z : ℂ ↦ (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g z) *
        ENNReal.ofReal
          (confNatDensity α (TauCeti.unitDiscStandardAutomorphismEquiv u b a : ℂ) (g z))) *
        ENNReal.ofReal (hyperbolicAreaDensity z)) (ball (0 : ℂ) 1) := by
    intro z hz; dsimp only
    let Z : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
    have hgz : g z = (TauCeti.unitDiscStandardAutomorphismEquiv u b Z : ℂ) := by
      rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply, Complex.UnitDisc.coe_mk]
    have hdens : confNatDensity α (a : ℂ) z =
        confNatDensity α (TauCeti.unitDiscStandardAutomorphismEquiv u b a : ℂ) (g z) := by
      have hZ : z = (Z : ℂ) := rfl
      rw [hgz, hZ, ← confNatDensity_aut_apply_aut α u b a Z]
    rw [hdens]
    by_cases hzs : g z ∈ s <;> simp [hzs]
  rw [setLIntegral_congr_fun measurableSet_ball hEq]
  exact lintegral_hyperbolicArea_comp_aut u b fun w ↦
    s.indicator (fun _ ↦ (1 : ℝ≥0∞)) w *
      ENNReal.ofReal (confNatDensity α (TauCeti.unitDiscStandardAutomorphismEquiv u b a : ℂ) w)

/-- **Equivariance of `confNatMeasure` under the involutive Möbius transformation.** -/
theorem map_confNatMeasure_involutiveMoebius (α : ℝ) {b a : ℂ} (hb : ‖b‖ < 1) (ha : ‖a‖ < 1) :
    Measure.map (involutiveMoebius b) (confNatMeasure α a) =
      confNatMeasure α (involutiveMoebius b a) := by
  let B : Complex.UnitDisc := Complex.UnitDisc.mk b hb
  let A : Complex.UnitDisc := Complex.UnitDisc.mk a ha
  have h := map_confNatMeasure_aut α (-1) B A
  have hfun : (fun z : ℂ ↦
        ((-1 : Circle) : ℂ) * ((z - (B : ℂ)) / (1 - starRingEnd ℂ (B : ℂ) * z))) =
      involutiveMoebius b := by
    ext z; exact (involutiveMoebius_eq_neg_one_mul_div b z).symm
  have hpt : (TauCeti.unitDiscStandardAutomorphismEquiv (-1) B A : ℂ) =
      involutiveMoebius b a := by
    change (unitDiscInvolutiveMoebiusEquiv B A : ℂ) = involutiveMoebius b a
    rw [coe_unitDiscInvolutiveMoebiusEquiv_apply]; rfl
  have hA : (A : ℂ) = a := rfl
  rwa [hfun, hpt, hA] at h

/-- **Transitivity of the Möbius group action on the conformally natural subfamily via composite
involutive Möbius transformations.** -/
theorem map_comp_involutiveMoebius_confNatMeasure (α₀ : ℝ) (v w : Complex.UnitDisc) :
    Measure.map (involutiveMoebius (w : ℂ) ∘ involutiveMoebius (v : ℂ))
        (confNatMeasure α₀ (v : ℂ)) =
      confNatMeasure α₀ (w : ℂ) := by
  rw [← Measure.map_map (measurable_involutiveMoebius (w : ℂ))
    (measurable_involutiveMoebius (v : ℂ)),
    map_confNatMeasure_involutiveMoebius α₀ v.norm_lt_one v.norm_lt_one,
    involutiveMoebius_self,
    map_confNatMeasure_involutiveMoebius α₀ w.norm_lt_one (by simp),
    involutiveMoebius_zero_right]

/-- **Transitivity of the disc automorphism group on the conformally natural subfamily for fixed
`α₀`.** -/
theorem exists_aut_map_confNatMeasure_eq (α₀ : ℝ) (v w : Complex.UnitDisc) :
    ∃ (e : Equiv.Perm Complex.UnitDisc) (_ : e ∈ TauCeti.unitDiscAut) (g : ℂ → ℂ),
      (∀ z : Complex.UnitDisc, g (z : ℂ) = (e z : ℂ)) ∧
        e v = w ∧
        Measure.map g (confNatMeasure α₀ (v : ℂ)) = confNatMeasure α₀ (w : ℂ) := by
  refine ⟨unitDiscInvolutiveMoebiusEquiv w * unitDiscInvolutiveMoebiusEquiv v,
    TauCeti.unitDiscAut.mul_mem
      (unitDiscInvolutiveMoebiusEquiv_mem_unitDiscAut w)
      (unitDiscInvolutiveMoebiusEquiv_mem_unitDiscAut v),
    involutiveMoebius (w : ℂ) ∘ involutiveMoebius (v : ℂ),
    fun z ↦ ?_, ?_, map_comp_involutiveMoebius_confNatMeasure α₀ v w⟩
  · simp [Equiv.Perm.mul_apply, coe_unitDiscInvolutiveMoebiusEquiv_apply]
  · simp [Equiv.Perm.mul_apply]

end Papers.arxiv_2407_16733

end
