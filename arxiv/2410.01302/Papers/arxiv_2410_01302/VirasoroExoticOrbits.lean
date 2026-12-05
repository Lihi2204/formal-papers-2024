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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2410_01302.Uniformisation
public import Papers.arxiv_2410_01302.VirasoroClassification

import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exotic Virasoro Coadjoint Orbits, Exhaustion, and Table A.1

Formalisation of Appendix A (§A.7b–A.7d and Table A.1) of Blau and Youmans
(`arXiv:2410.01302v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **App. A.7b**: `exoticHypF`, `exoticHypPotPaper`, `exoticHypStabPaper`, `exoticHypBasis`,
  `not_continuous_exoticHypPotPaper_of_le`, `smoothExoticHypPot`, `smoothExoticHypBasis`.
- **App. A.7c**: `exoticParFDeformed`, `exoticParDenom`, `exoticParPotDeformed`, `exoticParPot`,
  `exoticParStab`, `exoticParBasis`, `exoticParDenom_neg_counterexample`.
- **App. A.7d**: `const_potential_trichotomy`,
  `exoticHyp_not_const_in_coadjointOrbit`, `smoothExoticHyp_not_const_in_coadjointOrbit`,
  `exoticPar_not_const_in_coadjointOrbit` (full Table A.1 classification with group stabilisers
  and winding numbers is proved in `VirasoroTableA1.lean`).

## Source correspondence & formalization notes

Corresponds to Appendix A (§A.7b–A.7d, Table A.1). Includes counterexamples and sharp repairs for
the exotic hyperbolic smooth domain `0 < ℓ < n` (`not_continuous_exoticHypPotPaper_of_le`), the
globally smooth family `smoothExoticHypBasis` for all `ℓ > 0`, the sign `(-1)^n` in odd-`n`
exotic monodromies (`not_isConj_monodromy_exoticHyp_pos_of_odd`,
`not_isConj_monodromy_exoticPar_pos_of_odd`), and the sharp deformed parabolic positivity
threshold `-(π * n) < s * t` (`exoticParDenom_neg_counterexample`).
-/

public section

namespace Papers.arxiv_2410_01302

open Filter Function Matrix Set
open Matrix.SpecialLinearGroup (ellipticModel hyperbolicModel parabolicLowerModel
  IsDegenerateSL2 IsEllipticSL2 IsHyperbolicSL2 IsParabolicSL2
  ellipticModel_apply_zero_zero ellipticModel_apply_one_one
  hyperbolicModel_apply_zero_zero hyperbolicModel_apply_zero_one
  hyperbolicModel_apply_one_zero hyperbolicModel_apply_one_one
  parabolicLowerModel_apply_zero_zero parabolicLowerModel_apply_zero_one
  parabolicLowerModel_apply_one_zero parabolicLowerModel_apply_one_one)
open scoped ContDiff MatrixGroups Topology

/-! ### Private Helpers -/

private lemma neg_one_pow_sl2_mul (n : ℕ) (M : SL(2, ℝ)) (i j : Fin 2) :
    (((-1 : SL(2, ℝ)) ^ n * M : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (-1 : ℝ) ^ n * (M : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, neg_mul, one_mul, Matrix.SpecialLinearGroup.coe_neg,
      Matrix.neg_apply, ih]; ring

private lemma isConj_neg_one_pow_mul (n : ℕ) {A B : SL(2, ℝ)} (h : IsConj A B) :
    IsConj ((-1 : SL(2, ℝ)) ^ n * A) ((-1 : SL(2, ℝ)) ^ n * B) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h; refine isConj_iff.mpr ⟨c, ?_⟩
  have hcomm : c * (-1 : SL(2, ℝ)) ^ n = (-1 : SL(2, ℝ)) ^ n * c :=
    Commute.pow_right (by simp [Commute, SemiconjBy]) n
  calc c * ((-1 : SL(2, ℝ)) ^ n * A) * c⁻¹
      = (c * (-1 : SL(2, ℝ)) ^ n) * A * c⁻¹ := by group
    _ = (-1 : SL(2, ℝ)) ^ n * (c * A * c⁻¹) := by rw [hcomm]; group
    _ = (-1 : SL(2, ℝ)) ^ n * B := by rw [hc]

private lemma isHyperbolicSL2_neg_one_pow_hyperbolicModel (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsHyperbolicSL2 ((-1 : SL(2, ℝ)) ^ n * hyperbolicModel ℓ) := by
  rw [Matrix.SpecialLinearGroup.isHyperbolicSL2_iff, Matrix.trace_fin_two, neg_one_pow_sl2_mul,
    neg_one_pow_sl2_mul, hyperbolicModel_apply_zero_zero, hyperbolicModel_apply_one_one,
    ← mul_add, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hgt : 2 < Real.exp (-(Real.pi * ℓ)) + Real.exp (Real.pi * ℓ) := by
    rw [Real.exp_neg, ← sub_pos]; field_simp
    nlinarith [sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos Real.pi_pos hℓ))),
      Real.exp_pos (Real.pi * ℓ)]
  linarith [le_abs_self (Real.exp (-(Real.pi * ℓ)) + Real.exp (Real.pi * ℓ))]

private lemma isParabolicSL2_neg_one_pow_parabolicLowerModel (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    IsParabolicSL2 ((-1 : SL(2, ℝ)) ^ n * parabolicLowerModel t) := by
  rw [Matrix.SpecialLinearGroup.isParabolicSL2_iff]; refine ⟨?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [Matrix.trace_fin_two, neg_one_pow_sl2_mul, neg_one_pow_sl2_mul,
      parabolicLowerModel_apply_zero_zero, parabolicLowerModel_apply_one_one, ← mul_add,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; norm_num
  · have h10 := congrArg (fun M : SL(2, ℝ) ↦ M 1 0) h
    rw [neg_one_pow_sl2_mul, parabolicLowerModel_apply_one_zero,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_ne (by decide), mul_eq_zero] at h10
    exact ht (h10.resolve_left (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)))
  · have h10 := congrArg (fun M : SL(2, ℝ) ↦ M 1 0) h
    rw [neg_one_pow_sl2_mul, parabolicLowerModel_apply_one_zero,
      Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply_ne (by decide), neg_zero, mul_eq_zero] at h10
    exact ht (h10.resolve_left (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)))

private lemma dense_cos_ne_zero {c : ℝ} (hc : c ≠ 0) : Dense {φ : ℝ | Real.cos (c * φ) ≠ 0} := by
  intro x; rw [Metric.mem_closure_iff]; intro ε hε
  by_cases hcx : Real.cos (c * x) ≠ 0
  · exact ⟨x, hcx, by simpa using hε⟩
  · have hcx0 : Real.cos (c * x) = 0 := not_not.mp hcx
    let δ := min (ε / 2) (1 / |c|); have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hsx : Real.sin (c * x) ≠ 0 := fun h ↦ by
      have h1 := Real.cos_sq_add_sin_sq (c * x); rw [hcx0, h] at h1; norm_num at h1
    have hsd : Real.sin (c * δ) ≠ 0 := fun h ↦ by
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
      have hk0 : k ≠ 0 := fun h0 ↦ by simp [h0, hc, hδ.ne'] at hk
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hcd : |c * δ| ≤ 1 := by
        rw [abs_mul, abs_of_pos hδ]
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg c)).trans_eq
          (by field_simp [abs_ne_zero.mpr hc])
      have h2 : |(k : ℝ) * Real.pi| ≤ 1 := hk ▸ hcd
      rw [abs_mul, abs_of_pos Real.pi_pos] at h2; nlinarith [Real.pi_gt_three]
    refine ⟨x + δ, by simp [mul_add, Real.cos_add, hcx0, hsx, hsd], ?_⟩
    rw [Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos hδ]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

private lemma hasDerivAt_exp_mul_c (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * x)) x :=
  ((hasDerivAt_id' x).const_mul c).exp.congr_deriv (by ring)

private lemma sin_eq_two_tan_div (θ : ℝ) (hcos : Real.cos θ ≠ 0) :
    Real.sin (2 * θ) = 2 * Real.tan θ / (1 + Real.tan θ ^ 2) := by
  rw [Real.sin_two_mul, Real.tan_eq_sin_div_cos]; field_simp [hcos]
  rw [Real.cos_sq_add_sin_sq]; ring

private lemma cos_sq_eq_inv_one_add_tan_sq (θ : ℝ) (hcos : Real.cos θ ≠ 0) :
    Real.cos θ ^ 2 = 1 / (1 + Real.tan θ ^ 2) := by
  rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]; rw [Real.cos_sq_add_sin_sq]

private lemma eventually_cos_half_ne_zero (n : ℕ) {φ : ℝ} (hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0) :
    ∀ᶠ x in 𝓝 φ, Real.cos ((n : ℝ) * x / 2) ≠ 0 :=
  (isOpen_ne.preimage (Real.continuous_cos.comp
    ((continuous_const.mul continuous_id).div_const 2))).mem_nhds hcos

private lemma hasDerivAt_tan_half (n : ℕ) {φ : ℝ} (hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0) :
    ∀ᶠ x in 𝓝 φ, HasDerivAt (fun t ↦ Real.tan ((n : ℝ) * t / 2))
      (((n : ℝ) / 2) * (1 + Real.tan ((n : ℝ) * x / 2) ^ 2)) x :=
  (eventually_cos_half_ne_zero n hcos).mono fun x hx ↦ by
    refine ((Real.hasDerivAt_tan hx).comp x (((hasDerivAt_id' x).const_mul (n : ℝ)).div_const
      2)).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]; field_simp [hx]; rw [Real.cos_sq_add_sin_sq]; ring

private lemma tan_half_derivs (c : ℝ) (n : ℕ) {φ : ℝ} (hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0) :
    let u : ℝ → ℝ := fun x ↦ Real.tan ((n : ℝ) * x / 2)
    (deriv (fun x ↦ u x + c * x) =ᶠ[𝓝 φ] fun x ↦ (n : ℝ) / 2 * (1 + u x ^ 2) + c) ∧
    (iteratedDeriv 2 (fun x ↦ u x + c * x) =ᶠ[𝓝 φ]
      fun x ↦ (n : ℝ) ^ 2 / 2 * u x * (1 + u x ^ 2)) ∧
    (iteratedDeriv 3 (fun x ↦ u x + c * x) φ =
      (n : ℝ) ^ 3 / 4 * (1 + u φ ^ 2) * (1 + 3 * u φ ^ 2)) := by
  intro u; have hu0 := hasDerivAt_tan_half n hcos
  have hd1 : deriv (fun x ↦ u x + c * x) =ᶠ[𝓝 φ] fun x ↦ (n : ℝ) / 2 * (1 + u x ^ 2) + c :=
    hu0.mono fun x h ↦ (h.fun_add (((hasDerivAt_id' x).const_mul c).congr_deriv (mul_one c))).deriv
  have hd2 : iteratedDeriv 2 (fun x ↦ u x + c * x) =ᶠ[𝓝 φ]
      fun x ↦ (n : ℝ) ^ 2 / 2 * u x * (1 + u x ^ 2) :=
    (hu0.and hd1.eventually_nhds).mono fun x ⟨hux, hdx⟩ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hdx,
        ((((hasDerivAt_const x (1 : ℝ)).fun_add (hux.fun_pow 2)).const_mul ((n : ℝ) / 2)).fun_add
          (hasDerivAt_const x c)).deriv]; simp; ring
  refine ⟨hd1, hd2, ?_⟩; have hux := hu0.self_of_nhds
  rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hd2,
    ((hux.const_mul ((n : ℝ) ^ 2 / 2)).fun_mul
      ((hasDerivAt_const φ (1 : ℝ)).fun_add (hux.fun_pow 2))).deriv]; simp; ring

private lemma wronskian_div_sqrt_eq_one {A₁ A₂ D : ℝ → ℝ} (hA₁ : Differentiable ℝ A₁)
    (hA₂ : Differentiable ℝ A₂) (hD : Differentiable ℝ D) (hDpos : ∀ φ, 0 < D φ)
    (hw : ∀ φ, A₁ φ * deriv A₂ φ - deriv A₁ φ * A₂ φ = D φ) (φ : ℝ) :
    (A₁ φ / Real.sqrt (D φ)) * deriv (fun x ↦ A₂ x / Real.sqrt (D x)) φ -
      deriv (fun x ↦ A₁ x / Real.sqrt (D x)) φ * (A₂ φ / Real.sqrt (D φ)) = 1 := by
  have hs := Real.sqrt_ne_zero'.mpr (hDpos φ); have hDs := (hD φ).hasDerivAt.sqrt (hDpos φ).ne'
  have hsq2 : Real.sqrt (D φ) ^ 2 = D φ := Real.sq_sqrt (hDpos φ).le
  have hsq4 : Real.sqrt (D φ) ^ 4 = D φ ^ 2 := by
    linear_combination (Real.sqrt (D φ) ^ 2 + D φ) * hsq2
  rw [((hA₁ φ).hasDerivAt.fun_div hDs hs).deriv, ((hA₂ φ).hasDerivAt.fun_div hDs hs).deriv]
  field_simp [hs]; rw [hsq4, hsq2, ← hw φ]; ring

private lemma monodromyMatrix_eq_of_shift {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (M : SL(2, ℝ))
    (h1 : ∀ φ : ℝ, Ψ.ψ₁ (φ + 2 * Real.pi) = M 0 0 * Ψ.ψ₁ φ + M 0 1 * Ψ.ψ₂ φ)
    (h2 : ∀ φ : ℝ, Ψ.ψ₂ (φ + 2 * Real.pi) = M 1 0 * Ψ.ψ₁ φ + M 1 1 * Ψ.ψ₂ φ) :
    Ψ.monodromyMatrix (2 * Real.pi) = M := by
  refine ((Ψ.shift_eq_smul_iff hper M).mp ?_).symm
  ext φ <;> simp [ODE.HillBasis.shift_ψ₁, ODE.HillBasis.shift_ψ₂, ODE.smul_ψ₁, ODE.smul_ψ₂, h1, h2]

private lemma cos_half_add_two_pi (n : ℕ) (φ : ℝ) : Real.cos ((n : ℝ) * (φ + 2 * Real.pi) / 2) =
    (-1 : ℝ) ^ n * Real.cos ((n : ℝ) * φ / 2) := by
  rw [show (n : ℝ) * (φ + 2 * Real.pi) / 2 = (n : ℝ) * φ / 2 + n * Real.pi by ring,
    Real.cos_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring

private lemma sin_half_add_two_pi (n : ℕ) (φ : ℝ) : Real.sin ((n : ℝ) * (φ + 2 * Real.pi) / 2) =
    (-1 : ℝ) ^ n * Real.sin ((n : ℝ) * φ / 2) := by
  rw [show (n : ℝ) * (φ + 2 * Real.pi) / 2 = (n : ℝ) * φ / 2 + n * Real.pi by ring,
    Real.sin_add, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; ring

private lemma sin_nat_add_two_pi (n : ℕ) (φ : ℝ) :
    Real.sin ((n : ℝ) * (φ + 2 * Real.pi)) = Real.sin ((n : ℝ) * φ) := by
  rw [show (n : ℝ) * (φ + 2 * Real.pi) = (n : ℝ) * φ + n * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi]

private lemma cos_half_add_div {n : ℕ} (hn : n ≠ 0) (φ : ℝ) :
    Real.cos ((n : ℝ) * (φ + 2 * Real.pi / n) / 2) = -Real.cos ((n : ℝ) * φ / 2) := by
  rw [show (n : ℝ) * (φ + 2 * Real.pi / n) / 2 = (n : ℝ) * φ / 2 + Real.pi by
    field_simp [Nat.cast_ne_zero.mpr hn], Real.cos_add_pi]

private lemma sin_half_add_div {n : ℕ} (hn : n ≠ 0) (φ : ℝ) :
    Real.sin ((n : ℝ) * (φ + 2 * Real.pi / n) / 2) = -Real.sin ((n : ℝ) * φ / 2) := by
  rw [show (n : ℝ) * (φ + 2 * Real.pi / n) / 2 = (n : ℝ) * φ / 2 + Real.pi by
    field_simp [Nat.cast_ne_zero.mpr hn], Real.sin_add_pi]

private lemma sin_nat_add_div {n : ℕ} (hn : n ≠ 0) (φ : ℝ) :
    Real.sin ((n : ℝ) * (φ + 2 * Real.pi / n)) = Real.sin ((n : ℝ) * φ) := by
  rw [show (n : ℝ) * (φ + 2 * Real.pi / n) = (n : ℝ) * φ + 2 * Real.pi by
    field_simp [Nat.cast_ne_zero.mpr hn], Real.sin_add_two_pi]

private lemma cos_half_pi_div {n : ℕ} (hn : 1 ≤ n) :
    Real.cos ((n : ℝ) * (Real.pi / n) / 2) = 0 := by
  rw [show (n : ℝ) * (Real.pi / n) / 2 = Real.pi / 2 by
    field_simp [(by positivity : (n : ℝ) ≠ 0)], Real.cos_pi_div_two]

private lemma cos_half_three_pi_div {n : ℕ} (hn : 1 ≤ n) :
    Real.cos ((n : ℝ) * (3 * Real.pi / n) / 2) = 0 := by
  rw [show (n : ℝ) * (3 * Real.pi / n) / 2 = Real.pi / 2 + Real.pi by
    field_simp [(by positivity : (n : ℝ) ≠ 0)]; ring,
    Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]

private lemma cos_eq_zero_iff_int (x : ℝ) :
    Real.cos x = 0 ↔ ∃ k : ℤ, x = (2 * (k : ℝ) + 1) * Real.pi / 2 := by
  rw [← Real.sin_pi_div_two_sub, Real.sin_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by push_cast; linarith⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by push_cast; linarith⟩⟩

private lemma psl_neg_one_pow_mul (n : ℕ) (M : SL(2, ℝ)) :
    (((-1 : SL(2, ℝ)) ^ n * M : SL(2, ℝ)) : PSL(2, ℝ)) = (M : PSL(2, ℝ)) := by
  have h1 : ((-1 : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by simp
  have hpow : (((-1 : SL(2, ℝ)) ^ n : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ', QuotientGroup.mk_mul, ih, h1, mul_one]
  rw [QuotientGroup.mk_mul, hpow, one_mul]

private lemma wronskian_exp_half_trig (ℓ : ℝ) (n : ℕ) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (φ : ℝ) : (Real.exp (-(ℓ / 2 * g φ)) * Real.cos ((n : ℝ) * φ / 2)) *
        deriv (fun x ↦ Real.exp (ℓ / 2 * g x) * Real.sin ((n : ℝ) * x / 2)) φ -
      deriv (fun x ↦ Real.exp (-(ℓ / 2 * g x)) * Real.cos ((n : ℝ) * x / 2)) φ *
        (Real.exp (ℓ / 2 * g φ) * Real.sin ((n : ℝ) * φ / 2)) =
      ((n : ℝ) + ℓ * deriv g φ * Real.sin ((n : ℝ) * φ)) / 2 := by
  have hgφ := (hg φ).hasDerivAt
  have harg : HasDerivAt (fun x ↦ (n : ℝ) * x / 2) ((n : ℝ) / 2) φ := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id' φ).const_mul (n : ℝ)).div_const 2
  rw [(((hgφ.const_mul (ℓ / 2)).fun_neg.exp).fun_mul harg.cos).deriv,
    (((hgφ.const_mul (ℓ / 2)).exp).fun_mul harg.sin).deriv]
  have hexp : Real.exp (-(ℓ / 2 * g φ)) * Real.exp (ℓ / 2 * g φ) = 1 := by
    rw [← Real.exp_add]; simp
  rw [show Real.sin ((n : ℝ) * φ) = 2 * Real.sin ((n : ℝ) * φ / 2) * Real.cos ((n : ℝ) * φ / 2)
    by simpa [two_mul] using Real.sin_two_mul ((n : ℝ) * φ / 2)]
  linear_combination ((n : ℝ) / 2 * (Real.cos ((n : ℝ) * φ / 2) ^ 2 +
    Real.sin ((n : ℝ) * φ / 2) ^ 2) + ℓ * deriv g φ * Real.sin ((n : ℝ) * φ / 2) *
    Real.cos ((n : ℝ) * φ / 2)) * hexp + ((n : ℝ) / 2) * Real.cos_sq_add_sin_sq ((n : ℝ) * φ / 2)

private lemma ncard_Ico_affine_eq {N : ℕ} {P : ℝ → Prop} (a b : ℝ) (ha : 0 < a)
    (hiff : ∀ φ : ℝ, P φ ↔ ∃ k : ℤ, φ = b + a * k)
    (hin : ∀ k : Fin N, b + a * (k : ℝ) ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hlo : b - a < 0) (hhi : 2 * Real.pi ≤ b + a * (N : ℝ)) :
    ({φ ∈ Ico (0 : ℝ) (2 * Real.pi) | P φ}).ncard = N := by
  let f : Fin N → ℝ := fun k ↦ b + a * (k : ℝ)
  have hrange : Set.range f = {φ ∈ Ico (0 : ℝ) (2 * Real.pi) | P φ} := by
    ext φ; refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ ⟨hin k, (hiff _).mpr ⟨k, rfl⟩⟩, fun ⟨⟨_, _⟩, hP⟩ ↦ ?_⟩
    obtain ⟨k, hk⟩ := (hiff φ).mp hP
    have hk0 : 0 ≤ k := Classical.byContradiction fun hlt ↦ by
      have : (k : ℝ) ≤ -1 := (by exact_mod_cast Int.le_sub_one_of_lt (not_le.mp hlt)); nlinarith
    have hk_cast : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0
    have hkn : k.toNat < N := Classical.byContradiction fun hge ↦ by
      have : (N : ℝ) ≤ k := (by rw [← hk_cast]; exact_mod_cast Nat.le_of_not_lt hge); nlinarith
    exact ⟨⟨k.toNat, hkn⟩, by dsimp [f]; rw [hk_cast, ← hk]⟩
  rw [← hrange, Set.ncard_range_of_injective fun j k h ↦
    Fin.ext (Nat.cast_injective (mul_left_cancel₀ ha.ne' (add_left_cancel h))), Nat.card_fin]

private lemma ncard_Ico_sin_nat_mul_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ({φ ∈ Ico (0 : ℝ) (2 * Real.pi) | Real.sin ((n : ℝ) * φ) = 0}).ncard = 2 * n := by
  have hn0 : (0 : ℝ) < n := by positivity
  refine ncard_Ico_affine_eq (Real.pi / n) 0 (by positivity) (fun φ ↦ ?_)
    (fun k ↦ ⟨by positivity, ?_⟩) (by nlinarith [Real.pi_pos, div_pos Real.pi_pos hn0])
    (by field_simp [hn0.ne']; push_cast; linarith)
  · rw [Real.sin_eq_zero_iff]; exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by field_simp [hn0.ne']; linarith⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk, zero_add]; field_simp [hn0.ne']⟩⟩
  · rw [zero_add, div_mul_eq_mul_div, div_lt_iff₀ hn0]
    nlinarith [show (k : ℝ) < 2 * n by exact_mod_cast k.isLt, Real.pi_pos]

private lemma ncard_Ico_cos_half_nat_mul_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ({φ ∈ Ico (0 : ℝ) (2 * Real.pi) | Real.cos ((n : ℝ) * φ / 2) = 0}).ncard = n := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlo : Real.pi / (n : ℝ) - 2 * Real.pi / n < 0 := by
    rw [show Real.pi / (n : ℝ) - 2 * Real.pi / n = -(Real.pi / n) by ring]
    exact neg_lt_zero.mpr (div_pos Real.pi_pos hn0)
  refine ncard_Ico_affine_eq (2 * Real.pi / n) (Real.pi / n) (by positivity) (fun φ ↦ ?_)
    (fun k ↦ ⟨by positivity, ?_⟩) hlo (by field_simp [hn0.ne']; linarith [Real.pi_pos])
  · rw [cos_eq_zero_iff_int]; exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by field_simp [hn0.ne'] at hk ⊢; linarith⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; field_simp [hn0.ne']; ring⟩⟩
  · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    rw [show Real.pi / (n : ℝ) + 2 * Real.pi / n * k = (2 * (k : ℝ) + 1) * Real.pi / n by ring,
      div_lt_iff₀ hn0]; nlinarith [Real.pi_pos]

private noncomputable def hillBasisCast {L₁ L₂ : ℝ → ℝ} (hL : L₁ = L₂) (Ψ : ODE.HillBasis L₁) :
    ODE.HillBasis L₂ where
  ψ₁ := Ψ.ψ₁; ψ₂ := Ψ.ψ₂; contDiff_ψ₁ := Ψ.contDiff_ψ₁; contDiff_ψ₂ := Ψ.contDiff_ψ₂
  hill_ψ₁ x := hL ▸ Ψ.hill_ψ₁ x; hill_ψ₂ x := hL ▸ Ψ.hill_ψ₂ x
  wronskian_eq_one := Ψ.wronskian_eq_one

private noncomputable def hillBasisOfSchwarzianDense {L F A₁ A₂ D : ℝ → ℝ} {n : ℕ} (_hn : 1 ≤ n)
    (hL_cont : Continuous L) (hA₁ : ContDiff ℝ ∞ A₁) (hA₂ : ContDiff ℝ ∞ A₂)
    (hD : ContDiff ℝ ∞ D) (hDpos : ∀ φ, 0 < D φ)
    (hw : ∀ φ, A₁ φ * deriv A₂ φ - deriv A₁ φ * A₂ φ = D φ)
    (hA₁_ne : ∀ φ, Real.cos ((n : ℝ) * φ / 2) ≠ 0 → A₁ φ ≠ 0)
    (hF_eq : ∀ φ, Real.cos ((n : ℝ) * φ / 2) ≠ 0 → A₂ φ / A₁ φ = F φ)
    (hSch : ∀ φ, Real.cos ((n : ℝ) * φ / 2) ≠ 0 → (1 / 2 : ℝ) * Dynamics.schwarzian F φ = L φ) :
    ODE.HillBasis L := by
  let s : ℝ → ℝ := fun φ ↦ Real.sqrt (D φ)
  have hs_ne (φ : ℝ) : s φ ≠ 0 := Real.sqrt_ne_zero'.mpr (hDpos φ)
  have hs_cd : ContDiff ℝ ∞ s := hD.sqrt fun φ ↦ (hDpos φ).ne'
  let Ψ₀ := ODE.hillBasisOfWronskianOne (hA₁.div hs_cd hs_ne) (hA₂.div hs_cd hs_ne) fun φ ↦
    wronskian_div_sqrt_eq_one (hA₁.differentiable (by simp)) (hA₂.differentiable (by simp))
      (hD.differentiable (by simp)) hDpos hw φ
  have hdense : Dense {φ : ℝ | Real.cos ((n : ℝ) * φ / 2) ≠ 0} := by
    have hc : ((n : ℝ) / 2) ≠ 0 := by positivity
    simpa only [mul_div_assoc', div_mul_eq_mul_div] using dense_cos_ne_zero hc
  refine hillBasisCast (Continuous.ext_on hdense (ODE.contDiff_reconstructedHillPotential
    (hA₁.div hs_cd hs_ne) (hA₂.div hs_cd hs_ne)).continuous hL_cont fun φ hφ ↦ ?_) Ψ₀
  have hnhds : ∀ᶠ x in 𝓝 φ, hillPrepotentialReal Ψ₀ x = F x :=
    (eventually_cos_half_ne_zero n hφ).mono fun x hx ↦ by
      simp only [hillPrepotentialReal_def, Ψ₀, ODE.hillBasisOfWronskianOne_ψ₁,
        ODE.hillBasisOfWronskianOne_ψ₂, Pi.div_apply]
      rw [div_div_div_cancel_right₀ (hs_ne x), hF_eq x hx]
  rw [← schwarzian_hillPrepotentialReal Ψ₀ (by
      simp only [Ψ₀, ODE.hillBasisOfWronskianOne_ψ₁, Pi.div_apply]
      exact div_ne_zero (hA₁_ne φ hφ) (hs_ne φ)),
    Dynamics.schwarzian_congr_nhds hnhds, hSch φ hφ]

private lemma strictMono_hillPrepotentialReal_of_ne_zero {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hψ₁ : ∀ φ : ℝ, Ψ.ψ₁ φ ≠ 0) : StrictMono (hillPrepotentialReal Ψ) :=
  strictMono_of_deriv_pos fun φ ↦
    (deriv_hillPrepotentialReal Ψ (hψ₁ φ)).symm ▸ div_pos one_pos (sq_pos_of_ne_zero (hψ₁ φ))

/-! ### §A.7b Exotic Hyperbolic Representatives ($\ell, n$), Errata, and Smooth Family -/

/-- Exotic hyperbolic prepotential $F_{\ell,n}(\varphi) = e^{\ell\varphi}\tan(n\varphi/2)$. -/
noncomputable def exoticHypF (ℓ : ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  Real.exp (ℓ * φ) * Real.tan ((n : ℝ) * φ / 2)

/-- Paper exotic hyperbolic potential $L_{\ell,n}$ (smooth iff $\ell < n$). -/
noncomputable def exoticHypPotPaper (ℓ : ℝ) (n : ℕ) (φ : ℝ) : ℝ := -(ℓ ^ 2 / 4) -
  (n : ℝ) * ((n : ℝ) ^ 2 + ℓ ^ 2) / (2 * ((n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ))) +
  3 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - ℓ ^ 2) / (4 * ((n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ)) ^ 2)

/-- Paper exotic hyperbolic stabiliser vector field $v_{\ell,n}$ (smooth iff $\ell < n$). -/
noncomputable def exoticHypStabPaper (ℓ : ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  Real.sin ((n : ℝ) * φ) / ((n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ))

theorem exoticHypF_def (ℓ : ℝ) (n : ℕ) :
    exoticHypF ℓ n = fun φ ↦ Real.exp (ℓ * φ) * Real.tan ((n : ℝ) * φ / 2) := by rfl

@[simp, grind =] theorem exoticHypF_apply (ℓ : ℝ) (n : ℕ) (φ : ℝ) :
    exoticHypF ℓ n φ = Real.exp (ℓ * φ) * Real.tan ((n : ℝ) * φ / 2) := by rfl

theorem exoticHypPotPaper_def (ℓ : ℝ) (n : ℕ) : exoticHypPotPaper ℓ n = fun φ ↦ -(ℓ ^ 2 / 4) -
    (n : ℝ) * ((n : ℝ) ^ 2 + ℓ ^ 2) / (2 * ((n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ))) +
    3 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - ℓ ^ 2) /
      (4 * ((n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ)) ^ 2) := by rfl

@[simp, grind =] theorem exoticHypPotPaper_apply (ℓ : ℝ) (n : ℕ) (φ : ℝ) :
    exoticHypPotPaper ℓ n φ = -(ℓ ^ 2 / 4) -
      (n : ℝ) * ((n : ℝ) ^ 2 + ℓ ^ 2) / (2 * ((n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ))) +
      3 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - ℓ ^ 2) /
        (4 * ((n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ)) ^ 2) := by rfl

theorem exoticHypStabPaper_def (ℓ : ℝ) (n : ℕ) : exoticHypStabPaper ℓ n = fun φ ↦
    Real.sin ((n : ℝ) * φ) / ((n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ)) := by rfl

@[simp, grind =] theorem exoticHypStabPaper_apply (ℓ : ℝ) (n : ℕ) (φ : ℝ) :
    exoticHypStabPaper ℓ n φ =
      Real.sin ((n : ℝ) * φ) / ((n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ)) := by rfl

private lemma exoticHypDenom_zero_exists {ℓ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hℓ : (n : ℝ) ≤ ℓ) :
    ∃ φ ∈ Icc (-(Real.pi / (2 * (n : ℝ)))) 0, (n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ) = 0 := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hlo : (n : ℝ) + ℓ * Real.sin ((n : ℝ) * -(Real.pi / (2 * (n : ℝ)))) ≤ 0 := by
    rw [show (n : ℝ) * -(Real.pi / (2 * (n : ℝ))) = -(Real.pi / 2) by field_simp [hn0.ne'],
      Real.sin_neg, Real.sin_pi_div_two]; linarith
  exact intermediate_value_Icc (neg_nonpos.mpr (by positivity)) (continuous_const.add
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id)))).continuousOn ⟨hlo, by simp⟩

theorem exoticHypPotPaper_singular_of_le {ℓ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hℓ : (n : ℝ) ≤ ℓ) :
    ∃ φ : ℝ, (n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ) = 0 :=
  let ⟨φ, _, hφ⟩ := exoticHypDenom_zero_exists hn hℓ; ⟨φ, hφ⟩

theorem deriv_exoticHypF_le_zero_of_le {ℓ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hℓ : (n : ℝ) ≤ ℓ) :
    deriv (exoticHypF ℓ n) (-(Real.pi / (2 * (n : ℝ)))) ≤ 0 := by
  have hn0 : (0 : ℝ) < n := by positivity
  let φ := -(Real.pi / (2 * (n : ℝ)))
  have hθ : (n : ℝ) * φ / 2 = -(Real.pi / 4) := by dsimp [φ]; field_simp [hn0.ne']; ring
  have hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0 := by rw [hθ, Real.cos_neg]; simp
  rw [exoticHypF_def, ((hasDerivAt_exp_mul_c ℓ φ).fun_mul
    (hasDerivAt_tan_half n hcos).self_of_nhds).deriv, hθ, Real.tan_neg, Real.tan_pi_div_four]
  nlinarith [Real.exp_pos (ℓ * φ)]

theorem not_continuous_exoticHypPotPaper_of_le {ℓ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hℓ : (n : ℝ) ≤ ℓ) :
    ¬ Continuous (exoticHypPotPaper ℓ n) := by
  intro hcont; obtain ⟨φ₀, ⟨hlo, hhi⟩, hden0⟩ := exoticHypDenom_zero_exists hn hℓ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ1 : (1 : ℝ) ≤ ℓ := le_trans hn1 hℓ
  have hφ₀_lt : φ₀ < 0 := lt_of_le_of_ne hhi fun hz ↦ by simp [hz] at hden0; linarith
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuous_iff.mp hcont φ₀ 1 zero_lt_one
  let ε := min (δ / 2) (min (-φ₀) (1 / (2 * ℓ * (n : ℝ))))
  have hε : 0 < ε :=
    lt_min (by positivity) (lt_min (neg_pos.mpr hφ₀_lt) (div_pos one_pos (by nlinarith)))
  have hlo_n : -(Real.pi / 2) ≤ (n : ℝ) * φ₀ := by
    have hmul' := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ n)
    rw [show (n : ℝ) * -(Real.pi / (2 * (n : ℝ))) = -(Real.pi / 2) by
      field_simp [(by linarith : (n : ℝ) ≠ 0)]] at hmul'
    exact hmul'
  have hε_neg : ε ≤ -φ₀ := (min_le_right (δ / 2) _).trans (min_le_left (-φ₀) _)
  have hhi_ε : φ₀ + ε ≤ 0 := by linarith
  have hsin_lt := Real.strictMonoOn_sin (a := (n : ℝ) * φ₀) (b := (n : ℝ) * (φ₀ + ε))
    ⟨hlo_n, by nlinarith [Real.pi_pos]⟩
    ⟨by nlinarith, by nlinarith [hhi_ε, Real.pi_pos]⟩ (by nlinarith)
  have hden_pos : 0 < (n : ℝ) + ℓ * Real.sin ((n : ℝ) * (φ₀ + ε)) := by nlinarith
  have hmul : ℓ * ((n : ℝ) * ε) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (le_trans (min_le_right _ _) (min_le_right _ _)) (by positivity)) (by positivity)).trans_eq
    (by field_simp [(by linarith : ℓ ≠ 0), (by linarith : (n : ℝ) ≠ 0)])
  have habs : Real.sin ((n : ℝ) * (φ₀ + ε)) - Real.sin ((n : ℝ) * φ₀) ≤ (n : ℝ) * ε :=
    (le_abs_self _).trans ((Real.abs_sin_sub_sin_le _ _).trans_eq (by
      rw [show (n : ℝ) * (φ₀ + ε) - (n : ℝ) * φ₀ = (n : ℝ) * ε by ring,
        abs_of_pos (by positivity)]))
  have hden_le : (n : ℝ) + ℓ * Real.sin ((n : ℝ) * (φ₀ + ε)) ≤ 1 / 2 := by nlinarith
  have hterm2 : 2 ≤ (n : ℝ) * ((n : ℝ) ^ 2 + ℓ ^ 2) /
      (2 * ((n : ℝ) + ℓ * Real.sin ((n : ℝ) * (φ₀ + ε)))) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show (2 : ℝ) ≤ (n : ℝ) * ((n : ℝ) ^ 2 + ℓ ^ 2) by nlinarith,
      mul_le_mul_of_nonneg_left (show 2 * ((n : ℝ) + ℓ * Real.sin ((n : ℝ) * (φ₀ + ε))) ≤ 1
        by linarith) zero_le_two]
  have hterm3 : 3 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - ℓ ^ 2) /
      (4 * ((n : ℝ) + ℓ * Real.sin ((n : ℝ) * (φ₀ + ε))) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith))
      (by positivity)
  have hpot_le : exoticHypPotPaper ℓ n (φ₀ + ε) ≤ -(ℓ ^ 2 / 4) - 2 := by
    rw [exoticHypPotPaper_apply]; linarith
  have hdist : dist (φ₀ + ε) φ₀ < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
    exact lt_of_le_of_lt (min_le_left (δ / 2) _) (half_lt_self hδ)
  have hlt := hδ_lt (φ₀ + ε) hdist
  rw [Real.dist_eq, show exoticHypPotPaper ℓ n φ₀ = -(ℓ ^ 2 / 4) by simp [hden0],
    abs_sub_comm] at hlt
  linarith [le_abs_self (-(ℓ ^ 2 / 4) - exoticHypPotPaper ℓ n (φ₀ + ε))]

private lemma exoticHypDenom_pos {ℓ : ℝ} {n : ℕ} (_hn : 1 ≤ n) (hℓ : 0 ≤ ℓ) (hℓn : ℓ < n)
    (φ : ℝ) : 0 < ((n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ)) / 2 := by
  nlinarith [Real.neg_one_le_sin ((n : ℝ) * φ)]

theorem schwarzian_exoticHypF {ℓ : ℝ} {n : ℕ} (_hn : 1 ≤ n) (φ : ℝ)
    (hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0) (hden : (n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ) ≠ 0) :
    (1 / 2 : ℝ) * Dynamics.schwarzian (exoticHypF ℓ n) φ = exoticHypPotPaper ℓ n φ := by
  let u : ℝ → ℝ := fun x ↦ Real.tan ((n : ℝ) * x / 2); have hu0 := hasDerivAt_tan_half n hcos
  have hd1 : deriv (exoticHypF ℓ n) =ᶠ[𝓝 φ]
      fun x ↦ Real.exp (ℓ * x) * (ℓ * u x + ((n : ℝ) / 2) * (1 + u x ^ 2)) := hu0.mono fun x hux ↦
    by rw [exoticHypF_def, ((hasDerivAt_exp_mul_c ℓ x).fun_mul hux).deriv]; ring
  have hd2 : iteratedDeriv 2 (exoticHypF ℓ n) =ᶠ[𝓝 φ] fun x ↦ Real.exp (ℓ * x) *
      (ℓ ^ 2 * u x + ℓ * (n : ℝ) * (1 + u x ^ 2) + ((n : ℝ) ^ 2 / 2) * u x * (1 + u x ^ 2)) :=
    (hu0.and hd1.eventually_nhds).mono fun x ⟨hux, hdx⟩ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one, Filter.EventuallyEq.deriv_eq hdx,
        ((hasDerivAt_exp_mul_c ℓ x).fun_mul ((hux.const_mul ℓ).fun_add
          (((hasDerivAt_const x (1 : ℝ)).fun_add (hux.fun_pow 2)).const_mul
            ((n : ℝ) / 2)))).deriv]
      simp; ring
  have hd3 : iteratedDeriv 3 (exoticHypF ℓ n) φ = Real.exp (ℓ * φ) * (ℓ ^ 3 * u φ +
      (3 / 2 : ℝ) * ℓ ^ 2 * (n : ℝ) * (1 + u φ ^ 2) + (3 / 2 : ℝ) * ℓ * (n : ℝ) ^ 2 * u φ *
        (1 + u φ ^ 2) + ((n : ℝ) ^ 3 / 4) * (1 + u φ ^ 2) * (1 + 3 * u φ ^ 2)) := by
    have hux := hu0.self_of_nhds
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hd2, ((hasDerivAt_exp_mul_c ℓ φ).fun_mul
      (((hux.const_mul (ℓ ^ 2)).fun_add (((hasDerivAt_const φ (1 : ℝ)).fun_add
        (hux.fun_pow 2)).const_mul (ℓ * (n : ℝ)))).fun_add
          ((hux.const_mul ((n : ℝ) ^ 2 / 2)).fun_mul
            ((hasDerivAt_const φ (1 : ℝ)).fun_add (hux.fun_pow 2))))).deriv]
    simp; ring
  have hsin : Real.sin ((n : ℝ) * φ) = 2 * u φ / (1 + u φ ^ 2) := by
    simpa [u, show 2 * ((n : ℝ) * φ / 2) = (n : ℝ) * φ by ring]
      using sin_eq_two_tan_div ((n : ℝ) * φ / 2) hcos
  have h1u : 1 + u φ ^ 2 ≠ 0 := by positivity
  set d := (n : ℝ) * (1 + u φ ^ 2) + 2 * ℓ * u φ
  have hden_eq : (n : ℝ) + ℓ * (2 * u φ / (1 + u φ ^ 2)) = d / (1 + u φ ^ 2) := by
    dsimp [d]; field_simp [h1u]
  have hd_ne : d ≠ 0 := fun hz ↦ hden <| by rw [hsin, hden_eq, hz, zero_div]
  have hlin_eq : ℓ * u φ + ((n : ℝ) / 2) * (1 + u φ ^ 2) = d / 2 := by dsimp [d]; ring
  rw [Dynamics.schwarzian_def, hd1.self_of_nhds, hd2.self_of_nhds, hd3, exoticHypPotPaper_apply,
    hsin, hden_eq]
  dsimp only
  rw [hlin_eq]
  field_simp [Real.exp_ne_zero (ℓ * φ), h1u, hd_ne]; dsimp [d]; ring

/-- Sharp exotic hyperbolic Hill basis $(\ell, n)$ ($n \ge 1$, $0 < \ell < n$) for
$L_{\ell, n}$ (`exoticHypPotPaper ℓ n`). -/
noncomputable def exoticHypBasis (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) (hℓn : ℓ < n) :
    ODE.HillBasis (exoticHypPotPaper ℓ n) := by
  have hpos := exoticHypDenom_pos hn hℓ.le hℓn
  have hdn : ∀ φ, (n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ) ≠ 0 := fun φ ↦ by linarith [hpos φ]
  have hs : Continuous fun φ ↦ Real.sin ((n : ℝ) * φ) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hL_cont : Continuous (exoticHypPotPaper ℓ n) :=
    (continuous_const.sub (continuous_const.div (continuous_const.mul (continuous_const.add
      (continuous_const.mul hs))) fun φ ↦ mul_ne_zero two_ne_zero (hdn φ))).add
      (continuous_const.div (continuous_const.mul ((continuous_const.add
        (continuous_const.mul hs)).pow 2)) fun φ ↦
          mul_ne_zero (by norm_num) (pow_ne_zero 2 (hdn φ)))
  refine hillBasisOfSchwarzianDense hn hL_cont ((Real.contDiff_exp.comp
      (contDiff_const.mul contDiff_id).neg).mul (Real.contDiff_cos.comp
      ((contDiff_const.mul contDiff_id).div_const 2)))
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul (Real.contDiff_sin.comp
      ((contDiff_const.mul contDiff_id).div_const 2)))
    ((contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul contDiff_id)))).div_const 2) hpos (fun φ ↦ by
      simpa using wronskian_exp_half_trig ℓ n differentiable_id φ)
    (fun φ hcos ↦ mul_ne_zero (Real.exp_ne_zero _) hcos) (fun φ hcos ↦ by
      simp only [Function.comp_def, id_eq, exoticHypF_apply, Real.tan_eq_sin_div_cos]
      rw [show -(ℓ / 2 * φ) = -(ℓ * φ) + ℓ / 2 * φ by ring, Real.exp_add, Real.exp_neg]
      field_simp [hcos, Real.exp_ne_zero (ℓ * φ)])
    (fun φ hcos ↦ schwarzian_exoticHypF hn φ hcos (by linarith [hpos φ]))

@[simp] theorem exoticHypBasis_ψ₁ (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) (hℓn : ℓ < n)
    (φ : ℝ) : (exoticHypBasis ℓ n hn hℓ hℓn).ψ₁ φ = Real.exp (-(ℓ / 2 * φ)) *
      Real.cos ((n : ℝ) * φ / 2) / Real.sqrt (((n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ)) / 2) := by
  dsimp [exoticHypBasis, hillBasisOfSchwarzianDense, hillBasisCast]
  exact congrFun (ODE.hillBasisOfWronskianOne_ψ₁ _ _ _) φ

@[simp] theorem exoticHypBasis_ψ₂ (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) (hℓn : ℓ < n)
    (φ : ℝ) : (exoticHypBasis ℓ n hn hℓ hℓn).ψ₂ φ = Real.exp (ℓ / 2 * φ) *
      Real.sin ((n : ℝ) * φ / 2) / Real.sqrt (((n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ)) / 2) := by
  dsimp [exoticHypBasis, hillBasisOfSchwarzianDense, hillBasisCast]
  exact congrFun (ODE.hillBasisOfWronskianOne_ψ₂ _ _ _) φ

theorem contDiff_exoticHypPotPaper {ℓ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hℓ : 0 < ℓ) (hℓn : ℓ < n) :
    ContDiff ℝ ∞ (exoticHypPotPaper ℓ n) := (exoticHypBasis ℓ n hn hℓ hℓn).contDiff_potential

theorem periodic_exoticHypPotPaper_div (ℓ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Function.Periodic (exoticHypPotPaper ℓ n) (2 * Real.pi / n) := fun φ ↦ by
  simp only [exoticHypPotPaper_apply, sin_nat_add_div (by omega : n ≠ 0)]

theorem periodic_exoticHypPotPaper (ℓ : ℝ) (n : ℕ) :
    Function.Periodic (exoticHypPotPaper ℓ n) (2 * Real.pi) := fun φ ↦ by
  simp only [exoticHypPotPaper_apply, sin_nat_add_two_pi]

theorem monodromyMatrix_exoticHypBasis (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) (hℓn : ℓ < n) :
    (exoticHypBasis ℓ n hn hℓ hℓn).monodromyMatrix (2 * Real.pi) =
      (-1 : SL(2, ℝ)) ^ n * hyperbolicModel ℓ := by
  refine monodromyMatrix_eq_of_shift _ (periodic_exoticHypPotPaper ℓ n) _ (fun φ ↦ ?_) fun φ ↦ ?_
  all_goals simp only [exoticHypBasis_ψ₁, exoticHypBasis_ψ₂, neg_one_pow_sl2_mul,
    hyperbolicModel_apply_zero_zero, hyperbolicModel_apply_zero_one,
    hyperbolicModel_apply_one_zero, hyperbolicModel_apply_one_one, mul_zero,
    sin_nat_add_two_pi, cos_half_add_two_pi, sin_half_add_two_pi]
  · rw [show -(ℓ / 2 * (φ + 2 * Real.pi)) = -(ℓ / 2 * φ) + -(Real.pi * ℓ) by ring, Real.exp_add]
    ring
  · rw [show ℓ / 2 * (φ + 2 * Real.pi) = ℓ / 2 * φ + Real.pi * ℓ by ring, Real.exp_add]; ring

theorem monodromyMatrix_exoticHypBasis_ne_of_odd {ℓ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n)
    (hℓ : 0 < ℓ) (hℓn : ℓ < n) :
    (exoticHypBasis ℓ n hn hℓ hℓn).monodromyMatrix (2 * Real.pi) ≠ hyperbolicModel ℓ := fun h ↦ by
  have h00 := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) h
  rw [monodromyMatrix_exoticHypBasis, neg_one_pow_sl2_mul, hodd.neg_one_pow,
    hyperbolicModel_apply_zero_zero] at h00; linarith [Real.exp_pos (-(Real.pi * ℓ))]

theorem not_isConj_monodromy_exoticHyp_pos_of_odd {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {ℓ m : ℝ}
    {n : ℕ} (hodd : Odd n)
    (hm : Ψ.monodromyMatrix (2 * Real.pi) = (-1 : SL(2, ℝ)) ^ n * hyperbolicModel ℓ) :
    ¬ IsConj (Ψ.monodromyMatrix (2 * Real.pi)) (hyperbolicModel m) := fun hc ↦ by
  have htr : (Ψ.monodromyMatrix (2 * Real.pi) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (hyperbolicModel m : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    obtain ⟨S, hS⟩ := isConj_iff.mp hc.symm
    rw [← hS, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  simp only [Matrix.trace_fin_two] at htr
  rw [hm, neg_one_pow_sl2_mul, neg_one_pow_sl2_mul, hodd.neg_one_pow] at htr
  simp only [hyperbolicModel_apply_zero_zero, hyperbolicModel_apply_one_one] at htr
  linarith [Real.exp_pos (-(Real.pi * ℓ)), Real.exp_pos (Real.pi * ℓ),
    Real.exp_pos (-(Real.pi * m)), Real.exp_pos (Real.pi * m)]

theorem psl_monodromyMatrix_exoticHypBasis (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ)
    (hℓn : ℓ < n) : ((exoticHypBasis ℓ n hn hℓ hℓn).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) =
      (hyperbolicModel ℓ : PSL(2, ℝ)) := by
  rw [monodromyMatrix_exoticHypBasis, psl_neg_one_pow_mul]

theorem exoticHypStabPaper_eq_vHyperbolic (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) (hℓn : ℓ < n)
    (φ : ℝ) : exoticHypStabPaper ℓ n φ = vHyperbolic (exoticHypBasis ℓ n hn hℓ hℓn) φ := by
  have hpos := exoticHypDenom_pos hn hℓ.le hℓn φ
  simp only [exoticHypStabPaper_apply, vHyperbolic_apply, exoticHypBasis_ψ₁, exoticHypBasis_ψ₂,
    div_mul_div_comm]
  have hexp : Real.exp (-(ℓ / 2 * φ)) * Real.exp (ℓ / 2 * φ) = 1 := by rw [← Real.exp_add]; simp
  rw [mul_mul_mul_comm, hexp, one_mul, ← sq, Real.sq_sqrt hpos.le,
    show Real.sin ((n : ℝ) * φ) = 2 * Real.sin ((n : ℝ) * φ / 2) *
      Real.cos ((n : ℝ) * φ / 2) by simpa [two_mul] using Real.sin_two_mul ((n : ℝ) * φ / 2)]
  field_simp [hpos.ne']

theorem virasoroInf_exoticHypStabPaper (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) (hℓn : ℓ < n)
    (φ : ℝ) : virasoroInf (exoticHypStabPaper ℓ n) (exoticHypPotPaper ℓ n) φ = 0 := by
  rw [show exoticHypStabPaper ℓ n = vHyperbolic (exoticHypBasis ℓ n hn hℓ hℓn) from
    funext (exoticHypStabPaper_eq_vHyperbolic ℓ n hn hℓ hℓn)]; exact virasoroInf_vHyperbolic _ φ

theorem periodic_exoticHypStabPaper_div (ℓ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Function.Periodic (exoticHypStabPaper ℓ n) (2 * Real.pi / n) := fun φ ↦ by
  simp only [exoticHypStabPaper_apply, sin_nat_add_div (by omega : n ≠ 0)]

theorem exoticHypStabPaper_zero_iff {ℓ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hℓ : 0 ≤ ℓ) (hℓn : ℓ < n)
    (φ : ℝ) : exoticHypStabPaper ℓ n φ = 0 ↔ Real.sin ((n : ℝ) * φ) = 0 := by
  rw [exoticHypStabPaper_apply, div_eq_zero_iff,
    or_iff_left (by linarith [exoticHypDenom_pos hn hℓ hℓn φ])]

theorem exoticHypStabPaper_zeros_ncard {ℓ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hℓ : 0 ≤ ℓ) (hℓn : ℓ < n) :
    ({φ ∈ Ico (0 : ℝ) (2 * Real.pi) | exoticHypStabPaper ℓ n φ = 0}).ncard = 2 * n := by
  simp only [exoticHypStabPaper_zero_iff hn hℓ hℓn]; exact ncard_Ico_sin_nat_mul_eq_zero hn

theorem tendsto_exoticHypPotPaper_zero {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    Tendsto (fun ℓ : ℝ ↦ exoticHypPotPaper ℓ n φ) (𝓝 0) (𝓝 ((n : ℝ) ^ 2 / 4)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : exoticHypPotPaper 0 n φ = (n : ℝ) ^ 2 / 4 := by
    simp only [exoticHypPotPaper_apply]; field_simp [hn0]; ring
  rw [← hval, show (fun ℓ : ℝ ↦ exoticHypPotPaper ℓ n φ) = fun ℓ ↦ -(ℓ ^ 2 / 4) -
      (n : ℝ) * ((n : ℝ) ^ 2 + ℓ ^ 2) / (2 * ((n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ))) +
      3 * (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - ℓ ^ 2) / (4 * ((n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ)) ^ 2)
    from funext fun ℓ ↦ exoticHypPotPaper_apply ℓ n φ]
  have hd : ContinuousAt (fun ℓ : ℝ ↦ (n : ℝ) + ℓ * Real.sin ((n : ℝ) * φ)) 0 :=
    continuousAt_const.add (continuousAt_id.mul continuousAt_const)
  refine ContinuousAt.tendsto ((((continuousAt_id.pow 2).div_const 4).neg.sub
    ((continuousAt_const.mul (continuousAt_const.add (continuousAt_id.pow 2))).div
      (continuousAt_const.mul hd) (by simp [hn0]))).add
    ((continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2))).div
      (continuousAt_const.mul (hd.pow 2)) (by simp [hn0])))

theorem exoticHypBasis_ψ₁_eq_zero_iff (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) (hℓn : ℓ < n)
    (φ : ℝ) : (exoticHypBasis ℓ n hn hℓ hℓn).ψ₁ φ = 0 ↔ Real.cos ((n : ℝ) * φ / 2) = 0 := by
  rw [exoticHypBasis_ψ₁, div_eq_zero_iff,
    or_iff_left (Real.sqrt_ne_zero'.mpr (exoticHypDenom_pos hn hℓ.le hℓn φ)),
    mul_eq_zero, or_iff_right (Real.exp_ne_zero _)]

theorem exoticHypBasis_ψ₁_pi_div (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) (hℓn : ℓ < n) :
    (exoticHypBasis ℓ n hn hℓ hℓn).ψ₁ (Real.pi / n) = 0 :=
  (exoticHypBasis_ψ₁_eq_zero_iff ℓ n hn hℓ hℓn _).mpr (cos_half_pi_div hn)

theorem exoticHypBasis_ψ₁_three_pi_div (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) (hℓn : ℓ < n) :
    (exoticHypBasis ℓ n hn hℓ hℓn).ψ₁ (3 * Real.pi / n) = 0 :=
  (exoticHypBasis_ψ₁_eq_zero_iff ℓ n hn hℓ hℓn _).mpr (cos_half_three_pi_div hn)

private noncomputable def smoothBump (n : ℕ) (φ : ℝ) : ℝ :=
  Real.smoothTransition (Real.sin ((n : ℝ) * φ))

private lemma smoothBump_contDiff (n : ℕ) : ContDiff ℝ ∞ (smoothBump n) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private noncomputable def smoothBumpInt (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), smoothBump n x

private lemma smoothBumpInt_pos {n : ℕ} (hn : 1 ≤ n) : 0 < smoothBumpInt n := by
  have hc := (smoothBump_contDiff n).continuous; have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < ∫ x in (0 : ℝ)..(Real.pi / n), smoothBump n x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _) (fun x hx ↦
      Real.smoothTransition.pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hx.1)
        (by calc (n : ℝ) * x < (n : ℝ) * (Real.pi / n) := by gcongr; exact hx.2
          _ = Real.pi := by field_simp [(by linarith : (n : ℝ) ≠ 0)]))) (by positivity)
  have h2 : 0 ≤ ∫ x in (Real.pi / n)..(2 * Real.pi), smoothBump n x :=
    intervalIntegral.integral_nonneg
      (by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos])
      fun x _ ↦ Real.smoothTransition.nonneg _
  rw [smoothBumpInt, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (Real.pi / n)) (hc.intervalIntegrable (Real.pi / n) (2 * Real.pi))]
  linarith

private noncomputable def smoothBumpDeriv (n : ℕ) (φ : ℝ) : ℝ :=
  (2 * Real.pi / smoothBumpInt n) * smoothBump n φ

private lemma smoothBumpDeriv_contDiff (n : ℕ) : ContDiff ℝ ∞ (smoothBumpDeriv n) :=
  contDiff_const.mul (smoothBump_contDiff n)

private lemma smoothBumpDeriv_periodic_div {n : ℕ} (hn : n ≠ 0) :
    Function.Periodic (smoothBumpDeriv n) (2 * Real.pi / n) := fun φ ↦ by
  simp only [smoothBumpDeriv, smoothBump, sin_nat_add_div hn]

private noncomputable def smoothBumpPrim (n : ℕ) (φ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..φ, smoothBumpDeriv n x

private lemma hasDerivAt_smoothBumpPrim (n : ℕ) (φ : ℝ) :
    HasDerivAt (smoothBumpPrim n) (smoothBumpDeriv n φ) φ :=
  ((smoothBumpDeriv_contDiff n).continuous.integral_hasStrictDerivAt 0 φ).hasDerivAt

private lemma contDiff_smoothBumpPrim (n : ℕ) : ContDiff ℝ ∞ (smoothBumpPrim n) :=
  contDiff_infty_iff_deriv.mpr ⟨fun φ ↦ (hasDerivAt_smoothBumpPrim n φ).differentiableAt, by
    rw [show deriv (smoothBumpPrim n) = smoothBumpDeriv n from funext fun φ ↦
      (hasDerivAt_smoothBumpPrim n φ).deriv]; exact smoothBumpDeriv_contDiff n⟩

private lemma smoothBumpPrim_two_pi {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), smoothBumpDeriv n x = 2 * Real.pi := by
  simp only [smoothBumpDeriv, intervalIntegral.integral_const_mul]
  rw [show ∫ x in (0 : ℝ)..(2 * Real.pi), smoothBump n x = smoothBumpInt n from rfl,
    div_mul_cancel₀ _ (smoothBumpInt_pos hn).ne']

private lemma smoothBumpPrim_add_div {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    smoothBumpPrim n (φ + 2 * Real.pi / n) = smoothBumpPrim n φ + 2 * Real.pi / n := by
  have hn0 : n ≠ 0 := by omega
  have hper := smoothBumpDeriv_periodic_div hn0
  have hc := (smoothBumpDeriv_contDiff n).continuous
  have hz := hper.intervalIntegral_add_zsmul_eq (n : ℤ) 0 fun a b ↦ hc.intervalIntegrable a b
  rw [zero_add, zero_add, zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _
    (Nat.cast_ne_zero.mpr hn0), smoothBumpPrim_two_pi hn, zsmul_eq_mul, Int.cast_natCast] at hz
  rw [smoothBumpPrim, hper.intervalIntegral_add_eq_add 0 φ fun a b ↦ hc.intervalIntegrable a b,
    zero_add, show ∫ x in (0 : ℝ)..(2 * Real.pi / n), smoothBumpDeriv n x = 2 * Real.pi / n
      by field_simp [Nat.cast_ne_zero.mpr hn0]; linarith]; rfl

private lemma smoothBumpPrim_add_two_pi {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    smoothBumpPrim n (φ + 2 * Real.pi) = smoothBumpPrim n φ + 2 * Real.pi := by
  have hn0 : n ≠ 0 := by omega
  have hmul : (n : ℝ) * (2 * Real.pi / n) = 2 * Real.pi :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn0)
  have hper : Function.Periodic (smoothBumpDeriv n) (2 * Real.pi) :=
    hmul ▸ by simpa only [nsmul_eq_mul] using (smoothBumpDeriv_periodic_div hn0).nsmul n
  rw [smoothBumpPrim, hper.intervalIntegral_add_eq_add 0 φ fun a b ↦
    (smoothBumpDeriv_contDiff n).continuous.intervalIntegrable a b, zero_add,
    smoothBumpPrim_two_pi hn]; rfl

/-- Smooth positive Wronskian denominator for the smooth exotic hyperbolic basis. -/
noncomputable def smoothExoticHypDenom (ℓ : ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  ((n : ℝ) + ℓ * smoothBumpDeriv n φ * Real.sin ((n : ℝ) * φ)) / 2

theorem smoothExoticHypDenom_pos {ℓ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hℓ : 0 ≤ ℓ) (φ : ℝ) :
    0 < smoothExoticHypDenom ℓ n φ := by
  have hmul : 0 ≤ smoothBumpDeriv n φ * Real.sin ((n : ℝ) * φ) := by
    rcases le_or_gt (Real.sin ((n : ℝ) * φ)) 0 with hs | hs
    · simp [smoothBumpDeriv, smoothBump, Real.smoothTransition.zero_of_nonpos hs]
    · exact mul_nonneg (mul_nonneg (div_pos Real.two_pi_pos (smoothBumpInt_pos hn)).le
        (Real.smoothTransition.nonneg _)) hs.le
  have h0 : 0 ≤ ℓ * smoothBumpDeriv n φ * Real.sin ((n : ℝ) * φ) := by
    rw [mul_assoc]; exact mul_nonneg hℓ hmul
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  dsimp [smoothExoticHypDenom]; linarith

theorem smoothExoticHypDenom_contDiff (ℓ : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (smoothExoticHypDenom ℓ n) :=
  ((contDiff_const.add ((contDiff_const.mul (smoothBumpDeriv_contDiff n)).mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))))).div_const 2

theorem smoothExoticHypDenom_periodic_div (ℓ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Function.Periodic (smoothExoticHypDenom ℓ n) (2 * Real.pi / n) := fun φ ↦ by
  rw [smoothExoticHypDenom, smoothExoticHypDenom,
    smoothBumpDeriv_periodic_div (by omega : n ≠ 0) φ, sin_nat_add_div (by omega : n ≠ 0)]

/-- First component of the globally smooth exotic hyperbolic Hill basis. -/
noncomputable def smoothExoticHypPsi₁ (ℓ : ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  Real.exp (-(ℓ / 2 * smoothBumpPrim n φ)) * Real.cos ((n : ℝ) * φ / 2) /
    Real.sqrt (smoothExoticHypDenom ℓ n φ)

/-- Second component of the globally smooth exotic hyperbolic Hill basis. -/
noncomputable def smoothExoticHypPsi₂ (ℓ : ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  Real.exp (ℓ / 2 * smoothBumpPrim n φ) * Real.sin ((n : ℝ) * φ / 2) /
    Real.sqrt (smoothExoticHypDenom ℓ n φ)

/-- Smooth exotic hyperbolic potential $L_{\ell,n}^{\mathrm{sm}}$ valid for all $\ell > 0$. -/
noncomputable def smoothExoticHypPot (ℓ : ℝ) (n : ℕ) : ℝ → ℝ :=
  ODE.reconstructedHillPotential (smoothExoticHypPsi₁ ℓ n) (smoothExoticHypPsi₂ ℓ n)

/-- Globally smooth exotic hyperbolic Hill basis valid for all $n \ge 1$ and $\ell > 0$. -/
noncomputable def smoothExoticHypBasis (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    ODE.HillBasis (smoothExoticHypPot ℓ n) := by
  have hs_cd := (smoothExoticHypDenom_contDiff ℓ n).sqrt fun φ ↦
    (smoothExoticHypDenom_pos hn hℓ.le φ).ne'
  have hs_ne (φ : ℝ) := Real.sqrt_ne_zero'.mpr (smoothExoticHypDenom_pos hn hℓ.le φ)
  have hA₁ : ContDiff ℝ ∞ (fun φ ↦ Real.exp (-(ℓ / 2 * smoothBumpPrim n φ)) *
      Real.cos ((n : ℝ) * φ / 2)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_smoothBumpPrim n)).neg).mul
      (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const 2))
  have hA₂ : ContDiff ℝ ∞ (fun φ ↦ Real.exp (ℓ / 2 * smoothBumpPrim n φ) *
      Real.sin ((n : ℝ) * φ / 2)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_smoothBumpPrim n))).mul
      (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const 2))
  refine ODE.hillBasisOfWronskianOne (hA₁.div hs_cd hs_ne) (hA₂.div hs_cd hs_ne) fun φ ↦
    wronskian_div_sqrt_eq_one (hA₁.differentiable (by simp)) (hA₂.differentiable (by simp))
      ((smoothExoticHypDenom_contDiff ℓ n).differentiable (by simp))
      (smoothExoticHypDenom_pos hn hℓ.le) (fun x ↦ ?_) φ
  rw [wronskian_exp_half_trig ℓ n ((contDiff_smoothBumpPrim n).differentiable (by simp)) x,
    (hasDerivAt_smoothBumpPrim n x).deriv]; rfl

@[simp] theorem smoothExoticHypBasis_ψ₁ (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) (φ : ℝ) :
    (smoothExoticHypBasis ℓ n hn hℓ).ψ₁ φ = smoothExoticHypPsi₁ ℓ n φ :=
  congrFun (ODE.hillBasisOfWronskianOne_ψ₁ _ _ _) φ

@[simp] theorem smoothExoticHypBasis_ψ₂ (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) (φ : ℝ) :
    (smoothExoticHypBasis ℓ n hn hℓ).ψ₂ φ = smoothExoticHypPsi₂ ℓ n φ :=
  congrFun (ODE.hillBasisOfWronskianOne_ψ₂ _ _ _) φ

theorem contDiff_smoothExoticHypPot (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    ContDiff ℝ ∞ (smoothExoticHypPot ℓ n) := (smoothExoticHypBasis ℓ n hn hℓ).contDiff_potential

theorem periodic_smoothExoticHypPot_div (ℓ : ℝ) {n : ℕ} (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    Function.Periodic (smoothExoticHypPot ℓ n) (2 * Real.pi / n) := by
  rw [show smoothExoticHypPot ℓ n = ODE.reconstructedHillPotential
      (smoothExoticHypBasis ℓ n hn hℓ).ψ₁ (smoothExoticHypBasis ℓ n hn hℓ).ψ₂ from by
    simp only [smoothExoticHypPot, funext (smoothExoticHypBasis_ψ₁ ℓ n hn hℓ),
      funext (smoothExoticHypBasis_ψ₂ ℓ n hn hℓ)]]
  refine ODE.periodic_reconstructedHillPotential_of_mulVec
    (smoothExoticHypBasis ℓ n hn hℓ).contDiff_ψ₁ (smoothExoticHypBasis ℓ n hn hℓ).contDiff_ψ₂
    (-hyperbolicModel (ℓ / n)) (2 * Real.pi / n) fun φ ↦ ?_
  have hn0 : n ≠ 0 := by omega
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp only [Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, hyperbolicModel_apply_zero_zero,
    hyperbolicModel_apply_zero_one, hyperbolicModel_apply_one_zero, hyperbolicModel_apply_one_one,
    smoothExoticHypBasis_ψ₁, smoothExoticHypBasis_ψ₂, smoothExoticHypPsi₁, smoothExoticHypPsi₂,
    smoothBumpPrim_add_div hn, smoothExoticHypDenom_periodic_div ℓ hn φ, cos_half_add_div hn0,
    sin_half_add_div hn0]
  · rw [show -(ℓ / 2 * (smoothBumpPrim n φ + 2 * Real.pi / n)) =
      -(ℓ / 2 * smoothBumpPrim n φ) + -(Real.pi * (ℓ / n)) by ring, Real.exp_add]; ring
  · rw [show ℓ / 2 * (smoothBumpPrim n φ + 2 * Real.pi / n) =
      ℓ / 2 * smoothBumpPrim n φ + Real.pi * (ℓ / n) by ring, Real.exp_add]; ring

theorem periodic_smoothExoticHypPot (ℓ : ℝ) {n : ℕ} (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    Function.Periodic (smoothExoticHypPot ℓ n) (2 * Real.pi) := by
  have hmul : (n : ℝ) * (2 * Real.pi / n) = 2 * Real.pi :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))
  exact hmul ▸ by simpa only [nsmul_eq_mul] using (periodic_smoothExoticHypPot_div ℓ hn hℓ).nsmul n

theorem monodromyMatrix_smoothExoticHypBasis (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    (smoothExoticHypBasis ℓ n hn hℓ).monodromyMatrix (2 * Real.pi) =
      (-1 : SL(2, ℝ)) ^ n * hyperbolicModel ℓ := by
  refine monodromyMatrix_eq_of_shift _ (periodic_smoothExoticHypPot ℓ hn hℓ) _
    (fun φ ↦ ?_) (fun φ ↦ ?_)
  all_goals
    have hd := ((smoothExoticHypDenom_periodic_div ℓ hn).nsmul n) φ
    rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))] at hd
    simp only [smoothExoticHypBasis_ψ₁, smoothExoticHypBasis_ψ₂, smoothExoticHypPsi₁,
      smoothExoticHypPsi₂, neg_one_pow_sl2_mul, hyperbolicModel_apply_zero_zero,
      hyperbolicModel_apply_zero_one, hyperbolicModel_apply_one_zero,
      hyperbolicModel_apply_one_one, mul_zero, smoothBumpPrim_add_two_pi hn,
      cos_half_add_two_pi, sin_half_add_two_pi, hd]
  · rw [show -(ℓ / 2 * (smoothBumpPrim n φ + 2 * Real.pi)) =
      -(ℓ / 2 * smoothBumpPrim n φ) + -(Real.pi * ℓ) by ring, Real.exp_add]; ring
  · rw [show ℓ / 2 * (smoothBumpPrim n φ + 2 * Real.pi) =
      ℓ / 2 * smoothBumpPrim n φ + Real.pi * ℓ by ring, Real.exp_add]; ring

theorem psl_monodromyMatrix_smoothExoticHypBasis (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    ((smoothExoticHypBasis ℓ n hn hℓ).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) =
      (hyperbolicModel ℓ : PSL(2, ℝ)) := by
  rw [monodromyMatrix_smoothExoticHypBasis, psl_neg_one_pow_mul]

theorem virasoroInf_vHyperbolic_smoothExoticHypBasis (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ)
    (φ : ℝ) : virasoroInf (vHyperbolic (smoothExoticHypBasis ℓ n hn hℓ))
      (smoothExoticHypPot ℓ n) φ = 0 := virasoroInf_vHyperbolic _ φ

theorem periodic_vHyperbolic_smoothExoticHypBasis (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    Function.Periodic (vHyperbolic (smoothExoticHypBasis ℓ n hn hℓ)) (2 * Real.pi) := by
  refine periodic_vHyperbolic_of_monodromy _ (periodic_smoothExoticHypPot ℓ hn hℓ) ℓ ?_
  rw [monodromyMatrix_smoothExoticHypBasis]; rcases Nat.even_or_odd n with he | ho
  · exact Or.inl (by rw [he.neg_one_pow, one_mul])
  · exact Or.inr (by rw [ho.neg_one_pow, neg_one_mul])

theorem vHyperbolic_smoothExoticHypBasis_zero_iff (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ)
    (φ : ℝ) : vHyperbolic (smoothExoticHypBasis ℓ n hn hℓ) φ = 0 ↔
      Real.sin ((n : ℝ) * φ) = 0 := by
  simp only [vHyperbolic_apply, smoothExoticHypBasis_ψ₁, smoothExoticHypBasis_ψ₂,
    smoothExoticHypPsi₁, smoothExoticHypPsi₂, div_mul_div_comm]
  have hexp : Real.exp (-(ℓ / 2 * smoothBumpPrim n φ)) *
      Real.exp (ℓ / 2 * smoothBumpPrim n φ) = 1 := by rw [← Real.exp_add]; simp
  rw [mul_mul_mul_comm, hexp, one_mul, ← sq,
    Real.sq_sqrt (smoothExoticHypDenom_pos hn hℓ.le φ).le,
    div_eq_zero_iff, or_iff_left (smoothExoticHypDenom_pos hn hℓ.le φ).ne',
    show Real.sin ((n : ℝ) * φ) = 2 * Real.sin ((n : ℝ) * φ / 2) * Real.cos ((n : ℝ) * φ / 2)
      by simpa [two_mul] using Real.sin_two_mul ((n : ℝ) * φ / 2), mul_comm (Real.cos _)]
  simp [mul_assoc]

theorem vHyperbolic_smoothExoticHypBasis_zeros_ncard (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    ({φ ∈ Ico (0 : ℝ) (2 * Real.pi) |
      vHyperbolic (smoothExoticHypBasis ℓ n hn hℓ) φ = 0}).ncard = 2 * n := by
  simp only [vHyperbolic_smoothExoticHypBasis_zero_iff]; exact ncard_Ico_sin_nat_mul_eq_zero hn

theorem smoothExoticHypBasis_ψ₁_eq_zero_iff (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) (φ : ℝ) :
    (smoothExoticHypBasis ℓ n hn hℓ).ψ₁ φ = 0 ↔ Real.cos ((n : ℝ) * φ / 2) = 0 := by
  simp [smoothExoticHypPsi₁, Real.exp_ne_zero,
    (Real.sqrt_pos.mpr (smoothExoticHypDenom_pos hn hℓ.le φ)).ne']

theorem smoothExoticHypBasis_ψ₁_pi_div (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    (smoothExoticHypBasis ℓ n hn hℓ).ψ₁ (Real.pi / n) = 0 :=
  (smoothExoticHypBasis_ψ₁_eq_zero_iff ℓ n hn hℓ _).mpr (cos_half_pi_div hn)

theorem smoothExoticHypBasis_ψ₁_three_pi_div (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    (smoothExoticHypBasis ℓ n hn hℓ).ψ₁ (3 * Real.pi / n) = 0 :=
  (smoothExoticHypBasis_ψ₁_eq_zero_iff ℓ n hn hℓ _).mpr (cos_half_three_pi_div hn)

/-! #### §A.7c Exotic Parabolic Representatives $(\pm, n)$ and Parameter Erratum -/

/-- Deformed exotic parabolic prepotential
$F_{s,t,n}(\varphi) = \tan(n\varphi/2) + \frac{st}{2\pi}\varphi$. -/
noncomputable def exoticParFDeformed (s t : ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  Real.tan ((n : ℝ) * φ / 2) + s * t / (2 * Real.pi) * φ

/-- Wronskian denominator $D_{s,t,n}(\varphi) = \frac{n}{2} + \frac{st}{2\pi}\cos^2(n\varphi/2)$
for the deformed exotic parabolic basis. -/
noncomputable def exoticParDenom (s t : ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  (n : ℝ) / 2 + s * t / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2

/-- Deformed exotic parabolic Hill potential $L_{s,t,n} = \frac{1}{2}\mathrm{Sch}(F_{s,t,n})$. -/
noncomputable def exoticParPotDeformed (s t : ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  (n : ℝ) ^ 3 / 8 *
    ((n : ℝ) / 2 + s * t / (2 * Real.pi) * (3 - 2 * Real.cos ((n : ℝ) * φ / 2) ^ 2)) /
    ((n : ℝ) / 2 + s * t / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2) ^ 2

/-- Canonical exotic parabolic Hill potential $L_{s,n} = L_{s,1,n}$. -/
noncomputable def exoticParPot (s : ℝ) (n : ℕ) (φ : ℝ) : ℝ := exoticParPotDeformed s 1 n φ

/-- Exotic parabolic stabiliser vector field
$v_{s,n}(\varphi) = \cos^2(n\varphi/2) / D_{s,1,n}(\varphi)$. -/
noncomputable def exoticParStab (s : ℝ) (n : ℕ) (φ : ℝ) : ℝ :=
  Real.cos ((n : ℝ) * φ / 2) ^ 2 /
    ((n : ℝ) / 2 + s / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2)

theorem exoticParFDeformed_def (s t : ℝ) (n : ℕ) : exoticParFDeformed s t n =
    fun φ ↦ Real.tan ((n : ℝ) * φ / 2) + s * t / (2 * Real.pi) * φ := by rfl

@[simp, grind =] theorem exoticParFDeformed_apply (s t : ℝ) (n : ℕ) (φ : ℝ) :
    exoticParFDeformed s t n φ = Real.tan ((n : ℝ) * φ / 2) + s * t / (2 * Real.pi) * φ := by rfl

theorem exoticParDenom_def (s t : ℝ) (n : ℕ) : exoticParDenom s t n =
    fun φ ↦ (n : ℝ) / 2 + s * t / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2 := by rfl

@[simp, grind =] theorem exoticParDenom_apply (s t : ℝ) (n : ℕ) (φ : ℝ) : exoticParDenom s t n φ =
    (n : ℝ) / 2 + s * t / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2 := by rfl

theorem exoticParPotDeformed_def (s t : ℝ) (n : ℕ) : exoticParPotDeformed s t n = fun φ ↦
    (n : ℝ) ^ 3 / 8 *
      ((n : ℝ) / 2 + s * t / (2 * Real.pi) * (3 - 2 * Real.cos ((n : ℝ) * φ / 2) ^ 2)) /
      ((n : ℝ) / 2 + s * t / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2) ^ 2 := by rfl

@[simp, grind =] theorem exoticParPotDeformed_apply (s t : ℝ) (n : ℕ) (φ : ℝ) :
    exoticParPotDeformed s t n φ = (n : ℝ) ^ 3 / 8 *
      ((n : ℝ) / 2 + s * t / (2 * Real.pi) * (3 - 2 * Real.cos ((n : ℝ) * φ / 2) ^ 2)) /
      ((n : ℝ) / 2 + s * t / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2) ^ 2 := by rfl

theorem exoticParPot_def (s : ℝ) (n : ℕ) : exoticParPot s n = fun φ ↦ (n : ℝ) ^ 3 / 8 *
    ((n : ℝ) / 2 + s / (2 * Real.pi) * (3 - 2 * Real.cos ((n : ℝ) * φ / 2) ^ 2)) /
    ((n : ℝ) / 2 + s / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2) ^ 2 := by
  ext φ; simp [exoticParPot, exoticParPotDeformed]

@[simp, grind =] theorem exoticParPot_apply (s : ℝ) (n : ℕ) (φ : ℝ) : exoticParPot s n φ =
    (n : ℝ) ^ 3 / 8 *
      ((n : ℝ) / 2 + s / (2 * Real.pi) * (3 - 2 * Real.cos ((n : ℝ) * φ / 2) ^ 2)) /
      ((n : ℝ) / 2 + s / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2) ^ 2 := by
  simp [exoticParPot, exoticParPotDeformed]

theorem exoticParStab_def (s : ℝ) (n : ℕ) : exoticParStab s n = fun φ ↦
    Real.cos ((n : ℝ) * φ / 2) ^ 2 /
      ((n : ℝ) / 2 + s / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2) := by rfl

@[simp, grind =] theorem exoticParStab_apply (s : ℝ) (n : ℕ) (φ : ℝ) : exoticParStab s n φ =
    Real.cos ((n : ℝ) * φ / 2) ^ 2 /
      ((n : ℝ) / 2 + s / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2) := by rfl

theorem exoticParDenom_pos {s t : ℝ} {n : ℕ} (hn : 1 ≤ n) (hst : -(Real.pi * n) < s * t)
    (φ : ℝ) : 0 < exoticParDenom s t n φ := by
  have hc0 : 0 ≤ Real.cos ((n : ℝ) * φ / 2) ^ 2 := sq_nonneg _
  have hc1 : Real.cos ((n : ℝ) * φ / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmul : 0 < (2 * Real.pi) * exoticParDenom s t n φ := by
    rw [exoticParDenom_apply, show (2 * Real.pi) * ((n : ℝ) / 2 + s * t / (2 * Real.pi) *
        Real.cos ((n : ℝ) * φ / 2) ^ 2) = Real.pi * n + s * t * Real.cos ((n : ℝ) * φ / 2) ^ 2 by
      field_simp [Real.two_pi_pos.ne']]
    rcases le_or_gt 0 (s * t) with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos Real.pi_pos (by positivity)) (mul_nonneg h hc0)
    · nlinarith
  exact pos_of_mul_pos_right hmul Real.two_pi_pos.le

theorem exoticParDenom_pos_one {s : ℝ} {n : ℕ} (hn : 1 ≤ n) (hs : s = 1 ∨ s = -1) (φ : ℝ) :
    0 < exoticParDenom s 1 n φ :=
  exoticParDenom_pos hn (by rcases hs with rfl | rfl <;>
    nlinarith [Real.pi_gt_three, show (1 : ℝ) ≤ n by exact_mod_cast hn]) φ

theorem exoticParDenom_neg_counterexample : exoticParDenom (-1) 4 1 0 < 0 := by
  rw [exoticParDenom_apply, Nat.cast_one, mul_zero, zero_div, Real.cos_zero, one_pow, mul_one,
    show (1 : ℝ) / 2 + -1 * 4 / (2 * Real.pi) = (Real.pi - 4) / (2 * Real.pi) by
      field_simp [Real.two_pi_pos.ne']; ring]
  exact div_neg_of_neg_of_pos (sub_neg.mpr Real.pi_lt_four) Real.two_pi_pos

theorem schwarzian_exoticParFDeformed (s t : ℝ) {n : ℕ} (hn : 1 ≤ n) (φ : ℝ)
    (hcos : Real.cos ((n : ℝ) * φ / 2) ≠ 0)
    (hden : (n : ℝ) / 2 + s * t / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2 ≠ 0) :
    (1 / 2 : ℝ) * Dynamics.schwarzian (exoticParFDeformed s t n) φ =
      exoticParPotDeformed s t n φ := by
  let u : ℝ → ℝ := fun x ↦ Real.tan ((n : ℝ) * x / 2)
  obtain ⟨hd1, hd2, hd3⟩ := tan_half_derivs (s * t / (2 * Real.pi)) n hcos
  have h1u : 1 + u φ ^ 2 ≠ 0 := by positivity
  have hcos2 : Real.cos ((n : ℝ) * φ / 2) ^ 2 = 1 / (1 + u φ ^ 2) :=
    cos_sq_eq_inv_one_add_tan_sq _ hcos
  have hlin : (n : ℝ) / 2 * (1 + u φ ^ 2) + s * t / (2 * Real.pi) ≠ 0 := fun hz ↦ hden <| by
    rw [hcos2, show (n : ℝ) / 2 + s * t / (2 * Real.pi) * (1 / (1 + u φ ^ 2)) =
      ((n : ℝ) / 2 * (1 + u φ ^ 2) + s * t / (2 * Real.pi)) / (1 + u φ ^ 2) by
      field_simp [h1u]]
    exact div_eq_zero_iff.mpr (Or.inl hz)
  rw [show exoticParFDeformed s t n = fun x ↦ u x + s * t / (2 * Real.pi) * x from
      funext (exoticParFDeformed_apply s t n),
    Dynamics.schwarzian_def, hd1.self_of_nhds, hd2.self_of_nhds, hd3, exoticParPotDeformed_apply,
    hcos2]
  have hden' : (n : ℝ) / 2 + s * t / (2 * Real.pi) * (1 / (1 + u φ ^ 2)) ≠ 0 := hcos2 ▸ hden
  field_simp [h1u, hlin, hden', Real.two_pi_pos.ne']; ring

/-- Sharp deformed exotic parabolic Hill basis $(\pm, t, n)$ ($n \ge 1$, $-\pi n < st$) for
$L_{s,t,n}$ (`exoticParPotDeformed s t n`). -/
noncomputable def exoticParBasis (s t : ℝ) (n : ℕ) (hn : 1 ≤ n) (hst : -(Real.pi * n) < s * t) :
    ODE.HillBasis (exoticParPotDeformed s t n) := by
  have hpos := exoticParDenom_pos hn hst
  have hdn : ∀ φ, (n : ℝ) / 2 + s * t / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2 ≠ 0 :=
    fun φ ↦ (hpos φ).ne'
  have hL_cd : ContDiff ℝ ∞ (exoticParPotDeformed s t n) :=
    (contDiff_const.mul (contDiff_const.add (contDiff_const.mul (contDiff_const.sub
      (contDiff_const.mul ((Real.contDiff_cos.comp
        ((contDiff_const.mul contDiff_id).div_const 2)).pow 2)))))).div
      ((contDiff_const.add (contDiff_const.mul ((Real.contDiff_cos.comp
        ((contDiff_const.mul contDiff_id).div_const 2)).pow 2))).pow 2) fun φ ↦
        pow_ne_zero 2 (hdn φ)
  have hA₁ : ContDiff ℝ ∞ (fun φ ↦ Real.cos ((n : ℝ) * φ / 2)) :=
    Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const 2)
  have hA₂ : ContDiff ℝ ∞ (fun φ ↦ Real.sin ((n : ℝ) * φ / 2) +
      s * t / (2 * Real.pi) * φ * Real.cos ((n : ℝ) * φ / 2)) :=
    (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const 2)).add
      ((contDiff_const.mul contDiff_id).mul hA₁)
  have hD : ContDiff ℝ ∞ (exoticParDenom s t n) := contDiff_const.add (contDiff_const.mul
    ((Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const 2)).pow 2))
  refine hillBasisOfSchwarzianDense hn hL_cd.continuous hA₁ hA₂ hD hpos (fun φ ↦ ?_)
    (fun _ hcos ↦ hcos) (fun φ hcos ↦ by
      simp only [exoticParFDeformed_apply, Real.tan_eq_sin_div_cos]; field_simp [hcos])
    (fun φ hcos ↦ schwarzian_exoticParFDeformed s t hn φ hcos (hdn φ))
  have hd1 : HasDerivAt (fun x ↦ Real.cos ((n : ℝ) * x / 2))
      (-((n : ℝ) / 2) * Real.sin ((n : ℝ) * φ / 2)) φ :=
    ((Real.hasDerivAt_cos _).comp φ (by simpa [div_eq_mul_inv] using
      ((hasDerivAt_id' φ).const_mul (n : ℝ)).div_const 2)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x ↦ Real.sin ((n : ℝ) * x / 2) +
        s * t / (2 * Real.pi) * x * Real.cos ((n : ℝ) * x / 2))
      ((n : ℝ) / 2 * Real.cos ((n : ℝ) * φ / 2) + (s * t / (2 * Real.pi) *
        Real.cos ((n : ℝ) * φ / 2) + s * t / (2 * Real.pi) * φ *
          (-((n : ℝ) / 2) * Real.sin ((n : ℝ) * φ / 2)))) φ :=
    (((Real.hasDerivAt_sin _).comp φ (by simpa [div_eq_mul_inv] using
      ((hasDerivAt_id' φ).const_mul (n : ℝ)).div_const 2)).congr_deriv (by ring)).fun_add
      ((((hasDerivAt_id' φ).const_mul (s * t / (2 * Real.pi))).fun_mul hd1).congr_deriv (by ring))
  rw [hd1.deriv, hd2.deriv, exoticParDenom_apply]
  linear_combination ((n : ℝ) / 2) * Real.cos_sq_add_sin_sq ((n : ℝ) * φ / 2)

@[simp] theorem exoticParBasis_ψ₁ (s t : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hst : -(Real.pi * n) < s * t) (φ : ℝ) : (exoticParBasis s t n hn hst).ψ₁ φ =
    Real.cos ((n : ℝ) * φ / 2) /
      Real.sqrt ((n : ℝ) / 2 + s * t / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2) :=
  congrFun (ODE.hillBasisOfWronskianOne_ψ₁ _ _ _) φ

@[simp] theorem exoticParBasis_ψ₂ (s t : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hst : -(Real.pi * n) < s * t) (φ : ℝ) : (exoticParBasis s t n hn hst).ψ₂ φ =
    (Real.sin ((n : ℝ) * φ / 2) + s * t / (2 * Real.pi) * φ * Real.cos ((n : ℝ) * φ / 2)) /
      Real.sqrt ((n : ℝ) / 2 + s * t / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2) :=
  congrFun (ODE.hillBasisOfWronskianOne_ψ₂ _ _ _) φ

theorem contDiff_exoticParPotDeformed {s t : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hst : -(Real.pi * n) < s * t) : ContDiff ℝ ∞ (exoticParPotDeformed s t n) :=
  (exoticParBasis s t n hn hst).contDiff_potential

theorem periodic_exoticParPotDeformed_div (s t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Function.Periodic (exoticParPotDeformed s t n) (2 * Real.pi / n) := fun φ ↦ by
  simp only [exoticParPotDeformed_apply, cos_half_add_div (by omega : n ≠ 0), neg_sq]

theorem periodic_exoticParPotDeformed (s t : ℝ) (n : ℕ) :
    Function.Periodic (exoticParPotDeformed s t n) (2 * Real.pi) := fun φ ↦ by
  have hsq1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  simp only [exoticParPotDeformed_apply, cos_half_add_two_pi, mul_pow, hsq1, one_mul]

theorem monodromyMatrix_exoticParBasis (s t : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hst : -(Real.pi * n) < s * t) : (exoticParBasis s t n hn hst).monodromyMatrix (2 * Real.pi) =
    (-1 : SL(2, ℝ)) ^ n * parabolicLowerModel (s * t) := by
  have hsq1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  refine monodromyMatrix_eq_of_shift _ (periodic_exoticParPotDeformed s t n) _
    (fun φ ↦ ?_) (fun φ ↦ ?_)
  all_goals simp only [exoticParBasis_ψ₁, exoticParBasis_ψ₂, neg_one_pow_sl2_mul,
    parabolicLowerModel_apply_zero_zero, parabolicLowerModel_apply_zero_one,
    parabolicLowerModel_apply_one_zero, parabolicLowerModel_apply_one_one,
    cos_half_add_two_pi, sin_half_add_two_pi, mul_pow, hsq1, one_mul]
  · ring
  · field_simp [Real.two_pi_pos.ne']; ring

theorem monodromyMatrix_exoticParBasis_ne_of_odd {s t : ℝ} {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n)
    (hst : -(Real.pi * n) < s * t) :
    (exoticParBasis s t n hn hst).monodromyMatrix (2 * Real.pi) ≠ parabolicLowerModel (s * t) :=
  fun h ↦ by
  have h00 := congrArg (fun M : SL(2, ℝ) ↦ M 0 0) h
  rw [monodromyMatrix_exoticParBasis, neg_one_pow_sl2_mul, hodd.neg_one_pow,
    parabolicLowerModel_apply_zero_zero] at h00; linarith

theorem not_isConj_monodromy_exoticPar_pos_of_odd {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {s t u : ℝ}
    {n : ℕ} (hodd : Odd n)
    (hm : Ψ.monodromyMatrix (2 * Real.pi) = (-1 : SL(2, ℝ)) ^ n * parabolicLowerModel (s * t)) :
    ¬ IsConj (Ψ.monodromyMatrix (2 * Real.pi)) (parabolicLowerModel u) := fun hc ↦ by
  have htr : (Ψ.monodromyMatrix (2 * Real.pi) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (parabolicLowerModel u : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    obtain ⟨S, hS⟩ := isConj_iff.mp hc.symm
    rw [← hS, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  simp only [Matrix.trace_fin_two] at htr
  rw [hm, neg_one_pow_sl2_mul, neg_one_pow_sl2_mul, hodd.neg_one_pow] at htr
  simp only [parabolicLowerModel_apply_zero_zero, parabolicLowerModel_apply_one_one] at htr
  linarith

theorem psl_monodromyMatrix_exoticParBasis (s t : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hst : -(Real.pi * n) < s * t) :
    ((exoticParBasis s t n hn hst).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) =
      (parabolicLowerModel (s * t) : PSL(2, ℝ)) := by
  rw [monodromyMatrix_exoticParBasis, psl_neg_one_pow_mul]

theorem isConj_monodromyMatrix_exoticParBasis_of_pos {s t : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hst : 0 < s * t) : IsConj ((exoticParBasis s t n hn
      (by linarith [mul_pos Real.pi_pos (by positivity : (0 : ℝ) < n)])).monodromyMatrix
        (2 * Real.pi)) ((-1 : SL(2, ℝ)) ^ n * parabolicLowerModel 1) := by
  rw [monodromyMatrix_exoticParBasis]
  exact isConj_neg_one_pow_mul n
    (Matrix.SpecialLinearGroup.isConj_parabolicLowerModel_one_of_pos hst)

theorem isConj_monodromyMatrix_exoticParBasis_of_neg {s t : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hst : -(Real.pi * n) < s * t) (hneg : s * t < 0) :
    IsConj ((exoticParBasis s t n hn hst).monodromyMatrix (2 * Real.pi))
      ((-1 : SL(2, ℝ)) ^ n * parabolicLowerModel (-1)) := by
  rw [monodromyMatrix_exoticParBasis]
  exact isConj_neg_one_pow_mul n
    (Matrix.SpecialLinearGroup.isConj_parabolicLowerModel_neg_one_of_neg hneg)

theorem tendsto_exoticParPotDeformed_zero (s : ℝ) {n : ℕ} (hn : 1 ≤ n) (φ : ℝ) :
    Tendsto (fun t : ℝ ↦ exoticParPotDeformed s t n φ) (𝓝 0) (𝓝 ((n : ℝ) ^ 2 / 4)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : exoticParPotDeformed s 0 n φ = (n : ℝ) ^ 2 / 4 := by
    simp only [exoticParPotDeformed_apply, mul_zero, zero_div]; field_simp [hn0]; ring
  rw [← hval, show (fun t : ℝ ↦ exoticParPotDeformed s t n φ) = fun t ↦ (n : ℝ) ^ 3 / 8 *
      ((n : ℝ) / 2 + s * t / (2 * Real.pi) * (3 - 2 * Real.cos ((n : ℝ) * φ / 2) ^ 2)) /
      ((n : ℝ) / 2 + s * t / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2) ^ 2 from
    funext fun t ↦ exoticParPotDeformed_apply s t n φ]
  refine ContinuousAt.tendsto ((continuousAt_const.mul (continuousAt_const.add
    (((continuousAt_const.mul continuousAt_id).div_const _).mul continuousAt_const))).div
      ((continuousAt_const.add (((continuousAt_const.mul continuousAt_id).div_const _).mul
        continuousAt_const)).pow 2) (by simp [hn0]))

theorem exoticParStab_eq_vParabolic (s : ℝ) (n : ℕ) (hn : 1 ≤ n) (hs : -(Real.pi * n) < s)
    (φ : ℝ) : exoticParStab s n φ =
      vParabolic (exoticParBasis s 1 n hn (by simpa using hs)) φ := by
  have hs' : -(Real.pi * n) < s * 1 := by simpa using hs
  have hpos : 0 < (n : ℝ) / 2 + s / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2 := by
    simpa [exoticParDenom_apply] using exoticParDenom_pos hn hs' φ
  simp only [exoticParStab_apply, vParabolic_apply, exoticParBasis_ψ₁, mul_one, div_pow,
    Real.sq_sqrt hpos.le]

theorem virasoroInf_exoticParStab (s : ℝ) (n : ℕ) (hn : 1 ≤ n) (hs : -(Real.pi * n) < s)
    (φ : ℝ) : virasoroInf (exoticParStab s n) (exoticParPot s n) φ = 0 := by
  rw [show exoticParStab s n = vParabolic (exoticParBasis s 1 n hn (by simpa using hs)) from
    funext (exoticParStab_eq_vParabolic s n hn hs)]
  exact virasoroInf_vParabolic _ φ

theorem exoticParStab_zero_iff {s : ℝ} {n : ℕ} (hn : 1 ≤ n) (hs : -(Real.pi * n) < s) (φ : ℝ) :
    exoticParStab s n φ = 0 ↔ Real.cos ((n : ℝ) * φ / 2) = 0 := by
  have hs' : -(Real.pi * n) < s * 1 := by simpa using hs
  have hpos : (n : ℝ) / 2 + s / (2 * Real.pi) * Real.cos ((n : ℝ) * φ / 2) ^ 2 ≠ 0 := by
    simpa [exoticParDenom_apply] using (exoticParDenom_pos hn hs' φ).ne'
  rw [exoticParStab_apply, div_eq_zero_iff, or_iff_left hpos]; simp

theorem exoticParStab_zeros_ncard {s : ℝ} {n : ℕ} (hn : 1 ≤ n) (hs : -(Real.pi * n) < s) :
    ({φ ∈ Ico (0 : ℝ) (2 * Real.pi) | exoticParStab s n φ = 0}).ncard = n := by
  simp only [exoticParStab_zero_iff hn hs]; exact ncard_Ico_cos_half_nat_mul_eq_zero hn

theorem periodic_exoticParStab_div (s : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Function.Periodic (exoticParStab s n) (2 * Real.pi / n) := fun φ ↦ by
  simp only [exoticParStab_apply, cos_half_add_div (by omega : n ≠ 0), neg_sq]

theorem exoticParBasis_ψ₁_eq_zero_iff (s t : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hst : -(Real.pi * n) < s * t) (φ : ℝ) :
    (exoticParBasis s t n hn hst).ψ₁ φ = 0 ↔ Real.cos ((n : ℝ) * φ / 2) = 0 := by
  have hpos := exoticParDenom_pos hn hst φ; rw [exoticParDenom_apply] at hpos
  simp [exoticParBasis_ψ₁, (Real.sqrt_pos.mpr hpos).ne']

theorem exoticParBasis_ψ₁_pi_div (s t : ℝ) (n : ℕ) (hn : 1 ≤ n) (hst : -(Real.pi * n) < s * t) :
    (exoticParBasis s t n hn hst).ψ₁ (Real.pi / n) = 0 :=
  (exoticParBasis_ψ₁_eq_zero_iff s t n hn hst _).mpr (cos_half_pi_div hn)

theorem exoticParBasis_ψ₁_three_pi_div (s t : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hst : -(Real.pi * n) < s * t) :
    (exoticParBasis s t n hn hst).ψ₁ (3 * Real.pi / n) = 0 :=
  (exoticParBasis_ψ₁_eq_zero_iff s t n hn hst _).mpr (cos_half_three_pi_div hn)

/-! #### §A.7d Constant Exhaustion, Non-Equivalence of Exotic Orbits, and Table A.1 -/

/-- Every constant Hill potential $L_0 \in \mathbb{R}$ belongs to one of the four standard
constant orbit types (degenerate, elliptic, standard parabolic, or standard hyperbolic). -/
theorem const_potential_trichotomy (L₀ : ℝ) :
    (∃ (n : ℕ) (hn : 1 ≤ n), L₀ = (n : ℝ) ^ 2 / 4 ∧
      IsDegenerateSL2 ((degBasis n hn).monodromyMatrix (2 * Real.pi))) ∨
    (∃ (α : ℝ) (n₀ : ℕ), α ∈ Set.Ioo (0 : ℝ) 1 ∧ L₀ = (α + n₀) ^ 2 / 4 ∧
      ∀ hc : 0 < α + n₀, IsEllipticSL2 ((ellBasis α n₀ hc).monodromyMatrix (2 * Real.pi))) ∨
    (L₀ = 0 ∧ IsParabolicSL2 (parStdBasis.monodromyMatrix (2 * Real.pi))) ∨
    (∃ (ℓ : ℝ) (hℓ : 0 < ℓ), L₀ = -(ℓ ^ 2 / 4) ∧
      IsHyperbolicSL2 ((hypStdBasis ℓ hℓ).monodromyMatrix (2 * Real.pi))) := by
  rcases lt_trichotomy L₀ 0 with hlt | rfl | hgt
  · let ℓ := 2 * Real.sqrt (-L₀)
    have hℓ : 0 < ℓ := mul_pos two_pos (Real.sqrt_pos.mpr (neg_pos.mpr hlt))
    refine Or.inr (Or.inr (Or.inr ⟨ℓ, hℓ, ?_, ?_⟩))
    · dsimp [ℓ]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    · rw [monodromyMatrix_hypStdBasis]
      simpa using isHyperbolicSL2_neg_one_pow_hyperbolicModel 0 hℓ
  · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
    rw [monodromyMatrix_parStdBasis]
    simpa using isParabolicSL2_neg_one_pow_parabolicLowerModel 0 one_ne_zero
  · let r := 2 * Real.sqrt L₀; let n₀ : ℕ := ⌊r⌋₊; let α := r - n₀
    have hα_nn : 0 ≤ α := sub_nonneg.mpr (Nat.floor_le (by positivity))
    have hα_lt : α < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one r)
    have hr_sq : r ^ 2 / 4 = L₀ := by dsimp [r]; rw [mul_pow, Real.sq_sqrt hgt.le]; ring
    rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
    · have hrn : r = n₀ := by linarith
      have hr_pos : 0 < r := by positivity
      have hn₀ : 1 ≤ n₀ := by
        by_contra hlt'; have hn0 : n₀ = 0 := by omega
        simp [hn0] at hrn; linarith
      refine Or.inl ⟨n₀, hn₀, by rw [← hr_sq, hrn], ?_⟩
      rw [monodromyMatrix_degBasis, Matrix.SpecialLinearGroup.isDegenerateSL2_iff]
      rcases Nat.even_or_odd n₀ with he | ho
      · exact Or.inl he.neg_one_pow
      · exact Or.inr ho.neg_one_pow
    · exact Or.inr (Or.inl ⟨α, n₀, ⟨hα_pos, hα_lt⟩, by rw [← hr_sq]; dsimp [α]; ring, fun hc ↦ by
        rw [monodromyMatrix_ellBasis, Matrix.SpecialLinearGroup.isEllipticSL2_iff,
          Matrix.trace_fin_two, neg_one_pow_sl2_mul, neg_one_pow_sl2_mul,
          ellipticModel_apply_zero_zero, ellipticModel_apply_one_one, ← mul_add, abs_mul, abs_pow,
          abs_neg, abs_one, one_pow, one_mul, ← two_mul, abs_mul, abs_of_pos two_pos]
        have hsin : 0 < Real.sin (Real.pi * α) := Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos hα_pos) (mul_lt_of_lt_one_right Real.pi_pos hα_lt)
        have hcos_lt : |Real.cos (Real.pi * α)| < 1 := by
          rcases abs_cases (Real.cos (Real.pi * α)) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
            nlinarith [Real.cos_sq_add_sin_sq (Real.pi * α), sq_pos_of_pos hsin]
        linarith⟩)

private lemma not_const_in_coadjointOrbit_of_no_zero {L L₀ : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (Φ : ODE.HillBasis L₀) (hΦ : ∀ y : ℝ, Φ.ψ₁ y ≠ 0)
    (hzero : ∃ φ₁ φ₂ : ℝ, φ₁ ≠ φ₂ ∧ Ψ.ψ₁ φ₁ = 0 ∧ Ψ.ψ₁ φ₂ = 0) :
    L₀ ∉ coadjointOrbit L := fun horb ↦ by
  obtain ⟨f, hf⟩ := mem_coadjointOrbit_iff.mp (coadjointOrbit_symm horb)
  let Φ' := hillBasisCast hf (coadjointPullbackBasis Φ f)
  obtain ⟨S, hS, -⟩ := ODE.existsUnique_smul_eq Φ' Ψ
  obtain ⟨φ₁, φ₂, hne, hz₁, hz₂⟩ := hzero
  have hroot (φ : ℝ) (hz : Ψ.ψ₁ φ = 0) :
      S 0 0 + S 0 1 * hillPrepotentialReal Φ (f φ) = 0 := by
    have h0 : (S • Φ').ψ₁ φ = 0 := hS ▸ hz
    have h1 : (S 0 0 * Φ.ψ₁ (f φ) + S 0 1 * Φ.ψ₂ (f φ)) / Real.sqrt (deriv f φ) = 0 := by
      simpa [Φ', hillBasisCast, ODE.smul_ψ₁, coadjointPullbackBasis_ψ₁, coadjointPullbackBasis_ψ₂,
        add_div, mul_div_assoc'] using h0
    have h2 : S 0 0 * Φ.ψ₁ (f φ) + S 0 1 * Φ.ψ₂ (f φ) = 0 :=
      (div_eq_zero_iff.mp h1).resolve_right (Real.sqrt_ne_zero'.mpr (f.deriv_pos φ))
    rw [hillPrepotentialReal_def]; field_simp [hΦ (f φ)]; rw [h2, mul_zero]
  have h1 := hroot φ₁ hz₁; have h2 := hroot φ₂ hz₂
  by_cases hs : S 0 1 = 0
  · have hs0 : S 0 0 = 0 := by simpa [hs] using h1
    have hdet := Matrix.SpecialLinearGroup.det_coe S
    rw [Matrix.det_fin_two, hs, hs0] at hdet; norm_num at hdet
  · have hFeq : hillPrepotentialReal Φ (f φ₁) = hillPrepotentialReal Φ (f φ₂) := by
      apply mul_left_cancel₀ hs; linarith
    exact hne (f.injective ((strictMono_hillPrepotentialReal_of_ne_zero Φ hΦ).injective hFeq))

private lemma not_const_in_coadjointOrbit_of_two_zeros {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi))
    (hm : IsHyperbolicSL2 (Ψ.monodromyMatrix (2 * Real.pi)) ∨
      IsParabolicSL2 (Ψ.monodromyMatrix (2 * Real.pi)))
    (hzero : ∃ φ₁ φ₂ : ℝ, φ₁ ≠ φ₂ ∧ Ψ.ψ₁ φ₁ = 0 ∧ Ψ.ψ₁ φ₂ = 0) (L₀ : ℝ) :
    (fun _ ↦ L₀) ∉ coadjointOrbit L := fun horb ↦ by
  rcases const_potential_trichotomy L₀ with ⟨n, hn, rfl, hdeg⟩ | ⟨α, n₀, hα, rfl, hell⟩ |
    ⟨rfl, _⟩ | ⟨ℓ, hℓ, rfl, _⟩
  · have hconj := isConj_monodromyMatrix_coadjointOrbit hper horb Ψ (degBasis n hn)
    have hd := (Matrix.SpecialLinearGroup.isDegenerateSL2_iff_of_isConj hconj).mp hdeg
    exact hm.elim hd.not_isHyperbolicSL2 hd.not_isParabolicSL2
  · have hc : 0 < α + n₀ := add_pos_of_pos_of_nonneg hα.1 (Nat.cast_nonneg n₀)
    have hconj := isConj_monodromyMatrix_coadjointOrbit hper horb Ψ (ellBasis α n₀ hc)
    have he := (Matrix.SpecialLinearGroup.isEllipticSL2_iff_of_isConj hconj).mp (hell hc)
    exact hm.elim he.not_isHyperbolicSL2 he.not_isParabolicSL2
  · exact not_const_in_coadjointOrbit_of_no_zero Ψ parStdBasis
      (fun _ ↦ by rw [parStdBasis_ψ₁]; exact Real.sqrt_ne_zero'.mpr Real.two_pi_pos) hzero horb
  · have hΦ : ∀ φ : ℝ, (hypStdBasis ℓ hℓ).ψ₁ φ ≠ 0 := fun φ ↦ by
      rw [hypStdBasis_ψ₁]
      exact div_ne_zero (Real.exp_ne_zero _) (Real.sqrt_ne_zero'.mpr hℓ)
    exact not_const_in_coadjointOrbit_of_no_zero Ψ (hypStdBasis ℓ hℓ) hΦ hzero horb

private lemma pi_div_ne_three_pi_div {n : ℕ} (hn : 1 ≤ n) :
    Real.pi / n ≠ 3 * Real.pi / n := by
  have hn0 : (0 : ℝ) < n := by positivity
  exact ne_of_lt (by rw [div_lt_div_iff_of_pos_right hn0]; linarith [Real.pi_pos])

/-- The exotic hyperbolic potential $L_{\ell,n}$ ($0 < \ell < n$) has no constant representative in
its Virasoro coadjoint orbit. -/
theorem exoticHyp_not_const_in_coadjointOrbit {ℓ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hℓ : 0 < ℓ)
    (hℓn : ℓ < n) (L₀ : ℝ) : (fun _ ↦ L₀) ∉ coadjointOrbit (exoticHypPotPaper ℓ n) :=
  not_const_in_coadjointOrbit_of_two_zeros (exoticHypBasis ℓ n hn hℓ hℓn)
    (periodic_exoticHypPotPaper ℓ n)
    (Or.inl (by rw [monodromyMatrix_exoticHypBasis]
                exact isHyperbolicSL2_neg_one_pow_hyperbolicModel n hℓ))
    ⟨Real.pi / n, 3 * Real.pi / n, pi_div_ne_three_pi_div hn,
      exoticHypBasis_ψ₁_pi_div ℓ n hn hℓ hℓn, exoticHypBasis_ψ₁_three_pi_div ℓ n hn hℓ hℓn⟩ L₀

/-- The globally smooth exotic hyperbolic potential $L_{\ell,n}^{\mathrm{sm}}$ ($\ell > 0$,
$n \ge 1$) has no constant representative in its Virasoro coadjoint orbit. -/
theorem smoothExoticHyp_not_const_in_coadjointOrbit {ℓ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hℓ : 0 < ℓ)
    (L₀ : ℝ) : (fun _ ↦ L₀) ∉ coadjointOrbit (smoothExoticHypPot ℓ n) :=
  not_const_in_coadjointOrbit_of_two_zeros (smoothExoticHypBasis ℓ n hn hℓ)
    (periodic_smoothExoticHypPot ℓ hn hℓ)
    (Or.inl (by rw [monodromyMatrix_smoothExoticHypBasis]
                exact isHyperbolicSL2_neg_one_pow_hyperbolicModel n hℓ))
    ⟨Real.pi / n, 3 * Real.pi / n, pi_div_ne_three_pi_div hn,
      smoothExoticHypBasis_ψ₁_pi_div ℓ n hn hℓ, smoothExoticHypBasis_ψ₁_three_pi_div ℓ n hn hℓ⟩ L₀

/-- The exotic parabolic potential $L_{s,n}$ ($s \in \{1, -1\}$, $n \ge 1$) has no constant
representative in its Virasoro coadjoint orbit. -/
theorem exoticPar_not_const_in_coadjointOrbit {s : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hs : s = 1 ∨ s = -1) (L₀ : ℝ) : (fun _ ↦ L₀) ∉ coadjointOrbit (exoticParPot s n) := by
  have hst : -(Real.pi * n) < s * 1 := by
    rcases hs with rfl | rfl <;>
      nlinarith [Real.pi_gt_three, show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hs0 : s * 1 ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  exact not_const_in_coadjointOrbit_of_two_zeros (exoticParBasis s 1 n hn hst)
    (periodic_exoticParPotDeformed s 1 n)
    (Or.inr (by rw [monodromyMatrix_exoticParBasis]
                exact isParabolicSL2_neg_one_pow_parabolicLowerModel n hs0))
    ⟨Real.pi / n, 3 * Real.pi / n, pi_div_ne_three_pi_div hn,
      exoticParBasis_ψ₁_pi_div s 1 n hn hst, exoticParBasis_ψ₁_three_pi_div s 1 n hn hst⟩ L₀

end Papers.arxiv_2410_01302
