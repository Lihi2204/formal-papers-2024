module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Davide Tebaldi and Roberto Zanasi, "Residues in Partial Fraction Decomposition Applied to Pole
Sensitivity Analysis and Root Locus Construction", arXiv:2410.16518 (v1),
https://arxiv.org/abs/2410.16518 (DOI: 10.1109/LCSYS.2024.3511995). Original paper copyright
(c) 2024 Davide Tebaldi and Roberto Zanasi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_16518.PartialFractions

import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pole Sensitivity of Linearly Controlled Feedback Systems

This module formalizes Section III of Tebaldi and Zanasi (`arXiv:2410.16518v1`):

1. **Simple-pole velocity (`dp_j / dK = -\bar{k}_j`)**:
   - `PoleSensitivity.poleSensitivity_simplePole_general`: along any smooth root branch `p(K)` of
     `Δ(s, K) = D(s) + K N(s)` at a simple pole `p(K₀)`, the velocity `dp / dK` equals
     `- simplePoleResidue N (Δ K₀) (p K₀) = - N(p(K₀)) / Δ_s(p(K₀), K₀)`.
   - `PoleSensitivity.exists_simplePoleBranch_closedLoop`: via the complex implicit function
     theorem, every simple root `p₀` of `Δ(s, K₀)` admits a local smooth branch `p(K)` with
     `p(K₀) = p₀` and `HasPoleSensitivity sys.charPoly K₀ p (- simplePoleResidue ...)`.
   - `PoleSensitivity.poleSensitivity_simplePole_monic`: when `Δ(s, K₀) = ∏ h, (s - poles h)` is
     monic with distinct poles, `dp_j / dK = - coverUpResidue N poles j`.
2. **Multiple-pole sensitivity (`|dp_j / dK| → ∞`)**:
   - `PoleSensitivity.multiplePoleResidue`: the higher-order residue `\bar{k}_{j, r}` at a
     pole of multiplicity `r`.
   - `PoleSensitivity.multiple_pole_displacement_eq` and
     `PoleSensitivity.multiple_pole_norm_ratio_eq`: exact algebraic and fractional-power modulus
     laws `‖(p(K) - p₀) / (K - K₀)‖ = (‖N(p(K))‖ / ‖Q(p(K))‖)^(1/r) * ‖K - K₀‖^(-(r-1)/r)`.
   - `PoleSensitivity.poleSensitivity_multiplePole_tendsto_atTop`: for `r > 1` and `N(p₀) ≠ 0`,
     the velocity modulus diverges to `+∞` as `K → K₀` (`K ≠ K₀`).
3. **Numerical case study and source discrepancy witnesses**:
   - `PoleSensitivity.caseStudyPlant`: `G(s) = 4s / ((s + 4)((s + 1)^2 + 4))`, with exact open-loop
     poles `-4` and `-1 ± 2i`, exact initial pole velocities `16/13` and `-8/13 ± (1/13)i`, and
     exact closed-loop characteristic polynomial `s^3 + 6s^2 + 21s + 20` at `K = 2`.
   - `PoleSensitivity.errata_theorem1_nonmonic_counterexample` and
     `PoleSensitivity.errata_property1_prod_sign_counterexample`: compiling counterexamples
     showing why the monic cover-up formula requires leading coefficient `1` and why the signed
     balanced-product identity for multiple poles fails for `r ≥ 2` when `dK > 0`.

## Main declarations

- `PoleSensitivity.poleSensitivity_simplePole_general`,
  `PoleSensitivity.exists_simplePoleBranch_closedLoop`,
  `PoleSensitivity.poleSensitivity_simplePole_monic`.
- `PoleSensitivity.multiplePoleResidue`, `PoleSensitivity.multiple_pole_displacement_eq`,
  `PoleSensitivity.multiple_pole_norm_ratio_eq`,
  `PoleSensitivity.poleSensitivity_multiplePole_tendsto_atTop`.
- `PoleSensitivity.caseStudyPlant`, `PoleSensitivity.caseStudyPlant_velocity_0_pole1`,
  `PoleSensitivity.caseStudyPlant_velocity_0_pole2`,
  `PoleSensitivity.caseStudyPlant_velocity_0_pole3`.
- `PoleSensitivity.errata_theorem1_nonmonic_counterexample`,
  `PoleSensitivity.errata_property1_prod_sign_counterexample`.
-/

@[expose] public section

open scoped BigOperators Filter Topology
open Polynomial Complex

namespace Papers.arxiv_2410_16518.PoleSensitivity

/-! ### 1. Simple-Pole Sensitivity -/

/-- Along any differentiable pole branch `p` of `sys.charPoly` at `K₀` passing through a simple
root `p(K₀)` (where `Δ_s(p(K₀), K₀) ≠ 0`), the pole velocity `dp / dK` equals minus the
simple-pole residue `N(p(K₀)) / Δ_s(p(K₀), K₀)`. -/
theorem poleSensitivity_simplePole_general (sys : FeedbackPlant) (K₀ : ℂ) (p : ℂ → ℂ) (v : ℂ)
    (hSens : HasPoleSensitivity sys.charPoly K₀ p v)
    (hSimple : (sys.charPoly K₀).derivative.eval (p K₀) ≠ 0) :
    v = -simplePoleResidue sys.openNum (sys.charPoly K₀) (p K₀) := by
  have hDen : HasDerivAt (fun K ↦ sys.openDen.eval (p K))
      (sys.openDen.derivative.eval (p K₀) * v) K₀ :=
    (sys.openDen.hasDerivAt (p K₀)).comp K₀ hSens.hasDerivAt
  have hNum : HasDerivAt (fun K ↦ K * sys.openNum.eval (p K))
      (1 * sys.openNum.eval (p K₀) + K₀ * (sys.openNum.derivative.eval (p K₀) * v)) K₀ :=
    (hasDerivAt_id K₀).mul ((sys.openNum.hasDerivAt (p K₀)).comp K₀ hSens.hasDerivAt)
  have hSum : HasDerivAt (fun K ↦ (sys.charPoly K).eval (p K))
      ((sys.charPoly K₀).derivative.eval (p K₀) * v + sys.openNum.eval (p K₀)) K₀ := by
    have hEq : (fun K ↦ (sys.charPoly K).eval (p K)) =
        fun K ↦ sys.openDen.eval (p K) + K * sys.openNum.eval (p K) := by
      ext K
      exact sys.charPoly_eval K (p K)
    rw [hEq]
    convert hDen.add hNum using 1
    simp only [FeedbackPlant.charPoly_def, derivative_add, derivative_C_mul, eval_add, eval_mul,
      eval_C]
    ring
  have hZero : HasDerivAt (fun K ↦ (sys.charPoly K).eval (p K)) 0 K₀ :=
    (hasDerivAt_const K₀ (0 : ℂ)).congr_of_eventuallyEq hSens.eventually_root
  have hLin : (sys.charPoly K₀).derivative.eval (p K₀) * v + sys.openNum.eval (p K₀) = 0 :=
    hSum.unique hZero
  rw [simplePoleResidue_def, ← neg_div, eq_div_iff hSimple, mul_comm]
  exact eq_neg_of_add_eq_zero_left hLin

/-- Existence of a smooth local pole branch via the implicit function theorem: for any simple root
`p₀` of `sys.charPoly K₀`, there exists a complex-differentiable branch `p : ℂ → ℂ` near `K₀` with
`p(K₀) = p₀` and pole sensitivity `-simplePoleResidue sys.openNum (sys.charPoly K₀) p₀`. -/
theorem exists_simplePoleBranch_closedLoop (sys : FeedbackPlant) (K₀ p₀ : ℂ)
    (hRoot : (sys.charPoly K₀).eval p₀ = 0)
    (hSimple : (sys.charPoly K₀).derivative.eval p₀ ≠ 0) :
    ∃ p : ℂ → ℂ, p K₀ = p₀ ∧
      HasPoleSensitivity sys.charPoly K₀ p
        (-simplePoleResidue sys.openNum (sys.charPoly K₀) p₀) := by
  let d : ℂ := (sys.charPoly K₀).derivative.eval p₀
  let n₀ : ℂ := sys.openNum.eval p₀
  let leftDeriv : ℂ × ℂ →L[ℂ] ℂ :=
    d • ContinuousLinearMap.fst ℂ ℂ ℂ + n₀ • ContinuousLinearMap.snd ℂ ℂ ℂ
  have hLeftDeriv : HasStrictFDerivAt
      (fun x : ℂ × ℂ ↦ sys.openDen.eval x.1 + x.2 * sys.openNum.eval x.1)
      leftDeriv (p₀, K₀) := by
    have hFst : HasStrictFDerivAt (fun x : ℂ × ℂ ↦ x.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (p₀, K₀) :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt
    have hSnd : HasStrictFDerivAt (fun x : ℂ × ℂ ↦ x.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) (p₀, K₀) :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasStrictFDerivAt
    have hD := (sys.openDen.hasStrictDerivAt p₀).hasStrictFDerivAt.comp (p₀, K₀) hFst
    have hN := (sys.openNum.hasStrictDerivAt p₀).hasStrictFDerivAt.comp (p₀, K₀) hFst
    refine (hD.add (hSnd.mul hN)).congr_fderiv ?_
    rw [ContinuousLinearMap.ext_iff]
    intro x
    simp only [leftDeriv, d, n₀, add_apply, FunLike.coe_smul, ContinuousLinearMap.coe_comp,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      FeedbackPlant.charPoly_def, derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C]
    ring
  have hRangeLeft : LinearMap.range leftDeriv.toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨(y / d, 0), ?_⟩
    change d * (y / d) + n₀ * 0 = y
    rw [mul_div_cancel₀ _ hSimple, mul_zero, add_zero]
  have hRangeRight : LinearMap.range (ContinuousLinearMap.snd ℂ ℂ ℂ).toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    exact ⟨(0, y), rfl⟩
  have hCompl : IsCompl (LinearMap.ker leftDeriv.toLinearMap)
      (LinearMap.ker (ContinuousLinearMap.snd ℂ ℂ ℂ).toLinearMap) := by
    rw [isCompl_iff]
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rw [Submodule.eq_bot_iff]
      rintro ⟨u, w⟩ huw
      rcases Submodule.mem_inf.mp huw with ⟨hu, hw⟩
      have hw0 : w = 0 := by simpa using hw
      have hu0 : d * u + n₀ * w = 0 := by
        change d * u + n₀ * w = 0 at hu
        exact hu
      rw [hw0, mul_zero, add_zero, mul_eq_zero] at hu0
      rcases hu0 with hd0 | hu0
      · exact False.elim (hSimple hd0)
      · exact Prod.ext hu0 hw0
    · rw [Submodule.eq_top_iff']
      rintro ⟨u, w⟩
      refine Submodule.mem_sup.mpr ⟨(-(n₀ * w / d), w), ?_, (u + n₀ * w / d, 0), ?_, ?_⟩
      · change d * (-(n₀ * w / d)) + n₀ * w = 0
        rw [mul_neg, mul_div_cancel₀ _ hSimple, neg_add_cancel]
      · change (0 : ℂ) = 0
        rfl
      · ext
        · simp [mul_comm]
        · simp
  let φ : ImplicitFunctionData ℂ (ℂ × ℂ) ℂ ℂ :=
    { leftFun := fun x ↦ sys.openDen.eval x.1 + x.2 * sys.openNum.eval x.1
      leftDeriv := leftDeriv
      rightFun := Prod.snd
      rightDeriv := ContinuousLinearMap.snd ℂ ℂ ℂ
      pt := (p₀, K₀)
      hasStrictFDerivAt_leftFun := hLeftDeriv
      hasStrictFDerivAt_rightFun := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasStrictFDerivAt
      range_leftDeriv := hRangeLeft
      range_rightDeriv := hRangeRight
      isCompl_ker := hCompl }
  have hLeftPt : φ.leftFun φ.pt = 0 := by
    simpa [φ, FeedbackPlant.charPoly_eval] using hRoot
  let p : ℂ → ℂ := fun K ↦ (φ.implicitFunction 0 K).1
  have hpK₀ : p K₀ = p₀ := by
    have himg : φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun φ.pt) = φ.pt :=
      φ.implicitFunction_apply_image.self_of_nhds
    rw [hLeftPt] at himg
    change (φ.implicitFunction 0 K₀).1 = p₀
    rw [himg]
  have hEv : ∀ᶠ K in 𝓝 K₀, (sys.charPoly K).eval (p K) = 0 := by
    have hMap : Filter.Tendsto (fun K : ℂ ↦ (0, K)) (𝓝 K₀) (𝓝 (φ.prodFun φ.pt)) := by
      have hProdPt : φ.prodFun φ.pt = (0, K₀) := by
        rw [φ.prodFun_apply, hLeftPt]
      rw [hProdPt]
      exact tendsto_const_nhds.prodMk_nhds Filter.tendsto_id
    have h1 := hMap.eventually φ.leftFun_implicitFunction
    have h2 := hMap.eventually φ.rightFun_implicitFunction
    filter_upwards [h1, h2] with K hL hR
    have hSnd : (φ.implicitFunction 0 K).2 = K := hR
    rw [FeedbackPlant.charPoly_eval]
    change φ.leftFun (φ.implicitFunction 0 K) = 0 at hL
    dsimp [φ] at hL
    rwa [hSnd] at hL
  have hDiff : DifferentiableAt ℂ p K₀ := by
    have hImpDiff : DifferentiableAt ℂ (φ.implicitFunction 0) K₀ := by
      have h1 := φ.differentiableAt_implicitFunction
      rwa [hLeftPt] at h1
    exact (ContinuousLinearMap.fst ℂ ℂ ℂ).differentiableAt.comp K₀ hImpDiff
  let v : ℂ := deriv p K₀
  have hv : HasDerivAt p v K₀ := hDiff.hasDerivAt
  have hSens : HasPoleSensitivity sys.charPoly K₀ p v := ⟨hEv, hv⟩
  have hvEq : v = -simplePoleResidue sys.openNum (sys.charPoly K₀) p₀ := by
    have hSimp' : (sys.charPoly K₀).derivative.eval (p K₀) ≠ 0 := by rwa [hpK₀]
    have h1 := poleSensitivity_simplePole_general sys K₀ p v hSens hSimp'
    rwa [hpK₀] at h1
  exact ⟨p, hpK₀, ⟨hEv, hvEq ▸ hv⟩⟩

/-- When the closed-loop characteristic polynomial at `K₀` is monic with distinct roots
`poles : Fin n → ℂ`, the pole velocity along any branch through `poles j` equals minus the
cover-up residue `-coverUpResidue sys.openNum poles j`. -/
theorem poleSensitivity_simplePole_monic (sys : FeedbackPlant) (K₀ : ℂ) {n : ℕ}
    {poles : Fin n → ℂ} (hInj : Function.Injective poles)
    (hFact : sys.charPoly K₀ = ∏ h : Fin n, (X - C (poles h))) (j : Fin n)
    (p : ℂ → ℂ) (v : ℂ) (hpj : p K₀ = poles j)
    (hSens : HasPoleSensitivity sys.charPoly K₀ p v) :
    v = -coverUpResidue sys.openNum poles j := by
  have hDerivNe : (sys.charPoly K₀).derivative.eval (p K₀) ≠ 0 := by
    rw [hpj, hFact, derivative_prod_X_sub_eval]
    exact prod_erase_ne_zero hInj j
  have hv := poleSensitivity_simplePole_general sys K₀ p v hSens hDerivNe
  rw [hpj, hFact, simplePoleResidue_eq_coverUpResidue_of_monic] at hv
  exact hv

/-! ### 2. Multiple-Pole Sensitivity (`|dp_j / dK| → ∞`) -/

/-- The higher-order residue `\bar{k}_{j, r} = N(p₀) / ∏_{h ≠ j} (p₀ - otherPoles h)` associated
with a pole `p₀` of multiplicity `r` whose remaining distinct poles are `otherPoles`. -/
noncomputable def multiplePoleResidue (N : ℂ[X]) (p₀ : ℂ) {m : ℕ} (otherPoles : Fin m → ℂ) :
    ℂ :=
  N.eval p₀ / ∏ h : Fin m, (p₀ - otherPoles h)

@[simp]
theorem multiplePoleResidue_def (N : ℂ[X]) (p₀ : ℂ) {m : ℕ} (otherPoles : Fin m → ℂ) :
    multiplePoleResidue N p₀ otherPoles = N.eval p₀ / ∏ h : Fin m, (p₀ - otherPoles h) :=
  rfl

private theorem charPoly_factor_rootMultiplicity (P : ℂ[X]) (hP : P ≠ 0) (p₀ : ℂ) :
    ∃ Q : ℂ[X], P = (X - C p₀) ^ P.rootMultiplicity p₀ * Q ∧ Q.eval p₀ ≠ 0 := by
  let r := P.rootMultiplicity p₀
  let D : ℂ[X] := (X - C p₀) ^ r
  have hMonic : D.Monic := (monic_X_sub_C p₀).pow r
  have hDvd : D ∣ P := pow_rootMultiplicity_dvd P p₀
  let Q : ℂ[X] := P /ₘ D
  have hMod : P %ₘ D = 0 := (modByMonic_eq_zero_iff_dvd hMonic).mpr hDvd
  have hEq : P = D * Q := by
    have h := modByMonic_add_div P D
    rw [hMod, zero_add] at h
    exact h.symm
  have hQne : Q.eval p₀ ≠ 0 := by
    intro hQ0
    have hDvdQ : X - C p₀ ∣ Q := dvd_iff_isRoot.mpr hQ0
    have hDvdSucc : (X - C p₀) ^ (r + 1) ∣ P := by
      rw [pow_succ, hEq]
      exact mul_dvd_mul_left D hDvdQ
    exact pow_rootMultiplicity_not_dvd hP p₀ hDvdSucc
  exact ⟨Q, hEq, hQne⟩

/-- Exact algebraic displacement identity around a pole `p₀` of multiplicity `r`: writing
`Δ(s, K₀) = (s - p₀)^r * Q(s)`, any root `s` of `Δ(·, K)` satisfies
`(s - p₀)^r * Q(s) = -(K - K₀) * N(s)`. -/
theorem multiple_pole_displacement_eq (sys : FeedbackPlant) (K₀ p₀ : ℂ) {r : ℕ} (Q : ℂ[X])
    (hFact : sys.charPoly K₀ = (X - C p₀) ^ r * Q) {K s : ℂ}
    (hRoot : (sys.charPoly K).eval s = 0) :
    (s - p₀) ^ r * Q.eval s = -(K - K₀) * sys.openNum.eval s := by
  rw [sys.charPoly_sub K K₀, hFact, eval_add, eval_mul, eval_mul, eval_pow, eval_sub, eval_X,
    eval_C, eval_C] at hRoot
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left hRoot

/-- Quantitative modulus law near a multiple pole of multiplicity `r`: when `Q(s) ≠ 0` and `K ≠ K₀`,
`‖(s - p₀) / (K - K₀)‖ = (‖N(s)‖ / ‖Q(s)‖)^(1 / r) * ‖K - K₀‖^(-((r : ℝ) - 1) / r)`. -/
theorem multiple_pole_norm_ratio_eq (sys : FeedbackPlant) (K₀ p₀ : ℂ) {r : ℕ} (hr : 0 < r)
    (Q : ℂ[X]) (hFact : sys.charPoly K₀ = (X - C p₀) ^ r * Q) {K s : ℂ} (hK : K ≠ K₀)
    (hQ : Q.eval s ≠ 0) (hRoot : (sys.charPoly K).eval s = 0) :
    ‖(s - p₀) / (K - K₀)‖ =
      (‖sys.openNum.eval s‖ / ‖Q.eval s‖) ^ ((1 : ℝ) / r) *
        ‖K - K₀‖ ^ (-((r : ℝ) - 1) / r) := by
  have hDisp := multiple_pole_displacement_eq sys K₀ p₀ Q hFact hRoot
  have hNormEq : ‖s - p₀‖ ^ r * ‖Q.eval s‖ = ‖K - K₀‖ * ‖sys.openNum.eval s‖ := by
    have h1 := congrArg norm hDisp
    simpa [norm_mul, norm_pow, norm_neg, norm_sub_rev] using h1
  have hKpos : 0 < ‖K - K₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hK)
  have hQpos : 0 < ‖Q.eval s‖ := norm_pos_iff.mpr hQ
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hrne : (r : ℝ) ≠ 0 := hrpos.ne'
  have hRatioPow : (‖s - p₀‖ / ‖K - K₀‖) ^ r =
      (‖sys.openNum.eval s‖ / ‖Q.eval s‖) * ‖K - K₀‖ ^ (-((r : ℝ) - 1)) := by
    have hKpow : ‖K - K₀‖ ^ r ≠ 0 := pow_ne_zero r hKpos.ne'
    have hrpow : ‖K - K₀‖ ^ (-((r : ℝ) - 1)) = (‖K - K₀‖ ^ (r - 1))⁻¹ := by
      rw [← Real.rpow_natCast ‖K - K₀‖ (r - 1), ← Real.rpow_neg hKpos.le,
        Nat.cast_sub (Nat.succ_le_of_lt hr), Nat.cast_one]
    rw [div_pow, hrpow]
    have hSplit : ‖K - K₀‖ ^ r = ‖K - K₀‖ * ‖K - K₀‖ ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hr), pow_succ']
    field_simp [hQpos.ne', hKpos.ne', hKpow]
    rw [hSplit]
    calc
      ‖s - p₀‖ ^ r * ‖Q.eval s‖ * ‖K - K₀‖ ^ (r - 1)
          = (‖s - p₀‖ ^ r * ‖Q.eval s‖) * ‖K - K₀‖ ^ (r - 1) := by ring
      _ = (‖K - K₀‖ * ‖sys.openNum.eval s‖) * ‖K - K₀‖ ^ (r - 1) := by rw [hNormEq]
      _ = ‖K - K₀‖ * ‖K - K₀‖ ^ (r - 1) * ‖sys.openNum.eval s‖ := by ring
  rw [norm_div]
  have hBaseNonneg : 0 ≤ ‖s - p₀‖ / ‖K - K₀‖ := div_nonneg (norm_nonneg _) hKpos.le
  calc
    ‖s - p₀‖ / ‖K - K₀‖ = ((‖s - p₀‖ / ‖K - K₀‖) ^ (r : ℝ)) ^ ((1 : ℝ) / r) := by
      rw [← Real.rpow_mul hBaseNonneg, mul_one_div_cancel hrne, Real.rpow_one]
    _ = ((‖sys.openNum.eval s‖ / ‖Q.eval s‖) * ‖K - K₀‖ ^ (-((r : ℝ) - 1))) ^ ((1 : ℝ) / r) := by
      rw [Real.rpow_natCast, hRatioPow]
    _ = (‖sys.openNum.eval s‖ / ‖Q.eval s‖) ^ ((1 : ℝ) / r) *
          (‖K - K₀‖ ^ (-((r : ℝ) - 1))) ^ ((1 : ℝ) / r) :=
      Real.mul_rpow (div_nonneg (norm_nonneg _) hQpos.le) (Real.rpow_nonneg hKpos.le _)
    _ = (‖sys.openNum.eval s‖ / ‖Q.eval s‖) ^ ((1 : ℝ) / r) *
          ‖K - K₀‖ ^ (-((r : ℝ) - 1) / r) := by
      rw [← Real.rpow_mul hKpos.le, mul_one_div]

/-- Infinite pole sensitivity modulus at a multiple pole: if `p₀` is a pole of `sys.charPoly K₀`
of multiplicity `r > 1` with `N(p₀) ≠ 0`, then along any continuous root branch `p` with
`p(K₀) = p₀`, the velocity modulus `‖(p(K) - p₀) / (K - K₀)‖` diverges to `+∞` as `K → K₀`
(`K ≠ K₀`). -/
theorem poleSensitivity_multiplePole_tendsto_atTop (sys : FeedbackPlant) (K₀ p₀ : ℂ)
    (hPne : sys.charPoly K₀ ≠ 0) (hMult : 1 < (sys.charPoly K₀).rootMultiplicity p₀)
    (hNumNe : sys.openNum.eval p₀ ≠ 0) (p : ℂ → ℂ) (hpK₀ : p K₀ = p₀)
    (hpCont : ContinuousAt p K₀) (hRoot : ∀ᶠ K in 𝓝 K₀, (sys.charPoly K).eval (p K) = 0) :
    Filter.Tendsto (fun K ↦ ‖(p K - p₀) / (K - K₀)‖) (𝓝[≠] K₀) Filter.atTop := by
  let r := (sys.charPoly K₀).rootMultiplicity p₀
  obtain ⟨Q, hFact, hQne⟩ := charPoly_factor_rootMultiplicity (sys.charPoly K₀) hPne p₀
  have hpTend : Filter.Tendsto p (𝓝[≠] K₀) (𝓝 p₀) := by
    rw [← hpK₀]
    exact hpCont.tendsto.mono_left nhdsWithin_le_nhds
  have hQcont : ContinuousAt (fun s ↦ Q.eval s) p₀ := (Q.hasDerivAt p₀).continuousAt
  have hQev : ∀ᶠ K in 𝓝[≠] K₀, Q.eval (p K) ≠ 0 :=
    (hQcont.tendsto.comp hpTend).eventually_ne hQne
  have hQnormCont : ContinuousAt (fun K ↦ ‖Q.eval (p K)‖) K₀ :=
    (hQcont.comp_of_eq hpCont hpK₀).norm
  have hNnormCont : ContinuousAt (fun K ↦ ‖sys.openNum.eval (p K)‖) K₀ :=
    ((sys.openNum.hasDerivAt p₀).continuousAt.comp_of_eq hpCont hpK₀).norm
  have hNnormPos : 0 < ‖sys.openNum.eval p₀‖ := norm_pos_iff.mpr hNumNe
  have hQnormPos : 0 < ‖Q.eval p₀‖ := norm_pos_iff.mpr hQne
  have hNev : ∀ᶠ K in 𝓝[≠] K₀, ‖sys.openNum.eval p₀‖ / 2 ≤ ‖sys.openNum.eval (p K)‖ := by
    have hlt : ‖sys.openNum.eval p₀‖ / 2 < ‖sys.openNum.eval (p K₀)‖ := by
      rw [hpK₀]
      linarith
    have hEv := hNnormCont.tendsto.eventually (Ioi_mem_nhds hlt)
    exact (hEv.mono fun _ h ↦ h.le).filter_mono nhdsWithin_le_nhds
  have hQle : ∀ᶠ K in 𝓝[≠] K₀, ‖Q.eval (p K)‖ ≤ 2 * ‖Q.eval p₀‖ := by
    have hgt : ‖Q.eval (p K₀)‖ < 2 * ‖Q.eval p₀‖ := by
      rw [hpK₀]
      linarith
    have hEv := hQnormCont.tendsto.eventually (Iio_mem_nhds hgt)
    exact (hEv.mono fun _ h ↦ h.le).filter_mono nhdsWithin_le_nhds
  have hRootev : ∀ᶠ K in 𝓝[≠] K₀, (sys.charPoly K).eval (p K) = 0 :=
    hRoot.filter_mono nhdsWithin_le_nhds
  have hKne : ∀ᶠ K in 𝓝[≠] K₀, K ≠ K₀ := self_mem_nhdsWithin
  let c : ℝ := (‖sys.openNum.eval p₀‖ / 2) / (2 * ‖Q.eval p₀‖)
  have hcPos : 0 < c := by positivity
  have hPowLower : ∀ᶠ K in 𝓝[≠] K₀, c / ‖K - K₀‖ ≤ ‖(p K - p₀) / (K - K₀)‖ ^ r := by
    have hBall : ∀ᶠ K in 𝓝[≠] K₀, K ∈ Metric.ball K₀ 1 :=
      (Filter.eventually_iff.mpr (Metric.ball_mem_nhds K₀ zero_lt_one)).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hKne, hQev, hNev, hQle, hRootev, hBall] with K hK hQK hNK hQKle hRK hKball
    have hDisp := multiple_pole_displacement_eq sys K₀ p₀ Q hFact hRK
    have hNormEq : ‖p K - p₀‖ ^ r * ‖Q.eval (p K)‖ = ‖K - K₀‖ * ‖sys.openNum.eval (p K)‖ := by
      have h1 := congrArg norm hDisp
      simpa [r, norm_mul, norm_pow, norm_neg, norm_sub_rev] using h1
    have hKpos : 0 < ‖K - K₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hK)
    have hKle1 : ‖K - K₀‖ ≤ 1 := by
      have hlt : ‖K - K₀‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hKball
      exact hlt.le
    have hQpos : 0 < ‖Q.eval (p K)‖ := norm_pos_iff.mpr hQK
    have hrSubNe : r - 1 ≠ 0 := Nat.sub_ne_zero_iff_lt.mpr hMult
    have hKpowLe : ‖K - K₀‖ ^ (r - 1) ≤ ‖K - K₀‖ :=
      pow_le_of_le_one hKpos.le hKle1 hrSubNe
    have hRatioEq : ‖(p K - p₀) / (K - K₀)‖ ^ r =
        (‖sys.openNum.eval (p K)‖ / ‖Q.eval (p K)‖) / ‖K - K₀‖ ^ (r - 1) := by
      have hSplit : ‖K - K₀‖ ^ r = ‖K - K₀‖ * ‖K - K₀‖ ^ (r - 1) := by
        change ‖K - K₀‖ ^ (sys.charPoly K₀).rootMultiplicity p₀ =
          ‖K - K₀‖ * ‖K - K₀‖ ^ ((sys.charPoly K₀).rootMultiplicity p₀ - 1)
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_of_lt hMult), pow_succ']
      rw [norm_div, div_pow]
      field_simp [hQpos.ne', hKpos.ne']
      rw [hSplit]
      calc
        ‖p K - p₀‖ ^ r * ‖Q.eval (p K)‖ * ‖K - K₀‖ ^ (r - 1)
            = (‖p K - p₀‖ ^ r * ‖Q.eval (p K)‖) * ‖K - K₀‖ ^ (r - 1) := by ring
        _ = (‖K - K₀‖ * ‖sys.openNum.eval (p K)‖) * ‖K - K₀‖ ^ (r - 1) := by rw [hNormEq]
        _ = ‖K - K₀‖ * ‖K - K₀‖ ^ (r - 1) * ‖sys.openNum.eval (p K)‖ := by ring
    have hcLe : c ≤ ‖sys.openNum.eval (p K)‖ / ‖Q.eval (p K)‖ :=
      div_le_div₀ (by positivity) hNK hQpos hQKle
    rw [hRatioEq]
    calc
      c / ‖K - K₀‖ ≤ (‖sys.openNum.eval (p K)‖ / ‖Q.eval (p K)‖) / ‖K - K₀‖ :=
        div_le_div_of_nonneg_right hcLe hKpos.le
      _ ≤ (‖sys.openNum.eval (p K)‖ / ‖Q.eval (p K)‖) / ‖K - K₀‖ ^ (r - 1) :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hKpos _) hKpowLe
  rw [Filter.tendsto_atTop]
  intro b
  let B : ℝ := max b 1
  let M : ℝ := B ^ r
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hMpos : 0 < M := pow_pos hBpos r
  have hSmall : ∀ᶠ K in 𝓝[≠] K₀, K ∈ Metric.ball K₀ (c / M) :=
    (Filter.eventually_iff.mpr (Metric.ball_mem_nhds K₀ (div_pos hcPos hMpos))).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hKne, hPowLower, hSmall] with K hK hLow hBall
  have hKpos : 0 < ‖K - K₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hK)
  have hKlt : ‖K - K₀‖ < c / M := by simpa [Metric.mem_ball, Complex.dist_eq] using hBall
  have hKM : ‖K - K₀‖ * M < c := (lt_div_iff₀ hMpos).mp hKlt
  have hMle : B ^ r ≤ ‖(p K - p₀) / (K - K₀)‖ ^ r := by
    have h1 : M ≤ c / ‖K - K₀‖ := (le_div_iff₀ hKpos).mpr (by linarith)
    exact h1.trans hLow
  have hBle : B ≤ ‖(p K - p₀) / (K - K₀)‖ :=
    le_of_pow_le_pow_left₀ (by lia) (norm_nonneg _) hMle
  exact (le_max_left b 1).trans hBle

/-! ### 3. Section III Numerical Case Study (`G(s) = 4s / ((s + 4)((s + 1)^2 + 4))`) -/

/-- Open-loop plant of the Section III numerical case study:
`G(s) = 4s / ((s + 4)((s + 1)^2 + 4)) = 4s / (s^3 + 6s^2 + 13s + 20)`. -/
noncomputable def caseStudyPlant : FeedbackPlant where
  openNum := 4 * X
  openDen := (X + 4) * ((X + 1) ^ 2 + 4)

@[simp]
theorem caseStudyPlant_def :
    caseStudyPlant = ⟨4 * X, (X + 4) * ((X + 1) ^ 2 + 4)⟩ :=
  rfl

/-- Exact pole tuple `(-4, -1 + 2i, -1 - 2i)` of `caseStudyPlant` at `K = 0`. -/
noncomputable def caseStudyPoles0 : Fin 3 → ℂ
  | 0 => -4
  | 1 => -1 + 2 * I
  | 2 => -1 - 2 * I

/-- Distinctness of the three open-loop poles `(-4, -1 + 2i, -1 - 2i)` of `caseStudyPlant`. -/
theorem caseStudyPoles0_injective : Function.Injective caseStudyPoles0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [caseStudyPoles0] at hij ⊢
  all_goals exact False.elim (by
    rw [Complex.ext_iff] at hij
    norm_num at hij)

/-- Exact monic linear factorization of `caseStudyPlant.charPoly 0`. -/
theorem caseStudyPlant_charPoly_zero :
    caseStudyPlant.charPoly 0 = ∏ h : Fin 3, (X - C (caseStudyPoles0 h)) := by
  rw [FeedbackPlant.charPoly_zero, Fin.prod_univ_three]
  simp only [caseStudyPlant_def, caseStudyPoles0]
  have hQuad : (X - C (-1 + 2 * I)) * (X - C (-1 - 2 * I)) = (X + 1) ^ 2 + 4 := by
    have h1 : (-1 + 2 * I) + (-1 - 2 * I) = (-2 : ℂ) := by ring
    have h2 : (-1 + 2 * I) * (-1 - 2 * I) = (5 : ℂ) := by
      calc
        (-1 + 2 * I) * (-1 - 2 * I) = 1 - 4 * I ^ 2 := by ring
        _ = 1 - 4 * (-1) := by rw [I_sq]
        _ = 5 := by norm_num
    calc
      (X - C (-1 + 2 * I)) * (X - C (-1 - 2 * I))
          = X ^ 2 - C ((-1 + 2 * I) + (-1 - 2 * I)) * X +
              C ((-1 + 2 * I) * (-1 - 2 * I)) := by
            simp only [map_add, map_mul]
            ring
      _ = X ^ 2 - C (-2 : ℂ) * X + C 5 := by rw [h1, h2]
      _ = (X + 1) ^ 2 + 4 := by
            simp only [map_neg, map_ofNat]
            ring
  rw [mul_assoc, hQuad]
  simp only [map_neg, map_ofNat]
  ring

/-- Exact initial pole velocity `16/13` at pole `p₁ = -4` (`K = 0`) for `caseStudyPlant`. -/
theorem caseStudyPlant_velocity_0_pole1 :
    -coverUpResidue caseStudyPlant.openNum caseStudyPoles0 0 = (16 / 13 : ℂ) := by
  have herase : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  rw [coverUpResidue_def, herase, Finset.prod_pair (by decide)]
  simp only [caseStudyPlant_def, caseStudyPoles0, eval_mul, eval_ofNat, eval_X]
  have h1 : (-4 - (-1 + 2 * I)) * (-4 - (-1 - 2 * I)) = (13 : ℂ) := by
    calc
      (-4 - (-1 + 2 * I)) * (-4 - (-1 - 2 * I)) = (-3) ^ 2 - (2 * I) ^ 2 := by ring
      _ = 9 - 4 * I ^ 2 := by ring
      _ = 9 - 4 * (-1) := by rw [I_sq]
      _ = 13 := by norm_num
  rw [h1]
  ring

/-- Exact initial pole velocity `-8/13 + (1/13)i` at pole `p₂ = -1 + 2i` (`K = 0`) for
`caseStudyPlant`. -/
theorem caseStudyPlant_velocity_0_pole2 :
    -coverUpResidue caseStudyPlant.openNum caseStudyPoles0 1 = -8 / 13 + (1 / 13) * I := by
  have herase : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  rw [coverUpResidue_def, herase, Finset.prod_pair (by decide)]
  simp only [caseStudyPlant_def, caseStudyPoles0, eval_mul, eval_ofNat, eval_X]
  have hden : ((-1 + 2 * I) - (-4)) * ((-1 + 2 * I) - (-1 - 2 * I)) = -8 + 12 * I := by
    calc
      ((-1 + 2 * I) - (-4)) * ((-1 + 2 * I) - (-1 - 2 * I))
          = (3 + 2 * I) * (4 * I) := by ring
      _ = 12 * I + 8 * I ^ 2 := by ring
      _ = 12 * I + 8 * (-1) := by rw [I_sq]
      _ = -8 + 12 * I := by ring
  rw [hden]
  have hne : (-8 + 12 * I : ℂ) ≠ 0 := by
    intro h
    rw [Complex.ext_iff] at h
    norm_num at h
  rw [← neg_div, div_eq_iff hne]
  calc
    -(4 * (-1 + 2 * I))
        = (-8 / 13 + (1 / 13) * I) * (-8 + 12 * I) - (12 / 13 : ℂ) * (I ^ 2 + 1) := by ring
    _ = (-8 / 13 + (1 / 13) * I) * (-8 + 12 * I) := by rw [I_sq]; ring

/-- Exact initial pole velocity `-8/13 - (1/13)i` at pole `p₃ = -1 - 2i` (`K = 0`) for
`caseStudyPlant`. -/
theorem caseStudyPlant_velocity_0_pole3 :
    -coverUpResidue caseStudyPlant.openNum caseStudyPoles0 2 = -8 / 13 - (1 / 13) * I := by
  have herase : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [coverUpResidue_def, herase, Finset.prod_pair (by decide)]
  simp only [caseStudyPlant_def, caseStudyPoles0, eval_mul, eval_ofNat, eval_X]
  have hden : ((-1 - 2 * I) - (-4)) * ((-1 - 2 * I) - (-1 + 2 * I)) = -8 - 12 * I := by
    calc
      ((-1 - 2 * I) - (-4)) * ((-1 - 2 * I) - (-1 + 2 * I))
          = (3 - 2 * I) * (-4 * I) := by ring
      _ = -12 * I + 8 * I ^ 2 := by ring
      _ = -12 * I + 8 * (-1) := by rw [I_sq]
      _ = -8 - 12 * I := by ring
  rw [hden]
  have hne : (-8 - 12 * I : ℂ) ≠ 0 := by
    intro h
    rw [Complex.ext_iff] at h
    norm_num at h
  rw [← neg_div, div_eq_iff hne]
  calc
    -(4 * (-1 - 2 * I))
        = (-8 / 13 - (1 / 13) * I) * (-8 - 12 * I) - (12 / 13 : ℂ) * (I ^ 2 + 1) := by ring
    _ = (-8 / 13 - (1 / 13) * I) * (-8 - 12 * I) := by rw [I_sq]; ring

/-- Exact closed-loop characteristic polynomial `s^3 + 6s^2 + 21s + 20` of `caseStudyPlant`
at gain `K = 2`. -/
theorem caseStudyPlant_charPoly_two :
    caseStudyPlant.charPoly 2 = X ^ 3 + 6 * X ^ 2 + 21 * X + 20 := by
  simp only [FeedbackPlant.charPoly_def, caseStudyPlant_def, map_ofNat]
  ring

/-! ### 4. Compiling Source Discrepancy Counterexamples -/

/-- Counterexample showing that the monic cover-up residue formula requires the closed-loop
characteristic polynomial `Δ(s, K)` to be monic: for `D(s) = (s + 1)(s + 2)`, `N(s) = s^2`,
and `K₀ = 1`, `Δ(s, 1) = 2s^2 + 3s + 2` has simple roots `p₀ ≠ p₁` and leading coefficient
`2 ≠ 1`, so the true pole velocity `v = -coverUpResidue N p 0 / 2` differs from
`-coverUpResidue N p 0`. -/
theorem errata_theorem1_nonmonic_counterexample :
    ∃ (sys : FeedbackPlant) (K₀ : ℂ) (p : Fin 2 → ℂ) (branch : ℂ → ℂ) (v : ℂ),
      Function.Injective p ∧
      sys.charPoly K₀ = 2 * ∏ h : Fin 2, (X - C (p h)) ∧
      branch K₀ = p 0 ∧
      HasPoleSensitivity sys.charPoly K₀ branch v ∧
      v = -coverUpResidue sys.openNum p 0 / 2 ∧
      v ≠ -coverUpResidue sys.openNum p 0 := by
  let sys : FeedbackPlant := ⟨X ^ 2, (X + 1) * (X + 2)⟩
  let s₇ : ℂ := ((Real.sqrt 7 : ℝ) : ℂ) * I
  let r₀ : ℂ := (-3 + s₇) / 4
  let r₁ : ℂ := (-3 - s₇) / 4
  let p : Fin 2 → ℂ := ![r₀, r₁]
  have hReal7 : (Real.sqrt 7 : ℝ) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs₇ : s₇ ^ 2 = -7 := by
    calc
      s₇ ^ 2 = (((Real.sqrt 7 : ℝ) ^ 2 : ℝ) : ℂ) * I ^ 2 := by
        dsimp [s₇]
        push_cast
        ring
      _ = (7 : ℂ) * (-1) := by rw [hReal7, I_sq]; norm_num
      _ = -7 := by ring
  have hs₇Ne : s₇ ≠ 0 := by
    intro h0
    rw [h0] at hs₇
    norm_num at hs₇
  have hrNe : r₀ ≠ r₁ := by
    intro hEq
    have hDiff : r₀ - r₁ = 0 := sub_eq_zero.mpr hEq
    have hCalc : r₀ - r₁ = s₇ / 2 := by
      dsimp [r₀, r₁]
      ring
    rw [hCalc] at hDiff
    exact hs₇Ne (div_eq_zero_iff.mp hDiff |>.resolve_right (by norm_num))
  have hpInj : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hrNe hij)
    · exact False.elim (hrNe hij.symm)
    · rfl
  have hFact : sys.charPoly 1 = 2 * ∏ h : Fin 2, (X - C (p h)) := by
    rw [Fin.prod_univ_two]
    simp only [sys, FeedbackPlant.charPoly_def, p, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hSum : r₀ + r₁ = -3 / 2 := by dsimp [r₀, r₁]; ring
    have hProd : r₀ * r₁ = 1 := by
      calc
        r₀ * r₁ = (9 - s₇ ^ 2) / 16 := by dsimp [r₀, r₁]; ring
        _ = (9 - (-7)) / 16 := by rw [hs₇]
        _ = 1 := by norm_num
    have hQuad : C (2 : ℂ) * ((X - C r₀) * (X - C r₁)) =
        C (2 : ℂ) * X ^ 2 - C (2 * (r₀ + r₁)) * X + C (2 * (r₀ * r₁)) := by
      simp only [map_add, map_mul]
      ring
    rw [show (2 : ℂ[X]) = C 2 from (map_ofNat C 2).symm, hQuad, hSum, hProd]
    have hNeg3 : (2 * (-3 / 2 : ℂ)) = -3 := by norm_num
    have hTwo1 : (2 * (1 : ℂ)) = 2 := by norm_num
    rw [hNeg3, hTwo1]
    simp only [map_neg, map_ofNat, map_one]
    ring
  have hRoot0 : (sys.charPoly 1).eval (p 0) = 0 := by
    rw [hFact, Fin.prod_univ_two]
    simp
  have hFactC : sys.charPoly 1 = C 2 * ∏ h : Fin 2, (X - C (p h)) := by
    rw [hFact, map_ofNat]
  have hDerivNe0 : (sys.charPoly 1).derivative.eval (p 0) ≠ 0 := by
    rw [hFactC, derivative_C_mul, eval_mul, eval_C, derivative_prod_X_sub_eval]
    exact mul_ne_zero (by norm_num) (prod_erase_ne_zero hpInj 0)
  obtain ⟨branch, hBr0, hSens⟩ := exists_simplePoleBranch_closedLoop sys 1 (p 0) hRoot0 hDerivNe0
  have hv : (-simplePoleResidue sys.openNum (sys.charPoly 1) (p 0)) =
      -coverUpResidue sys.openNum p 0 / 2 := by
    rw [hFactC, simplePoleResidue_eq_coverUpResidue_div]
    ring
  have hCoverNe : coverUpResidue sys.openNum p 0 ≠ 0 := by
    rw [coverUpResidue_def]
    refine div_ne_zero ?_ (prod_erase_ne_zero hpInj 0)
    simp only [sys, p, Matrix.cons_val_zero, eval_pow, eval_X]
    refine pow_ne_zero 2 ?_
    intro hr0
    have hEv := hRoot0
    simp only [p, Matrix.cons_val_zero] at hEv
    rw [hr0] at hEv
    simp only [sys, FeedbackPlant.charPoly_eval, eval_mul, eval_add, eval_X, eval_one, eval_ofNat,
      eval_pow] at hEv
    norm_num at hEv
  have hNe : -simplePoleResidue sys.openNum (sys.charPoly 1) (p 0) ≠
      -coverUpResidue sys.openNum p 0 := by
    rw [hv]
    intro hEq
    apply hCoverNe
    have hDiff : (-coverUpResidue sys.openNum p 0 / 2) - (-coverUpResidue sys.openNum p 0) = 0 :=
      sub_eq_zero.mpr hEq
    have hId : coverUpResidue sys.openNum p 0 =
        2 * ((-coverUpResidue sys.openNum p 0 / 2) - (-coverUpResidue sys.openNum p 0)) := by
      ring
    rw [hId, hDiff, mul_zero]
  exact ⟨sys, 1, p, branch, -simplePoleResidue sys.openNum (sys.charPoly 1) (p 0),
    hpInj, hFact, hBr0, hSens, hv, hNe⟩

/-- Counterexample to the signed balanced-product identity
`∏_{p_h = p_j} dp_h = (-1)^{r-1} |dp_j|^r` and `|dp_j|^r / dK = -\bar{k}_{j, r}` in the proof
of the multiple-pole property: for `G(s) = 1 / s^2` (`p_1 = 0`, `r_1 = 2`) and any positive
increment `dK > 0`, the two roots `s₁, s₂` of `s^2 + dK = 0` satisfy
`s₁ * s₂ = dK ≠ -|s₁|^2` and `|s₁|^2 / dK = 1 ≠ -1 = -\bar{k}_{1, 2}`. -/
theorem errata_property1_prod_sign_counterexample :
    ∃ (sys : FeedbackPlant) (p₀ : ℂ) (otherPoles : Fin 0 → ℂ),
      sys.charPoly 0 = (X - C p₀) ^ 2 * ∏ h : Fin 0, (X - C (otherPoles h)) ∧
      multiplePoleResidue sys.openNum p₀ otherPoles = 1 ∧
      ∀ dK : ℝ, 0 < dK →
        let s₁ : ℂ := ((Real.sqrt dK : ℝ) : ℂ) * I
        let s₂ : ℂ := -((Real.sqrt dK : ℝ) : ℂ) * I
        (sys.charPoly (dK : ℂ)).eval s₁ = 0 ∧
        (sys.charPoly (dK : ℂ)).eval s₂ = 0 ∧
        (s₁ - p₀) * (s₂ - p₀) = (dK : ℂ) ∧
        (s₁ - p₀) * (s₂ - p₀) ≠ (-1 : ℂ) ^ (2 - 1) * ((‖s₁ - p₀‖ ^ 2 : ℝ) : ℂ) ∧
        (‖s₁ - p₀‖ ^ 2) / dK ≠ -(multiplePoleResidue sys.openNum p₀ otherPoles).re := by
  let sys : FeedbackPlant := ⟨1, X ^ 2⟩
  let otherPoles : Fin 0 → ℂ := Fin.elim0
  refine ⟨sys, 0, otherPoles, ?_, ?_, ?_⟩
  · simp [sys]
  · simp [sys, multiplePoleResidue_def]
  · intro dK hdK s₁ s₂
    have hRealSq : (Real.sqrt dK : ℝ) ^ 2 = dK := Real.sq_sqrt hdK.le
    have hSq : (((Real.sqrt dK : ℝ) : ℂ) ^ 2) = (dK : ℂ) := by
      exact_mod_cast hRealSq
    have hNorm : ‖s₁ - 0‖ = Real.sqrt dK := by
      have h1 : s₁ - 0 = ((Real.sqrt dK : ℝ) : ℂ) * I := by
        dsimp [s₁]
        ring
      rw [h1, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg dK)]
    have hSqNorm : ‖s₁ - 0‖ ^ 2 = dK := by
      rw [hNorm, Real.sq_sqrt hdK.le]
    have hProd : (s₁ - 0) * (s₂ - 0) = (dK : ℂ) := by
      calc
        (s₁ - 0) * (s₂ - 0) = -(((Real.sqrt dK : ℝ) : ℂ) ^ 2 * I ^ 2) := by
          dsimp [s₁, s₂]
          ring
        _ = -((dK : ℂ) * (-1)) := by rw [hSq, I_sq]
        _ = (dK : ℂ) := by ring
    refine ⟨?_, ?_, hProd, ?_, ?_⟩
    · simp only [sys, FeedbackPlant.charPoly_eval, eval_pow, eval_X, eval_one, mul_one]
      calc
        s₁ ^ 2 + (dK : ℂ) = (((Real.sqrt dK : ℝ) : ℂ) ^ 2) * I ^ 2 + (dK : ℂ) := by
          dsimp [s₁]
          ring
        _ = (dK : ℂ) * (-1) + (dK : ℂ) := by rw [hSq, I_sq]
        _ = 0 := by ring
    · simp only [sys, FeedbackPlant.charPoly_eval, eval_pow, eval_X, eval_one, mul_one]
      calc
        s₂ ^ 2 + (dK : ℂ) = (((Real.sqrt dK : ℝ) : ℂ) ^ 2) * I ^ 2 + (dK : ℂ) := by
          dsimp [s₂]
          ring
        _ = (dK : ℂ) * (-1) + (dK : ℂ) := by rw [hSq, I_sq]
        _ = 0 := by ring
    · rw [hProd, hSqNorm]
      intro hEq
      have hre := congrArg Complex.re hEq
      norm_num at hre
      linarith
    · rw [hSqNorm, div_self hdK.ne']
      simp [sys, multiplePoleResidue_def]
      norm_num

end Papers.arxiv_2410_16518.PoleSensitivity
