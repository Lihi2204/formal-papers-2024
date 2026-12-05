module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "Lorentzian
   anti-de Sitter plane", arXiv:2407.07172v1, https://arxiv.org/abs/2407.07172v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Papers.arxiv_2407_07172.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Reachable Sets, Causal Diamonds, Compactness, and Erratum 2

Formalization of Sections 1.9–1.10 and 2.9–2.10 of A. Z. Ali and Yu. L. Sachkov,
"Lorentzian anti-de Sitter plane" (`arXiv:2407.07172v1`, Russian original), together with
counterexamples and sharp repairs for the translation-invariance and arrival-time discrepancies
in §§1.10 and 2.10 (Erratum 2). All results are proved under standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2407_07172.reachableSet0`, `reachableSet0Pos`, `reachableSet0Neg`
* `Papers.arxiv_2407_07172.constControlCurve`, `hasDerivAt_constControlCurve`,
  `isFutureCausalCurveOn_constControlCurve`, `isAdmissibleControlOn_constControlCurve`
* `Papers.arxiv_2407_07172.constControlParam`, `bijOn_reachableSet0Pos`, `bijOn_reachableSet0Neg`
* `Papers.arxiv_2407_07172.monotoneOn_sub_arctan_sinh_of_isLipFutureCausalCurveOn`,
  `monotoneOn_add_arctan_sinh_of_isLipFutureCausalCurveOn`
* `Papers.arxiv_2407_07172.reachableSet`, `pastReachableSet`,
  `optimalExistenceSet`, `strictOptimalRegion`
* `Papers.arxiv_2407_07172.lipCausalLe_iff_abs_arctan_sinh_sub_le`,
  `causalLe_iff_lipCausalLe`, `lipCausalLe_zero_iff_mem_reachableSet0`,
  `mem_reachableSet_iff_lipCausalLe`, `reachableSet_inter_pastReachableSet_eq_lipCausalSegment`
* `Papers.arxiv_2407_07172.isCompact_lipCausalSegment_of_lt`,
  `isCompact_lipCausalSegment_zero_of_lt`, `not_isCompact_lipCausalSegment_zero_pi`
* `Papers.arxiv_2407_07172.paperConstPhi`, `paperReachableSet`, `paperOptimalSet`,
  `erratum_constControl_translation`, `erratum_paperReachableSet_counterexample`,
  `erratum_paperOptimalSet_omits_conj_and_shifted`, `erratum_sup_final_time_unnormalized`,
  `arrival_time_le_of_compact_diamond`, `sup_final_time_lt_top_of_lower_bound`

## Source correspondence

* `variantAli.tex`:
  - §§1.9, 2.9 (`L301–307, L1383–1445`): `reachableSet0`, `constControlCurve`,
    `bijOn_reachableSet0Pos`, `bijOn_reachableSet0Neg`,
    `monotoneOn_sub_arctan_sinh_of_isLipFutureCausalCurveOn`,
    `monotoneOn_add_arctan_sinh_of_isLipFutureCausalCurveOn`,
    `lipCausalLe_zero_iff_mem_reachableSet0`.
  - §§1.10, 2.10 (`L308–314, L1446–1494`): `reachableSet`, `pastReachableSet`,
    `optimalExistenceSet`, `strictOptimalRegion`, `isCompact_lipCausalSegment_of_lt`,
    `not_isCompact_lipCausalSegment_zero_pi`, and Erratum 2 counterexamples/repairs.

## Formalization Notes

In §§1.10 and 2.10 (`variantAli.tex` `L310–313, L1448–1492`), the source text erroneously treats
the `θ`-coordinate as translation-invariant (writing `φ(t) = (u₁ / u₂) arctan(sinh(u₂ t)) + φ₀`
and `|θ - θ₀|` in `V_{q₀}` and `B_{q₀}`), omits the conjugate point `(-θ₀, φ₀ + π)` from `B_{q₀}`,
and claims `sup t₁ < ∞` without normalizing `u₁` (and with a typo `θ̇ = u₁ / cosh θ`). This module
proves explicit counterexamples (`erratum_constControl_translation`,
`erratum_paperReachableSet_counterexample`, `erratum_paperOptimalSet_omits_conj_and_shifted`,
`erratum_sup_final_time_unnormalized`) and establishes the sharp repaired statements.
-/

public section

open Filter Manifold MeasureTheory Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace Papers.arxiv_2407_07172

/-! ### 0. Auxiliary Calculus and Bounds for `arctan ∘ sinh` -/

private theorem hasDerivAt_arctan_sinh (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.arctan (Real.sinh x)) (Real.cosh θ)⁻¹ θ := by
  have h : HasDerivAt (fun x : ℝ ↦ Real.arctan (Real.sinh x))
      (1 / (1 + Real.sinh θ ^ 2) * Real.cosh θ) θ :=
    (Real.hasDerivAt_arctan (Real.sinh θ)).comp θ (Real.hasDerivAt_sinh θ)
  convert h using 1
  have hch : Real.cosh θ ≠ 0 := (Real.cosh_pos θ).ne'
  have hsq : 1 + Real.sinh θ ^ 2 = Real.cosh θ ^ 2 := (Real.cosh_sq' θ).symm
  rw [hsq]
  field_simp [hch]

private theorem contDiff_arctan_sinh : ContDiff ℝ ∞ (fun θ : ℝ ↦ Real.arctan (Real.sinh θ)) :=
  Real.contDiff_arctan.comp Real.contDiff_sinh

private theorem strictMono_arctan_sinh : StrictMono (fun θ : ℝ ↦ Real.arctan (Real.sinh θ)) :=
  Real.arctan_strictMono.comp Real.sinh_strictMono

private theorem arctan_sinh_neg (θ : ℝ) :
    Real.arctan (Real.sinh (-θ)) = -Real.arctan (Real.sinh θ) := by
  rw [Real.sinh_neg, Real.arctan_neg]

private theorem arctan_sinh_abs (θ : ℝ) :
    Real.arctan (Real.sinh |θ|) = |Real.arctan (Real.sinh θ)| := by
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg]
    have h0 : Real.arctan (Real.sinh 0) ≤ Real.arctan (Real.sinh θ) :=
      strictMono_arctan_sinh.monotone h
    simpa only [Real.sinh_zero, Real.arctan_zero] using h0
  · rw [abs_of_nonpos h, arctan_sinh_neg, abs_of_nonpos]
    have h0 : Real.arctan (Real.sinh θ) ≤ Real.arctan (Real.sinh 0) :=
      strictMono_arctan_sinh.monotone h
    simpa only [Real.sinh_zero, Real.arctan_zero] using h0

private theorem abs_arctan_sinh_lt_pi_div_two (θ : ℝ) :
    |Real.arctan (Real.sinh θ)| < Real.pi / 2 :=
  abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

private theorem abs_le_arsinh_tan_of_abs_arctan_sinh_le {θ M : ℝ}
    (hM0 : 0 ≤ M) (hM : M < Real.pi / 2)
    (hθ : |Real.arctan (Real.sinh θ)| ≤ M) :
    |θ| ≤ Real.arsinh (Real.tan M) := by
  rw [← arctan_sinh_abs] at hθ
  have h0 : 0 ≤ Real.arctan (Real.sinh |θ|) := by
    have := strictMono_arctan_sinh.monotone (abs_nonneg θ)
    simpa only [Real.sinh_zero, Real.arctan_zero] using this
  have htan : Real.tan (Real.arctan (Real.sinh |θ|)) ≤ Real.tan M := by
    refine Real.strictMonoOn_tan.monotoneOn ?_ ?_ hθ
    · exact ⟨by linarith [Real.pi_pos], Real.arctan_lt_pi_div_two _⟩
    · exact ⟨by linarith [Real.pi_pos], hM⟩
  rw [Real.tan_arctan] at htan
  exact Real.sinh_strictMono.le_iff_le.mp (by rwa [Real.sinh_arsinh])

private theorem arctan_sinh_two_lt_two_mul_arctan_sinh_one :
    Real.arctan (Real.sinh 2) < 2 * Real.arctan (Real.sinh 1) := by
  have he : (5 : ℝ) / 2 < Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hinv : Real.exp (-1) < 2 / 5 := by
    rw [Real.exp_neg, inv_lt_comm₀ he_pos (by positivity)]
    linarith
  have hsh1 : (1 : ℝ) < Real.sinh 1 := by
    rw [Real.sinh_eq]
    linarith
  have hat1 : Real.pi / 4 < Real.arctan (Real.sinh 1) := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono hsh1
  have hat2 : Real.arctan (Real.sinh 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  linarith

/-! ### 1. Constant-Control Trajectories and Reachable Set from the Origin -/

/-- The reachable set `V = {(θ, φ) | arctan(sinh |θ|) ≤ φ}` from the origin `(0, 0)`. -/
def reachableSet0 : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | Real.arctan (Real.sinh |q.1|) ≤ q.2}

theorem reachableSet0_def :
    reachableSet0 = {q : ℝ × ℝ | Real.arctan (Real.sinh |q.1|) ≤ q.2} := by rfl

@[simp]
theorem mem_reachableSet0_iff (q : ℝ × ℝ) :
    q ∈ reachableSet0 ↔ Real.arctan (Real.sinh |q.1|) ≤ q.2 := by rfl

/-- Positive half `V₊ = V ∩ {θ > 0}` of the reachable set from the origin. -/
def reachableSet0Pos : Set (ℝ × ℝ) :=
  reachableSet0 ∩ {q : ℝ × ℝ | 0 < q.1}

theorem reachableSet0Pos_def :
    reachableSet0Pos = reachableSet0 ∩ {q : ℝ × ℝ | 0 < q.1} := by rfl

@[simp]
theorem mem_reachableSet0Pos_iff (q : ℝ × ℝ) :
    q ∈ reachableSet0Pos ↔ Real.arctan (Real.sinh |q.1|) ≤ q.2 ∧ 0 < q.1 := by rfl

/-- Negative half `V₋ = V ∩ {θ < 0}` of the reachable set from the origin. -/
def reachableSet0Neg : Set (ℝ × ℝ) :=
  reachableSet0 ∩ {q : ℝ × ℝ | q.1 < 0}

theorem reachableSet0Neg_def :
    reachableSet0Neg = reachableSet0 ∩ {q : ℝ × ℝ | q.1 < 0} := by rfl

@[simp]
theorem mem_reachableSet0Neg_iff (q : ℝ × ℝ) :
    q ∈ reachableSet0Neg ↔ Real.arctan (Real.sinh |q.1|) ≤ q.2 ∧ q.1 < 0 := by rfl

/-- Explicit constant-control trajectory starting at `q₀ = (θ₀, φ₀)` with constant control
`u = (u₁, u₂)`. -/
def constControlCurve (q₀ u : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  if u.2 = 0 then (q₀.1, q₀.2 + (u.1 / Real.cosh q₀.1) * t)
  else (q₀.1 + u.2 * t,
    q₀.2 + (u.1 / u.2) *
      (Real.arctan (Real.sinh (q₀.1 + u.2 * t)) - Real.arctan (Real.sinh q₀.1)))

theorem constControlCurve_def (q₀ u : ℝ × ℝ) :
    constControlCurve q₀ u = fun t ↦
      if u.2 = 0 then (q₀.1, q₀.2 + (u.1 / Real.cosh q₀.1) * t)
      else (q₀.1 + u.2 * t,
        q₀.2 + (u.1 / u.2) *
          (Real.arctan (Real.sinh (q₀.1 + u.2 * t)) - Real.arctan (Real.sinh q₀.1))) := by rfl

theorem constControlCurve_of_eq_zero {q₀ u : ℝ × ℝ} (hu : u.2 = 0) (t : ℝ) :
    constControlCurve q₀ u t = (q₀.1, q₀.2 + (u.1 / Real.cosh q₀.1) * t) := by
  rw [constControlCurve_def]
  dsimp only
  split_ifs
  rfl

theorem constControlCurve_of_ne_zero {q₀ u : ℝ × ℝ} (hu : u.2 ≠ 0) (t : ℝ) :
    constControlCurve q₀ u t =
      (q₀.1 + u.2 * t,
        q₀.2 + (u.1 / u.2) *
          (Real.arctan (Real.sinh (q₀.1 + u.2 * t)) - Real.arctan (Real.sinh q₀.1))) := by
  rw [constControlCurve_def]
  dsimp only
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hu

@[simp]
theorem constControlCurve_at_zero (q₀ u : ℝ × ℝ) :
    constControlCurve q₀ u 0 = q₀ := by
  by_cases hu : u.2 = 0
  · rw [constControlCurve_of_eq_zero hu]; simp
  · rw [constControlCurve_of_ne_zero hu]; simp

/-- Smoothness (`C^∞`) of every constant-control trajectory. -/
theorem contDiff_constControlCurve (q₀ u : ℝ × ℝ) :
    ContDiff ℝ ∞ (constControlCurve q₀ u) := by
  by_cases hu : u.2 = 0
  · have hfun : constControlCurve q₀ u =
        fun t ↦ (q₀.1, q₀.2 + (u.1 / Real.cosh q₀.1) * t) :=
      funext (constControlCurve_of_eq_zero hu)
    rw [hfun]
    exact contDiff_const.prodMk (contDiff_const.add (contDiff_const.mul contDiff_id))
  · have hfun : constControlCurve q₀ u = fun t ↦
        (q₀.1 + u.2 * t,
          q₀.2 + (u.1 / u.2) *
            (Real.arctan (Real.sinh (q₀.1 + u.2 * t)) - Real.arctan (Real.sinh q₀.1))) :=
      funext (constControlCurve_of_ne_zero hu)
    rw [hfun]
    have hlin : ContDiff ℝ ∞ (fun t : ℝ ↦ q₀.1 + u.2 * t) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    exact hlin.prodMk
      (contDiff_const.add
        (contDiff_const.mul ((contDiff_arctan_sinh.comp hlin).sub contDiff_const)))

/-- Every constant-control curve solves the controlled ODE `q̇ = controlField u q`. -/
theorem hasDerivAt_constControlCurve (q₀ u : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (constControlCurve q₀ u) (controlField u (constControlCurve q₀ u t)) t := by
  by_cases hu : u.2 = 0
  · have hfun : constControlCurve q₀ u =
        fun s ↦ (q₀.1, q₀.2 + (u.1 / Real.cosh q₀.1) * s) :=
      funext (constControlCurve_of_eq_zero hu)
    rw [hfun, controlField_apply, hu]
    have h1 : HasDerivAt (fun _ : ℝ ↦ q₀.1) 0 t := hasDerivAt_const t q₀.1
    have h2 : HasDerivAt (fun s : ℝ ↦ q₀.2 + (u.1 / Real.cosh q₀.1) * s)
        (u.1 / Real.cosh q₀.1) t := by
      simpa only [mul_one] using
        ((hasDerivAt_id' t).const_mul (u.1 / Real.cosh q₀.1)).const_add q₀.2
    exact h1.prodMk h2
  · have hfun : constControlCurve q₀ u = fun s ↦
        (q₀.1 + u.2 * s,
          q₀.2 + (u.1 / u.2) *
            (Real.arctan (Real.sinh (q₀.1 + u.2 * s)) - Real.arctan (Real.sinh q₀.1))) :=
      funext (constControlCurve_of_ne_zero hu)
    rw [hfun, controlField_apply]
    have h1 : HasDerivAt (fun s : ℝ ↦ q₀.1 + u.2 * s) u.2 t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul u.2).const_add q₀.1
    have hcomp : HasDerivAt (fun s : ℝ ↦ Real.arctan (Real.sinh (q₀.1 + u.2 * s)))
        ((Real.cosh (q₀.1 + u.2 * t))⁻¹ * u.2) t := by
      exact HasDerivAt.comp t (hasDerivAt_arctan_sinh (q₀.1 + u.2 * t)) h1
    have h2 : HasDerivAt (fun s : ℝ ↦
        q₀.2 + (u.1 / u.2) *
          (Real.arctan (Real.sinh (q₀.1 + u.2 * s)) - Real.arctan (Real.sinh q₀.1)))
        (u.1 / Real.cosh (q₀.1 + u.2 * t)) t := by
      have hraw :=
        ((hcomp.sub_const (Real.arctan (Real.sinh q₀.1))).const_mul (u.1 / u.2)).const_add q₀.2
      convert hraw using 1
      field_simp [hu, (Real.cosh_pos (q₀.1 + u.2 * t)).ne']
    exact h1.prodMk h2

/-- A constant-control trajectory with `u ∈ controlSet` is an admissible control trajectory on
every nondegenerate compact interval `[a, b]`. -/
theorem isAdmissibleControlOn_constControlCurve {q₀ u : ℝ × ℝ} {a b : ℝ}
    (hu : u ∈ controlSet) (hab : a < b) :
    IsAdmissibleControlOn (constControlCurve q₀ u) (fun _ ↦ u) a b := by
  refine (isAdmissibleControlOn_iff _ _ _ _).mpr ⟨hab, ?_, ?_⟩
  · have hmd : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (constControlCurve q₀ u) (Icc a b) :=
      ((contDiff_constControlCurve q₀ u).of_le (by simp)).contMDiff.contMDiffOn
    exact hmd.isLocalLipschitzCurveOn (convex_Icc a b)
  · exact Filter.Eventually.of_forall fun t ↦ ⟨hasDerivAt_constControlCurve q₀ u t, hu⟩

/-- A constant-control trajectory with `u ∈ controlSet` is a smooth future-pointing causal curve
on every nondegenerate compact interval `[a, b]`. -/
theorem isFutureCausalCurveOn_constControlCurve {q₀ u : ℝ × ℝ} {a b : ℝ}
    (hu : u ∈ controlSet) (hab : a < b) :
    IsFutureCausalCurveOn adsTimeOrientation (constControlCurve q₀ u) a b := by
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (constControlCurve q₀ u) :=
    (contDiff_constControlCurve q₀ u).contMDiff
  refine .of_contMDiffOn hab hsm.contMDiffOn fun t ht ↦ ?_
  have hvel : curveVelocityWithin 𝓘(ℝ, ℝ × ℝ) (constControlCurve q₀ u) (Icc a b) t =
      curveVelocity 𝓘(ℝ, ℝ × ℝ) (constControlCurve q₀ u) t := by
    rw [← curveVelocityWithin_univ]
    exact curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hab t ht)
      (hsm.mdifferentiable (by simp) t).mdifferentiableWithinAt
  rw [hvel, isFutureCausalVector_controlField_iff]
  refine ⟨u, hu, ?_⟩
  rw [NormedSpace.fromTangentSpace_apply, curveVelocity_eq_deriv,
    (hasDerivAt_constControlCurve q₀ u t).deriv]

/-- Parametrization `(s, u) ↦ (s, u arctan(sinh s))` of `V₊` and `V₋` by constant-control
trajectories with `u₂ = ±1`. -/
def constControlParam (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 * Real.arctan (Real.sinh p.1))

theorem constControlParam_def :
    constControlParam = fun p : ℝ × ℝ ↦ (p.1, p.2 * Real.arctan (Real.sinh p.1)) := by rfl

@[simp]
theorem constControlParam_apply (p : ℝ × ℝ) :
    constControlParam p = (p.1, p.2 * Real.arctan (Real.sinh p.1)) := by rfl

/-- Constant-control trajectory from `(0, 0)` with `u₂ = 1` recovers `constControlParam`. -/
theorem constControlCurve_zero_pos_eq_param (s u : ℝ) :
    constControlCurve (0, 0) (u, 1) s = constControlParam (s, u) := by
  rw [constControlCurve_of_ne_zero one_ne_zero, constControlParam_apply]
  simp

/-- Constant-control trajectory from `(0, 0)` with `u₂ = -1` recovers `constControlParam`. -/
theorem constControlCurve_zero_neg_eq_param (s u : ℝ) :
    constControlCurve (0, 0) (-u, -1) (-s) = constControlParam (s, u) := by
  rw [constControlCurve_of_ne_zero (by norm_num : ((-u, (-1 : ℝ)) : ℝ × ℝ).2 ≠ 0),
    constControlParam_apply]
  simp

/-- Bijection between `{(s, u) | s > 0, u ≥ 1}` and `V₊ = V ∩ {θ > 0}`. -/
theorem bijOn_reachableSet0Pos :
    Set.BijOn constControlParam {p : ℝ × ℝ | 0 < p.1 ∧ 1 ≤ p.2} reachableSet0Pos := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, u⟩ ⟨hs, hu⟩
    rw [mem_reachableSet0Pos_iff, constControlParam_apply, abs_of_pos hs]
    have hat_pos : 0 < Real.arctan (Real.sinh s) := by
      have := strictMono_arctan_sinh hs
      simpa only [Real.sinh_zero, Real.arctan_zero] using this
    exact ⟨by nlinarith, hs⟩
  · rintro ⟨s₁, u₁⟩ ⟨hs₁, _⟩ ⟨s₂, u₂⟩ ⟨_, _⟩ heq
    have hs : s₁ = s₂ := congrArg Prod.fst heq
    subst hs
    have hat_pos : 0 < Real.arctan (Real.sinh s₁) := by
      have := strictMono_arctan_sinh hs₁
      simpa only [Real.sinh_zero, Real.arctan_zero] using this
    have hu : u₁ = u₂ := mul_right_cancel₀ hat_pos.ne' (congrArg Prod.snd heq)
    exact Prod.ext rfl hu
  · rintro ⟨θ, φ⟩ hq
    rw [mem_reachableSet0Pos_iff] at hq
    have hat_pos : 0 < Real.arctan (Real.sinh θ) := by
      have := strictMono_arctan_sinh hq.2
      simpa only [Real.sinh_zero, Real.arctan_zero] using this
    refine ⟨(θ, φ / Real.arctan (Real.sinh θ)), ⟨hq.2, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hat_pos, one_mul]
      simpa only [abs_of_pos hq.2] using hq.1
    · rw [constControlParam_apply, div_mul_cancel₀ _ hat_pos.ne']

/-- Bijection between `{(s, u) | s < 0, u ≤ -1}` and `V₋ = V ∩ {θ < 0}`. -/
theorem bijOn_reachableSet0Neg :
    Set.BijOn constControlParam {p : ℝ × ℝ | p.1 < 0 ∧ p.2 ≤ -1} reachableSet0Neg := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, u⟩ ⟨hs, hu⟩
    rw [mem_reachableSet0Neg_iff, constControlParam_apply, abs_of_neg hs, arctan_sinh_neg]
    have hat_neg : Real.arctan (Real.sinh s) < 0 := by
      have := strictMono_arctan_sinh hs
      simpa only [Real.sinh_zero, Real.arctan_zero] using this
    exact ⟨by nlinarith, hs⟩
  · rintro ⟨s₁, u₁⟩ ⟨hs₁, _⟩ ⟨s₂, u₂⟩ ⟨_, _⟩ heq
    have hs : s₁ = s₂ := congrArg Prod.fst heq
    subst hs
    have hat_neg : Real.arctan (Real.sinh s₁) < 0 := by
      have := strictMono_arctan_sinh hs₁
      simpa only [Real.sinh_zero, Real.arctan_zero] using this
    have hu : u₁ = u₂ := mul_right_cancel₀ hat_neg.ne (congrArg Prod.snd heq)
    exact Prod.ext rfl hu
  · rintro ⟨θ, φ⟩ hq
    rw [mem_reachableSet0Neg_iff] at hq
    have hat_neg : Real.arctan (Real.sinh θ) < 0 := by
      have := strictMono_arctan_sinh hq.2
      simpa only [Real.sinh_zero, Real.arctan_zero] using this
    refine ⟨(θ, φ / Real.arctan (Real.sinh θ)), ⟨hq.2, ?_⟩, ?_⟩
    · rw [div_le_iff_of_neg hat_neg]
      have h1 := hq.1
      rw [abs_of_neg hq.2, arctan_sinh_neg] at h1
      linarith
    · rw [constControlParam_apply, div_mul_cancel₀ _ hat_neg.ne]

/-! ### 2. Barrier 1-Forms and Exact Characterization of Causal Reachability -/

/-- Evaluation of the two barrier 1-forms `dφ ± dθ / cosh θ` on any admissible controlled
vector field is nonnegative. -/
theorem controlField_barrier_nonneg {q u : ℝ × ℝ} (hu : u ∈ controlSet) :
    0 ≤ (controlField u q).2 - (controlField u q).1 / Real.cosh q.1 ∧
      0 ≤ (controlField u q).2 + (controlField u q).1 / Real.cosh q.1 := by
  rw [controlField_apply]
  rw [mem_controlSet_iff_add_sub] at hu
  have hch : 0 < Real.cosh q.1 := Real.cosh_pos q.1
  constructor
  · rw [← sub_div]; exact div_nonneg hu.2.1 hch.le
  · rw [← add_div]; exact div_nonneg hu.1 hch.le

private theorem hasFDerivAt_barrier (s : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 + s * Real.arctan (Real.sinh p.1))
      (ContinuousLinearMap.snd ℝ ℝ ℝ +
        (s * (Real.cosh q.1)⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := by
  have hf1 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.arctan (Real.sinh p.1))
      ((Real.cosh q.1)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (hasDerivAt_arctan_sinh q.1).comp_hasFDerivAt q hasFDerivAt_fst
  convert hasFDerivAt_snd.add (hf1.const_mul s) using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp
  ring

private theorem monotoneOn_barrier_of_isLipFutureCausalCurveOn
    {γ : ℝ → ℝ × ℝ} {a b : ℝ} (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ a b) :
    MonotoneOn (fun t ↦ (γ t).2 + s * Real.arctan (Real.sinh (γ t).1)) (Icc a b) := by
  set F : ℝ × ℝ → ℝ := fun p ↦ p.2 + s * Real.arctan (Real.sinh p.1)
  have hF_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 1 F := by
    have hcd : ContDiff ℝ ∞ F :=
      contDiff_snd.add (contDiff_const.mul (contDiff_arctan_sinh.comp contDiff_fst))
    exact (hcd.of_le (by simp)).contMDiff
  have hae_fc := ((isLipFutureCausalCurveOn_iff adsTimeOrientation γ a b).mp hγ).2.2
  have hae_nonneg : ∀ᵐ τ ∂(volume.restrict (Icc a b)), 0 ≤ deriv (F ∘ γ) τ := by
    filter_upwards [hae_fc] with τ ⟨hmd, hfc⟩
    have hderiv_γ : HasDerivAt γ (deriv γ τ) τ := hmd.differentiableAt.hasDerivAt
    have hderiv_Fγ : HasDerivAt (F ∘ γ)
        ((deriv γ τ).2 + s * (Real.cosh (γ τ).1)⁻¹ * (deriv γ τ).1) τ := by
      have hcomp := (hasFDerivAt_barrier s (γ τ)).comp_hasDerivAt τ hderiv_γ
      convert hcomp using 1
      simp
    rw [hderiv_Fγ.deriv]
    have hvel : NormedSpace.fromTangentSpace (γ τ) (curveVelocity 𝓘(ℝ, ℝ × ℝ) γ τ) =
        deriv γ τ := by
      rw [NormedSpace.fromTangentSpace_apply, curveVelocity_eq_deriv]
    rw [isFutureCausalVector_controlField_iff, hvel] at hfc
    obtain ⟨u, hu, hcf⟩ := hfc
    have hbar := controlField_barrier_nonneg (q := γ τ) hu
    rw [hcf] at hbar
    rcases hs with rfl | rfl
    · simpa only [one_mul, div_eq_mul_inv, mul_comm] using hbar.2
    · have hEq : (deriv γ τ).2 + -1 * (Real.cosh (γ τ).1)⁻¹ * (deriv γ τ).1 =
          (deriv γ τ).2 - (deriv γ τ).1 / Real.cosh (γ τ).1 := by ring
      rw [hEq]
      exact hbar.1
  intro t₁ ht₁ t₂ ht₂ h12
  have hlip_sub : IsLocalLipschitzCurveOn 𝓘(ℝ, ℝ × ℝ) γ (Icc t₁ t₂) :=
    hγ.isLocalLipschitzCurveOn.mono (Icc_subset_Icc ht₁.1 ht₂.2)
  have hftc : ∫ τ in t₁..t₂, deriv (F ∘ γ) τ = F (γ t₂) - F (γ t₁) :=
    hlip_sub.integral_deriv_comp_eq_sub h12 hF_smooth
  have hae_sub : ∀ᵐ τ ∂(volume.restrict (Ioc t₁ t₂)), 0 ≤ deriv (F ∘ γ) τ :=
    ae_mono
      (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₁.1 ht₂.2)) le_rfl)
      hae_nonneg
  have hint_nonneg : 0 ≤ ∫ τ in t₁..t₂, deriv (F ∘ γ) τ := by
    rw [intervalIntegral.integral_of_le h12]
    exact setIntegral_nonneg_of_ae_restrict hae_sub
  linarith

/-- Along any locally Lipschitz future-pointing causal curve, `φ - arctan(sinh θ)` is monotone
nondecreasing. -/
theorem monotoneOn_sub_arctan_sinh_of_isLipFutureCausalCurveOn
    {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ a b) :
    MonotoneOn (fun t ↦ (γ t).2 - Real.arctan (Real.sinh (γ t).1)) (Icc a b) := by
  have h := monotoneOn_barrier_of_isLipFutureCausalCurveOn (-1) (Or.inr rfl) hγ
  convert h using 1
  ext t
  ring

/-- Along any locally Lipschitz future-pointing causal curve, `φ + arctan(sinh θ)` is monotone
nondecreasing. -/
theorem monotoneOn_add_arctan_sinh_of_isLipFutureCausalCurveOn
    {γ : ℝ → ℝ × ℝ} {a b : ℝ} (hγ : IsLipFutureCausalCurveOn adsTimeOrientation γ a b) :
    MonotoneOn (fun t ↦ (γ t).2 + Real.arctan (Real.sinh (γ t).1)) (Icc a b) := by
  have h := monotoneOn_barrier_of_isLipFutureCausalCurveOn 1 (Or.inl rfl) hγ
  convert h using 1
  ext t
  ring

private theorem causalLe_of_abs_arctan_sinh_sub_le {q₀ q₁ : ℝ × ℝ}
    (hineq : |Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q₀.1)| ≤ q₁.2 - q₀.2) :
    CausalLe adsTimeOrientation q₀ q₁ := by
  by_cases hθ : q₁.1 = q₀.1
  · by_cases hφ : q₁.2 = q₀.2
    · rw [Prod.ext hθ hφ]; exact CausalLe.refl _ _
    · have hφ_lt : q₀.2 < q₁.2 := by
        rw [hθ, sub_self, abs_zero] at hineq
        exact lt_of_le_of_ne (by linarith) (Ne.symm hφ)
      let u : ℝ × ℝ := ((q₁.2 - q₀.2) * Real.cosh q₀.1, 0)
      have hu : u ∈ controlSet := by
        rw [mem_controlSet_iff]
        refine ⟨?_, mul_pos (by linarith) (Real.cosh_pos q₀.1)⟩
        change 0 ≤ ((q₁.2 - q₀.2) * Real.cosh q₀.1) ^ 2 - (0 : ℝ) ^ 2
        rw [zero_pow two_ne_zero, sub_zero]
        positivity
      refine (causalLe_iff _ _ _).mpr (Or.inr ⟨constControlCurve q₀ u, 0, 1,
        isFutureCausalCurveOn_constControlCurve hu zero_lt_one,
        constControlCurve_at_zero q₀ u, ?_⟩)
      rw [constControlCurve_of_eq_zero rfl]
      ext
      · exact hθ.symm
      · change q₀.2 + ((q₁.2 - q₀.2) * Real.cosh q₀.1 / Real.cosh q₀.1) * 1 = q₁.2
        field_simp [(Real.cosh_pos q₀.1).ne']; ring
  · have hΔθ : q₁.1 - q₀.1 ≠ 0 := sub_ne_zero.mpr hθ
    have hΔf : Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q₀.1) ≠ 0 :=
      sub_ne_zero.mpr (strictMono_arctan_sinh.injective.ne hθ)
    let u : ℝ × ℝ :=
      ((q₁.2 - q₀.2) * (q₁.1 - q₀.1) /
        (Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q₀.1)), q₁.1 - q₀.1)
    have hu_abs : |u.2| ≤ u.1 := by
      rcases lt_or_gt_of_ne hθ with hlt | hgt
      · have hf_lt : Real.arctan (Real.sinh q₁.1) < Real.arctan (Real.sinh q₀.1) :=
          strictMono_arctan_sinh hlt
        rw [abs_of_neg (by linarith)] at hineq
        change |q₁.1 - q₀.1| ≤ (q₁.2 - q₀.2) * (q₁.1 - q₀.1) /
          (Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q₀.1))
        rw [abs_of_neg (by linarith), le_div_iff_of_neg (by linarith)]
        nlinarith
      · have hf_gt : Real.arctan (Real.sinh q₀.1) < Real.arctan (Real.sinh q₁.1) :=
          strictMono_arctan_sinh hgt
        rw [abs_of_pos (by linarith)] at hineq
        change |q₁.1 - q₀.1| ≤ (q₁.2 - q₀.2) * (q₁.1 - q₀.1) /
          (Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q₀.1))
        rw [abs_of_pos (by linarith), le_div_iff₀ (by linarith)]
        nlinarith
    have hu : u ∈ controlSet :=
      (mem_controlSet_iff_abs u).mpr ⟨hu_abs, lt_of_lt_of_le (abs_pos.mpr hΔθ) hu_abs⟩
    refine (causalLe_iff _ _ _).mpr (Or.inr ⟨constControlCurve q₀ u, 0, 1,
      isFutureCausalCurveOn_constControlCurve hu zero_lt_one,
      constControlCurve_at_zero q₀ u, ?_⟩)
    rw [constControlCurve_of_ne_zero hΔθ]
    ext
    · change q₀.1 + (q₁.1 - q₀.1) * 1 = q₁.1; ring
    · change q₀.2 + ((q₁.2 - q₀.2) * (q₁.1 - q₀.1) /
          (Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q₀.1)) / (q₁.1 - q₀.1)) *
          (Real.arctan (Real.sinh (q₀.1 + (q₁.1 - q₀.1) * 1)) - Real.arctan (Real.sinh q₀.1)) =
        q₁.2
      have harg : q₀.1 + (q₁.1 - q₀.1) * 1 = q₁.1 := by ring
      rw [harg]; field_simp [hΔθ, hΔf]; ring

/-- Exact coordinate characterization of causal reachability `LipCausalLe` on the universal
anti-de Sitter plane. -/
theorem lipCausalLe_iff_abs_arctan_sinh_sub_le (q₀ q₁ : ℝ × ℝ) :
    LipCausalLe adsTimeOrientation q₀ q₁ ↔
      |Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q₀.1)| ≤ q₁.2 - q₀.2 := by
  constructor
  · intro h
    rw [lipCausalLe_iff] at h
    rcases h with rfl | ⟨γ, a, b, hγ, ha, hb⟩
    · simp
    · have hsub := monotoneOn_sub_arctan_sinh_of_isLipFutureCausalCurveOn hγ
        (left_mem_Icc.mpr hγ.lt.le) (right_mem_Icc.mpr hγ.lt.le) hγ.lt.le
      have hadd := monotoneOn_add_arctan_sinh_of_isLipFutureCausalCurveOn hγ
        (left_mem_Icc.mpr hγ.lt.le) (right_mem_Icc.mpr hγ.lt.le) hγ.lt.le
      dsimp only at hsub hadd
      rw [ha, hb] at hsub hadd
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hineq
    exact (causalLe_of_abs_arctan_sinh_sub_le hineq).lipCausalLe

/-- Smooth causal reachability coincides with Lipschitz causal reachability on the universal
anti-de Sitter plane (every causally related pair is connected by a constant-control curve). -/
theorem causalLe_iff_lipCausalLe (q₀ q₁ : ℝ × ℝ) :
    CausalLe adsTimeOrientation q₀ q₁ ↔ LipCausalLe adsTimeOrientation q₀ q₁ :=
  ⟨CausalLe.lipCausalLe, fun h ↦
    causalLe_of_abs_arctan_sinh_sub_le ((lipCausalLe_iff_abs_arctan_sinh_sub_le q₀ q₁).mp h)⟩

/-- Exact characterization of the reachable set from the origin `(0, 0)`. -/
theorem lipCausalLe_zero_iff_mem_reachableSet0 (q : ℝ × ℝ) :
    LipCausalLe adsTimeOrientation (0, 0) q ↔ q ∈ reachableSet0 := by
  rw [lipCausalLe_iff_abs_arctan_sinh_sub_le, mem_reachableSet0_iff]
  simp only [Real.sinh_zero, Real.arctan_zero, sub_zero, arctan_sinh_abs]

/-- Smooth causal reachability from `(0, 0)` equals `reachableSet0`. -/
theorem causalLe_zero_iff_mem_reachableSet0 (q : ℝ × ℝ) :
    CausalLe adsTimeOrientation (0, 0) q ↔ q ∈ reachableSet0 := by
  rw [causalLe_iff_lipCausalLe, lipCausalLe_zero_iff_mem_reachableSet0]

/-! ### 3. General Reachable Sets, Optimal Existence Domain, and Diamond Compactness -/

/-- Exact future reachable set from an arbitrary basepoint `q₀`. -/
def reachableSet (q₀ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)| ≤ q.2 - q₀.2}

theorem reachableSet_def (q₀ : ℝ × ℝ) :
    reachableSet q₀ =
      {q : ℝ × ℝ | |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)| ≤ q.2 - q₀.2} := by
  rfl

@[simp]
theorem mem_reachableSet_iff (q₀ q : ℝ × ℝ) :
    q ∈ reachableSet q₀ ↔
      |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)| ≤ q.2 - q₀.2 := by rfl

theorem reachableSet_zero : reachableSet (0, 0) = reachableSet0 := by
  ext q
  simp only [mem_reachableSet_iff, mem_reachableSet0_iff, Real.sinh_zero, Real.arctan_zero,
    sub_zero, arctan_sinh_abs]

/-- Exact past reachable set from an arbitrary endpoint `q₁`. -/
def pastReachableSet (q₁ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | |Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q.1)| ≤ q₁.2 - q.2}

theorem pastReachableSet_def (q₁ : ℝ × ℝ) :
    pastReachableSet q₁ =
      {q : ℝ × ℝ | |Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q.1)| ≤ q₁.2 - q.2} := by
  rfl

@[simp]
theorem mem_pastReachableSet_iff (q₁ q : ℝ × ℝ) :
    q ∈ pastReachableSet q₁ ↔
      |Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q.1)| ≤ q₁.2 - q.2 := by rfl

/-- Sharp existence domain for optimal trajectories starting from `q₀`, including the unique
upper-boundary conjugate point `(-θ₀, φ₀ + π)`. -/
def optimalExistenceSet (q₀ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ |
    |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)| ≤ q.2 - q₀.2 ∧
      (q.2 < q₀.2 + Real.pi - |Real.arctan (Real.sinh q.1) + Real.arctan (Real.sinh q₀.1)| ∨
        q = (-q₀.1, q₀.2 + Real.pi))}

theorem optimalExistenceSet_def (q₀ : ℝ × ℝ) :
    optimalExistenceSet q₀ =
      {q : ℝ × ℝ |
        |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)| ≤ q.2 - q₀.2 ∧
          (q.2 < q₀.2 + Real.pi - |Real.arctan (Real.sinh q.1) + Real.arctan (Real.sinh q₀.1)| ∨
            q = (-q₀.1, q₀.2 + Real.pi))} := by rfl

@[simp]
theorem mem_optimalExistenceSet_iff (q₀ q : ℝ × ℝ) :
    q ∈ optimalExistenceSet q₀ ↔
      |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)| ≤ q.2 - q₀.2 ∧
        (q.2 < q₀.2 + Real.pi - |Real.arctan (Real.sinh q.1) + Real.arctan (Real.sinh q₀.1)| ∨
          q = (-q₀.1, q₀.2 + Real.pi)) := by rfl

/-- Open interior region `C'_{q₀}` of unique timelike optimal trajectories from `q₀`. -/
def strictOptimalRegion (q₀ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ |
    |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)| < q.2 - q₀.2 ∧
      q.2 < q₀.2 + Real.pi - |Real.arctan (Real.sinh q.1) + Real.arctan (Real.sinh q₀.1)|}

theorem strictOptimalRegion_def (q₀ : ℝ × ℝ) :
    strictOptimalRegion q₀ =
      {q : ℝ × ℝ |
        |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)| < q.2 - q₀.2 ∧
          q.2 < q₀.2 + Real.pi - |Real.arctan (Real.sinh q.1) + Real.arctan (Real.sinh q₀.1)|} := by
  rfl

@[simp]
theorem mem_strictOptimalRegion_iff (q₀ q : ℝ × ℝ) :
    q ∈ strictOptimalRegion q₀ ↔
      |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)| < q.2 - q₀.2 ∧
        q.2 < q₀.2 + Real.pi - |Real.arctan (Real.sinh q.1) + Real.arctan (Real.sinh q₀.1)| := by
  rfl

theorem strictOptimalRegion_subset_optimalExistenceSet (q₀ : ℝ × ℝ) :
    strictOptimalRegion q₀ ⊆ optimalExistenceSet q₀ := fun _ hq ↦ ⟨hq.1.le, Or.inl hq.2⟩

theorem optimalExistenceSet_subset_reachableSet (q₀ : ℝ × ℝ) :
    optimalExistenceSet q₀ ⊆ reachableSet q₀ := fun _ hq ↦ hq.1

theorem mem_reachableSet_iff_lipCausalLe (q₀ q₁ : ℝ × ℝ) :
    q₁ ∈ reachableSet q₀ ↔ LipCausalLe adsTimeOrientation q₀ q₁ :=
  (lipCausalLe_iff_abs_arctan_sinh_sub_le q₀ q₁).symm

theorem mem_pastReachableSet_iff_lipCausalLe (q₀ q₁ : ℝ × ℝ) :
    q₀ ∈ pastReachableSet q₁ ↔ LipCausalLe adsTimeOrientation q₀ q₁ :=
  (lipCausalLe_iff_abs_arctan_sinh_sub_le q₀ q₁).symm

theorem mem_reachableSet_inter_pastReachableSet_iff (q₀ q₁ q : ℝ × ℝ) :
    q ∈ reachableSet q₀ ∩ pastReachableSet q₁ ↔ q ∈ lipCausalSegment adsTimeOrientation q₀ q₁ := by
  rw [mem_inter_iff, mem_reachableSet_iff_lipCausalLe, mem_pastReachableSet_iff_lipCausalLe,
    mem_lipCausalSegment_iff]

theorem reachableSet_inter_pastReachableSet_eq_lipCausalSegment (q₀ q₁ : ℝ × ℝ) :
    reachableSet q₀ ∩ pastReachableSet q₁ = lipCausalSegment adsTimeOrientation q₀ q₁ :=
  Set.ext (mem_reachableSet_inter_pastReachableSet_iff q₀ q₁)

theorem isClosed_reachableSet (q₀ : ℝ × ℝ) : IsClosed (reachableSet q₀) := by
  have hcont : Continuous (fun q : ℝ × ℝ ↦
      |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)| - (q.2 - q₀.2)) :=
    ((contDiff_arctan_sinh.continuous.comp continuous_fst).sub continuous_const).abs.sub
      (continuous_snd.sub continuous_const)
  have heq : reachableSet q₀ =
      (fun q : ℝ × ℝ ↦
        |Real.arctan (Real.sinh q.1) - Real.arctan (Real.sinh q₀.1)| - (q.2 - q₀.2)) ⁻¹' Iic 0 := by
    ext q; simp
  rw [heq]
  exact isClosed_Iic.preimage hcont

theorem isClosed_pastReachableSet (q₁ : ℝ × ℝ) : IsClosed (pastReachableSet q₁) := by
  have hcont : Continuous (fun q : ℝ × ℝ ↦
      |Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q.1)| - (q₁.2 - q.2)) :=
    (continuous_const.sub (contDiff_arctan_sinh.continuous.comp continuous_fst)).abs.sub
      (continuous_const.sub continuous_snd)
  have heq : pastReachableSet q₁ =
      (fun q : ℝ × ℝ ↦
        |Real.arctan (Real.sinh q₁.1) - Real.arctan (Real.sinh q.1)| - (q₁.2 - q.2)) ⁻¹' Iic 0 := by
    ext q; simp
  rw [heq]
  exact isClosed_Iic.preimage hcont

theorem isClosed_lipCausalSegment (q₀ q₁ : ℝ × ℝ) :
    IsClosed (lipCausalSegment adsTimeOrientation q₀ q₁) := by
  rw [← reachableSet_inter_pastReachableSet_eq_lipCausalSegment]
  exact (isClosed_reachableSet q₀).inter (isClosed_pastReachableSet q₁)

/-- Explicit coordinate box enclosing a causal diamond strictly below the conjugate boundary. -/
theorem mem_Icc_box_of_mem_lipCausalSegment {q₀ q₁ q : ℝ × ℝ}
    (hup : q₁.2 < q₀.2 + Real.pi -
      |Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh q₀.1)|)
    (hq : q ∈ lipCausalSegment adsTimeOrientation q₀ q₁) :
    |q.1| ≤ Real.arsinh (Real.tan
      (max 0 ((q₁.2 - q₀.2 +
        |Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh q₀.1)|) / 2))) ∧
      q₀.2 ≤ q.2 ∧ q.2 ≤ q₁.2 := by
  rw [← mem_reachableSet_inter_pastReachableSet_iff] at hq
  rcases hq with ⟨h1, h2⟩
  rw [mem_reachableSet_iff] at h1
  rw [mem_pastReachableSet_iff] at h2
  have hφ0 : q₀.2 ≤ q.2 := by linarith [abs_nonneg (Real.arctan (Real.sinh q.1) -
    Real.arctan (Real.sinh q₀.1))]
  have hφ1 : q.2 ≤ q₁.2 := by linarith [abs_nonneg (Real.arctan (Real.sinh q₁.1) -
    Real.arctan (Real.sinh q.1))]
  set f₀ := Real.arctan (Real.sinh q₀.1)
  set f₁ := Real.arctan (Real.sinh q₁.1)
  set fq := Real.arctan (Real.sinh q.1)
  have hpos_bound : 2 * fq ≤ (q₁.2 - q₀.2) + |f₁ + f₀| := by
    have ha : fq - f₀ ≤ |fq - f₀| := le_abs_self _
    have hb : fq - f₁ ≤ |f₁ - fq| := by rw [abs_sub_comm]; exact le_abs_self _
    have hc : f₁ + f₀ ≤ |f₁ + f₀| := le_abs_self _
    linarith
  have hneg_bound : -(2 * fq) ≤ (q₁.2 - q₀.2) + |f₁ + f₀| := by
    have ha : f₀ - fq ≤ |fq - f₀| := by rw [abs_sub_comm]; exact le_abs_self _
    have hb : f₁ - fq ≤ |f₁ - fq| := le_abs_self _
    have hc : -(f₁ + f₀) ≤ |f₁ + f₀| := neg_le_abs _
    linarith
  have habs_fq : |fq| ≤ max 0 ((q₁.2 - q₀.2 + |f₁ + f₀|) / 2) :=
    le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) (le_max_right _ _)
  have hM_lt : max 0 ((q₁.2 - q₀.2 + |f₁ + f₀|) / 2) < Real.pi / 2 :=
    max_lt (by linarith [Real.pi_pos]) (by linarith)
  exact ⟨abs_le_arsinh_tan_of_abs_arctan_sinh_le (le_max_left _ _) hM_lt habs_fq, hφ0, hφ1⟩

/-- Every causal diamond `J⁺(q₀) ∩ J⁻(q₁)` strictly below the conjugate boundary is compact. -/
theorem isCompact_lipCausalSegment_of_lt {q₀ q₁ : ℝ × ℝ}
    (hup : q₁.2 < q₀.2 + Real.pi -
      |Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh q₀.1)|) :
    IsCompact (lipCausalSegment adsTimeOrientation q₀ q₁) := by
  set R := Real.arsinh (Real.tan
    (max 0 ((q₁.2 - q₀.2 +
      |Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh q₀.1)|) / 2)))
  refine ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_Icc (a := q₀.2) (b := q₁.2))).of_isClosed_subset
    (isClosed_lipCausalSegment q₀ q₁) (fun q hq ↦ ?_)
  obtain ⟨hθ, hφ0, hφ1⟩ := mem_Icc_box_of_mem_lipCausalSegment hup hq
  exact ⟨abs_le.mp hθ, hφ0, hφ1⟩

/-- Compactness of causal diamonds starting at the origin `(0, 0)` strictly below the upper
boundary `φ = π - arctan(sinh |θ|)`. -/
theorem isCompact_lipCausalSegment_zero_of_lt {q₁ : ℝ × ℝ}
    (hup : q₁.2 < Real.pi - Real.arctan (Real.sinh |q₁.1|)) :
    IsCompact (lipCausalSegment adsTimeOrientation (0, 0) q₁) := by
  refine isCompact_lipCausalSegment_of_lt ?_
  simpa only [Real.sinh_zero, Real.arctan_zero, add_zero, zero_add, arctan_sinh_abs] using hup

/-- Sharpness of the upper boundary: the causal diamond between `(0, 0)` and the conjugate point
`(0, π)` is not compact (it contains the entire horizontal line `φ = π / 2`). -/
theorem not_isCompact_lipCausalSegment_zero_pi :
    ¬ IsCompact (lipCausalSegment adsTimeOrientation (0, 0) (0, Real.pi)) := by
  intro hcomp
  obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set θ : ℝ := max C 0 + 1
  have hmem : (θ, Real.pi / 2) ∈ lipCausalSegment adsTimeOrientation (0, 0) (0, Real.pi) := by
    rw [← mem_reachableSet_inter_pastReachableSet_iff, mem_inter_iff,
      mem_reachableSet_iff, mem_pastReachableSet_iff]
    have hlt := abs_arctan_sinh_lt_pi_div_two θ
    simp only [Real.sinh_zero, Real.arctan_zero, sub_zero, zero_sub, abs_neg]
    exact ⟨by linarith, by linarith⟩
  have hball := hC hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hball
  have hfst : |θ| ≤ ‖(θ, Real.pi / 2)‖ := by
    simpa only [Real.norm_eq_abs] using norm_fst_le (θ, Real.pi / 2)
  have hθ_pos : 0 < θ := by positivity
  rw [abs_of_pos hθ_pos] at hfst
  have hC_le : C ≤ max C 0 := le_max_left C 0
  linarith

/-! ### 4. Erratum 2: Translation-Invariance and Arrival-Time Discrepancies and Repairs -/

/-- The source paper's literal formula for the `φ`-coordinate of a constant-control trajectory
from `q₀ = (θ₀, φ₀)` (omitting `cosh θ₀` when `u₂ = 0` and the `θ₀`-shift when `u₂ ≠ 0`). -/
def paperConstPhi (q₀ u : ℝ × ℝ) (t : ℝ) : ℝ :=
  if u.2 = 0 then q₀.2 + u.1 * t
  else q₀.2 + (u.1 / u.2) * Real.arctan (Real.sinh (u.2 * t))

theorem paperConstPhi_def (q₀ u : ℝ × ℝ) :
    paperConstPhi q₀ u = fun t ↦
      if u.2 = 0 then q₀.2 + u.1 * t
      else q₀.2 + (u.1 / u.2) * Real.arctan (Real.sinh (u.2 * t)) := by rfl

@[simp]
theorem paperConstPhi_apply (q₀ u : ℝ × ℝ) (t : ℝ) :
    paperConstPhi q₀ u t =
      if u.2 = 0 then q₀.2 + u.1 * t
      else q₀.2 + (u.1 / u.2) * Real.arctan (Real.sinh (u.2 * t)) := by rfl

/-- The source paper's literal (translation-shifted) reachable-set formula `V_{q₀}`. -/
def paperReachableSet (q₀ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | q₀.2 + Real.arctan (Real.sinh |q.1 - q₀.1|) ≤ q.2}

theorem paperReachableSet_def (q₀ : ℝ × ℝ) :
    paperReachableSet q₀ = {q : ℝ × ℝ | q₀.2 + Real.arctan (Real.sinh |q.1 - q₀.1|) ≤ q.2} := by
  rfl

@[simp]
theorem mem_paperReachableSet_iff (q₀ q : ℝ × ℝ) :
    q ∈ paperReachableSet q₀ ↔ q₀.2 + Real.arctan (Real.sinh |q.1 - q₀.1|) ≤ q.2 := by rfl

/-- The source paper's literal optimal-existence set formula `B_{q₀}`. -/
def paperOptimalSet (q₀ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ |
    q₀.2 + Real.arctan (Real.sinh |q.1 - q₀.1|) ≤ q.2 ∧
      q.2 < q₀.2 + Real.pi - Real.arctan (Real.sinh |q.1 - q₀.1|)}

theorem paperOptimalSet_def (q₀ : ℝ × ℝ) :
    paperOptimalSet q₀ =
      {q : ℝ × ℝ |
        q₀.2 + Real.arctan (Real.sinh |q.1 - q₀.1|) ≤ q.2 ∧
          q.2 < q₀.2 + Real.pi - Real.arctan (Real.sinh |q.1 - q₀.1|)} := by rfl

@[simp]
theorem mem_paperOptimalSet_iff (q₀ q : ℝ × ℝ) :
    q ∈ paperOptimalSet q₀ ↔
      q₀.2 + Real.arctan (Real.sinh |q.1 - q₀.1|) ≤ q.2 ∧
        q.2 < q₀.2 + Real.pi - Real.arctan (Real.sinh |q.1 - q₀.1|) := by rfl

/-- Disproof of the source paper's translation-shifted constant-control formula:
at `q₀ = (1, 0)` with admissible constant control `u = (1, 1) ∈ controlSet` and `t = 1`,
the actual solution has `φ(1) ≠ paperConstPhi (1, 0) (1, 1) 1`. -/
theorem erratum_constControl_translation :
    (1, 1) ∈ controlSet ∧
      IsAdmissibleControlOn (constControlCurve (1, 0) (1, 1)) (fun _ ↦ (1, 1)) 0 1 ∧
      (constControlCurve (1, 0) (1, 1) 1).2 ≠ paperConstPhi (1, 0) (1, 1) 1 := by
  have hu : ((1 : ℝ), (1 : ℝ)) ∈ controlSet := by
    rw [mem_controlSet_iff]; norm_num
  refine ⟨hu, isAdmissibleControlOn_constControlCurve hu zero_lt_one, ?_⟩
  rw [constControlCurve_of_ne_zero (by norm_num : ((1 : ℝ), (1 : ℝ)).2 ≠ 0), paperConstPhi_apply]
  simp only [one_ne_zero, ↓reduceIte, div_one, one_mul, zero_add]
  have h1 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h1]
  linarith [arctan_sinh_two_lt_two_mul_arctan_sinh_one]

/-- Disproof of the source paper's translation-shifted reachable-set formula `V_{q₀}`:
at `q₀ = (1, 0)`, both inclusions between `reachableSet (1, 0)` and `paperReachableSet (1, 0)`
fail. -/
theorem erratum_paperReachableSet_counterexample :
    let q₁ : ℝ × ℝ := (2, Real.arctan (Real.sinh 2) - Real.arctan (Real.sinh 1))
    let q₂ : ℝ × ℝ := (-1, Real.arctan (Real.sinh 2))
    (LipCausalLe adsTimeOrientation (1, 0) q₁ ∧ q₁ ∉ paperReachableSet (1, 0)) ∧
      (q₂ ∈ paperReachableSet (1, 0) ∧ ¬ LipCausalLe adsTimeOrientation (1, 0) q₂) := by
  dsimp only
  have hlt := arctan_sinh_two_lt_two_mul_arctan_sinh_one
  have hmono : Real.arctan (Real.sinh 1) < Real.arctan (Real.sinh 2) :=
    strictMono_arctan_sinh (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lipCausalLe_iff_abs_arctan_sinh_sub_le]
    rw [abs_of_pos (by linarith : 0 < Real.arctan (Real.sinh 2) - Real.arctan (Real.sinh 1))]
    simp
  · rw [mem_paperReachableSet_iff]
    norm_num
    linarith
  · rw [mem_paperReachableSet_iff]
    have hnorm : |(-1 : ℝ) - 1| = 2 := by norm_num
    rw [hnorm]; simp
  · rw [lipCausalLe_iff_abs_arctan_sinh_sub_le]
    rw [arctan_sinh_neg]
    have hpos : 0 < Real.arctan (Real.sinh 1) := by
      have := strictMono_arctan_sinh zero_lt_one
      simpa only [Real.sinh_zero, Real.arctan_zero] using this
    have habs : |-Real.arctan (Real.sinh 1) - Real.arctan (Real.sinh 1)| =
        2 * Real.arctan (Real.sinh 1) := by
      have : -Real.arctan (Real.sinh 1) - Real.arctan (Real.sinh 1) =
          -(2 * Real.arctan (Real.sinh 1)) := by ring
      rw [this, abs_neg, abs_of_pos (by linarith)]
    rw [habs]
    linarith

/-- Disproof of the source paper's formula for `B_{q₀}`: at `q₀ = (0, 0)` it omits the conjugate
point `(0, π)`, and at `q₀ = (1, 0)` it disagrees with the true optimal existence domain. -/
theorem erratum_paperOptimalSet_omits_conj_and_shifted :
    ((0, Real.pi) ∈ optimalExistenceSet (0, 0) ∧ (0, Real.pi) ∉ paperOptimalSet (0, 0)) ∧
      paperOptimalSet (1, 0) ≠ optimalExistenceSet (1, 0) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_optimalExistenceSet_iff]
    simp only [Real.sinh_zero, Real.arctan_zero, sub_zero, abs_zero, neg_zero, zero_add,
      or_true, and_true]
    exact Real.pi_pos.le
  · rw [mem_paperOptimalSet_iff]
    simp
  · intro heq
    set q₁ : ℝ × ℝ := (2, Real.arctan (Real.sinh 2) - Real.arctan (Real.sinh 1))
    have hmem : q₁ ∈ optimalExistenceSet (1, 0) := by
      rw [mem_optimalExistenceSet_iff]
      have hmono : Real.arctan (Real.sinh 1) < Real.arctan (Real.sinh 2) :=
        strictMono_arctan_sinh (by norm_num)
      have hpos1 : 0 < Real.arctan (Real.sinh 1) := by
        have := strictMono_arctan_sinh zero_lt_one
        simpa only [Real.sinh_zero, Real.arctan_zero] using this
      have hpos2 : 0 < Real.arctan (Real.sinh 2) := lt_trans hpos1 hmono
      have hat2 : Real.arctan (Real.sinh 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      refine ⟨?_, Or.inl ?_⟩
      · change |Real.arctan (Real.sinh 2) - Real.arctan (Real.sinh 1)| ≤
          Real.arctan (Real.sinh 2) - Real.arctan (Real.sinh 1) - 0
        rw [abs_of_pos (by linarith)]; linarith
      · change Real.arctan (Real.sinh 2) - Real.arctan (Real.sinh 1) <
          0 + Real.pi - |Real.arctan (Real.sinh 2) + Real.arctan (Real.sinh 1)|
        rw [abs_of_pos (by linarith)]
        linarith
    rw [← heq, mem_paperOptimalSet_iff] at hmem
    have h1 := hmem.1
    change 0 + Real.arctan (Real.sinh |(2 : ℝ) - 1|) ≤
      Real.arctan (Real.sinh 2) - Real.arctan (Real.sinh 1) at h1
    norm_num at h1
    linarith [arctan_sinh_two_lt_two_mul_arctan_sinh_one]

/-- Every positive arrival time `T > 0` is achieved by an admissible control trajectory from
`(0, 0)` to `(0, 1)` (by scaling the constant vertical control `u = (1 / T, 0)`). -/
theorem exists_admissibleControl_zero_to_vertical {T : ℝ} (hT : 0 < T) :
    ∃ q u, IsAdmissibleControlOn q u 0 T ∧ q 0 = (0, 0) ∧ q T = (0, 1) := by
  let u : ℝ × ℝ := (1 / T, 0)
  have hu : u ∈ controlSet := by
    rw [mem_controlSet_iff]
    refine ⟨?_, by change 0 < 1 / T; positivity⟩
    change 0 ≤ (1 / T) ^ 2 - (0 : ℝ) ^ 2
    rw [zero_pow two_ne_zero, sub_zero]
    positivity
  refine ⟨constControlCurve (0, 0) u, fun _ ↦ u,
    isAdmissibleControlOn_constControlCurve hu hT, constControlCurve_at_zero _ _, ?_⟩
  rw [constControlCurve_of_eq_zero rfl]
  ext
  · rfl
  · change 0 + (1 / T / Real.cosh 0) * T = 1
    rw [Real.cosh_zero, div_one]
    field_simp [hT.ne']
    ring

/-- Disproof of the unnormalized finite-arrival-time claim: without a positive lower bound on
`u₁`, the supremum of admissible arrival times from `(0, 0)` to `(0, 1)` is `+∞`. -/
theorem erratum_sup_final_time_unnormalized :
    (⨆ (t₁ : ℝ) (_ : ∃ q u, IsAdmissibleControlOn q u 0 t₁ ∧ q 0 = (0, 0) ∧ q t₁ = (0, 1)),
      ENNReal.ofReal t₁) = ⊤ := by
  by_contra hne
  set S := ⨆ (t₁ : ℝ) (_ : ∃ q u, IsAdmissibleControlOn q u 0 t₁ ∧
    q 0 = (0, 0) ∧ q t₁ = (0, 1)), ENNReal.ofReal t₁
  set T : ℝ := S.toReal + 1
  have hT : 0 < T := by positivity
  have hle : ENNReal.ofReal T ≤ S :=
    le_iSup₂_of_le T (exists_admissibleControl_zero_to_vertical hT) le_rfl
  have hS_eq : ENNReal.ofReal S.toReal = S := ENNReal.ofReal_toReal hne
  have hlt : S < ENNReal.ofReal T := by
    rw [← hS_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hT).mpr (by linarith)
  exact not_lt_of_ge hle hlt

/-- Sharp repaired arrival-time bound: in the compact-diamond regime
`q₁.2 < q₀.2 + π - |arctan(sinh θ₁) + arctan(sinh θ₀)|`, every admissible trajectory from `q₀`
to `q₁` whose control satisfies `u₁(t) ≥ c > 0` a.e. has duration bounded uniformly by
`(q₁.2 - q₀.2) * cosh R / c`. -/
theorem arrival_time_le_of_compact_diamond {q₀ q₁ : ℝ × ℝ} {q u : ℝ → ℝ × ℝ} {t₀ t₁ c : ℝ}
    (hup : q₁.2 < q₀.2 + Real.pi -
      |Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh q₀.1)|)
    (hc : 0 < c)
    (hadm : IsAdmissibleControlOn q u t₀ t₁)
    (h0 : q t₀ = q₀) (h1 : q t₁ = q₁)
    (hbound : ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), c ≤ (u t).1) :
    t₁ - t₀ ≤ (q₁.2 - q₀.2) * Real.cosh
      (Real.arsinh (Real.tan (max 0 ((q₁.2 - q₀.2 +
        |Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh q₀.1)|) / 2)))) / c := by
  set R := Real.arsinh (Real.tan (max 0 ((q₁.2 - q₀.2 +
    |Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh q₀.1)|) / 2)))
  have hlip : IsLipFutureCausalCurveOn adsTimeOrientation q t₀ t₁ :=
    hadm.isLipFutureCausalCurveOn
  have hseg : ∀ t ∈ Icc t₀ t₁, q t ∈ lipCausalSegment adsTimeOrientation q₀ q₁ := by
    intro t ht
    rw [mem_lipCausalSegment_iff]
    constructor
    · rcases eq_or_lt_of_le ht.1 with rfl | hlt
      · rw [h0]; exact LipCausalLe.refl _ _
      · exact (lipCausalLe_iff _ _ _).mpr (Or.inr ⟨q, t₀, t, hlip.mono le_rfl hlt ht.2, h0, rfl⟩)
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [h1]; exact LipCausalLe.refl _ _
      · exact (lipCausalLe_iff _ _ _).mpr (Or.inr ⟨q, t, t₁, hlip.mono ht.1 hlt le_rfl, rfl, h1⟩)
  have hcosh_le : ∀ t ∈ Icc t₀ t₁, Real.cosh (q t).1 ≤ Real.cosh R := by
    intro t ht
    have hθ : |(q t).1| ≤ R := (mem_Icc_box_of_mem_lipCausalSegment hup (hseg t ht)).1
    rw [← Real.cosh_abs (q t).1]
    have hR0 : 0 ≤ R := by
      have hM0 : 0 ≤ max 0 ((q₁.2 - q₀.2 +
        |Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh q₀.1)|) / 2) := le_max_left _ _
      have hM_lt : max 0 ((q₁.2 - q₀.2 +
        |Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh q₀.1)|) / 2) < Real.pi / 2 :=
        max_lt (by linarith [Real.pi_pos]) (by linarith)
      have htan0 : 0 ≤ Real.tan (max 0 ((q₁.2 - q₀.2 +
        |Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh q₀.1)|) / 2)) :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two hM0 hM_lt.le
      exact Real.arsinh_nonneg_iff.mpr htan0
    exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg hR0]; exact hθ)
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) 1 (Prod.snd : ℝ × ℝ → ℝ) :=
    contDiff_snd.contMDiff
  have hint_deriv : IntervalIntegrable (deriv (Prod.snd ∘ q)) volume t₀ t₁ :=
    (hlip.isLocalLipschitzCurveOn.absolutelyContinuousOnInterval_comp hlip.lt.le hsnd)
      |>.intervalIntegrable_deriv_of_finiteDimensional
  have hftc : ∫ t in t₀..t₁, deriv (Prod.snd ∘ q) t = q₁.2 - q₀.2 := by
    have h := hlip.isLocalLipschitzCurveOn.integral_deriv_comp_eq_sub hlip.lt.le hsnd
    rwa [h0, h1] at h
  have hadm_ae := ((isAdmissibleControlOn_iff _ _ _ _).mp hadm).2.2
  have hae_ge : (fun _ : ℝ ↦ c / Real.cosh R) ≤ᵐ[volume.restrict (Icc t₀ t₁)]
      deriv (Prod.snd ∘ q) := by
    have hIcc : ∀ᵐ t ∂(volume.restrict (Icc t₀ t₁)), t ∈ Icc t₀ t₁ :=
      ae_restrict_mem measurableSet_Icc
    filter_upwards [hadm_ae, hbound, hIcc] with t ⟨hd, _⟩ hct ht
    have hdsnd : HasDerivAt (Prod.snd ∘ q) ((u t).1 / Real.cosh (q t).1) t := by
      convert hasFDerivAt_snd.comp_hasDerivAt t hd using 1
      simp [controlField_apply]
    rw [hdsnd.deriv]
    exact div_le_div₀ (by linarith) hct (Real.cosh_pos _) (hcosh_le t ht)
  have hint_le : (t₁ - t₀) * (c / Real.cosh R) ≤ ∫ t in t₀..t₁, deriv (Prod.snd ∘ q) t := by
    have hconst : ∫ _ in t₀..t₁, (c / Real.cosh R) = (t₁ - t₀) * (c / Real.cosh R) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    exact intervalIntegral.integral_mono_ae_restrict hlip.lt.le intervalIntegrable_const
      hint_deriv hae_ge
  rw [hftc] at hint_le
  have hchR : 0 < Real.cosh R := Real.cosh_pos R
  rw [le_div_iff₀ hc]
  have hmul := mul_le_mul_of_nonneg_right hint_le hchR.le
  have hcancel : (t₁ - t₀) * (c / Real.cosh R) * Real.cosh R = (t₁ - t₀) * c := by
    field_simp [hchR.ne']
  linarith

/-- Corollary: with any uniform positive lower bound `c ≤ u₁(t)` a.e. (for instance `u₁ = 1` or
unit-speed `u₁² - u₂² = 1`), the supremum of arrival times to any point in the compact-diamond
regime is finite. -/
theorem sup_final_time_lt_top_of_lower_bound {q₀ q₁ : ℝ × ℝ} {c : ℝ}
    (hup : q₁.2 < q₀.2 + Real.pi -
      |Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh q₀.1)|)
    (hc : 0 < c) :
    (⨆ (t₁ : ℝ) (_ : ∃ q u, IsAdmissibleControlOn q u 0 t₁ ∧ q 0 = q₀ ∧ q t₁ = q₁ ∧
      ∀ᵐ t ∂(volume.restrict (Icc 0 t₁)), c ≤ (u t).1), ENNReal.ofReal t₁) < ⊤ := by
  set B : ℝ := (q₁.2 - q₀.2) * Real.cosh
    (Real.arsinh (Real.tan (max 0 ((q₁.2 - q₀.2 +
      |Real.arctan (Real.sinh q₁.1) + Real.arctan (Real.sinh q₀.1)|) / 2)))) / c
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B))
  refine iSup₂_le fun t₁ ⟨q, u, hadm, h0, h1, hbound⟩ ↦ ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hle := arrival_time_le_of_compact_diamond hup hc hadm h0 h1 hbound
  linarith

end Papers.arxiv_2407_07172

end
