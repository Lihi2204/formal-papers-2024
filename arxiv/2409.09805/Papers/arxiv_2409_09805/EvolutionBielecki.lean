module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "On equilibrium
   in control problems with applications to evolution systems", arXiv:2409.09805 (v1),
   https://arxiv.org/abs/2409.09805v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import TauCeti.Analysis.Semigroups.GrowthBound

import PaperLib.Analysis.Semigroups.Duhamel
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# Mild Evolution Solutions, Compact Semigroup Duhamel Regularity, and Bielecki Norms

Foundational operator-semigroup and functional-analytic infrastructure under standard Lean axioms
for systems of abstract semilinear evolution equations on `[0, T]` under proportional initial-final
mutual control conditions:

1. **Mild evolution solutions and the Duhamel operator on `C(Set.Icc 0 T, X)`**: interval endpoints
   `iccZero` and `iccEnd`, bounded linear orbit map `semigroupOrbitCLM`, variation-of-constants
   Duhamel integral operator `duhamelIcc` and `duhamelIccCLM` on `C(Set.Icc 0 T, X)`, Bochner
   integral semigroup-factorization `realOperator_integral_realOperator`, continuous binary
   superposition `pairCompContinuousMap`, and mild solution predicates `IsMildEvolutionSolution`
   and `IsMutualControlMildSolution`.
2. **Compact `C₀`-semigroups and Arzelà–Ascoli Duhamel compactness**: `IsCompactSemigroup`,
   operator-norm continuity `IsCompactSemigroup.continuousOn_realOperator_Ioi` on `(0, ∞)`,
   pointwise relative compactness `IsCompactSemigroup.isCompact_closure_duhamel_eval`, and uniform
   relative compactness `IsCompactSemigroup.isCompact_closure_image_duhamelIcc` in
   `C(Set.Icc 0 T, X)`.
3. **Bielecki-type norms and Banach space `WithBielecki`**: exponentially weighted supremum norm
   `bieleckiNorm` and metric `bieleckiDist`, norm equivalence with the uniform norm, exponential
   integral estimates `integral_norm_le_bieleckiNorm_mul` and
   `exp_neg_mul_integral_norm_le_bieleckiNorm`, Banach space wrapper `WithBielecki θ T X` with
   continuous linear equivalence `withBieleckiCLE`, and closedness, convexity, and completeness of
   initial-value and bounded Bielecki slices.

## Main declarations

* `Papers.arxiv_2409_09805.iccZero`, `Papers.arxiv_2409_09805.iccEnd`
* `Papers.arxiv_2409_09805.semigroupOrbit`, `Papers.arxiv_2409_09805.semigroupOrbitCLM`,
  `Papers.arxiv_2409_09805.norm_realOperator_contraction_le_one`
* `Papers.arxiv_2409_09805.duhamelIcc`, `Papers.arxiv_2409_09805.duhamelIccCLM`,
  `Papers.arxiv_2409_09805.continuous_duhamelIcc`
* `Papers.arxiv_2409_09805.realOperator_integral_realOperator`,
  `Papers.arxiv_2409_09805.realOperator_duhamelIcc_iccEnd`
* `Papers.arxiv_2409_09805.pairCompContinuousMap`,
  `Papers.arxiv_2409_09805.continuous_pairCompContinuousMap`
* `Papers.arxiv_2409_09805.IsMildEvolutionSolution`,
  `Papers.arxiv_2409_09805.IsMutualControlMildSolution`
* `Papers.arxiv_2409_09805.IsCompactSemigroup`,
  `Papers.arxiv_2409_09805.IsCompactSemigroup.continuousOn_realOperator_Ioi`,
  `Papers.arxiv_2409_09805.IsCompactSemigroup.isCompact_closure_duhamel_eval`,
  `Papers.arxiv_2409_09805.IsCompactSemigroup.isCompact_closure_image_duhamelIcc`
* `Papers.arxiv_2409_09805.bieleckiNorm`, `Papers.arxiv_2409_09805.bieleckiDist`,
  `Papers.arxiv_2409_09805.integral_norm_le_bieleckiNorm_mul`,
  `Papers.arxiv_2409_09805.exp_neg_mul_integral_norm_le_bieleckiNorm_mul`
* `Papers.arxiv_2409_09805.WithBielecki`, `Papers.arxiv_2409_09805.withBieleckiCLE`,
  `Papers.arxiv_2409_09805.isClosed_initialSlice`,
  `Papers.arxiv_2409_09805.isComplete_initialSlice`,
  `Papers.arxiv_2409_09805.isClosed_boundedInitialSlice`,
  `Papers.arxiv_2409_09805.isComplete_boundedInitialSlice`

## Source correspondence

* `main.tex`, Section 2.1 (lines 169–196) and Section 3 (lines 367–382): mild solutions of
  abstract evolution equations, contraction semigroup bound `C_A = 1`, Duhamel integral operator,
  and compact `C₀`-semigroup complete continuity.
* `main.tex`, Section 2.2 (lines 198–210) and Section 4 (lines
  859–908, 955–1013): Bielecki norms `|u|_θ`, norm equivalence with `|u|_0`, exponential integral
  estimates, and completeness/closedness of fixed-initial-state slices.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2409_09805

/-! ### Interval endpoints and projection helpers on `[0, T]` -/

/-- Left endpoint `0` of the compact time interval `Set.Icc (0 : ℝ) T` for `0 ≤ T`. -/
def iccZero {T : ℝ} (hT : 0 ≤ T) : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT⟩

/-- Equational unfolding of `iccZero`. -/
theorem iccZero_def {T : ℝ} (hT : 0 ≤ T) : iccZero hT = ⟨0, Set.left_mem_Icc.mpr hT⟩ := by rfl

/-- Coercion of `iccZero hT` to `ℝ` is `0`. -/
@[simp, grind =]
theorem coe_iccZero {T : ℝ} (hT : 0 ≤ T) : ((iccZero hT : Set.Icc (0 : ℝ) T) : ℝ) = 0 := by rfl

/-- Right endpoint `T` of the compact time interval `Set.Icc (0 : ℝ) T` for `0 ≤ T`. -/
def iccEnd {T : ℝ} (hT : 0 ≤ T) : Set.Icc (0 : ℝ) T := ⟨T, Set.right_mem_Icc.mpr hT⟩

/-- Equational unfolding of `iccEnd`. -/
theorem iccEnd_def {T : ℝ} (hT : 0 ≤ T) : iccEnd hT = ⟨T, Set.right_mem_Icc.mpr hT⟩ := by rfl

/-- Coercion of `iccEnd hT` to `ℝ` is `T`. -/
@[simp, grind =]
theorem coe_iccEnd {T : ℝ} (hT : 0 ≤ T) : ((iccEnd hT : Set.Icc (0 : ℝ) T) : ℝ) = T := by rfl

/-- Clamping `0` onto `Set.Icc (0 : ℝ) T` yields `iccZero hT`. -/
theorem projIcc_zero {T : ℝ} (hT : 0 ≤ T) : Set.projIcc 0 T hT 0 = iccZero hT := by
  ext; exact (Set.coe_projIcc 0 T hT 0).trans (by simp [hT])

/-- Clamping `T` onto `Set.Icc (0 : ℝ) T` yields `iccEnd hT`. -/
theorem projIcc_end {T : ℝ} (hT : 0 ≤ T) : Set.projIcc 0 T hT T = iccEnd hT := by
  ext; exact (Set.coe_projIcc 0 T hT T).trans (by simp [hT])

/-! ### Local operator-norm bounds, orbits, and Duhamel operator on `C(Set.Icc 0 T, X)` -/

/-- Every contraction semigroup satisfies `‖S(t)‖ ≤ 1` at all real times. -/
theorem norm_realOperator_contraction_le_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.ContractionSemigroup X) (t : ℝ) :
    ‖S.toStronglyContinuousSemigroup.realOperator t‖ ≤ 1 :=
  S.contracting_real t

section SemigroupDuhamel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Every strongly continuous semigroup on a Banach space is uniformly bounded in operator norm on
`(-∞, T]`, with bound `C_A ≥ 1`. -/
theorem exists_norm_realOperator_le (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (T : ℝ) :
    ∃ C_A : ℝ, 1 ≤ C_A ∧ ∀ t : ℝ, t ≤ T → ‖S.realOperator t‖ ≤ C_A := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  have hexp : 1 ≤ Real.exp (max ω 0 * max T 0) :=
    Real.one_le_exp (mul_nonneg (le_max_right ω 0) (le_max_right T 0))
  refine ⟨M * Real.exp (max ω 0 * max T 0), by nlinarith [hb.one_le], fun t ht ↦ ?_⟩
  rcases le_total t 0 with ht0 | ht0
  · rw [S.realOperator_of_nonpos ht0]
    exact ContinuousLinearMap.norm_id_le.trans (by nlinarith [hb.one_le])
  · exact hb.norm_le_mul_exp_max_zero_mul_of_le ht0 (ht.trans (le_max_left T 0))

/-- The homogeneous semigroup orbit `t ↦ S(t) x₀` restricted to `Set.Icc (0 : ℝ) T`. -/
noncomputable def semigroupOrbit (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (T : ℝ)
    (x₀ : X) : C(Set.Icc (0 : ℝ) T, X) where
  toFun t := S.realOperator (t : ℝ) x₀
  continuous_toFun := (S.continuous_realOperator_apply x₀).comp continuous_subtype_val

/-- Equational unfolding of `semigroupOrbit`. -/
theorem semigroupOrbit_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (T : ℝ)
    (x₀ : X) :
    (semigroupOrbit S T x₀ : Set.Icc (0 : ℝ) T → X) =
      fun t : Set.Icc (0 : ℝ) T ↦ S.realOperator (t : ℝ) x₀ := by rfl

/-- Pointwise evaluation of `semigroupOrbit`. -/
@[simp, grind =]
theorem semigroupOrbit_apply (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (T : ℝ)
    (x₀ : X) (t : Set.Icc (0 : ℝ) T) :
    semigroupOrbit S T x₀ t = S.realOperator (t : ℝ) x₀ := by rfl

/-- At `iccZero hT`, the homogeneous orbit evaluates to the initial state `x₀`. -/
theorem semigroupOrbit_iccZero (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (x₀ : X) :
    semigroupOrbit S T x₀ (iccZero hT) = x₀ := by
  simp [semigroupOrbit_apply]

/-- Uniform norm estimate `‖semigroupOrbit S T x₀‖ ≤ C_A * ‖x₀‖` under an operator-norm bound `C_A`
on `Set.Icc (0 : ℝ) T`. -/
theorem norm_semigroupOrbit_le_of_bound (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T C_A : ℝ} (hCA_nn : 0 ≤ C_A) (hCA : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖S.realOperator t‖ ≤ C_A)
    (x₀ : X) :
    ‖semigroupOrbit S T x₀‖ ≤ C_A * ‖x₀‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg hCA_nn (norm_nonneg x₀))).mpr fun t ↦ ?_
  exact ((S.realOperator (t : ℝ)).le_opNorm x₀).trans
    (mul_le_mul_of_nonneg_right (hCA (t : ℝ) t.2) (norm_nonneg x₀))

/-- Continuous linear map bundling `x₀ ↦ semigroupOrbit S T x₀`. -/
noncomputable def semigroupOrbitCLM (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (T : ℝ) : X →L[ℝ] C(Set.Icc (0 : ℝ) T, X) :=
  let hB := exists_norm_realOperator_le S T
  LinearMap.mkContinuous
    { toFun := semigroupOrbit S T
      map_add' := fun x y ↦ by ext t; simp
      map_smul' := fun c x ↦ by ext t; simp }
    hB.choose
    fun x₀ ↦ norm_semigroupOrbit_le_of_bound S (zero_le_one.trans hB.choose_spec.1)
      (fun t ht ↦ hB.choose_spec.2 t ht.2) x₀

/-- Applying `semigroupOrbitCLM` produces `semigroupOrbit`. -/
@[simp, grind =]
theorem semigroupOrbitCLM_apply (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (T : ℝ)
    (x₀ : X) :
    semigroupOrbitCLM S T x₀ = semigroupOrbit S T x₀ := by rfl

/-- Operator-norm bound on `semigroupOrbitCLM S T` from a bound on `S.realOperator` over `[0, T]`.
-/
theorem norm_semigroupOrbitCLM_le_of_bound (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T C_A : ℝ} (hCA_nn : 0 ≤ C_A) (hCA : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖S.realOperator t‖ ≤ C_A) :
    ‖semigroupOrbitCLM S T‖ ≤ C_A :=
  ContinuousLinearMap.opNorm_le_bound _ hCA_nn (norm_semigroupOrbit_le_of_bound S hCA_nn hCA)

private lemma continuous_realOperator_uncurry
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) :=
  continuousOn_univ.mp
    (S.continuousOn_realOperator_apply continuous_fst.continuousOn continuous_snd.continuousOn)

private lemma continuous_realOperator_comp_projIcc
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T) (r : ℝ)
    (w : C(Set.Icc (0 : ℝ) T, X)) :
    Continuous (fun s : ℝ ↦ S.realOperator (r - s) (w (Set.projIcc 0 T hT s))) :=
  (continuous_realOperator_uncurry S).comp
    ((continuous_const.sub continuous_id).prodMk (w.continuous.comp continuous_projIcc))

/-- Variation-of-constants Duhamel integral operator on `C(Set.Icc (0 : ℝ) T, X)`, mapping `w` to
`t ↦ ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s) (w (Set.projIcc 0 T hT s))`. -/
noncomputable def duhamelIcc (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (w : C(Set.Icc (0 : ℝ) T, X)) : C(Set.Icc (0 : ℝ) T, X) where
  toFun t := ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s) (w (Set.projIcc 0 T hT s))
  continuous_toFun := by
    let f : ℝ → X := fun s ↦ w (Set.projIcc 0 T hT s)
    have hf : ContinuousOn f (Set.Ici 0) := (w.continuous.comp continuous_projIcc).continuousOn
    have hcont : Continuous (fun t : Set.Icc (0 : ℝ) T ↦ S.duhamel f 0 (t : ℝ)) :=
      (S.continuousOn_duhamel hf 0).comp_continuous continuous_subtype_val fun t ↦ t.2.1
    refine hcont.congr fun t ↦ ?_
    rw [S.duhamel_eq_add_intervalIntegral f 0 t.2.1, map_zero, zero_add]

/-- Equational unfolding of `duhamelIcc`. -/
theorem duhamelIcc_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    (w : C(Set.Icc (0 : ℝ) T, X)) :
    (duhamelIcc S hT w : Set.Icc (0 : ℝ) T → X) =
      fun t : Set.Icc (0 : ℝ) T ↦ ∫ s in (0 : ℝ)..(t : ℝ),
        S.realOperator ((t : ℝ) - s) (w (Set.projIcc 0 T hT s)) := by rfl

/-- Pointwise evaluation of `duhamelIcc`. -/
@[simp, grind =]
theorem duhamelIcc_apply (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (w : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    duhamelIcc S hT w t =
      ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s) (w (Set.projIcc 0 T hT s)) := by rfl

/-- At the initial endpoint `iccZero hT`, `duhamelIcc` vanishes. -/
theorem duhamelIcc_iccZero (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (w : C(Set.Icc (0 : ℝ) T, X)) :
    duhamelIcc S hT w (iccZero hT) = 0 := by simp [duhamelIcc_apply]

/-- `duhamelIcc` maps zero forcing to zero. -/
@[simp]
theorem duhamelIcc_zero (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) :
    duhamelIcc S hT 0 = 0 := by ext t; simp [duhamelIcc_apply]

/-- Additivity of `duhamelIcc`. -/
theorem duhamelIcc_add (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    (w₁ w₂ : C(Set.Icc (0 : ℝ) T, X)) :
    duhamelIcc S hT (w₁ + w₂) = duhamelIcc S hT w₁ + duhamelIcc S hT w₂ := by
  ext t
  simp only [duhamelIcc_apply, ContinuousMap.add_apply, map_add]
  exact intervalIntegral.integral_add
    ((continuous_realOperator_comp_projIcc S hT (t : ℝ) w₁).intervalIntegrable 0 (t : ℝ))
    ((continuous_realOperator_comp_projIcc S hT (t : ℝ) w₂).intervalIntegrable 0 (t : ℝ))

/-- Homogeneity of `duhamelIcc` under real scalar multiplication. -/
theorem duhamelIcc_smul (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (c : ℝ) (w : C(Set.Icc (0 : ℝ) T, X)) :
    duhamelIcc S hT (c • w) = c • duhamelIcc S hT w := by
  ext t
  simp only [duhamelIcc_apply, ContinuousMap.smul_apply, map_smul, intervalIntegral.integral_smul]

/-- Negation covariance of `duhamelIcc`. -/
theorem duhamelIcc_neg (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    (w : C(Set.Icc (0 : ℝ) T, X)) :
    duhamelIcc S hT (-w) = -duhamelIcc S hT w := by
  simpa only [neg_one_smul] using duhamelIcc_smul S hT (-1 : ℝ) w

/-- Subtractivity of `duhamelIcc`. -/
theorem duhamelIcc_sub (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    (w₁ w₂ : C(Set.Icc (0 : ℝ) T, X)) :
    duhamelIcc S hT (w₁ - w₂) = duhamelIcc S hT w₁ - duhamelIcc S hT w₂ := by
  simpa only [sub_eq_add_neg, duhamelIcc_neg] using duhamelIcc_add S hT w₁ (-w₂)

/-- Pointwise integral norm bound for `duhamelIcc` under an operator-norm bound `C_A` on `[0, T]`.
-/
theorem norm_duhamelIcc_apply_le_integral (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T C_A : ℝ} (hT : 0 ≤ T) (hCA : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖S.realOperator r‖ ≤ C_A)
    (w : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    ‖duhamelIcc S hT w t‖ ≤ C_A * ∫ s in (0 : ℝ)..(t : ℝ), ‖w (Set.projIcc 0 T hT s)‖ := by
  rw [duhamelIcc_apply]
  calc ‖∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s) (w (Set.projIcc 0 T hT s))‖
      ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖S.realOperator ((t : ℝ) - s) (w (Set.projIcc 0 T hT s))‖ :=
        intervalIntegral.norm_integral_le_integral_norm t.2.1
    _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), C_A * ‖w (Set.projIcc 0 T hT s)‖ := by
        refine intervalIntegral.integral_mono_on t.2.1
          ((continuous_realOperator_comp_projIcc S hT (t : ℝ) w).norm.intervalIntegrable 0 (t : ℝ))
          ((continuous_const.mul
            (w.continuous.comp continuous_projIcc).norm).intervalIntegrable 0 (t : ℝ))
          fun s hs ↦ ?_
        have hts : (t : ℝ) - s ∈ Set.Icc (0 : ℝ) T :=
          ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, t.2.2]⟩
        exact ((S.realOperator ((t : ℝ) - s)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hCA _ hts) (norm_nonneg _))
    _ = C_A * ∫ s in (0 : ℝ)..(t : ℝ), ‖w (Set.projIcc 0 T hT s)‖ :=
        intervalIntegral.integral_const_mul C_A _

/-- Pointwise uniform-norm bound `‖duhamelIcc S hT w t‖ ≤ (t : ℝ) * C_A * ‖w‖`. -/
theorem norm_duhamelIcc_apply_le (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T C_A : ℝ} (hT : 0 ≤ T) (hCA : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖S.realOperator r‖ ≤ C_A)
    (w : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    ‖duhamelIcc S hT w t‖ ≤ (t : ℝ) * C_A * ‖w‖ := by
  have hCA_nn : 0 ≤ C_A := (norm_nonneg (S.realOperator 0)).trans (hCA 0 ⟨le_rfl, hT⟩)
  have hint : ∫ s in (0 : ℝ)..(t : ℝ), ‖w (Set.projIcc 0 T hT s)‖ ≤ (t : ℝ) * ‖w‖ := by
    calc ∫ s in (0 : ℝ)..(t : ℝ), ‖w (Set.projIcc 0 T hT s)‖
        ≤ ∫ _ in (0 : ℝ)..(t : ℝ), ‖w‖ :=
          intervalIntegral.integral_mono_on t.2.1
            ((w.continuous.comp continuous_projIcc).norm.intervalIntegrable 0 (t : ℝ))
            intervalIntegrable_const fun s _ ↦ w.norm_coe_le_norm (Set.projIcc 0 T hT s)
      _ = (t : ℝ) * ‖w‖ := by simp
  calc ‖duhamelIcc S hT w t‖
      ≤ C_A * ∫ s in (0 : ℝ)..(t : ℝ), ‖w (Set.projIcc 0 T hT s)‖ :=
        norm_duhamelIcc_apply_le_integral S hT hCA w t
    _ ≤ C_A * ((t : ℝ) * ‖w‖) := mul_le_mul_of_nonneg_left hint hCA_nn
    _ = (t : ℝ) * C_A * ‖w‖ := by ring

/-- Uniform norm bound `‖duhamelIcc S hT w‖ ≤ T * C_A * ‖w‖` on `C(Set.Icc (0 : ℝ) T, X)`. -/
theorem norm_duhamelIcc_le (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T C_A : ℝ}
    (hT : 0 ≤ T) (hCA : ∀ r ∈ Set.Icc (0 : ℝ) T, ‖S.realOperator r‖ ≤ C_A)
    (w : C(Set.Icc (0 : ℝ) T, X)) :
    ‖duhamelIcc S hT w‖ ≤ T * C_A * ‖w‖ := by
  have hCA_nn : 0 ≤ C_A := (norm_nonneg (S.realOperator 0)).trans (hCA 0 ⟨le_rfl, hT⟩)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
  exact (norm_duhamelIcc_apply_le S hT hCA w t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t.2.2 hCA_nn) (norm_nonneg w))

/-- Continuous linear map bundling `duhamelIcc S hT`. -/
noncomputable def duhamelIccCLM (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) : C(Set.Icc (0 : ℝ) T, X) →L[ℝ] C(Set.Icc (0 : ℝ) T, X) :=
  let hB := exists_norm_realOperator_le S T
  LinearMap.mkContinuous
    { toFun := duhamelIcc S hT
      map_add' := duhamelIcc_add S hT
      map_smul' := duhamelIcc_smul S hT }
    (T * hB.choose)
    (norm_duhamelIcc_le S hT fun r hr ↦ hB.choose_spec.2 r hr.2)

/-- Applying `duhamelIccCLM` agrees with `duhamelIcc`. -/
@[simp, grind =]
theorem duhamelIccCLM_apply (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (w : C(Set.Icc (0 : ℝ) T, X)) :
    duhamelIccCLM S hT w = duhamelIcc S hT w := by rfl

/-- Continuity of `duhamelIcc S hT` on `C(Set.Icc (0 : ℝ) T, X)`. -/
theorem continuous_duhamelIcc (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) : Continuous (duhamelIcc S hT) :=
  (duhamelIccCLM S hT).continuous

private lemma intervalIntegrable_realOperator_sub
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {b : ℝ} (hb : 0 ≤ b) {g : ℝ → X}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 b) :
    IntervalIntegrable (fun s ↦ S.realOperator (b - s) (g s)) MeasureTheory.volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb] at hg ⊢
  obtain ⟨C_A, _, hCA⟩ := exists_norm_realOperator_le S b
  have hmeas : AEStronglyMeasurable (fun s ↦ S.realOperator (b - s) (g s))
      (volume.restrict (Set.Ioc 0 b)) :=
    (continuous_realOperator_uncurry S).comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  refine (hg.norm.const_mul C_A).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact ((S.realOperator (b - s)).le_opNorm (g s)).trans
    (mul_le_mul_of_nonneg_right (hCA (b - s) (by linarith [hs.1])) (norm_nonneg (g s)))

/-- Semigroup factorization across a Bochner interval integral: applying `S(r)` for `0 ≤ r` to
`∫ s in 0..b, S(b - s) (g s)` for `0 ≤ b` yields `∫ s in 0..b, S(r + b - s) (g s)`. -/
theorem realOperator_integral_realOperator (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (g : ℝ → X)
    (hg : IntervalIntegrable g MeasureTheory.volume 0 b) :
    S.realOperator r (∫ s in (0 : ℝ)..b, S.realOperator (b - s) (g s)) =
      ∫ s in (0 : ℝ)..b, S.realOperator (r + b - s) (g s) := by
  rw [← (S.realOperator r).intervalIntegral_comp_comm (intervalIntegrable_realOperator_sub S hb hg)]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_le : s ≤ b := (Set.uIcc_of_le hb ▸ hs).2
  change S.realOperator r (S.realOperator (b - s) (g s)) = S.realOperator (r + b - s) (g s)
  rw [← S.realOperator_add_apply r (b - s) hr (sub_nonneg.mpr hs_le), add_sub_assoc]

/-- Applying `S(r)` to the terminal Duhamel value `duhamelIcc S hT w (iccEnd hT)` gives
`∫ s in 0..T, S(r + T - s) (w s)`. -/
theorem realOperator_duhamelIcc_iccEnd (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T : ℝ} (hT : 0 ≤ T) (w : C(Set.Icc (0 : ℝ) T, X)) {r : ℝ} (hr : 0 ≤ r) :
    S.realOperator r (duhamelIcc S hT w (iccEnd hT)) =
      ∫ s in (0 : ℝ)..T, S.realOperator (r + T - s) (w (Set.projIcc 0 T hT s)) := by
  rw [duhamelIcc_apply, coe_iccEnd]
  exact realOperator_integral_realOperator S hr hT _
    ((w.continuous.comp continuous_projIcc).intervalIntegrable 0 T)

end SemigroupDuhamel

/-! ### Continuous binary Nemytskii composition and mild solution predicates -/

/-- Continuous pointwise binary composition `(x, y) ↦ (t ↦ F (x t) (y t))` on `C(α, ·)`. -/
def pairCompContinuousMap {α X Y Z : Type*} [TopologicalSpace α] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (F : X → Y → Z)
    (hF : Continuous (Function.uncurry F)) (x : C(α, X)) (y : C(α, Y)) : C(α, Z) :=
  (⟨Function.uncurry F, hF⟩ : C(X × Y, Z)).comp (x.prodMk y)

/-- Equational unfolding of `pairCompContinuousMap`. -/
theorem pairCompContinuousMap_def {α X Y Z : Type*} [TopologicalSpace α] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (F : X → Y → Z)
    (hF : Continuous (Function.uncurry F)) (x : C(α, X)) (y : C(α, Y)) :
    (pairCompContinuousMap F hF x y : α → Z) = fun t ↦ F (x t) (y t) := by rfl

/-- Pointwise evaluation of `pairCompContinuousMap`. -/
@[simp, grind =]
theorem pairCompContinuousMap_apply {α X Y Z : Type*} [TopologicalSpace α] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (F : X → Y → Z)
    (hF : Continuous (Function.uncurry F)) (x : C(α, X)) (y : C(α, Y)) (t : α) :
    pairCompContinuousMap F hF x y t = F (x t) (y t) := by rfl

/-- Joint continuity of `(x, y) ↦ pairCompContinuousMap F hF x y` on `C(α, X) × C(α, Y)` when `α`
is locally compact (in particular when `α` is compact Hausdorff such as `Set.Icc (0 : ℝ) T`). -/
theorem continuous_pairCompContinuousMap {α X Y Z : Type*} [TopologicalSpace α]
    [LocallyCompactSpace α] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {F : X → Y → Z} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun p : C(α, X) × C(α, Y) ↦ pairCompContinuousMap F hF p.1 p.2) := by
  refine (ContinuousMap.continuous_postcomp ⟨Function.uncurry F, hF⟩).comp ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  rw [ContinuousAt, ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK W hW hKW
  have hcov : ∀ t ∈ K, ∃ L : Set α, ∃ U : Set X, ∃ V : Set Y,
      IsCompact L ∧ L ∈ 𝓝 t ∧ IsOpen U ∧ IsOpen V ∧
      Set.MapsTo x₀ L U ∧ Set.MapsTo y₀ L V ∧ U ×ˢ V ⊆ W := by
    intro t ht
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hW (x₀ t) (y₀ t) (hKW ht)
    have hnhds : x₀ ⁻¹' U ∩ y₀ ⁻¹' V ∈ 𝓝 t :=
      Filter.inter_mem ((hU.preimage x₀.continuous).mem_nhds hxU)
        ((hV.preimage y₀.continuous).mem_nhds hyV)
    obtain ⟨L, hL_nhds, hL_sub, hL_comp⟩ := local_compact_nhds hnhds
    exact ⟨L, U, V, hL_comp, hL_nhds, hU, hV,
      fun s hs ↦ (hL_sub hs).1, fun s hs ↦ (hL_sub hs).2, hUV⟩
  choose! L U V hLc hLnhds hUo hVo hxL hyL hUV using hcov
  obtain ⟨F₀, hF₀_sub, hF₀_cov⟩ := hK.elim_nhds_subcover L hLnhds
  have hmem : (⋂ t ∈ F₀, {p : C(α, X) × C(α, Y) |
      Set.MapsTo p.1 (L t) (U t) ∧ Set.MapsTo p.2 (L t) (V t)}) ∈ 𝓝 (x₀, y₀) := by
    refine F₀.iInter_mem_sets.mpr fun t ht ↦ ?_
    have htK := hF₀_sub t ht
    exact prod_mem_nhds
      (ContinuousMap.eventually_mapsTo (hLc t htK) (hUo t htK) (hxL t htK))
      (ContinuousMap.eventually_mapsTo (hLc t htK) (hVo t htK) (hyL t htK))
  filter_upwards [hmem] with p hp s hsK
  obtain ⟨t, htF₀, hsL⟩ := Set.mem_iUnion₂.mp (hF₀_cov hsK)
  have htK := hF₀_sub t htF₀
  have hp_t := (Set.mem_iInter₂.mp hp) t htF₀
  exact hUV t htK ⟨hp_t.1 hsL, hp_t.2 hsL⟩

section MildPredicates

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Predicate stating that `u ∈ C([0, T]; X)` is a mild solution of `u'(t) = A u(t) + F(t, u(t))`
on `[0, T]` with respect to the strongly continuous semigroup `S`. -/
def IsMildEvolutionSolution (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (F : ℝ → X → X) (u : C(Set.Icc (0 : ℝ) T, X)) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) T,
    u t = S.realOperator (t : ℝ) (u (iccZero hT)) +
      ∫ s in (0 : ℝ)..(t : ℝ), S.realOperator ((t : ℝ) - s) (F s (u (Set.projIcc 0 T hT s)))

/-- Equational unfolding of `IsMildEvolutionSolution`. -/
theorem isMildEvolutionSolution_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (F : ℝ → X → X) (u : C(Set.Icc (0 : ℝ) T, X)) :
    IsMildEvolutionSolution S hT F u =
      (∀ t : Set.Icc (0 : ℝ) T,
        u t = S.realOperator (t : ℝ) (u (iccZero hT)) +
          ∫ s in (0 : ℝ)..(t : ℝ),
            S.realOperator ((t : ℝ) - s) (F s (u (Set.projIcc 0 T hT s)))) := by rfl

/-- Logical unfolding of `IsMildEvolutionSolution`. -/
@[simp, grind =]
theorem isMildEvolutionSolution_iff {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {T : ℝ}
    {hT : 0 ≤ T} {F : ℝ → X → X} {u : C(Set.Icc (0 : ℝ) T, X)} :
    IsMildEvolutionSolution S hT F u ↔
      ∀ t : Set.Icc (0 : ℝ) T,
        u t = S.realOperator (t : ℝ) (u (iccZero hT)) +
          ∫ s in (0 : ℝ)..(t : ℝ),
            S.realOperator ((t : ℝ) - s) (F s (u (Set.projIcc 0 T hT s))) := by rfl

/-- Predicate stating that `(x, y) ∈ C([0, T]; X) × C([0, T]; X)` is a mild solution of the coupled
evolution system driven by `(F, G)` subject to the proportional controllability condition
`x(T) - a • x(0) = k • (y(T) - b • y(0))`. -/
def IsMutualControlMildSolution (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {T : ℝ}
    (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X) (x y : C(Set.Icc (0 : ℝ) T, X)) : Prop :=
  (∀ t : Set.Icc (0 : ℝ) T,
    x t = S.realOperator (t : ℝ) (x (iccZero hT)) +
      ∫ s in (0 : ℝ)..(t : ℝ),
        S.realOperator ((t : ℝ) - s) (F (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)))) ∧
  (∀ t : Set.Icc (0 : ℝ) T,
    y t = S.realOperator (t : ℝ) (y (iccZero hT)) +
      ∫ s in (0 : ℝ)..(t : ℝ),
        S.realOperator ((t : ℝ) - s) (G (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)))) ∧
  x (iccEnd hT) - a • x (iccZero hT) = k • (y (iccEnd hT) - b • y (iccZero hT))

/-- Equational unfolding of `IsMutualControlMildSolution`. -/
theorem isMutualControlMildSolution_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    {T : ℝ} (hT : 0 ≤ T) (a b k : ℝ) (F G : X → X → X) (x y : C(Set.Icc (0 : ℝ) T, X)) :
    IsMutualControlMildSolution S hT a b k F G x y =
      ((∀ t : Set.Icc (0 : ℝ) T,
        x t = S.realOperator (t : ℝ) (x (iccZero hT)) +
          ∫ s in (0 : ℝ)..(t : ℝ),
            S.realOperator ((t : ℝ) - s)
              (F (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)))) ∧
      (∀ t : Set.Icc (0 : ℝ) T,
        y t = S.realOperator (t : ℝ) (y (iccZero hT)) +
          ∫ s in (0 : ℝ)..(t : ℝ),
            S.realOperator ((t : ℝ) - s)
              (G (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)))) ∧
      x (iccEnd hT) - a • x (iccZero hT) = k • (y (iccEnd hT) - b • y (iccZero hT))) := by rfl

/-- Logical unfolding of `IsMutualControlMildSolution`. -/
@[simp, grind =]
theorem isMutualControlMildSolution_iff {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {T : ℝ} {hT : 0 ≤ T} {a b k : ℝ} {F G : X → X → X} {x y : C(Set.Icc (0 : ℝ) T, X)} :
    IsMutualControlMildSolution S hT a b k F G x y ↔
      (∀ t : Set.Icc (0 : ℝ) T,
        x t = S.realOperator (t : ℝ) (x (iccZero hT)) +
          ∫ s in (0 : ℝ)..(t : ℝ),
            S.realOperator ((t : ℝ) - s)
              (F (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)))) ∧
      (∀ t : Set.Icc (0 : ℝ) T,
        y t = S.realOperator (t : ℝ) (y (iccZero hT)) +
          ∫ s in (0 : ℝ)..(t : ℝ),
            S.realOperator ((t : ℝ) - s)
              (G (x (Set.projIcc 0 T hT s)) (y (Set.projIcc 0 T hT s)))) ∧
      x (iccEnd hT) - a • x (iccZero hT) = k • (y (iccEnd hT) - b • y (iccZero hT)) := by rfl

/-- Characterization of `IsMutualControlMildSolution` in `C(Set.Icc (0 : ℝ) T, X)` via
`semigroupOrbit`, `duhamelIcc`, and `pairCompContinuousMap` when `F` and `G` are continuous. -/
theorem isMutualControlMildSolution_iff_duhamelIcc [CompleteSpace X]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {T : ℝ} (hT : 0 ≤ T) {a b k : ℝ}
    {F G : X → X → X} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) {x y : C(Set.Icc (0 : ℝ) T, X)} :
    IsMutualControlMildSolution S hT a b k F G x y ↔
      x = semigroupOrbit S T (x (iccZero hT)) +
            duhamelIcc S hT (pairCompContinuousMap F hF x y) ∧
      y = semigroupOrbit S T (y (iccZero hT)) +
            duhamelIcc S hT (pairCompContinuousMap G hG x y) ∧
      x (iccEnd hT) - a • x (iccZero hT) = k • (y (iccEnd hT) - b • y (iccZero hT)) := by
  simp only [isMutualControlMildSolution_iff, DFunLike.ext_iff, ContinuousMap.add_apply,
    semigroupOrbit_apply, duhamelIcc_apply, pairCompContinuousMap_apply]

end MildPredicates

/-! ### Compact `C₀`-semigroups and Arzelà–Ascoli Duhamel compactness -/

/-- A strongly continuous semigroup `S` is compact if `S t` is a compact operator for every strictly
positive time `t > 0`. -/
def IsCompactSemigroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) : Prop :=
  ∀ t : ℝ≥0, 0 < t → IsCompactOperator (S t)

/-- Equational unfolding of `IsCompactSemigroup`. -/
theorem isCompactSemigroup_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) :
    IsCompactSemigroup S = (∀ t : ℝ≥0, 0 < t → IsCompactOperator (S t)) := by rfl

/-- Logical unfolding of `IsCompactSemigroup`. -/
@[simp, grind =]
theorem isCompactSemigroup_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} :
    IsCompactSemigroup S ↔ ∀ t : ℝ≥0, 0 < t → IsCompactOperator (S t) := by rfl

/-- At every strictly positive real time `0 < t`, `S.realOperator t` is a compact operator. -/
theorem IsCompactSemigroup.isCompactOperator_realOperator {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    (hS : IsCompactSemigroup S) {t : ℝ} (ht : 0 < t) :
    IsCompactOperator (S.realOperator t) := by
  rw [S.realOperator_def]
  exact hS t.toNNReal (Real.toNNReal_pos.mpr ht)

section CompactSemigroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Operator-norm continuity on `(0, ∞)` for a compact strongly continuous semigroup on a Banach
space. -/
theorem IsCompactSemigroup.continuousOn_realOperator_Ioi
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} (hS : IsCompactSemigroup S) :
    ContinuousOn S.realOperator (Set.Ioi (0 : ℝ)) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ : ℝ := t₀ / 2
  have hδ : 0 < δ := half_pos ht₀_pos
  have htd₀ : 0 < t₀ - δ := by dsimp [δ]; linarith
  let K : Set X := closure ((S.realOperator δ : X →ₗ[ℝ] X) '' Metric.closedBall 0 1)
  have hK : IsCompact K :=
    (hS.isCompactOperator_realOperator hδ).isCompact_closure_image_closedBall
      (f := (S.realOperator δ : X →ₗ[ℝ] X)) 1
  obtain ⟨C_A, hCA1, hCA⟩ := exists_norm_realOperator_le S (2 * t₀)
  have hCA_pos : 0 < C_A := lt_of_lt_of_le zero_lt_one hCA1
  let ι := Set.Icc (0 : ℝ) (2 * t₀)
  let F : ι → X → X := fun r y ↦ S.realOperator (r : ℝ) y
  have hEq_all : Equicontinuous F := fun x₀ ↦ Metric.equicontinuousAt_iff.mpr fun ε' hε' ↦ by
    refine ⟨ε' / C_A, div_pos hε' hCA_pos, fun x hx r ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    change ‖S.realOperator (r : ℝ) x - S.realOperator (r : ℝ) x₀‖ < ε'
    rw [← map_sub]
    calc ‖S.realOperator (r : ℝ) (x - x₀)‖
        ≤ C_A * ‖x - x₀‖ := ((S.realOperator (r : ℝ)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hCA (r : ℝ) r.2.2) (norm_nonneg _))
      _ < C_A * (ε' / C_A) := by
          rw [← dist_eq_norm]; exact mul_lt_mul_of_pos_left hx hCA_pos
      _ = ε' := mul_div_cancel₀ ε' hCA_pos.ne'
  have hEq : EquicontinuousOn F K := hEq_all.equicontinuousOn K
  let r₀ : ι := ⟨t₀ - δ, htd₀.le, by dsimp [δ]; linarith⟩
  have hUnif : TendstoUniformlyOn F (fun y ↦ S.realOperator (t₀ - δ) y) (𝓝 r₀) K :=
    hEq.tendstoUniformlyOn_of_tendsto hK fun y _ ↦
      (S.continuous_realOperator_apply y).continuousAt.comp continuous_subtype_val.continuousAt
  obtain ⟨η₁, hη₁_pos, hη₁⟩ :=
    Metric.eventually_nhds_iff.mp (Metric.tendstoUniformlyOn_iff.mp hUnif (ε / 2) (half_pos hε))
  refine ⟨min (δ / 2) η₁, lt_min (half_pos hδ) hη₁_pos, fun t ht ↦ ?_⟩
  have ht_abs : |t - t₀| < min (δ / 2) η₁ := by simpa [Real.dist_eq] using ht
  have ht_δ : 0 ≤ t - δ := by
    have := (abs_lt.mp (ht_abs.trans_le (min_le_left _ _))).1
    dsimp [δ] at this ⊢; linarith
  have ht_ub : t - δ ≤ 2 * t₀ := by
    have := (abs_lt.mp (ht_abs.trans_le (min_le_left _ _))).2
    dsimp [δ] at this ⊢; linarith
  let r : ι := ⟨t - δ, ht_δ, ht_ub⟩
  have hr_dist : dist r r₀ < η₁ := by
    change |(t - δ) - (t₀ - δ)| < η₁
    simpa [sub_sub_sub_cancel_right] using ht_abs.trans_le (min_le_right _ _)
  have hK_bound : ∀ y ∈ K, ‖(S.realOperator (t - δ) - S.realOperator (t₀ - δ)) y‖ ≤ ε / 2 := by
    intro y hy
    have hdist := hη₁ hr_dist y hy
    rw [dist_comm, dist_eq_norm] at hdist
    exact hdist.le
  have hfac : S.realOperator t - S.realOperator t₀ =
      (S.realOperator (t - δ) - S.realOperator (t₀ - δ)).comp (S.realOperator δ) := by
    have h1 : S.realOperator t = (S.realOperator (t - δ)).comp (S.realOperator δ) := by
      rw [← S.realOperator_add (t - δ) δ ht_δ hδ.le, sub_add_cancel]
    have h2 : S.realOperator t₀ = (S.realOperator (t₀ - δ)).comp (S.realOperator δ) := by
      rw [← S.realOperator_add (t₀ - δ) δ htd₀.le hδ.le, sub_add_cancel]
    rw [h1, h2, ContinuousLinearMap.sub_comp]
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (b := ε / 2) ?_ (half_lt_self hε)
  rw [hfac]
  refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ ?_
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : X := ‖x‖⁻¹ • x
    have hu_mem : S.realOperator δ u ∈ K := by
      refine subset_closure ⟨u, ?_, rfl⟩
      simp only [Metric.mem_closedBall, dist_zero_right, u, norm_smul, norm_inv,
        Real.norm_of_nonneg (norm_nonneg x), inv_mul_cancel₀ hx_pos.ne', le_rfl]
    have hxu : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne']
    have hlhs : ((S.realOperator (t - δ) - S.realOperator (t₀ - δ)).comp (S.realOperator δ)) x =
        ‖x‖ • ((S.realOperator (t - δ) - S.realOperator (t₀ - δ)) (S.realOperator δ u)) := by
      conv_lhs => rw [ContinuousLinearMap.comp_apply, hxu, map_smul, map_smul]
    rw [hlhs, norm_smul, Real.norm_of_nonneg (norm_nonneg x), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK_bound _ hu_mem) (norm_nonneg x)

/-- Pointwise relative compactness of the Duhamel operator on a Banach space: for a compact
semigroup `S`, `0 ≤ T`, `t ∈ [0, T]`, and bounded `W ⊆ C([0, T]; X)`, the set
`{duhamelIcc S hT w t | w ∈ W}` has compact closure in `X`. -/
theorem IsCompactSemigroup.isCompact_closure_duhamel_eval
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} (hS : IsCompactSemigroup S) {T : ℝ}
    (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) {W : Set C(Set.Icc (0 : ℝ) T, X)}
    (hW : Bornology.IsBounded W) :
    IsCompact (closure ((fun w ↦ duhamelIcc S hT w t) '' W)) := by
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
  · have ht_eq : t = iccZero hT := Subtype.ext ht0.symm
    refine (Set.finite_singleton (0 : X)).totallyBounded.subset ?_
    rintro _ ⟨w, -, rfl⟩; simp [ht_eq]
  · obtain ⟨R, hR⟩ := hW.subset_closedBall 0
    let M : ℝ := max R 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hW_bound : ∀ w ∈ W, ‖w‖ ≤ M := fun w hw ↦ by
      have hwR : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw
      exact hwR.trans (le_max_left R 1)
    obtain ⟨C_A, hCA1, hCA⟩ := exists_norm_realOperator_le S T
    have hCA_pos : 0 < C_A := lt_of_lt_of_le zero_lt_one hCA1
    rw [Metric.totallyBounded_iff]
    intro r hr
    let τ : ℝ := (t : ℝ)
    let δ : ℝ := min (τ / 2) (r / (4 * C_A * M))
    have hδ_pos : 0 < δ := lt_min (half_pos ht_pos) (div_pos hr (by positivity))
    have hτδ_nn : 0 ≤ τ - δ := by linarith [min_le_left (τ / 2) (r / (4 * C_A * M))]
    have hδ_ub : C_A * M * |τ - (τ - δ)| < r / 2 := by
      have habs : |τ - (τ - δ)| = δ := by rw [sub_sub_cancel, abs_of_pos hδ_pos]
      rw [habs]
      calc C_A * M * δ ≤ C_A * M * (r / (4 * C_A * M)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = r / 4 := by field_simp
        _ < r / 2 := by linarith
    have hcomp_δ : IsCompact (closure ((S.realOperator δ : X →ₗ[ℝ] X) ''
        Metric.closedBall 0 (T * C_A * M))) :=
      (hS.isCompactOperator_realOperator hδ_pos).isCompact_closure_image_closedBall
        (f := (S.realOperator δ : X →ₗ[ℝ] X)) (T * C_A * M)
    obtain ⟨Z, hZ_fin, hZ_cov⟩ := Metric.totallyBounded_iff.mp
      (hcomp_δ.totallyBounded.subset subset_closure) (r / 2) (half_pos hr)
    refine ⟨Z, hZ_fin, ?_⟩
    rintro _ ⟨w, hwW, rfl⟩
    let g : ℝ → X := fun s ↦ w (Set.projIcc 0 T hT s)
    have hg_cont : Continuous g := w.continuous.comp continuous_projIcc
    have hsplit : duhamelIcc S hT w t =
        (∫ s in (0 : ℝ)..(τ - δ), S.realOperator (τ - s) (g s)) +
          ∫ s in (τ - δ)..τ, S.realOperator (τ - s) (g s) := by
      rw [duhamelIcc_apply]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_realOperator_comp_projIcc S hT τ w).intervalIntegrable 0 (τ - δ))
        ((continuous_realOperator_comp_projIcc S hT τ w).intervalIntegrable (τ - δ) τ)).symm
    let u_w : X := ∫ s in (0 : ℝ)..(τ - δ), S.realOperator ((τ - δ) - s) (g s)
    have hfac : ∫ s in (0 : ℝ)..(τ - δ), S.realOperator (τ - s) (g s) = S.realOperator δ u_w := by
      symm
      simpa only [u_w, add_sub_cancel] using
        realOperator_integral_realOperator S hδ_pos.le hτδ_nn g (hg_cont.intervalIntegrable 0 _)
    have hu_ball : u_w ∈ Metric.closedBall 0 (T * C_A * M) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hτδ_Icc : τ - δ ∈ Set.Icc (0 : ℝ) T := ⟨hτδ_nn, by linarith [t.2.2]⟩
      have hu_eq : u_w = duhamelIcc S hT w ⟨τ - δ, hτδ_Icc⟩ := rfl
      rw [hu_eq]
      exact (norm_duhamelIcc_apply_le S hT (fun s hs ↦ hCA s hs.2) w ⟨τ - δ, hτδ_Icc⟩).trans
        (mul_le_mul (mul_le_mul_of_nonneg_right hτδ_Icc.2 hCA_pos.le) (hW_bound w hwW)
          (norm_nonneg w) (by positivity))
    obtain ⟨z, hzZ, hz_dist⟩ := Set.mem_iUnion₂.mp (hZ_cov ⟨u_w, hu_ball, rfl⟩)
    let v_w : X := ∫ s in (τ - δ)..τ, S.realOperator (τ - s) (g s)
    have hv_norm : ‖v_w‖ < r / 2 := by
      refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_)
        hδ_ub
      have hs_Ioc : s ∈ Set.Ioc (τ - δ) τ := by
        simpa [Set.uIoc_of_le (by linarith : τ - δ ≤ τ)] using hs
      exact ((S.realOperator (τ - s)).le_opNorm (g s)).trans
        (mul_le_mul (hCA (τ - s) (by linarith [hs_Ioc.1, t.2.2]))
          ((w.norm_coe_le_norm _).trans (hW_bound w hwW)) (norm_nonneg _) hCA_pos.le)
    refine Set.mem_iUnion₂.mpr ⟨z, hzZ, ?_⟩
    dsimp only
    rw [Metric.mem_ball, hsplit, hfac]
    calc dist (S.realOperator δ u_w + v_w) z
        ≤ dist (S.realOperator δ u_w + v_w) (S.realOperator δ u_w) +
            dist (S.realOperator δ u_w) z := dist_triangle _ _ _
      _ = ‖v_w‖ + dist (S.realOperator δ u_w) z := by simp [dist_eq_norm]
      _ < r / 2 + r / 2 := add_lt_add hv_norm hz_dist
      _ = r := add_halves r

private lemma equicontinuous_image_duhamelIcc
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} (hS : IsCompactSemigroup S) {T : ℝ}
    (hT : 0 ≤ T) {W : Set C(Set.Icc (0 : ℝ) T, X)} (hW : Bornology.IsBounded W) :
    Equicontinuous (fun f : (duhamelIcc S hT '' W) ↦ (f.1 : Set.Icc (0 : ℝ) T → X)) := by
  obtain ⟨R, hR⟩ := hW.subset_closedBall 0
  let M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hW_bound : ∀ w ∈ W, ‖w‖ ≤ M := fun w hw ↦ by
    have hwR : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw
    exact hwR.trans (le_max_left R 1)
  obtain ⟨C_A, hCA1, hCA⟩ := exists_norm_realOperator_le S T
  have hCA_pos : 0 < C_A := lt_of_lt_of_le zero_lt_one hCA1
  intro t₀
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  rcases eq_or_lt_of_le t₀.2.1 with ht₀_zero | ht₀_pos
  · have ht₀_eq : t₀ = iccZero hT := Subtype.ext ht₀_zero.symm
    refine ⟨ε / (2 * C_A * M), div_pos hε (by positivity), fun t ht ⟨_, w, hwW, rfl⟩ ↦ ?_⟩
    have ht_lt : (t : ℝ) < ε / (2 * C_A * M) := by
      have : |(t : ℝ) - (t₀ : ℝ)| < ε / (2 * C_A * M) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using ht
      rwa [← ht₀_zero, sub_zero, abs_of_nonneg t.2.1] at this
    rw [ht₀_eq, duhamelIcc_iccZero, dist_zero_left]
    calc ‖duhamelIcc S hT w t‖
        ≤ (t : ℝ) * C_A * ‖w‖ := norm_duhamelIcc_apply_le S hT (fun s hs ↦ hCA s hs.2) w t
      _ ≤ (t : ℝ) * C_A * M :=
          mul_le_mul_of_nonneg_left (hW_bound w hwW) (mul_nonneg t.2.1 hCA_pos.le)
      _ < (ε / (2 * C_A * M)) * C_A * M := by
          simpa [mul_assoc] using mul_lt_mul_of_pos_right ht_lt (mul_pos hCA_pos hM_pos)
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  · let τ₀ : ℝ := (t₀ : ℝ)
    let δ : ℝ := min (τ₀ / 4) (ε / (8 * C_A * M))
    have hδ_pos : 0 < δ := lt_min (by dsimp [τ₀]; linarith) (div_pos hε (by positivity))
    have huc : UniformContinuousOn S.realOperator (Set.Icc δ T) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (hS.continuousOn_realOperator_Ioi.mono fun s hs ↦ lt_of_lt_of_le hδ_pos hs.1)
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp huc
      (ε / (4 * (T + 1) * M)) (div_pos hε (by positivity))
    let η : ℝ := min (min (τ₀ / 4) (ε / (4 * C_A * M))) η₁
    have hη_pos : 0 < η :=
      lt_min (lt_min (by dsimp [τ₀]; linarith) (div_pos hε (by positivity))) hη₁_pos
    refine ⟨η, hη_pos, fun t ht ⟨_, w, hwW, rfl⟩ ↦ ?_⟩
    have ht_abs : |(t : ℝ) - τ₀| < η := by simpa [Subtype.dist_eq, Real.dist_eq, τ₀] using ht
    let a : ℝ := min (t : ℝ) τ₀
    let b : ℝ := max (t : ℝ) τ₀
    have hab : a ≤ b := min_le_max
    have hb_le : b ≤ T := max_le t.2.2 t₀.2.2
    have hba_eq : b - a = |(t : ℝ) - τ₀| :=
      (max_sub_min_eq_abs (t : ℝ) τ₀).trans (abs_sub_comm _ _)
    have ha_gt : δ < a := by
      have h1 : |(t : ℝ) - τ₀| < τ₀ / 4 :=
        ht_abs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : δ ≤ τ₀ / 4 := min_le_left _ _
      have h3 : (t : ℝ) > 3 * τ₀ / 4 := by linarith [(abs_lt.mp h1).1]
      have h4 : τ₀ / 2 < a := lt_min (by linarith) (by linarith)
      linarith
    have haδ_nn : 0 ≤ a - δ := sub_nonneg.mpr ha_gt.le
    let g : ℝ → X := fun s ↦ w (Set.projIcc 0 T hT s)
    have hg_norm : ∀ s : ℝ, ‖g s‖ ≤ M := fun s ↦ (w.norm_coe_le_norm _).trans (hW_bound w hwW)
    have hdist_eq : dist (duhamelIcc S hT w t₀) (duhamelIcc S hT w t) =
        ‖(∫ s in (0 : ℝ)..b, S.realOperator (b - s) (g s)) -
          ∫ s in (0 : ℝ)..a, S.realOperator (a - s) (g s)‖ := by
      rcases le_total (t : ℝ) τ₀ with hle | hle
      · rw [dist_eq_norm, duhamelIcc_apply, duhamelIcc_apply]
        dsimp only [a, b, τ₀, g]
        rw [min_eq_left hle, max_eq_right hle]
      · rw [dist_comm, dist_eq_norm, duhamelIcc_apply, duhamelIcc_apply]
        dsimp only [a, b, τ₀, g]
        rw [min_eq_right hle, max_eq_left hle]
    have hsplit_b : ∫ s in (0 : ℝ)..b, S.realOperator (b - s) (g s) =
        ((∫ s in (0 : ℝ)..(a - δ), S.realOperator (b - s) (g s)) +
          ∫ s in (a - δ)..a, S.realOperator (b - s) (g s)) +
          ∫ s in a..b, S.realOperator (b - s) (g s) := by
      have hb1 := (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_realOperator_comp_projIcc S hT b w).intervalIntegrable (μ := volume) 0 a)
        ((continuous_realOperator_comp_projIcc S hT b w).intervalIntegrable (μ := volume) a b)).symm
      have hb2 := (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_realOperator_comp_projIcc S hT b w).intervalIntegrable (μ := volume) 0 (a - δ))
        ((continuous_realOperator_comp_projIcc S hT b w).intervalIntegrable
          (μ := volume) (a - δ) a)).symm
      exact hb1.trans (congrArg (· + _) hb2)
    have hsplit_a : ∫ s in (0 : ℝ)..a, S.realOperator (a - s) (g s) =
        (∫ s in (0 : ℝ)..(a - δ), S.realOperator (a - s) (g s)) +
          ∫ s in (a - δ)..a, S.realOperator (a - s) (g s) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_realOperator_comp_projIcc S hT a w).intervalIntegrable 0 (a - δ))
        ((continuous_realOperator_comp_projIcc S hT a w).intervalIntegrable (a - δ) a)).symm
    have hsub_main : (∫ s in (0 : ℝ)..(a - δ), S.realOperator (b - s) (g s)) -
        (∫ s in (0 : ℝ)..(a - δ), S.realOperator (a - s) (g s)) =
        ∫ s in (0 : ℝ)..(a - δ), (S.realOperator (b - s) - S.realOperator (a - s)) (g s) := by
      simpa only [sub_apply] using (intervalIntegral.integral_sub
        ((continuous_realOperator_comp_projIcc S hT b w).intervalIntegrable 0 (a - δ))
        ((continuous_realOperator_comp_projIcc S hT a w).intervalIntegrable 0 (a - δ))).symm
    have hI1 : ‖∫ s in (0 : ℝ)..(a - δ),
        (S.realOperator (b - s) - S.realOperator (a - s)) (g s)‖ < ε / 4 := by
      have hconst : ‖∫ s in (0 : ℝ)..(a - δ),
          (S.realOperator (b - s) - S.realOperator (a - s)) (g s)‖ ≤
          (ε / (4 * (T + 1))) * |(a - δ) - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        have hs_Ioc : s ∈ Set.Ioc 0 (a - δ) := by simpa [Set.uIoc_of_le haδ_nn] using hs
        have hbs : b - s ∈ Set.Icc δ T := ⟨by linarith [hs_Ioc.2], by linarith [hs_Ioc.1]⟩
        have has : a - s ∈ Set.Icc δ T := ⟨by linarith [hs_Ioc.2], by linarith [hs_Ioc.1]⟩
        have hba_lt : dist (b - s) (a - s) < η₁ := by
          rw [Real.dist_eq, sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.mpr hab), hba_eq]
          exact ht_abs.trans_le (min_le_right _ _)
        have hop : ‖S.realOperator (b - s) - S.realOperator (a - s)‖ ≤ ε / (4 * (T + 1) * M) := by
          rw [← dist_eq_norm]
          exact (hη₁ (b - s) hbs (a - s) has hba_lt).le
        calc ‖(S.realOperator (b - s) - S.realOperator (a - s)) (g s)‖
            ≤ ‖S.realOperator (b - s) - S.realOperator (a - s)‖ * ‖g s‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (ε / (4 * (T + 1) * M)) * M :=
              mul_le_mul hop (hg_norm s) (norm_nonneg _) (by positivity)
          _ = ε / (4 * (T + 1)) := by field_simp
      have hlen : |(a - δ) - 0| < T + 1 := by rw [sub_zero, abs_of_nonneg haδ_nn]; linarith
      calc ‖∫ s in (0 : ℝ)..(a - δ), (S.realOperator (b - s) - S.realOperator (a - s)) (g s)‖
          ≤ (ε / (4 * (T + 1))) * |(a - δ) - 0| := hconst
        _ < (ε / (4 * (T + 1))) * (T + 1) :=
            mul_lt_mul_of_pos_left hlen (div_pos hε (by positivity))
        _ = ε / 4 := by field_simp
    have hI_δ : ∀ r : ℝ, r ≤ T → ‖∫ s in (a - δ)..a, S.realOperator (r - s) (g s)‖ ≤ ε / 8 := by
      intro r hrT
      calc ‖∫ s in (a - δ)..a, S.realOperator (r - s) (g s)‖
          ≤ (C_A * M) * |a - (a - δ)| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
            have hs_Ioc : s ∈ Set.Ioc (a - δ) a := by
              simpa [Set.uIoc_of_le (by linarith : a - δ ≤ a)] using hs
            exact ((S.realOperator (r - s)).le_opNorm _).trans
              (mul_le_mul (hCA (r - s) (by linarith [hs_Ioc.1])) (hg_norm s)
                (norm_nonneg _) hCA_pos.le)
        _ = C_A * M * δ := by rw [sub_sub_cancel, abs_of_pos hδ_pos]
        _ ≤ C_A * M * (ε / (8 * C_A * M)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε / 8 := by field_simp
    have hI2 := hI_δ b hb_le
    have hI3 := hI_δ a (hab.trans hb_le)
    have hI4 : ‖∫ s in a..b, S.realOperator (b - s) (g s)‖ < ε / 4 := by
      have hba_lt : |(t : ℝ) - τ₀| < ε / (4 * C_A * M) :=
        ht_abs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      calc ‖∫ s in a..b, S.realOperator (b - s) (g s)‖
          ≤ (C_A * M) * |b - a| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
            have hs_Ioc : s ∈ Set.Ioc a b := by simpa [Set.uIoc_of_le hab] using hs
            exact ((S.realOperator (b - s)).le_opNorm _).trans
              (mul_le_mul (hCA (b - s) (by linarith [hs_Ioc.1])) (hg_norm s)
                (norm_nonneg _) hCA_pos.le)
        _ = C_A * M * |(t : ℝ) - τ₀| := by rw [abs_of_nonneg (sub_nonneg.mpr hab), hba_eq]
        _ < C_A * M * (ε / (4 * C_A * M)) := mul_lt_mul_of_pos_left hba_lt (by positivity)
        _ = ε / 4 := by field_simp
    rw [hdist_eq, hsplit_b, hsplit_a]
    have h_rearrange :
        (((∫ s in (0 : ℝ)..(a - δ), S.realOperator (b - s) (g s)) +
          ∫ s in (a - δ)..a, S.realOperator (b - s) (g s)) +
          ∫ s in a..b, S.realOperator (b - s) (g s)) -
        ((∫ s in (0 : ℝ)..(a - δ), S.realOperator (a - s) (g s)) +
          ∫ s in (a - δ)..a, S.realOperator (a - s) (g s)) =
        (((∫ s in (0 : ℝ)..(a - δ), S.realOperator (b - s) (g s)) -
          (∫ s in (0 : ℝ)..(a - δ), S.realOperator (a - s) (g s))) +
          ((∫ s in (a - δ)..a, S.realOperator (b - s) (g s)) -
            ∫ s in (a - δ)..a, S.realOperator (a - s) (g s))) +
          ∫ s in a..b, S.realOperator (b - s) (g s) := by abel
    rw [h_rearrange, hsub_main]
    refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add le_rfl (norm_sub_le _ _))) le_rfl)) ?_
    linarith

/-- Uniform Arzelà–Ascoli compactness of the Duhamel operator: for a compact `C₀`-semigroup `S` on
a Banach space `X`, `0 ≤ T`, and a bounded subset `W ⊆ C([0, T]; X)`, the image
`duhamelIcc S hT '' W` has compact closure in `C([0, T]; X)`. -/
theorem IsCompactSemigroup.isCompact_closure_image_duhamelIcc
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} (hS : IsCompactSemigroup S) {T : ℝ}
    (hT : 0 ≤ T) {W : Set C(Set.Icc (0 : ℝ) T, X)} (hW : Bornology.IsBounded W) :
    IsCompact (closure (duhamelIcc S hT '' W)) := by
  let α := Set.Icc (0 : ℝ) T
  let 𝔖 : Set (Set α) := {K : Set α | IsCompact K}
  have hrng : IsClosed (Set.range (ContinuousMap.toUniformOnFunIsCompact (α := α) (β := X))) := by
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  have hclemb : IsClosedEmbedding (UniformOnFun.ofFun 𝔖 ∘ (fun f : C(α, X) ↦ (f : α → X))) :=
    ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, hrng⟩
  have heq := equicontinuous_image_duhamelIcc hS hT hW
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (𝔖 := 𝔖) (fun _ hK ↦ hK) hclemb
    (fun K _ ↦ heq.equicontinuousOn K) fun _ _ t _ ↦ ?_
  refine ⟨closure ((fun w ↦ duhamelIcc S hT w t) '' W),
    hS.isCompact_closure_duhamel_eval hT t hW, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact subset_closure ⟨w, hw, rfl⟩

end CompactSemigroup

/-! ### Bielecki-type norms, exponential integral estimates, and `WithBielecki` -/

section BieleckiSeminorm

variable {X : Type*} [SeminormedAddCommGroup X] {T : ℝ}

/-- The Bielecki norm `⨆ t : Set.Icc (0 : ℝ) T, Real.exp (-θ * (t : ℝ)) * ‖u t‖` on
`C(Set.Icc (0 : ℝ) T, X)`. -/
noncomputable def bieleckiNorm (θ : ℝ) (u : C(Set.Icc (0 : ℝ) T, X)) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) T, Real.exp (-θ * (t : ℝ)) * ‖u t‖

/-- Equational unfolding of `bieleckiNorm`. -/
theorem bieleckiNorm_def (θ : ℝ) (u : C(Set.Icc (0 : ℝ) T, X)) :
    bieleckiNorm θ u = ⨆ t : Set.Icc (0 : ℝ) T, Real.exp (-θ * (t : ℝ)) * ‖u t‖ := by rfl

/-- The Bielecki metric `bieleckiNorm θ (u - v)` on `C(Set.Icc (0 : ℝ) T, X)`. -/
noncomputable def bieleckiDist (θ : ℝ) (u v : C(Set.Icc (0 : ℝ) T, X)) : ℝ :=
  bieleckiNorm θ (u - v)

/-- Equational unfolding of `bieleckiDist`. -/
theorem bieleckiDist_def (θ : ℝ) (u v : C(Set.Icc (0 : ℝ) T, X)) :
    bieleckiDist θ u v = bieleckiNorm θ (u - v) := by rfl

private lemma bddAbove_bielecki_range (θ : ℝ) (u : C(Set.Icc (0 : ℝ) T, X)) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ) T ↦ Real.exp (-θ * (t : ℝ)) * ‖u t‖) :=
  (isCompact_range
    ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
      u.continuous.norm)).bddAbove

/-- At `θ = 0`, the Bielecki norm coincides with the uniform supremum norm `‖u‖`. -/
@[simp]
theorem bieleckiNorm_zero (u : C(Set.Icc (0 : ℝ) T, X)) : bieleckiNorm 0 u = ‖u‖ := by
  simp [bieleckiNorm, ContinuousMap.norm_eq_iSup_norm]

/-- Nonnegativity of `bieleckiNorm`. -/
theorem bieleckiNorm_nonneg (θ : ℝ) (u : C(Set.Icc (0 : ℝ) T, X)) : 0 ≤ bieleckiNorm θ u :=
  Real.sSup_nonneg (by rintro _ ⟨_, rfl⟩; positivity)

/-- Pointwise weighted bound `Real.exp (-θ * t) * ‖u t‖ ≤ bieleckiNorm θ u`. -/
theorem exp_mul_norm_apply_le_bieleckiNorm (θ : ℝ) (u : C(Set.Icc (0 : ℝ) T, X))
    (t : Set.Icc (0 : ℝ) T) :
    Real.exp (-θ * (t : ℝ)) * ‖u t‖ ≤ bieleckiNorm θ u :=
  le_ciSup (bddAbove_bielecki_range θ u) t

/-- Pointwise unweighted bound `‖u t‖ ≤ Real.exp (θ * t) * bieleckiNorm θ u`. -/
theorem norm_apply_le_exp_mul_bieleckiNorm (θ : ℝ) (u : C(Set.Icc (0 : ℝ) T, X))
    (t : Set.Icc (0 : ℝ) T) :
    ‖u t‖ ≤ Real.exp (θ * (t : ℝ)) * bieleckiNorm θ u := by
  have h := mul_le_mul_of_nonneg_left (exp_mul_norm_apply_le_bieleckiNorm θ u t)
    (Real.exp_nonneg (θ * (t : ℝ)))
  have hexp : Real.exp (θ * (t : ℝ)) * (Real.exp (-θ * (t : ℝ)) * ‖u t‖) = ‖u t‖ := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rwa [hexp] at h

/-- Upper-bound characterization of `bieleckiNorm θ u ≤ C` for `0 ≤ C`. -/
theorem bieleckiNorm_le_iff {θ C : ℝ} (hC : 0 ≤ C) (u : C(Set.Icc (0 : ℝ) T, X)) :
    bieleckiNorm θ u ≤ C ↔ ∀ t : Set.Icc (0 : ℝ) T, Real.exp (-θ * (t : ℝ)) * ‖u t‖ ≤ C :=
  ⟨fun h t ↦ (exp_mul_norm_apply_le_bieleckiNorm θ u t).trans h,
    fun h ↦ Real.sSup_le (by rintro _ ⟨t, rfl⟩; exact h t) hC⟩

/-- `bieleckiNorm` of the zero function is `0`. -/
@[simp]
theorem bieleckiNorm_zero_right (θ : ℝ) : bieleckiNorm θ (0 : C(Set.Icc (0 : ℝ) T, X)) = 0 :=
  le_antisymm ((bieleckiNorm_le_iff le_rfl 0).mpr fun _ ↦ by simp) (bieleckiNorm_nonneg θ 0)

/-- Symmetry under negation of `bieleckiNorm`. -/
@[simp]
theorem bieleckiNorm_neg (θ : ℝ) (u : C(Set.Icc (0 : ℝ) T, X)) :
    bieleckiNorm θ (-u) = bieleckiNorm θ u := by simp [bieleckiNorm]

/-- Triangle inequality for `bieleckiNorm`. -/
theorem bieleckiNorm_add_le (θ : ℝ) (u v : C(Set.Icc (0 : ℝ) T, X)) :
    bieleckiNorm θ (u + v) ≤ bieleckiNorm θ u + bieleckiNorm θ v := by
  refine (bieleckiNorm_le_iff (add_nonneg (bieleckiNorm_nonneg θ u) (bieleckiNorm_nonneg θ v))
    (u + v)).mpr fun t ↦ ?_
  calc Real.exp (-θ * (t : ℝ)) * ‖(u + v) t‖
      ≤ Real.exp (-θ * (t : ℝ)) * (‖u t‖ + ‖v t‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le (u t) (v t)) (Real.exp_nonneg _)
    _ = Real.exp (-θ * (t : ℝ)) * ‖u t‖ + Real.exp (-θ * (t : ℝ)) * ‖v t‖ := mul_add _ _ _
    _ ≤ bieleckiNorm θ u + bieleckiNorm θ v :=
        add_le_add (exp_mul_norm_apply_le_bieleckiNorm θ u t)
          (exp_mul_norm_apply_le_bieleckiNorm θ v t)

/-- Absolute homogeneity of `bieleckiNorm` under real scalar multiplication. -/
theorem bieleckiNorm_smul [NormedSpace ℝ X] (θ : ℝ) (c : ℝ) (u : C(Set.Icc (0 : ℝ) T, X)) :
    bieleckiNorm θ (c • u) = |c| * bieleckiNorm θ u := by
  have hle : ∀ (a : ℝ) (v : C(Set.Icc (0 : ℝ) T, X)),
      bieleckiNorm θ (a • v) ≤ |a| * bieleckiNorm θ v := fun a v ↦ by
    refine (bieleckiNorm_le_iff (mul_nonneg (abs_nonneg a) (bieleckiNorm_nonneg θ v))
      (a • v)).mpr fun t ↦ ?_
    calc Real.exp (-θ * (t : ℝ)) * ‖(a • v) t‖
        = |a| * (Real.exp (-θ * (t : ℝ)) * ‖v t‖) := by
          rw [ContinuousMap.smul_apply, norm_smul, Real.norm_eq_abs, mul_left_comm]
      _ ≤ |a| * bieleckiNorm θ v :=
          mul_le_mul_of_nonneg_left (exp_mul_norm_apply_le_bieleckiNorm θ v t) (abs_nonneg a)
  refine le_antisymm (hle c u) ?_
  by_cases hc : c = 0
  · simp [hc]
  · have hinv := mul_le_mul_of_nonneg_left (hle c⁻¹ (c • u)) (abs_nonneg c)
    rwa [inv_smul_smul₀ hc, ← mul_assoc, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hc),
      one_mul] at hinv

/-- General upper bound `bieleckiNorm θ u ≤ Real.exp (max 0 (-θ * T)) * ‖u‖` for all `θ, T : ℝ`. -/
theorem bieleckiNorm_le_exp_max_mul_norm (θ : ℝ) (u : C(Set.Icc (0 : ℝ) T, X)) :
    bieleckiNorm θ u ≤ Real.exp (max 0 (-θ * T)) * ‖u‖ := by
  refine (bieleckiNorm_le_iff (mul_nonneg (Real.exp_nonneg _) (norm_nonneg u)) u).mpr fun t ↦ ?_
  have hexp : -θ * (t : ℝ) ≤ max 0 (-θ * T) := by
    rcases le_total 0 θ with hθ | hθ
    · exact le_trans (by nlinarith [t.2.1]) (le_max_left _ _)
    · exact le_trans (by nlinarith [t.2.2]) (le_max_right _ _)
  exact mul_le_mul (Real.exp_le_exp.mpr hexp) (u.norm_coe_le_norm t)
    (norm_nonneg _) (Real.exp_nonneg _)

/-- General upper bound `‖u‖ ≤ Real.exp (max 0 (θ * T)) * bieleckiNorm θ u` for all `θ, T : ℝ`. -/
theorem norm_le_exp_max_mul_bieleckiNorm (θ : ℝ) (u : C(Set.Icc (0 : ℝ) T, X)) :
    ‖u‖ ≤ Real.exp (max 0 (θ * T)) * bieleckiNorm θ u := by
  refine (ContinuousMap.norm_le _
    (mul_nonneg (Real.exp_nonneg _) (bieleckiNorm_nonneg θ u))).mpr fun t ↦ ?_
  have hexp : θ * (t : ℝ) ≤ max 0 (θ * T) := by
    rcases le_total 0 θ with hθ | hθ
    · exact le_trans (by nlinarith [t.2.2]) (le_max_right _ _)
    · exact le_trans (by nlinarith [t.2.1]) (le_max_left _ _)
  exact (norm_apply_le_exp_mul_bieleckiNorm θ u t).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (bieleckiNorm_nonneg θ u))

/-- For `0 ≤ θ`, the Bielecki norm is bounded above by the uniform norm `‖u‖`. -/
theorem bieleckiNorm_le_norm {θ : ℝ} (hθ : 0 ≤ θ) (u : C(Set.Icc (0 : ℝ) T, X)) :
    bieleckiNorm θ u ≤ ‖u‖ := by
  refine (bieleckiNorm_le_iff (norm_nonneg u) u).mpr fun t ↦ ?_
  have hexp : Real.exp (-θ * (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
  exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg (u t))).trans
    ((one_mul ‖u t‖).le.trans (u.norm_coe_le_norm t))

/-- For `0 ≤ θ`, `Real.exp (-θ * T) * ‖u‖ ≤ bieleckiNorm θ u`. -/
theorem exp_neg_mul_norm_le_bieleckiNorm {θ : ℝ} (hθ : 0 ≤ θ) (u : C(Set.Icc (0 : ℝ) T, X)) :
    Real.exp (-θ * T) * ‖u‖ ≤ bieleckiNorm θ u := by
  have hnorm : ‖u‖ ≤ Real.exp (θ * T) * bieleckiNorm θ u := by
    refine (ContinuousMap.norm_le _
      (mul_nonneg (Real.exp_nonneg _) (bieleckiNorm_nonneg θ u))).mpr fun t ↦ ?_
    exact (norm_apply_le_exp_mul_bieleckiNorm θ u t).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [t.2.2]))
        (bieleckiNorm_nonneg θ u))
  have hmul := mul_le_mul_of_nonneg_left hnorm (Real.exp_nonneg (-θ * T))
  have hexp : Real.exp (-θ * T) * (Real.exp (θ * T) * bieleckiNorm θ u) = bieleckiNorm θ u := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  rwa [hexp] at hmul

private lemma integral_norm_le_bieleckiNorm_mul_aux (hT : 0 ≤ T) (θ : ℝ)
    (u : C(Set.Icc (0 : ℝ) T, X)) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) :
    ∫ s in (0 : ℝ)..τ, ‖u (Set.projIcc 0 T hT s)‖ ≤
      bieleckiNorm θ u * ∫ s in (0 : ℝ)..τ, Real.exp (θ * s) := by
  calc ∫ s in (0 : ℝ)..τ, ‖u (Set.projIcc 0 T hT s)‖
      ≤ ∫ s in (0 : ℝ)..τ, bieleckiNorm θ u * Real.exp (θ * s) := by
        refine intervalIntegral.integral_mono_on hτ0
          ((u.continuous.comp continuous_projIcc).norm.intervalIntegrable 0 τ)
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).intervalIntegrable 0 τ)
          fun s hs ↦ ?_
        have hproj : ((Set.projIcc 0 T hT s : Set.Icc (0 : ℝ) T) : ℝ) = s :=
          congrArg Subtype.val (Set.projIcc_of_mem hT ⟨hs.1, hs.2.trans hτT⟩)
        calc ‖u (Set.projIcc 0 T hT s)‖
            ≤ Real.exp (θ * ((Set.projIcc 0 T hT s : Set.Icc (0 : ℝ) T) : ℝ)) *
                bieleckiNorm θ u :=
              norm_apply_le_exp_mul_bieleckiNorm θ u (Set.projIcc 0 T hT s)
          _ = bieleckiNorm θ u * Real.exp (θ * s) := by rw [hproj, mul_comm]
    _ = bieleckiNorm θ u * ∫ s in (0 : ℝ)..τ, Real.exp (θ * s) :=
        intervalIntegral.integral_const_mul _ _

/-- First Bielecki integral estimate: on `[0, T]`, the `L¹` norm of `u` is bounded by
`bieleckiNorm θ u * ∫ s in (0 : ℝ)..T, Real.exp (θ * s)`. -/
theorem integral_norm_le_bieleckiNorm_mul (hT : 0 ≤ T) (θ : ℝ) (u : C(Set.Icc (0 : ℝ) T, X)) :
    ∫ s in (0 : ℝ)..T, ‖u (Set.projIcc 0 T hT s)‖ ≤
      bieleckiNorm θ u * ∫ s in (0 : ℝ)..T, Real.exp (θ * s) :=
  integral_norm_le_bieleckiNorm_mul_aux hT θ u hT le_rfl

/-- Second Bielecki integral estimate: for `t ∈ [0, T]`,
`Real.exp (-θ * t) * ∫ s in 0..t, ‖u s‖ ≤ bieleckiNorm θ u * ∫ s in 0..T, Real.exp (-(θ * s))`. -/
theorem exp_neg_mul_integral_norm_le_bieleckiNorm_mul (hT : 0 ≤ T) (θ : ℝ)
    (u : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    Real.exp (-θ * (t : ℝ)) * (∫ s in (0 : ℝ)..(t : ℝ), ‖u (Set.projIcc 0 T hT s)‖) ≤
      bieleckiNorm θ u * ∫ s in (0 : ℝ)..T, Real.exp (-(θ * s)) := by
  let τ : ℝ := (t : ℝ)
  have h1 := integral_norm_le_bieleckiNorm_mul_aux hT θ u t.2.1 t.2.2
  have hshift : Real.exp (-θ * τ) * (∫ s in (0 : ℝ)..τ, Real.exp (θ * s)) =
      ∫ r in (0 : ℝ)..τ, Real.exp (-(θ * r)) := by
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : (∫ s in (0 : ℝ)..τ, Real.exp (-θ * τ) * Real.exp (θ * s)) =
        ∫ s in (0 : ℝ)..τ, Real.exp (-(θ * (τ - s))) :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [← Real.exp_add]; congr 1; ring
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun r ↦ Real.exp (-(θ * r))) τ, sub_self,
      sub_zero]
  have hmono : ∫ r in (0 : ℝ)..τ, Real.exp (-(θ * r)) ≤
      ∫ s in (0 : ℝ)..T, Real.exp (-(θ * s)) := by
    have hcont : Continuous (fun r : ℝ ↦ Real.exp (-(θ * r))) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id).neg
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 τ)
      (hcont.intervalIntegrable (μ := volume) τ T)).symm
    have hnn : 0 ≤ ∫ s in τ..T, Real.exp (-(θ * s)) :=
      intervalIntegral.integral_nonneg t.2.2 fun s _ ↦ Real.exp_nonneg _
    linarith
  calc Real.exp (-θ * τ) * (∫ s in (0 : ℝ)..τ, ‖u (Set.projIcc 0 T hT s)‖)
      ≤ Real.exp (-θ * τ) * (bieleckiNorm θ u * ∫ s in (0 : ℝ)..τ, Real.exp (θ * s)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    _ = bieleckiNorm θ u * (Real.exp (-θ * τ) * ∫ s in (0 : ℝ)..τ, Real.exp (θ * s)) := by ring
    _ = bieleckiNorm θ u * ∫ r in (0 : ℝ)..τ, Real.exp (-(θ * r)) := by rw [hshift]
    _ ≤ bieleckiNorm θ u * ∫ s in (0 : ℝ)..T, Real.exp (-(θ * s)) :=
        mul_le_mul_of_nonneg_left hmono (bieleckiNorm_nonneg θ u)

end BieleckiSeminorm

/-- Separation property of `bieleckiNorm`: `bieleckiNorm θ u = 0 ↔ u = 0`. -/
@[simp]
theorem bieleckiNorm_eq_zero_iff {X : Type*} [NormedAddCommGroup X] {T : ℝ} (θ : ℝ)
    (u : C(Set.Icc (0 : ℝ) T, X)) :
    bieleckiNorm θ u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, bieleckiNorm_zero_right]⟩
  ext t
  have ht := norm_apply_le_exp_mul_bieleckiNorm θ u t
  rw [h, mul_zero] at ht
  exact norm_le_zero_iff.mp ht

/-! ### `WithBielecki` Banach space and initial-value slices -/

/-- Type copy of `C(Set.Icc (0 : ℝ) T, X)` equipped with the Bielecki norm `bieleckiNorm θ` and
metric `bieleckiDist θ`. -/
@[ext]
structure WithBielecki (θ T : ℝ) (X : Type*) [NormedAddCommGroup X] where
  /-- Wrap a continuous function `u : C(Set.Icc (0 : ℝ) T, X)` in `WithBielecki θ T X`. -/
  ofContinuousMap ::
  /-- Underlying continuous function in `C(Set.Icc (0 : ℝ) T, X)`. -/
  toContinuousMap : C(Set.Icc (0 : ℝ) T, X)

@[simp]
theorem toContinuousMap_ofContinuousMap {θ T : ℝ} {X : Type*} [NormedAddCommGroup X]
    (u : C(Set.Icc (0 : ℝ) T, X)) :
    (WithBielecki.ofContinuousMap u : WithBielecki θ T X).toContinuousMap = u := by rfl

@[simp]
theorem ofContinuousMap_toContinuousMap {θ T : ℝ} {X : Type*} [NormedAddCommGroup X]
    (x : WithBielecki θ T X) :
    WithBielecki.ofContinuousMap x.toContinuousMap = x := by rfl

/-- Bielecki-weighted `NormedAddCommGroup` structure on `WithBielecki θ T X` with norm
`bieleckiNorm θ`. -/
instance instNormedAddCommGroupWithBielecki (θ T : ℝ) (X : Type*) [NormedAddCommGroup X] :
    NormedAddCommGroup (WithBielecki θ T X) where
  zero := ⟨0⟩
  add x y := ⟨x.toContinuousMap + y.toContinuousMap⟩
  neg x := ⟨-x.toContinuousMap⟩
  sub x y := ⟨x.toContinuousMap - y.toContinuousMap⟩
  nsmul n x := ⟨n • x.toContinuousMap⟩
  zsmul n x := ⟨n • x.toContinuousMap⟩
  add_assoc x y z := WithBielecki.ext (add_assoc x.1 y.1 z.1)
  zero_add x := WithBielecki.ext (zero_add x.1)
  add_zero x := WithBielecki.ext (add_zero x.1)
  nsmul_zero x := WithBielecki.ext (zero_nsmul x.1)
  nsmul_succ n x := WithBielecki.ext (succ_nsmul x.1 n)
  zsmul_zero' x := WithBielecki.ext (zero_zsmul x.1)
  zsmul_succ' n x := WithBielecki.ext (SubNegMonoid.zsmul_succ' n x.1)
  zsmul_neg' n x := WithBielecki.ext (SubNegMonoid.zsmul_neg' n x.1)
  neg_add_cancel x := WithBielecki.ext (neg_add_cancel x.1)
  add_comm x y := WithBielecki.ext (add_comm x.1 y.1)
  sub_eq_add_neg x y := WithBielecki.ext (sub_eq_add_neg x.1 y.1)
  norm x := bieleckiNorm θ x.toContinuousMap
  dist x y := bieleckiDist θ x.toContinuousMap y.toContinuousMap
  dist_self x := by simp [bieleckiDist]
  dist_comm x y := by
    change bieleckiNorm θ (x.1 - y.1) = bieleckiNorm θ (y.1 - x.1)
    rw [← neg_sub y.1 x.1, bieleckiNorm_neg]
  dist_triangle x y z := by
    change bieleckiNorm θ (x.1 - z.1) ≤ bieleckiNorm θ (x.1 - y.1) + bieleckiNorm θ (y.1 - z.1)
    rw [(sub_add_sub_cancel x.1 y.1 z.1).symm]
    exact bieleckiNorm_add_le θ (x.1 - y.1) (y.1 - z.1)
  eq_of_dist_eq_zero {x y} h := by
    rw [bieleckiDist] at h
    exact WithBielecki.ext (sub_eq_zero.mp ((bieleckiNorm_eq_zero_iff θ (x.1 - y.1)).mp h))
  dist_eq x y := by
    change bieleckiNorm θ (x.1 - y.1) = bieleckiNorm θ (-x.1 + y.1)
    have h : x.1 - y.1 = -(-x.1 + y.1) := by abel
    rw [h, bieleckiNorm_neg]

@[simp]
theorem toContinuousMap_zero (θ T : ℝ) (X : Type*) [NormedAddCommGroup X] :
    (0 : WithBielecki θ T X).toContinuousMap = 0 := by rfl

@[simp]
theorem toContinuousMap_add {θ T : ℝ} {X : Type*} [NormedAddCommGroup X]
    (x y : WithBielecki θ T X) :
    (x + y).toContinuousMap = x.toContinuousMap + y.toContinuousMap := by rfl

@[simp]
theorem toContinuousMap_sub {θ T : ℝ} {X : Type*} [NormedAddCommGroup X]
    (x y : WithBielecki θ T X) :
    (x - y).toContinuousMap = x.toContinuousMap - y.toContinuousMap := by rfl

@[simp]
theorem toContinuousMap_neg {θ T : ℝ} {X : Type*} [NormedAddCommGroup X] (x : WithBielecki θ T X) :
    (-x).toContinuousMap = -x.toContinuousMap := by rfl

@[simp]
theorem norm_withBielecki {θ T : ℝ} {X : Type*} [NormedAddCommGroup X] (x : WithBielecki θ T X) :
    ‖x‖ = bieleckiNorm θ x.toContinuousMap := by rfl

@[simp]
theorem dist_withBielecki {θ T : ℝ} {X : Type*} [NormedAddCommGroup X]
    (x y : WithBielecki θ T X) :
    dist x y = bieleckiDist θ x.toContinuousMap y.toContinuousMap := by rfl

/-- Real `NormedSpace` structure on `WithBielecki θ T X`. -/
instance instNormedSpaceWithBielecki (θ T : ℝ) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] : NormedSpace ℝ (WithBielecki θ T X) where
  smul c x := ⟨c • x.toContinuousMap⟩
  one_smul x := WithBielecki.ext (one_smul ℝ x.1)
  mul_smul a b x := WithBielecki.ext (mul_smul a b x.1)
  smul_zero c := WithBielecki.ext (smul_zero c)
  smul_add c x y := WithBielecki.ext (smul_add c x.1 y.1)
  add_smul a b x := WithBielecki.ext (add_smul a b x.1)
  zero_smul x := WithBielecki.ext (zero_smul ℝ x.1)
  norm_smul_le c x := by
    change bieleckiNorm θ (c • x.1) ≤ ‖c‖ * bieleckiNorm θ x.1
    rw [bieleckiNorm_smul, Real.norm_eq_abs]

@[simp]
theorem toContinuousMap_smul {θ T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : ℝ) (x : WithBielecki θ T X) :
    (c • x).toContinuousMap = c • x.toContinuousMap := by rfl

private noncomputable def withBieleckiUniformEquiv (θ T : ℝ) (X : Type*) [NormedAddCommGroup X] :
    C(Set.Icc (0 : ℝ) T, X) ≃ᵤ WithBielecki θ T X where
  toFun := WithBielecki.ofContinuousMap
  invFun := WithBielecki.toContinuousMap
  left_inv _ := rfl
  right_inv _ := rfl
  uniformContinuous_toFun := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Real.exp (max 0 (-θ * T))))
      fun u v ↦ ?_).uniformContinuous
    rw [Real.coe_toNNReal _ (Real.exp_nonneg _), dist_withBielecki, bieleckiDist_def, dist_eq_norm]
    exact bieleckiNorm_le_exp_max_mul_norm θ (u - v)
  uniformContinuous_invFun := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Real.exp (max 0 (θ * T))))
      fun x y ↦ ?_).uniformContinuous
    rw [Real.coe_toNNReal _ (Real.exp_nonneg _), dist_eq_norm, dist_withBielecki, bieleckiDist_def]
    exact norm_le_exp_max_mul_bieleckiNorm θ (x.1 - y.1)

/-- Continuity of `WithBielecki.toContinuousMap`. -/
theorem continuous_toContinuousMap {θ T : ℝ} {X : Type*} [NormedAddCommGroup X] :
    Continuous (WithBielecki.toContinuousMap (θ := θ) (T := T) (X := X)) :=
  (withBieleckiUniformEquiv θ T X).uniformContinuous_invFun.continuous

/-- Continuity of `WithBielecki.ofContinuousMap`. -/
theorem continuous_ofContinuousMap {θ T : ℝ} {X : Type*} [NormedAddCommGroup X] :
    Continuous (WithBielecki.ofContinuousMap (θ := θ) (T := T) (X := X)) :=
  (withBieleckiUniformEquiv θ T X).uniformContinuous_toFun.continuous

/-- Completeness of `WithBielecki θ T X` when `X` is a complete normed group. -/
instance instCompleteSpaceWithBielecki (θ T : ℝ) (X : Type*) [NormedAddCommGroup X]
    [CompleteSpace X] : CompleteSpace (WithBielecki θ T X) :=
  (withBieleckiUniformEquiv θ T X).completeSpace_iff.mp inferInstance

/-- Continuous linear equivalence between `C(Set.Icc (0 : ℝ) T, X)` with the uniform norm and
`WithBielecki θ T X` with the Bielecki norm. -/
noncomputable def withBieleckiCLE (θ T : ℝ) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    C(Set.Icc (0 : ℝ) T, X) ≃L[ℝ] WithBielecki θ T X :=
  ContinuousLinearEquiv.equivOfInverse
    (LinearMap.mkContinuous
      { toFun := WithBielecki.ofContinuousMap
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (Real.exp (max 0 (-θ * T))) (bieleckiNorm_le_exp_max_mul_norm θ))
    (LinearMap.mkContinuous
      { toFun := WithBielecki.toContinuousMap
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (Real.exp (max 0 (θ * T))) fun x ↦ norm_le_exp_max_mul_bieleckiNorm θ x.1)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp]
theorem withBieleckiCLE_apply {θ T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : C(Set.Icc (0 : ℝ) T, X)) :
    withBieleckiCLE θ T X u = WithBielecki.ofContinuousMap u := by rfl

@[simp]
theorem withBieleckiCLE_symm_apply {θ T : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : WithBielecki θ T X) :
    (withBieleckiCLE θ T X).symm x = x.toContinuousMap := by rfl

/-- The initial-value slice `{y : WithBielecki θ T X | y.toContinuousMap (iccZero hT) = β}` is
closed in `WithBielecki θ T X`. -/
theorem isClosed_initialSlice {θ T : ℝ} {X : Type*} [NormedAddCommGroup X] (hT : 0 ≤ T) (β : X) :
    IsClosed {y : WithBielecki θ T X | y.toContinuousMap (iccZero hT) = β} :=
  isClosed_eq ((continuous_eval_const (iccZero hT)).comp continuous_toContinuousMap)
    continuous_const

/-- When `X` is complete, `{y : WithBielecki θ T X | y.toContinuousMap (iccZero hT) = β}` is
complete. -/
theorem isComplete_initialSlice {θ T : ℝ} {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (hT : 0 ≤ T) (β : X) :
    IsComplete {y : WithBielecki θ T X | y.toContinuousMap (iccZero hT) = β} :=
  (isClosed_initialSlice hT β).isComplete

/-- `CompleteSpace` instance on the initial-value subtype
`{y : WithBielecki θ T X // y.toContinuousMap (iccZero hT) = β}`. -/
instance instCompleteSpaceInitialSlice {θ T : ℝ} {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] (hT : 0 ≤ T) (β : X) :
    CompleteSpace {y : WithBielecki θ T X // y.toContinuousMap (iccZero hT) = β} :=
  (isComplete_initialSlice hT β).completeSpace_coe

/-- The initial-value slice is inhabited by the constant trajectory `β`. -/
theorem nonempty_initialSlice {θ T : ℝ} {X : Type*} [NormedAddCommGroup X] (hT : 0 ≤ T) (β : X) :
    ({y : WithBielecki θ T X | y.toContinuousMap (iccZero hT) = β}).Nonempty :=
  ⟨WithBielecki.ofContinuousMap (ContinuousMap.const _ β), rfl⟩

/-- The bounded Bielecki slice
`{y : WithBielecki θ T X | y.toContinuousMap (iccZero hT) = β ∧ ‖y‖ ≤ R₂}` is closed. -/
theorem isClosed_boundedInitialSlice {θ T R₂ : ℝ} {X : Type*} [NormedAddCommGroup X] (hT : 0 ≤ T)
    (β : X) :
    IsClosed {y : WithBielecki θ T X | y.toContinuousMap (iccZero hT) = β ∧ ‖y‖ ≤ R₂} :=
  (isClosed_initialSlice hT β).inter (isClosed_le continuous_norm continuous_const)

/-- When `X` is complete, the bounded Bielecki slice
`{y : WithBielecki θ T X | y.toContinuousMap (iccZero hT) = β ∧ ‖y‖ ≤ R₂}` is complete. -/
theorem isComplete_boundedInitialSlice {θ T R₂ : ℝ} {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] (hT : 0 ≤ T) (β : X) :
    IsComplete {y : WithBielecki θ T X | y.toContinuousMap (iccZero hT) = β ∧ ‖y‖ ≤ R₂} :=
  (isClosed_boundedInitialSlice hT β).isComplete

/-- `CompleteSpace` instance on the bounded Bielecki initial-value subtype
`{y : WithBielecki θ T X // y.toContinuousMap (iccZero hT) = β ∧ ‖y‖ ≤ R₂}`. -/
instance instCompleteSpaceBoundedInitialSlice {θ T R₂ : ℝ} {X : Type*} [NormedAddCommGroup X]
    [CompleteSpace X] (hT : 0 ≤ T) (β : X) :
    CompleteSpace {y : WithBielecki θ T X // y.toContinuousMap (iccZero hT) = β ∧ ‖y‖ ≤ R₂} :=
  (isComplete_boundedInitialSlice hT β).completeSpace_coe

/-- Convexity of `{y : WithBielecki θ T X | y.toContinuousMap (iccZero hT) = β ∧ ‖y‖ ≤ R₂}`. -/
theorem convex_boundedInitialSlice {θ T R₂ : ℝ} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hT : 0 ≤ T) (β : X) :
    Convex ℝ {y : WithBielecki θ T X | y.toContinuousMap (iccZero hT) = β ∧ ‖y‖ ≤ R₂} := by
  rintro y₁ ⟨hy₁, hny₁⟩ y₂ ⟨hy₂, hny₂⟩ a b ha hb hab
  refine ⟨by simp [hy₁, hy₂, ← add_smul, hab], ?_⟩
  calc ‖a • y₁ + b • y₂‖
      ≤ ‖a • y₁‖ + ‖b • y₂‖ := norm_add_le _ _
    _ = a * ‖y₁‖ + b * ‖y₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * R₂ + b * R₂ := add_le_add (mul_le_mul_of_nonneg_left hny₁ ha)
        (mul_le_mul_of_nonneg_left hny₂ hb)
    _ = R₂ := by rw [← add_mul, hab, one_mul]

/-- Boundedness of `{y : WithBielecki θ T X | y.toContinuousMap (iccZero hT) = β ∧ ‖y‖ ≤ R₂}`. -/
theorem isBounded_boundedInitialSlice {θ T R₂ : ℝ} {X : Type*} [NormedAddCommGroup X] (hT : 0 ≤ T)
    (β : X) :
    Bornology.IsBounded
      {y : WithBielecki θ T X | y.toContinuousMap (iccZero hT) = β ∧ ‖y‖ ≤ R₂} :=
  Metric.isBounded_closedBall.subset fun _ hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hy.2

/-- When `0 ≤ θ` and `‖β‖ ≤ R₂`, the bounded Bielecki slice is nonempty. -/
theorem nonempty_boundedInitialSlice {θ T R₂ : ℝ} {X : Type*} [NormedAddCommGroup X] (hT : 0 ≤ T)
    (hθ : 0 ≤ θ) {β : X} (hβ : ‖β‖ ≤ R₂) :
    ({y : WithBielecki θ T X | y.toContinuousMap (iccZero hT) = β ∧ ‖y‖ ≤ R₂}).Nonempty := by
  refine ⟨WithBielecki.ofContinuousMap (ContinuousMap.const _ β), rfl, ?_⟩
  calc ‖(WithBielecki.ofContinuousMap (ContinuousMap.const _ β) : WithBielecki θ T X)‖
      ≤ ‖ContinuousMap.const (Set.Icc (0 : ℝ) T) β‖ := bieleckiNorm_le_norm hθ _
    _ ≤ ‖β‖ := (ContinuousMap.norm_le _ (norm_nonneg β)).mpr fun _ ↦ le_rfl
    _ ≤ R₂ := hβ

end Papers.arxiv_2409_09805

end
