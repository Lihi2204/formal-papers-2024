module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio del Amo, George Datseris, Mark
   Holland, "Limitations of the Generalized Pareto Distribution-based estimators for the local
   dimension", arXiv:2411.14297 (v1), https://arxiv.org/abs/2411.14297v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14297.Basic
public import PaperLib.Dynamics.Ergodic.DyadicSolenoid
public import TauCeti.Geometry.Euclidean.Circle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Smale–Williams Solenoid Map, Invariant Measure, and Failure of Regular Variation

Formalizes Section 3.4 (`Axiom A Systems: The Solenoid`) of Ignacio del Amo, George Datseris,
and Mark Holland, *"Limitations of the Generalized Pareto Distribution-based estimators for the
local dimension"* (`arXiv:2411.14297v1`).

## Main declarations
- `solenoidAngleFromUnit`, `solenoidUnitVec`: topological group identification
  `UnitAddCircle ≃ₜ+ AddCircle (2 * π)` scaling distance by `2 * π`, and unit circle vector
  $\overline{\varphi} = (\cos\varphi, \sin\varphi)$ in `EuclideanSpace ℝ (Fin 2)`.
- `solenoidDisk`, `solenoidTorus`, `solenoidDefaultA`, `solenoidMap`: closed unit disk $V$, solid
  torus $\mathbb{T}_S$, default contraction $a = 0.076$, and Smale–Williams solenoid map
  `f_S(φ, v) = (2 • φ, a • v + (1/2) • solenoidUnitVec φ)` (`Eq. 11`), with forward
  invariance and injectivity on `solenoidTorus` for `0 < a < 1 / 4`.
- `solenoidIter`, `solenoidAttractor`: nested compact iterates $f_S^n(\mathbb{T}_S)$ and
  attracting invariant set $A_S = \bigcap_{n=0}^\infty f_S^n(\mathbb{T}_S)$ (`Eq. 12`).
- `solenoidFiberSum`, `solenoidEmbed`, `solenoidConjugacy`: symbolic embedding and topological
  conjugacy `Dynamics.dyadicSolenoid ≃ₜ solenoidAttractor a`.
- `solenoidMeasure`, `measurePreserving_solenoidMap`: invariant probability measure $\mu_S$ on
  $\mathbb{T}_S$ supported on $A_S$, pushed forward from `Dynamics.dyadicSolenoidHaarMeasure`.
- `solenoidDim`, `solenoidDim_default_bounds`: Hausdorff dimension formula
  $1 - \log 2 / \log a$ (`Eq. 13`) and numerical check $1.26 < \dim_H(A_S) < 1.28$ at
  $a = 0.076$.
- `solenoidMeasure_ball_eq`, `not_isRegularlyVaryingMeasureAt_solenoidMeasure`: exact cylinder
  ball measure at scales $r_k = \frac{1}{2} a^k$ and proof that $\mu_S$ is not regularly varying
  at any point $\zeta \in A_S$ for any index $\gamma$, establishing the counterexample to
  Pons et al.

## Source correspondence
- `MAIN.tex` Section 3.4 (`Axiom A Systems: The Solenoid`, lines 363–398), Eqs. `(11)`–`(13)`.

## Formalization Notes
- `MAIN.tex` line 367 defines $V = \{(x,y) : x^2+y^2 \le 1\}$ while line 369 writes $|v| < 1$ in
  $\mathbb{T}_S$; formalized with `solenoidDisk = Metric.closedBall 0 1` consistently with $V$ and
  Appendix B (`MAIN.tex` line 597).
-/

namespace Papers.arxiv_2411_14297

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal

public section

/-! ### Angle parametrization and planar unit vector -/

section AngleAndUnitVector

/-- Topological additive group isomorphism identifying `UnitAddCircle` with
`AddCircle (2 * Real.pi)` via `t ↦ 2 * Real.pi * t`. -/
noncomputable def solenoidAngleFromUnit : UnitAddCircle ≃ₜ+ AddCircle (2 * Real.pi) :=
  let eAdd : UnitAddCircle ≃+ AddCircle (2 * Real.pi) :=
    AddCircle.equivAddCircle 1 (2 * Real.pi) one_ne_zero Real.two_pi_pos.ne'
  let eHomeo : UnitAddCircle ≃ₜ AddCircle (2 * Real.pi) :=
    AddCircle.homeomorphAddCircle 1 (2 * Real.pi) one_ne_zero Real.two_pi_pos.ne'
  { eAdd, eHomeo with }

/-- Definitional unfolding of `solenoidAngleFromUnit`. -/
lemma solenoidAngleFromUnit_def (u : UnitAddCircle) :
    solenoidAngleFromUnit u =
      AddCircle.equivAddCircle 1 (2 * Real.pi) one_ne_zero Real.two_pi_pos.ne' u := by
  rfl

/-- Evaluation of `solenoidAngleFromUnit` on real representatives. -/
@[simp]
lemma solenoidAngleFromUnit_coe (t : ℝ) :
    solenoidAngleFromUnit (t : UnitAddCircle) =
      ((2 * Real.pi * t : ℝ) : AddCircle (2 * Real.pi)) := by
  rw [solenoidAngleFromUnit_def, AddCircle.equivAddCircle_apply_mk, inv_one, one_mul]
  congr 1
  ring

/-- Evaluation of `solenoidAngleFromUnit.symm` on real representatives. -/
@[simp]
lemma solenoidAngleFromUnit_symm_coe (θ : ℝ) :
    solenoidAngleFromUnit.symm (θ : AddCircle (2 * Real.pi)) =
      (((2 * Real.pi)⁻¹ * θ : ℝ) : UnitAddCircle) := by
  change (AddCircle.equivAddCircle 1 (2 * Real.pi) one_ne_zero Real.two_pi_pos.ne').symm
    (θ : AddCircle (2 * Real.pi)) = _
  rw [AddCircle.equivAddCircle_symm_apply_mk, mul_one, mul_comm]

/-- `solenoidAngleFromUnit` scales the quotient norm by `2 * Real.pi`. -/
lemma norm_solenoidAngleFromUnit (u : UnitAddCircle) :
    ‖solenoidAngleFromUnit u‖ = 2 * Real.pi * ‖u‖ := by
  induction u using QuotientAddGroup.induction_on with | H t =>
  rw [solenoidAngleFromUnit_coe]
  have hmul := AddCircle.norm_coe_mul (1 : ℝ) t (2 * Real.pi)
  rw [mul_one, abs_of_pos Real.two_pi_pos] at hmul
  exact hmul

/-- `solenoidAngleFromUnit` scales distances by `2 * Real.pi`. -/
lemma dist_solenoidAngleFromUnit (u v : UnitAddCircle) :
    dist (solenoidAngleFromUnit u) (solenoidAngleFromUnit v) = 2 * Real.pi * dist u v := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_solenoidAngleFromUnit]

/-- Unit planar vector $\overline{\varphi} = (\cos \varphi, \sin \varphi)$ in
`EuclideanSpace ℝ (Fin 2)` parametrized by `φ : AddCircle (2 * Real.pi)`. -/
noncomputable def solenoidUnitVec (φ : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2) :=
  TauCeti.circleSphereHomeomorph φ

/-- Definitional unfolding of `solenoidUnitVec`. -/
lemma solenoidUnitVec_def (φ : AddCircle (2 * Real.pi)) :
    solenoidUnitVec φ = TauCeti.circleSphereHomeomorph φ := by
  rfl

/-- Coordinate formula for `solenoidUnitVec` on a real angle `t : ℝ`. -/
@[simp]
lemma solenoidUnitVec_coe (t : ℝ) :
    solenoidUnitVec (t : AddCircle (2 * Real.pi)) = WithLp.toLp 2 ![Real.cos t, Real.sin t] := by
  rw [solenoidUnitVec_def, TauCeti.circleSphereHomeomorph_coe]

/-- Every vector `solenoidUnitVec φ` has Euclidean norm `1`. -/
@[simp]
lemma norm_solenoidUnitVec (φ : AddCircle (2 * Real.pi)) : ‖solenoidUnitVec φ‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (TauCeti.circleSphereHomeomorph φ).2

/-- `solenoidUnitVec` is continuous. -/
theorem continuous_solenoidUnitVec : Continuous solenoidUnitVec := by
  change Continuous (fun φ ↦ (TauCeti.circleSphereHomeomorph φ : EuclideanSpace ℝ (Fin 2)))
  exact continuous_subtype_val.comp TauCeti.circleSphereHomeomorph.continuous

/-- Shifting the angle by `Real.pi` negates `solenoidUnitVec`. -/
lemma solenoidUnitVec_add_pi (φ : AddCircle (2 * Real.pi)) :
    solenoidUnitVec (φ + (Real.pi : AddCircle (2 * Real.pi))) = -solenoidUnitVec φ := by
  induction φ using QuotientAddGroup.induction_on with | H t =>
  rw [← AddCircle.coe_add, solenoidUnitVec_coe, solenoidUnitVec_coe]
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

private lemma norm_toLp_cos_sin_sub (y t : ℝ) :
    ‖WithLp.toLp 2 ![Real.cos (y + t), Real.sin (y + t)] -
        WithLp.toLp 2 ![Real.cos y, Real.sin y]‖ ≤ |t| := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ i : Fin 2,
      ‖(WithLp.toLp 2 ![Real.cos (y + t), Real.sin (y + t)] -
        WithLp.toLp 2 ![Real.cos y, Real.sin y]) i‖ ^ 2 ≤ t ^ 2 := by
    rw [Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (Real.cos (y + t) - Real.cos y) ^ 2 + (Real.sin (y + t) - Real.sin y) ^ 2 ≤ t ^ 2
    have hid : (Real.cos (y + t) - Real.cos y) ^ 2 + (Real.sin (y + t) - Real.sin y) ^ 2 =
        4 * (Real.sin (t / 2)) ^ 2 := by
      have hc : Real.cos (y + t) * Real.cos y + Real.sin (y + t) * Real.sin y = Real.cos t := by
        rw [← Real.cos_sub]
        ring_nf
      have hc2 : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
        have h := Real.cos_two_mul (t / 2)
        have ht : 2 * (t / 2) = t := by ring
        rw [ht] at h
        linarith [Real.cos_sq_add_sin_sq (t / 2)]
      nlinarith [Real.cos_sq_add_sin_sq (y + t), Real.cos_sq_add_sin_sq y]
    rw [hid]
    have hsin : (Real.sin (t / 2)) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      have hsin_le := Real.abs_sin_le_abs (x := t / 2)
      exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (t / 2)), hsin_le]) hsin_le
    linarith
  calc √(∑ i : Fin 2, _) ≤ √(t ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |t| := Real.sqrt_sq_eq_abs t

/-- `solenoidUnitVec` is `1`-Lipschitz with respect to the quotient distance on
`AddCircle (2 * Real.pi)`. -/
lemma norm_solenoidUnitVec_sub_le (φ₁ φ₂ : AddCircle (2 * Real.pi)) :
    ‖solenoidUnitVec φ₁ - solenoidUnitVec φ₂‖ ≤ dist φ₁ φ₂ := by
  rw [dist_eq_norm]
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (φ₁ - φ₂)
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective φ₂
  let t : ℝ := x - ↑(round ((2 * Real.pi)⁻¹ * x)) * (2 * Real.pi)
  have ht_coe : (t : AddCircle (2 * Real.pi)) = φ₁ - (y : AddCircle (2 * Real.pi)) := by
    change ((x - ↑(round ((2 * Real.pi)⁻¹ * x)) * (2 * Real.pi) : ℝ) :
        AddCircle (2 * Real.pi)) = _
    rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, sub_zero]
    exact hx
  have hφ₁ : φ₁ = ((y + t : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [AddCircle.coe_add, ht_coe, add_sub_cancel]
  have hnorm : ‖φ₁ - (y : AddCircle (2 * Real.pi))‖ = |t| := by
    rw [← hx, AddCircle.norm_eq]
  rw [hnorm, hφ₁, solenoidUnitVec_coe, solenoidUnitVec_coe]
  exact norm_toLp_cos_sin_sub y t

/-- Lower bound on the chord length when one angle is displaced from the antipode `φ₂ + π` by a
small increment `φ₁ - φ₂`. -/
lemma two_sub_dist_le_norm_solenoidUnitVec_add_pi_sub (φ₁ φ₂ : AddCircle (2 * Real.pi)) :
    2 - dist φ₁ φ₂ ≤
      ‖solenoidUnitVec (φ₁ + (Real.pi : AddCircle (2 * Real.pi))) - solenoidUnitVec φ₂‖ := by
  rw [solenoidUnitVec_add_pi]
  have htri : ‖(-2 : ℝ) • solenoidUnitVec φ₂‖ ≤
      ‖-solenoidUnitVec φ₁ - solenoidUnitVec φ₂‖ + ‖solenoidUnitVec φ₁ - solenoidUnitVec φ₂‖ := by
    have heq : (-2 : ℝ) • solenoidUnitVec φ₂ =
        (-solenoidUnitVec φ₁ - solenoidUnitVec φ₂) + (solenoidUnitVec φ₁ - solenoidUnitVec φ₂) := by
      module
    rw [heq]
    exact norm_add_le _ _
  have htwo : ‖(-2 : ℝ) • solenoidUnitVec φ₂‖ = 2 := by
    rw [norm_smul, norm_solenoidUnitVec, mul_one, Real.norm_eq_abs]
    norm_num
  linarith [norm_solenoidUnitVec_sub_le φ₁ φ₂]

end AngleAndUnitVector

/-! ### Solid torus, Smale–Williams solenoid map, and attractor -/

section SolenoidMapAndAttractor

/-- Closed unit disk $V = \{v \in \mathbb{R}^2 : \|v\| \le 1\}$. -/
noncomputable def solenoidDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 1

/-- Definitional unfolding of `solenoidDisk`. -/
lemma solenoidDisk_def : solenoidDisk = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rfl

/-- Solid torus $\mathbb{T}_S = \mathrm{AddCircle}(2\pi) \times V$. -/
noncomputable def solenoidTorus : Set (AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2)) :=
  Set.univ ×ˢ solenoidDisk

/-- Definitional unfolding of `solenoidTorus`. -/
lemma solenoidTorus_def :
    solenoidTorus = (Set.univ : Set (AddCircle (2 * Real.pi))) ×ˢ solenoidDisk := by
  rfl

/-- Default solenoid radial contraction parameter $a = 0.076$. -/
noncomputable def solenoidDefaultA : ℝ :=
  76 / 1000

/-- Definitional unfolding of `solenoidDefaultA`. -/
lemma solenoidDefaultA_def : solenoidDefaultA = 76 / 1000 := by
  rfl

/-- Smale–Williams solenoid map
$f_S(\varphi, v) = (2\varphi \pmod{2\pi}, a v + \overline{\varphi}/2)$. -/
noncomputable def solenoidMap (a : ℝ)
    (p : AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2)) :
    AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2) :=
  (2 • p.1, a • p.2 + (1 / 2 : ℝ) • solenoidUnitVec p.1)

/-- Definitional unfolding of `solenoidMap`. -/
lemma solenoidMap_def (a : ℝ) (p : AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2)) :
    solenoidMap a p = (2 • p.1, a • p.2 + (1 / 2 : ℝ) • solenoidUnitVec p.1) := by
  rfl

/-- Coordinate evaluation of `solenoidMap`. -/
@[simp]
lemma solenoidMap_apply (a : ℝ) (φ : AddCircle (2 * Real.pi)) (v : EuclideanSpace ℝ (Fin 2)) :
    solenoidMap a (φ, v) = (2 • φ, a • v + (1 / 2 : ℝ) • solenoidUnitVec φ) := by
  rfl

/-- `solenoidMap a` is continuous for every `a : ℝ`. -/
theorem continuous_solenoidMap (a : ℝ) : Continuous (solenoidMap a) := by
  change Continuous (fun p : AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2) ↦
    (2 • p.1, a • p.2 + (1 / 2 : ℝ) • solenoidUnitVec p.1))
  refine Continuous.prodMk ?_ ?_
  · have h : (fun p : AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2) ↦ 2 • p.1) =
        fun p ↦ p.1 + p.1 := funext fun p ↦ two_nsmul p.1
    rw [h]
    exact continuous_fst.add continuous_fst
  · exact ((continuous_const (y := a)).smul continuous_snd).add
      ((continuous_const (y := (1 / 2 : ℝ))).smul (continuous_solenoidUnitVec.comp continuous_fst))

/-- For `0 ≤ a < 1 / 2`, `solenoidMap a` maps the solid torus strictly inside the open disk
cross the circle. -/
theorem mapsTo_solenoidMap_ball {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a < 1 / 2) :
    MapsTo (solenoidMap a) solenoidTorus (Set.univ ×ˢ Metric.ball 0 1) := by
  rintro ⟨φ, v⟩ ⟨_, hv⟩
  refine ⟨trivial, ?_⟩
  rw [solenoidDisk_def, mem_closedBall, dist_zero_right] at hv
  simp only [solenoidMap_apply, mem_ball, dist_zero_right]
  calc ‖a • v + (1 / 2 : ℝ) • solenoidUnitVec φ‖
      ≤ ‖a • v‖ + ‖(1 / 2 : ℝ) • solenoidUnitVec φ‖ := norm_add_le _ _
    _ = a * ‖v‖ + 1 / 2 := by
        rw [norm_smul, norm_smul, norm_solenoidUnitVec, mul_one, Real.norm_of_nonneg ha0,
          Real.norm_of_nonneg (by norm_num)]
    _ ≤ a * 1 + 1 / 2 := by nlinarith
    _ < 1 := by linarith

/-- For `0 ≤ a < 1 / 2`, `solenoidMap a` maps `solenoidTorus` into itself. -/
theorem mapsTo_solenoidMap_solenoidTorus {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a < 1 / 2) :
    MapsTo (solenoidMap a) solenoidTorus solenoidTorus :=
  (mapsTo_solenoidMap_ball ha0 ha2).mono_right (Set.prod_mono_right Metric.ball_subset_closedBall)

private lemma addCircle_two_nsmul_eq_zero_iff (d : AddCircle (2 * Real.pi)) :
    2 • d = 0 ↔ d = 0 ∨ d = (Real.pi : AddCircle (2 * Real.pi)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [AddCircle.nsmul_eq_zero_iff (by norm_num : 0 < 2)]
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hm_cases : m = 0 ∨ m = 1 := by omega
    rcases hm_cases with rfl | rfl
    · left; simp
    · right
      congr 1
      push_cast
      ring
  · rintro (rfl | rfl)
    · exact ⟨0, by norm_num, by simp⟩
    · refine ⟨1, by norm_num, ?_⟩
      congr 1
      push_cast
      ring

/-- For `0 < a < 1 / 4`, `solenoidMap a` is injective on `solenoidTorus`. -/
theorem injOn_solenoidMap_solenoidTorus {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4) :
    InjOn (solenoidMap a) solenoidTorus := by
  rintro ⟨φ₁, v₁⟩ ⟨_, hv₁⟩ ⟨φ₂, v₂⟩ ⟨_, hv₂⟩ h
  rw [solenoidDisk_def, mem_closedBall, dist_zero_right] at hv₁ hv₂
  simp only [solenoidMap_apply, Prod.mk.injEq] at h
  rcases h with ⟨hφ, hv⟩
  have h2d : 2 • (φ₁ - φ₂) = 0 := by rw [smul_sub, hφ, sub_self]
  rcases (addCircle_two_nsmul_eq_zero_iff (φ₁ - φ₂)).mp h2d with hd | hd
  · have hφ_eq : φ₁ = φ₂ := sub_eq_zero.mp hd
    subst hφ_eq
    have hav : a • v₁ = a • v₂ := add_right_cancel hv
    have hv_eq : v₁ = v₂ := smul_right_injective _ ha0.ne' hav
    simp [hv_eq]
  · exfalso
    have hφ₁ : φ₁ = φ₂ + (Real.pi : AddCircle (2 * Real.pi)) := by
      rw [← hd]
      abel
    rw [hφ₁, solenoidUnitVec_add_pi, smul_neg] at hv
    have hunit : solenoidUnitVec φ₂ = a • (v₁ - v₂) := by
      have hv' : a • v₁ - a • v₂ =
          (1 / 2 : ℝ) • solenoidUnitVec φ₂ + (1 / 2 : ℝ) • solenoidUnitVec φ₂ := by
        rw [sub_eq_iff_eq_add]
        calc a • v₁ = (a • v₁ + -((1 / 2 : ℝ) • solenoidUnitVec φ₂)) +
              (1 / 2 : ℝ) • solenoidUnitVec φ₂ := by abel
          _ = (a • v₂ + (1 / 2 : ℝ) • solenoidUnitVec φ₂) +
              (1 / 2 : ℝ) • solenoidUnitVec φ₂ := by rw [hv]
          _ = _ := by abel
      rw [smul_sub, hv', ← add_smul]
      norm_num
    have hnorm : (1 : ℝ) ≤ 2 * a := by
      calc (1 : ℝ) = ‖solenoidUnitVec φ₂‖ := (norm_solenoidUnitVec φ₂).symm
        _ = ‖a • (v₁ - v₂)‖ := by rw [hunit]
        _ = a * ‖v₁ - v₂‖ := by rw [norm_smul, Real.norm_of_nonneg ha0.le]
        _ ≤ a * (‖v₁‖ + ‖v₂‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) ha0.le
        _ ≤ a * (1 + 1) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
        _ = 2 * a := by ring
    linarith

/-- Forward iterate $f_S^n(\mathbb{T}_S)$ of the solid torus. -/
noncomputable def solenoidIter (a : ℝ) (n : ℕ) :
    Set (AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2)) :=
  (solenoidMap a)^[n] '' solenoidTorus

/-- Definitional unfolding of `solenoidIter`. -/
lemma solenoidIter_def (a : ℝ) (n : ℕ) :
    solenoidIter a n = (solenoidMap a)^[n] '' solenoidTorus := by
  rfl

/-- `solenoidTorus` is compact. -/
theorem isCompact_solenoidTorus : IsCompact solenoidTorus := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [solenoidTorus_def]
  exact isCompact_univ.prod (isCompact_closedBall 0 1)

/-- `solenoidIter a n` is compact for every `n : ℕ`. -/
theorem isCompact_solenoidIter (a : ℝ) (n : ℕ) : IsCompact (solenoidIter a n) := by
  rw [solenoidIter_def]
  exact isCompact_solenoidTorus.image ((continuous_solenoidMap a).iterate n)

/-- `solenoidIter a n` is closed for every `n : ℕ`. -/
theorem isClosed_solenoidIter (a : ℝ) (n : ℕ) : IsClosed (solenoidIter a n) :=
  (isCompact_solenoidIter a n).isClosed

/-- `solenoidIter a n` is nonempty for every `n : ℕ`. -/
theorem nonempty_solenoidIter (a : ℝ) (n : ℕ) : (solenoidIter a n).Nonempty := by
  rw [solenoidIter_def]
  exact ⟨(solenoidMap a)^[n] (0, 0), (0, 0), ⟨trivial, by simp [solenoidDisk_def]⟩, rfl⟩

/-- `solenoidIter a` is antitone when `0 ≤ a < 1 / 2`. -/
theorem antitone_solenoidIter {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a < 1 / 2) :
    Antitone (solenoidIter a) := by
  refine antitone_nat_of_succ_le fun n p hp ↦ ?_
  rw [solenoidIter_def] at hp ⊢
  rcases hp with ⟨q, hq, rfl⟩
  rw [Function.iterate_succ_apply]
  exact ⟨solenoidMap a q, mapsTo_solenoidMap_solenoidTorus ha0 ha2 hq, rfl⟩

/-- Attracting invariant set $A_S = \bigcap_{i=0}^\infty f_S^i(\mathbb{T}_S)$ of the solenoid
map. -/
noncomputable def solenoidAttractor (a : ℝ) :
    Set (AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2)) :=
  ⋂ n : ℕ, solenoidIter a n

/-- Definitional unfolding of `solenoidAttractor`. -/
lemma solenoidAttractor_def (a : ℝ) :
    solenoidAttractor a = ⋂ n : ℕ, solenoidIter a n := by
  rfl

/-- `solenoidAttractor a` is compact. -/
theorem isCompact_solenoidAttractor (a : ℝ) : IsCompact (solenoidAttractor a) := by
  rw [solenoidAttractor_def]
  exact (isCompact_solenoidIter a 0).of_isClosed_subset
    (isClosed_iInter fun n ↦ isClosed_solenoidIter a n) (iInter_subset _ 0)

/-- `solenoidAttractor a` is closed. -/
theorem isClosed_solenoidAttractor (a : ℝ) : IsClosed (solenoidAttractor a) :=
  (isCompact_solenoidAttractor a).isClosed

/-- `solenoidAttractor a` is contained in `solenoidTorus`. -/
theorem solenoidAttractor_subset_solenoidTorus (a : ℝ) :
    solenoidAttractor a ⊆ solenoidTorus := by
  intro p hp
  rw [solenoidAttractor_def] at hp
  have h0 := mem_iInter.mp hp 0
  simpa [solenoidIter_def] using h0

/-- For `0 ≤ a < 1 / 2`, `solenoidAttractor a` is nonempty. -/
theorem nonempty_solenoidAttractor {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a < 1 / 2) :
    (solenoidAttractor a).Nonempty := by
  rw [solenoidAttractor_def]
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (solenoidIter a) (fun n ↦ antitone_solenoidIter ha0 ha2 (Nat.le_succ n))
    (nonempty_solenoidIter a) (isCompact_solenoidIter a 0) (isClosed_solenoidIter a)

/-- For `0 ≤ a < 1 / 2`, `solenoidAttractor a` is strictly invariant:
$f_S(A_S) = A_S$. -/
theorem image_solenoidMap_solenoidAttractor {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a < 1 / 2) :
    solenoidMap a '' solenoidAttractor a = solenoidAttractor a := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [solenoidAttractor_def] at hp ⊢
    refine mem_iInter.mpr fun n ↦ ?_
    cases n with
    | zero =>
      rw [solenoidIter_def]
      simpa using mapsTo_solenoidMap_solenoidTorus ha0 ha2
        (solenoidAttractor_subset_solenoidTorus a hp)
    | succ n =>
      obtain ⟨q, hq, hqn⟩ := mem_iInter.mp hp n
      rw [solenoidIter_def]
      exact ⟨q, hq, by rw [Function.iterate_succ_apply', hqn]⟩
  · intro hy
    rw [solenoidAttractor_def] at hy ⊢
    let S : ℕ → Set (AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2)) :=
      fun n ↦ solenoidIter a n ∩ solenoidMap a ⁻¹' {y}
    have hS_anti : ∀ n : ℕ, S (n + 1) ⊆ S n := fun n p ⟨hp1, hp2⟩ ↦
      ⟨antitone_solenoidIter ha0 ha2 (Nat.le_succ n) hp1, hp2⟩
    have hS_ne : ∀ n : ℕ, (S n).Nonempty := by
      intro n
      obtain ⟨q, hq, hqn⟩ := mem_iInter.mp hy (n + 1)
      rw [Function.iterate_succ_apply'] at hqn
      exact ⟨(solenoidMap a)^[n] q, ⟨by rw [solenoidIter_def]; exact ⟨q, hq, rfl⟩, hqn⟩⟩
    have hS_compact0 : IsCompact (S 0) :=
      (isCompact_solenoidIter a 0).inter_right
        (isClosed_singleton.preimage (continuous_solenoidMap a))
    have hS_closed : ∀ n : ℕ, IsClosed (S n) := fun n ↦
      (isClosed_solenoidIter a n).inter (isClosed_singleton.preimage (continuous_solenoidMap a))
    obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S hS_anti hS_ne hS_compact0 hS_closed
    refine ⟨p, mem_iInter.mpr fun n ↦ (mem_iInter.mp hp n).1, ?_⟩
    exact (mem_iInter.mp hp 0).2

end SolenoidMapAndAttractor

/-! ### Topological conjugacy with `Dynamics.dyadicSolenoid` and invariant measure -/

section ConjugacyAndMeasure

/-- Angle coordinate in `AddCircle (2 * Real.pi)` of a point `x : Dynamics.dyadicSolenoid` at
index `k : ℤ`. -/
noncomputable def solenoidCoordAngle (x : Dynamics.dyadicSolenoid) (k : ℤ) :
    AddCircle (2 * Real.pi) :=
  solenoidAngleFromUnit (x.1 k)

/-- Definitional unfolding of `solenoidCoordAngle`. -/
lemma solenoidCoordAngle_def (x : Dynamics.dyadicSolenoid) (k : ℤ) :
    solenoidCoordAngle x k = solenoidAngleFromUnit (x.1 k) := by
  rfl

/-- Successive coordinates satisfy `solenoidCoordAngle x (k + 1) = 2 • solenoidCoordAngle x k`. -/
lemma solenoidCoordAngle_add_one (x : Dynamics.dyadicSolenoid) (k : ℤ) :
    solenoidCoordAngle x (k + 1) = 2 • solenoidCoordAngle x k := by
  rw [solenoidCoordAngle_def, solenoidCoordAngle_def,
    (Dynamics.mem_dyadicSolenoid_iff.mp x.2) k, map_nsmul]

/-- Shifting `x` shifts `solenoidCoordAngle` by `+1`. -/
lemma solenoidCoordAngle_shift (x : Dynamics.dyadicSolenoid) (k : ℤ) :
    solenoidCoordAngle (Dynamics.dyadicSolenoidShift x) k = solenoidCoordAngle x (k + 1) := by
  rw [solenoidCoordAngle_def, solenoidCoordAngle_def, Dynamics.dyadicSolenoidShift_apply_coe]

/-- Convergent fiber series $\frac{1}{2} \sum_{m=0}^\infty a^m \overline{x_{-(m+1)}}$ defining the
disk coordinate of the embedding of `Dynamics.dyadicSolenoid`. -/
noncomputable def solenoidFiberSum (a : ℝ) (x : Dynamics.dyadicSolenoid) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • ∑' m : ℕ, a ^ m • solenoidUnitVec (solenoidCoordAngle x (-(m + 1 : ℤ)))

/-- Definitional unfolding of `solenoidFiberSum`. -/
lemma solenoidFiberSum_def (a : ℝ) (x : Dynamics.dyadicSolenoid) :
    solenoidFiberSum a x =
      (1 / 2 : ℝ) • ∑' m : ℕ, a ^ m • solenoidUnitVec (solenoidCoordAngle x (-(m + 1 : ℤ))) := by
  rfl

/-- Summability of the fiber series for `|a| < 1`. -/
lemma summable_solenoidFiberTerm {a : ℝ} (ha : |a| < 1) (x : Dynamics.dyadicSolenoid) :
    Summable (fun m : ℕ ↦ a ^ m • solenoidUnitVec (solenoidCoordAngle x (-(m + 1 : ℤ)))) := by
  refine .of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg a) ha) fun m ↦ ?_
  rw [norm_smul, norm_solenoidUnitVec, mul_one, Real.norm_eq_abs, abs_pow]

/-- Canonical embedding of `Dynamics.dyadicSolenoid` into `AddCircle (2 * Real.pi) × ℝ²`. -/
noncomputable def solenoidEmbed (a : ℝ) (x : Dynamics.dyadicSolenoid) :
    AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2) :=
  (solenoidCoordAngle x 0, solenoidFiberSum a x)

/-- Definitional unfolding of `solenoidEmbed`. -/
lemma solenoidEmbed_def (a : ℝ) (x : Dynamics.dyadicSolenoid) :
    solenoidEmbed a x = (solenoidCoordAngle x 0, solenoidFiberSum a x) := by
  rfl

/-- Coordinate projection of `solenoidEmbed`. -/
@[simp]
lemma solenoidEmbed_fst (a : ℝ) (x : Dynamics.dyadicSolenoid) :
    (solenoidEmbed a x).1 = solenoidAngleFromUnit (Dynamics.dyadicSolenoidProj x) := by
  rw [solenoidEmbed_def, solenoidCoordAngle_def, Dynamics.dyadicSolenoidProj_apply]

/-- Semiconjugacy `solenoidMap a (solenoidEmbed a x) = solenoidEmbed a (dyadicSolenoidShift x)`. -/
theorem solenoidEmbed_semiconj {a : ℝ} (ha : |a| < 1) (x : Dynamics.dyadicSolenoid) :
    solenoidMap a (solenoidEmbed a x) = solenoidEmbed a (Dynamics.dyadicSolenoidShift x) := by
  rw [solenoidEmbed_def, solenoidMap_apply, solenoidEmbed_def]
  ext1
  · dsimp only
    rw [solenoidCoordAngle_shift, zero_add]
    exact (solenoidCoordAngle_add_one x 0).symm
  · dsimp only
    rw [solenoidFiberSum_def, solenoidFiberSum_def]
    have hsum := summable_solenoidFiberTerm ha (Dynamics.dyadicSolenoidShift x)
    rw [hsum.tsum_eq_zero_add]
    have h0 : a ^ 0 • solenoidUnitVec (solenoidCoordAngle (Dynamics.dyadicSolenoidShift x)
        (-((0 : ℕ) + 1 : ℤ))) = solenoidUnitVec (solenoidCoordAngle x 0) := by
      simp [solenoidCoordAngle_shift]
    have htail :
        (∑' m : ℕ, a ^ (m + 1) • solenoidUnitVec
          (solenoidCoordAngle (Dynamics.dyadicSolenoidShift x) (-((m + 1 : ℕ) + 1 : ℤ)))) =
          a • ∑' m : ℕ, a ^ m • solenoidUnitVec (solenoidCoordAngle x (-(m + 1 : ℤ))) := by
      have hterm : ∀ m : ℕ,
          a ^ (m + 1) • solenoidUnitVec
            (solenoidCoordAngle (Dynamics.dyadicSolenoidShift x) (-((m + 1 : ℕ) + 1 : ℤ))) =
            a • (a ^ m • solenoidUnitVec (solenoidCoordAngle x (-(m + 1 : ℤ)))) := by
        intro m
        rw [solenoidCoordAngle_shift, show (-((m + 1 : ℕ) + 1 : ℤ)) + 1 = -(m + 1 : ℤ) by omega,
          pow_succ', mul_smul]
      simp_rw [hterm]
      exact ((ContinuousLinearMap.lsmul ℝ ℝ a).map_tsum (summable_solenoidFiberTerm ha x)).symm
    rw [h0, htail, smul_add, smul_comm a (1 / 2 : ℝ), add_comm]

/-- `solenoidEmbed a` is continuous for `|a| < 1`. -/
theorem continuous_solenoidEmbed {a : ℝ} (ha : |a| < 1) : Continuous (solenoidEmbed a) := by
  have hfun : solenoidEmbed a = fun x ↦
      (solenoidAngleFromUnit (Dynamics.dyadicSolenoidProj x),
        (1 / 2 : ℝ) • ∑' m : ℕ, a ^ m • solenoidUnitVec (solenoidCoordAngle x (-(m + 1 : ℤ)))) := by
    ext x
    · exact solenoidEmbed_fst a x
    · simp [solenoidEmbed_def, solenoidFiberSum_def]
  rw [hfun]
  refine Continuous.prodMk ?_ ?_
  · exact solenoidAngleFromUnit.continuous.comp Dynamics.continuous_dyadicSolenoidProj
  · refine (continuous_const (y := (1 / 2 : ℝ))).smul ?_
    refine continuous_tsum (u := fun m : ℕ ↦ |a| ^ m) (fun m ↦ ?_)
      (summable_geometric_of_lt_one (abs_nonneg a) ha) (fun m x ↦ ?_)
    · refine (continuous_const (y := a ^ m)).smul (continuous_solenoidUnitVec.comp ?_)
      have hca : (fun x : Dynamics.dyadicSolenoid ↦ solenoidCoordAngle x (-(m + 1 : ℤ))) =
          fun x ↦ solenoidAngleFromUnit (x.1 (-(m + 1 : ℤ))) := by
        ext x; exact solenoidCoordAngle_def x (-(m + 1 : ℤ))
      rw [hca]
      exact solenoidAngleFromUnit.continuous.comp
        ((continuous_apply (-(m + 1 : ℤ))).comp continuous_subtype_val)
    · rw [norm_smul, norm_solenoidUnitVec, mul_one, Real.norm_eq_abs, abs_pow]

/-- For `0 ≤ a < 1 / 2`, `solenoidEmbed a x` lies inside `solenoidTorus`. -/
theorem solenoidEmbed_mem_solenoidTorus {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a < 1 / 2)
    (x : Dynamics.dyadicSolenoid) : solenoidEmbed a x ∈ solenoidTorus := by
  rw [solenoidTorus_def, solenoidEmbed_def]
  refine ⟨trivial, ?_⟩
  rw [solenoidDisk_def, mem_closedBall, dist_zero_right]
  dsimp only
  have hsum : Summable (fun m : ℕ ↦
      ‖a ^ m • solenoidUnitVec (solenoidCoordAngle x (-(m + 1 : ℤ)))‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (summable_geometric_of_lt_one ha0 (by linarith : a < 1))
    rw [norm_smul, norm_solenoidUnitVec, mul_one, Real.norm_of_nonneg (pow_nonneg ha0 m)]
  have hnorm_le : ‖∑' m : ℕ, a ^ m • solenoidUnitVec (solenoidCoordAngle x (-(m + 1 : ℤ)))‖ ≤
      (1 - a)⁻¹ := by
    calc ‖∑' m : ℕ, a ^ m • solenoidUnitVec (solenoidCoordAngle x (-(m + 1 : ℤ)))‖
        ≤ ∑' m : ℕ, ‖a ^ m • solenoidUnitVec (solenoidCoordAngle x (-(m + 1 : ℤ)))‖ :=
          norm_tsum_le_tsum_norm hsum
      _ = ∑' m : ℕ, a ^ m := by
          refine tsum_congr fun m ↦ ?_
          rw [norm_smul, norm_solenoidUnitVec, mul_one, Real.norm_of_nonneg (pow_nonneg ha0 m)]
      _ = (1 - a)⁻¹ := tsum_geometric_of_lt_one ha0 (by linarith)
  rw [solenoidFiberSum_def, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hhalf : (1 / 2 : ℝ) * (1 - a)⁻¹ < 1 := by
    have h1a : 1 / 2 < 1 - a := by linarith
    rw [← div_eq_mul_inv, div_lt_one (by linarith)]
    exact h1a
  exact (mul_le_mul_of_nonneg_left hnorm_le (by norm_num)).trans hhalf.le

/-- Iterated semiconjugacy for `solenoidEmbed a` and `dyadicSolenoidShift.symm^[n]`. -/
lemma solenoidEmbed_iterate_symm {a : ℝ} (ha : |a| < 1) (n : ℕ) (x : Dynamics.dyadicSolenoid) :
    (solenoidMap a)^[n] (solenoidEmbed a (Dynamics.dyadicSolenoidShift.symm^[n] x)) =
      solenoidEmbed a x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, solenoidEmbed_semiconj ha,
      Function.iterate_succ_apply' (Dynamics.dyadicSolenoidShift.symm :
        Dynamics.dyadicSolenoid → Dynamics.dyadicSolenoid),
      Dynamics.dyadicSolenoidShift.apply_symm_apply, ih]

/-- For `0 ≤ a < 1 / 2`, every `solenoidEmbed a x` lies in `solenoidAttractor a`. -/
theorem solenoidEmbed_mem_solenoidAttractor {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a < 1 / 2)
    (x : Dynamics.dyadicSolenoid) : solenoidEmbed a x ∈ solenoidAttractor a := by
  have ha1 : |a| < 1 := by rw [abs_of_nonneg ha0]; linarith
  rw [solenoidAttractor_def]
  refine mem_iInter.mpr fun n ↦ ?_
  rw [solenoidIter_def]
  exact ⟨solenoidEmbed a (Dynamics.dyadicSolenoidShift.symm^[n] x),
    solenoidEmbed_mem_solenoidTorus ha0 ha2 _, solenoidEmbed_iterate_symm ha1 n x⟩

/-- For `0 < a < 1 / 4`, `solenoidEmbed a` is injective. -/
theorem injective_solenoidEmbed {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4) :
    Function.Injective (solenoidEmbed a) := by
  intro x y hxy
  have ha1 : |a| < 1 := by rw [abs_of_pos ha0]; linarith
  have ha2 : a < 1 / 2 := by linarith
  have hrec : ∀ n : ℕ,
      solenoidEmbed a (Dynamics.dyadicSolenoidShift.symm^[n] x) =
        solenoidEmbed a (Dynamics.dyadicSolenoidShift.symm^[n] y) := by
    intro n
    induction n with
    | zero => simpa using hxy
    | succ n ih =>
      refine injOn_solenoidMap_solenoidTorus ha0 ha4
        (solenoidEmbed_mem_solenoidTorus ha0.le ha2 _)
        (solenoidEmbed_mem_solenoidTorus ha0.le ha2 _) ?_
      rw [solenoidEmbed_semiconj ha1, solenoidEmbed_semiconj ha1,
        Function.iterate_succ_apply', Function.iterate_succ_apply',
        Dynamics.dyadicSolenoidShift.apply_symm_apply,
        Dynamics.dyadicSolenoidShift.apply_symm_apply, ih]
  refine Dynamics.dyadicSolenoid_ext_of_proj_symm_iterate_eq fun n ↦ ?_
  have hn := congrArg Prod.fst (hrec n)
  simp only [solenoidEmbed_fst] at hn
  exact solenoidAngleFromUnit.injective hn

/-- For `0 < a < 1 / 4`, the range of `solenoidEmbed a` is `solenoidAttractor a`. -/
theorem range_solenoidEmbed {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4) :
    Set.range (solenoidEmbed a) = solenoidAttractor a := by
  have ha1 : |a| < 1 := by rw [abs_of_pos ha0]; linarith
  have ha2 : a < 1 / 2 := by linarith
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact solenoidEmbed_mem_solenoidAttractor ha0.le ha2 x
  · intro hp
    have hex_prev : ∀ q ∈ solenoidAttractor a,
        ∃ q' ∈ solenoidAttractor a, solenoidMap a q' = q := by
      intro q hq
      rwa [← image_solenoidMap_solenoidAttractor ha0.le ha2] at hq
    let step : {q // q ∈ solenoidAttractor a} → {q // q ∈ solenoidAttractor a} :=
      fun q ↦ ⟨Classical.choose (hex_prev q.1 q.2),
        (Classical.choose_spec (hex_prev q.1 q.2)).1⟩
    let orb : ℕ → {q // q ∈ solenoidAttractor a} := fun n ↦ step^[n] ⟨p, hp⟩
    have horb_map : ∀ n : ℕ, solenoidMap a (orb (n + 1)).1 = (orb n).1 := fun n ↦ by
      rw [show orb (n + 1) = step (orb n) from Function.iterate_succ_apply' step n ⟨p, hp⟩]
      exact (Classical.choose_spec (hex_prev (orb n).1 (orb n).2)).2
    let seq : ℤ → UnitAddCircle
      | Int.ofNat n => 2 ^ n • solenoidAngleFromUnit.symm p.1
      | Int.negSucc m => solenoidAngleFromUnit.symm (orb (m + 1)).1.1
    have hseq_neg : ∀ n : ℕ, seq (-(n : ℤ)) = solenoidAngleFromUnit.symm (orb n).1.1 := by
      intro n
      cases n with
      | zero => simp [seq, orb]
      | succ m => rfl
    have hseq_mem : seq ∈ Dynamics.dyadicSolenoid := by
      rw [Dynamics.mem_dyadicSolenoid_iff]
      intro k
      cases k with
      | ofNat n =>
        change seq ((n + 1 : ℕ) : ℤ) = 2 • seq (n : ℤ)
        simp only [seq, pow_succ', mul_smul]
      | negSucc m =>
        have hk1 : Int.negSucc m + 1 = -(m : ℤ) := by omega
        have hk0 : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
        rw [hk1, hk0, hseq_neg m, hseq_neg (m + 1), ← map_nsmul]
        congr 1
        exact (congrArg Prod.fst (horb_map m)).symm
    let x : Dynamics.dyadicSolenoid := ⟨seq, hseq_mem⟩
    refine ⟨x, ?_⟩
    have hx_angle : ∀ n : ℕ, solenoidCoordAngle x (-(n : ℤ)) = (orb n).1.1 := fun n ↦ by
      rw [solenoidCoordAngle_def]
      change solenoidAngleFromUnit (seq (-(n : ℤ))) = (orb n).1.1
      rw [hseq_neg n, solenoidAngleFromUnit.apply_symm_apply]
    have hx_p1 : (solenoidEmbed a x).1 = p.1 := by
      rw [solenoidEmbed_def]
      exact hx_angle 0
    have hp_exp : ∀ N : ℕ, p.2 = a ^ N • (orb N).1.2 + (1 / 2 : ℝ) • ∑ m ∈ Finset.range N,
        a ^ m • solenoidUnitVec (solenoidCoordAngle x (-(m + 1 : ℤ))) := by
      intro N
      induction N with
      | zero => simp [orb]
      | succ N ih =>
        have hstep : (orb N).1.2 =
            a • (orb (N + 1)).1.2 + (1 / 2 : ℝ) • solenoidUnitVec (orb (N + 1)).1.1 := by
          have := congrArg Prod.snd (horb_map N)
          simpa [solenoidMap_def] using this.symm
        rw [ih, hstep, Finset.sum_range_succ, ← hx_angle (N + 1), pow_succ', Nat.cast_succ]
        module
    have hlim_zero : Tendsto (fun N : ℕ ↦ a ^ N • (orb N).1.2) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le (by linarith))
      have hdisk := (solenoidAttractor_subset_solenoidTorus a (orb N).2).2
      rw [solenoidDisk_def, mem_closedBall, dist_zero_right] at hdisk
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ha0.le N)]
      exact mul_le_of_le_one_right (pow_nonneg ha0.le N) hdisk
    have hlim_sum : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) • ∑ m ∈ Finset.range N,
        a ^ m • solenoidUnitVec (solenoidCoordAngle x (-(m + 1 : ℤ))))
        atTop (𝓝 (solenoidFiberSum a x)) := by
      rw [solenoidFiberSum_def]
      exact (tendsto_const_nhds.smul (summable_solenoidFiberTerm ha1 x).hasSum.tendsto_sum_nat)
    have hlim_p : Tendsto (fun _ : ℕ ↦ p.2) atTop (𝓝 (0 + solenoidFiberSum a x)) := by
      have h1 := hlim_zero.add hlim_sum
      refine h1.congr fun N ↦ (hp_exp N).symm
    rw [zero_add] at hlim_p
    have hx_p2 : (solenoidEmbed a x).2 = p.2 := by
      rw [solenoidEmbed_def]
      exact (tendsto_nhds_unique tendsto_const_nhds hlim_p).symm
    exact Prod.ext hx_p1 hx_p2

/-- Topological conjugacy `Dynamics.dyadicSolenoid ≃ₜ solenoidAttractor a` for `0 < a < 1 / 4`. -/
noncomputable def solenoidConjugacy {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4) :
    Dynamics.dyadicSolenoid ≃ₜ solenoidAttractor a :=
  have ha1 : |a| < 1 := by rw [abs_of_pos ha0]; linarith
  let e : Dynamics.dyadicSolenoid ≃ solenoidAttractor a :=
    Equiv.ofBijective (fun x ↦ ⟨solenoidEmbed a x, solenoidEmbed_mem_solenoidAttractor ha0.le
      (by linarith) x⟩) ⟨fun x y h ↦ injective_solenoidEmbed ha0 ha4 (congrArg Subtype.val h),
      fun ⟨p, hp⟩ ↦ by
        rw [← range_solenoidEmbed ha0 ha4] at hp
        obtain ⟨x, hx⟩ := hp
        exact ⟨x, Subtype.ext hx⟩⟩
  Continuous.homeoOfEquivCompactToT2 (f := e)
    ((continuous_solenoidEmbed ha1).subtype_mk _)

/-- Evaluation of `solenoidConjugacy` as `solenoidEmbed`. -/
@[simp]
lemma coe_solenoidConjugacy {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4)
    (x : Dynamics.dyadicSolenoid) :
    (solenoidConjugacy ha0 ha4 x : AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2)) =
      solenoidEmbed a x := by
  rfl

/-- `solenoidConjugacy` intertwines `Dynamics.dyadicSolenoidShift` with `solenoidMap a`. -/
theorem solenoidConjugacy_semiconj {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4)
    (x : Dynamics.dyadicSolenoid) :
    solenoidMap a (solenoidConjugacy ha0 ha4 x : _) =
      (solenoidConjugacy ha0 ha4 (Dynamics.dyadicSolenoidShift x) : _) := by
  rw [coe_solenoidConjugacy, coe_solenoidConjugacy]
  exact solenoidEmbed_semiconj (by rw [abs_of_pos ha0]; linarith) x

/-- Canonical invariant probability measure $\mu_S$ on the solid torus pushed forward from
`Dynamics.dyadicSolenoidHaarMeasure`. -/
noncomputable def solenoidMeasure (a : ℝ) :
    Measure (AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2)) :=
  Dynamics.dyadicSolenoidHaarMeasure.map (solenoidEmbed a)

/-- Definitional unfolding of `solenoidMeasure`. -/
lemma solenoidMeasure_def (a : ℝ) :
    solenoidMeasure a = Dynamics.dyadicSolenoidHaarMeasure.map (solenoidEmbed a) := by
  rfl

/-- `solenoidMeasure a` is a probability measure for `|a| < 1`. -/
theorem isProbabilityMeasure_solenoidMeasure {a : ℝ} (ha : |a| < 1) :
    IsProbabilityMeasure (solenoidMeasure a) := by
  rw [solenoidMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (continuous_solenoidEmbed ha).aemeasurable).mpr
    inferInstance

/-- `solenoidMeasure a` is concentrated on `solenoidAttractor a` for `0 ≤ a < 1 / 2`. -/
theorem solenoidMeasure_compl_solenoidAttractor {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a < 1 / 2) :
    solenoidMeasure a (solenoidAttractor a)ᶜ = 0 := by
  have ha1 : |a| < 1 := by rw [abs_of_nonneg ha0]; linarith
  rw [solenoidMeasure_def, Measure.map_apply (continuous_solenoidEmbed ha1).measurable
    (isClosed_solenoidAttractor a).measurableSet.compl]
  have hpre : solenoidEmbed a ⁻¹' (solenoidAttractor a)ᶜ = ∅ := by
    ext x
    simp [solenoidEmbed_mem_solenoidAttractor ha0 ha2 x]
  rw [hpre, measure_empty]

/-- `solenoidMap a` preserves `solenoidMeasure a` for `|a| < 1`. -/
theorem measurePreserving_solenoidMap {a : ℝ} (ha : |a| < 1) :
    MeasurePreserving (solenoidMap a) (solenoidMeasure a) (solenoidMeasure a) := by
  have hshift : Measurable (Dynamics.dyadicSolenoidShift :
      Dynamics.dyadicSolenoid → Dynamics.dyadicSolenoid) :=
    Dynamics.dyadicSolenoidShift.continuous.measurable
  refine ⟨(continuous_solenoidMap a).measurable, ?_⟩
  rw [solenoidMeasure_def, Measure.map_map (continuous_solenoidMap a).measurable
    (continuous_solenoidEmbed ha).measurable]
  have hcomp : solenoidMap a ∘ solenoidEmbed a = solenoidEmbed a ∘ Dynamics.dyadicSolenoidShift :=
    funext (solenoidEmbed_semiconj ha)
  rw [hcomp, ← Measure.map_map (continuous_solenoidEmbed ha).measurable hshift,
    Dynamics.measurePreserving_dyadicSolenoidShift.map_eq]

end ConjugacyAndMeasure

/-! ### Hausdorff dimension and universal failure of regular variation -/

section DimensionAndCounterexample

/-- Theoretical Hausdorff dimension $1 - \frac{\log 2}{\log a}$ of the solenoid attractor. -/
noncomputable def solenoidDim (a : ℝ) : ℝ :=
  1 - Real.log 2 / Real.log a

/-- Definitional unfolding of `solenoidDim`. -/
lemma solenoidDim_def (a : ℝ) : solenoidDim a = 1 - Real.log 2 / Real.log a := by
  rfl

/-- For `0 < a < 1`, `1 < solenoidDim a`. -/
theorem one_lt_solenoidDim {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 1 < solenoidDim a := by
  rw [solenoidDim_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloga : Real.log a < 0 := Real.log_neg ha0 ha1
  have hneg : Real.log 2 / Real.log a < 0 := div_neg_of_pos_of_neg hlog2 hloga
  linarith

/-- For `0 < a < 1 / 4`, `solenoidDim a < 3 / 2`. -/
theorem solenoidDim_lt_three_halves {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4) :
    solenoidDim a < 3 / 2 := by
  rw [solenoidDim_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hloga : Real.log a < Real.log (1 / 4 : ℝ) := Real.log_lt_log ha0 ha4
  have hlog14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
    push_cast
    ring
  rw [hlog14] at hloga
  have hneg_lt : 2 * Real.log 2 < -Real.log a := by linarith
  have hdiv : Real.log 2 / (-Real.log a) < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  linarith [show -(Real.log 2 / Real.log a) = Real.log 2 / (-Real.log a) by ring]

/-- At the default parameter $a = 0.076$, $1.26 < \dim_H(A_S) < 1.28$ ($1 - \log 2 / \log 0.076
= 1.2689\dots$). -/
theorem solenoidDim_default_bounds :
    126 / 100 < solenoidDim solenoidDefaultA ∧ solenoidDim solenoidDefaultA < 128 / 100 := by
  rw [solenoidDim_def, solenoidDefaultA_def]
  have hlog_inv : -Real.log (76 / 1000 : ℝ) = Real.log (250 / 19 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  have hlog_pos : 0 < Real.log (250 / 19 : ℝ) := Real.log_pos (by norm_num)
  have hpow_lo : (250 / 19 : ℝ) ^ (13 : ℕ) < (2 : ℝ) ^ (50 : ℕ) := by norm_num
  have hpow_hi : (2 : ℝ) ^ (25 : ℕ) < (250 / 19 : ℝ) ^ (7 : ℕ) := by norm_num
  have hlog_lo : 13 * Real.log (250 / 19 : ℝ) < 50 * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) hpow_lo
    simpa [Real.log_pow] using h
  have hlog_hi : 25 * Real.log 2 < 7 * Real.log (250 / 19 : ℝ) := by
    have h := Real.log_lt_log (by positivity) hpow_hi
    simpa [Real.log_pow] using h
  have hdiv_lo : 26 / 100 < Real.log 2 / Real.log (250 / 19 : ℝ) := by
    rw [lt_div_iff₀ hlog_pos]
    linarith
  have hdiv_hi : Real.log 2 / Real.log (250 / 19 : ℝ) < 28 / 100 := by
    rw [div_lt_iff₀ hlog_pos]
    linarith
  have hrew : 1 - Real.log 2 / Real.log (76 / 1000 : ℝ) =
      1 + Real.log 2 / Real.log (250 / 19 : ℝ) := by
    rw [← hlog_inv]
    ring
  rw [hrew]
  exact ⟨by linarith, by linarith⟩

private lemma haarAddCircle_unit_ball_eq (c : UnitAddCircle) {ε : ℝ} (hε0 : 0 < ε)
    (hε2 : ε < 1 / 2) :
    AddCircle.haarAddCircle (Metric.ball c ε) = ENNReal.ofReal (2 * ε) := by
  have hvol_eq : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [← hvol_eq]
  refine le_antisymm ?_ ?_
  · calc volume (Metric.ball c ε) ≤ volume (Metric.closedBall c ε) :=
          measure_mono Metric.ball_subset_closedBall
      _ = ENNReal.ofReal (min 1 (2 * ε)) := AddCircle.volume_closedBall 1 ε
      _ = ENNReal.ofReal (2 * ε) := by rw [min_eq_right (by linarith)]
  · refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    let δr : ℝ := min (ε / 2) ((δ : ℝ) / 4)
    have hδ_pos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    have hδr_pos : 0 < δr := lt_min (half_pos hε0) (by positivity)
    have hδr_lt : ε - δr < ε := sub_lt_self ε hδr_pos
    have hsub : Metric.closedBall c (ε - δr) ⊆ Metric.ball c ε :=
      Metric.closedBall_subset_ball hδr_lt
    have hvol_sub : ENNReal.ofReal (2 * (ε - δr)) ≤ volume (Metric.ball c ε) := by
      calc ENNReal.ofReal (2 * (ε - δr))
          = ENNReal.ofReal (min 1 (2 * (ε - δr))) := by rw [min_eq_right (by linarith)]
        _ = volume (Metric.closedBall c (ε - δr)) := (AddCircle.volume_closedBall 1 (ε - δr)).symm
        _ ≤ volume (Metric.ball c ε) := measure_mono hsub
    have hadd : ENNReal.ofReal (2 * ε) ≤ ENNReal.ofReal (2 * (ε - δr)) + (δ : ℝ≥0∞) := by
      have hδr_le : 2 * δr ≤ (δ : ℝ) := by
        calc 2 * δr ≤ 2 * ((δ : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
          _ ≤ (δ : ℝ) := by linarith
      calc ENNReal.ofReal (2 * ε)
          ≤ ENNReal.ofReal (2 * (ε - δr) + (δ : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = ENNReal.ofReal (2 * (ε - δr)) + ENNReal.ofReal (δ : ℝ) :=
            ENNReal.ofReal_add (by linarith [min_le_left (ε / 2) ((δ : ℝ) / 4)]) hδ_pos.le
        _ = ENNReal.ofReal (2 * (ε - δr)) + (δ : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]
    exact hadd.trans (add_le_add hvol_sub le_rfl)

private lemma unitAddCircle_two_nsmul_eq_zero_of_ne_zero {u : UnitAddCircle}
    (h2 : 2 • u = 0) (hne : u ≠ 0) : u = ((1 / 2 : ℝ) : UnitAddCircle) := by
  rw [AddCircle.nsmul_eq_zero_iff (by norm_num : 0 < 2)] at h2
  rcases h2 with ⟨m, hm, rfl⟩
  have hm_cases : m = 0 ∨ m = 1 := by omega
  rcases hm_cases with rfl | rfl
  · exfalso; exact hne (by simp)
  · simp

private lemma sum_geom_head_bound {a s : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4) (hs0 : 0 ≤ s)
    (N : ℕ) :
    ∑ m ∈ Finset.range N, a ^ m * (s / (2 : ℝ) ^ (m + 1)) / 2 ≤ (2 / 7 : ℝ) * s := by
  have hrewrite : ∀ m : ℕ, a ^ m * (s / (2 : ℝ) ^ (m + 1)) / 2 = (s / 4) * (a / 2) ^ m := by
    intro m
    rw [pow_succ', div_pow]
    ring
  simp_rw [hrewrite, ← Finset.mul_sum]
  have hsum_le : ∑ m ∈ Finset.range N, (a / 2) ^ m ≤ (1 - a / 2)⁻¹ := by
    calc ∑ m ∈ Finset.range N, (a / 2) ^ m
        ≤ ∑' m : ℕ, (a / 2) ^ m :=
          (summable_geometric_of_lt_one (by linarith) (by linarith)).sum_le_tsum
            (Finset.range N) (fun m _ ↦ pow_nonneg (by linarith) m)
      _ = (1 - a / 2)⁻¹ := tsum_geometric_of_lt_one (by linarith) (by linarith)
  have hinv_le : (1 - a / 2)⁻¹ ≤ 8 / 7 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  calc (s / 4) * ∑ m ∈ Finset.range N, (a / 2) ^ m
      ≤ (s / 4) * (8 / 7) := mul_le_mul_of_nonneg_left (hsum_le.trans hinv_le) (by linarith)
    _ = (2 / 7 : ℝ) * s := by ring

private lemma tsum_geom_tail_eq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (N : ℕ) :
    ∑' m : ℕ, a ^ (m + N) = a ^ N / (1 - a) := by
  have hpow : ∀ m : ℕ, a ^ (m + N) = a ^ N * a ^ m := fun m ↦ by rw [pow_add, mul_comm]
  simp_rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one ha0 ha1, div_eq_mul_inv]

private lemma unitAddCircle_exists_rep_norm (u : UnitAddCircle) :
    ∃ t : ℝ, (t : UnitAddCircle) = u ∧ |t| = ‖u‖ := by
  obtain ⟨t₀, ht₀⟩ := QuotientAddGroup.mk_surjective u
  refine ⟨t₀ - ↑(round t₀), ?_, ?_⟩
  · rw [AddCircle.coe_sub, ← mul_one ((round t₀ : ℤ) : ℝ), ← zsmul_eq_mul,
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
    exact ht₀
  · rw [← ht₀, UnitAddCircle.norm_eq]

private lemma norm_unitAddCircle_coe_le (r : ℝ) : ‖(r : UnitAddCircle)‖ ≤ |r| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le r (0 : ℤ)

private noncomputable def solenoidFiberDiffTerm (a : ℝ) (y x : Dynamics.dyadicSolenoid)
    (m : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  a ^ m • (solenoidUnitVec (solenoidCoordAngle y (-(m + 1 : ℤ))) -
    solenoidUnitVec (solenoidCoordAngle x (-(m + 1 : ℤ))))

private lemma norm_solenoidFiberDiffTerm_le {a : ℝ} (ha0 : 0 ≤ a)
    (y x : Dynamics.dyadicSolenoid) (m : ℕ) :
    ‖solenoidFiberDiffTerm a y x m‖ ≤ 2 * a ^ m := by
  dsimp only [solenoidFiberDiffTerm]
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ha0 m)]
  have h2 : ‖solenoidUnitVec (solenoidCoordAngle y (-(m + 1 : ℤ))) -
      solenoidUnitVec (solenoidCoordAngle x (-(m + 1 : ℤ)))‖ ≤ 2 := by
    calc _ ≤ ‖solenoidUnitVec _‖ + ‖solenoidUnitVec _‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_solenoidUnitVec, norm_solenoidUnitVec]; norm_num
  linarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg ha0 m)]

private lemma summable_solenoidFiberDiffTerm {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (y x : Dynamics.dyadicSolenoid) : Summable (solenoidFiberDiffTerm a y x) :=
  .of_norm_bounded ((summable_geometric_of_lt_one ha0 ha1).mul_left 2)
    (norm_solenoidFiberDiffTerm_le ha0 y x)

private lemma solenoidFiberSum_sub_eq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (y x : Dynamics.dyadicSolenoid) :
    solenoidFiberSum a y - solenoidFiberSum a x =
      (1 / 2 : ℝ) • ∑' m : ℕ, solenoidFiberDiffTerm a y x m := by
  have ha_abs : |a| < 1 := by rwa [abs_of_nonneg ha0]
  rw [solenoidFiberSum_def, solenoidFiberSum_def, ← smul_sub,
    ← (summable_solenoidFiberTerm ha_abs y).tsum_sub (summable_solenoidFiberTerm ha_abs x)]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [← smul_sub]
  rfl

private lemma norm_solenoidFiberDiff_tail_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (y x : Dynamics.dyadicSolenoid) (N : ℕ) :
    ‖(1 / 2 : ℝ) • ∑' m : ℕ, solenoidFiberDiffTerm a y x (m + N)‖ ≤ a ^ N / (1 - a) := by
  have hts : Summable (fun m : ℕ ↦ ‖solenoidFiberDiffTerm a y x (m + N)‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun m ↦ norm_solenoidFiberDiffTerm_le ha0 y x (m + N))
      ((summable_nat_add_iff N).mpr ((summable_geometric_of_lt_one ha0 ha1).mul_left 2))
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * ‖∑' m : ℕ, solenoidFiberDiffTerm a y x (m + N)‖
      ≤ (1 / 2 : ℝ) * ∑' m : ℕ, ‖solenoidFiberDiffTerm a y x (m + N)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hts) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑' m : ℕ, 2 * a ^ (m + N) := by
        refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum
          (fun m ↦ norm_solenoidFiberDiffTerm_le ha0 y x (m + N)) hts
          ((summable_nat_add_iff N).mpr ((summable_geometric_of_lt_one ha0 ha1).mul_left 2)))
          (by norm_num)
    _ = ∑' m : ℕ, a ^ (m + N) := by rw [tsum_mul_left]; ring
    _ = a ^ N / (1 - a) := tsum_geom_tail_eq ha0 ha1 N

private lemma norm_solenoidFiberDiff_head_le {a s : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4)
    (hs0 : 0 ≤ s) (y x : Dynamics.dyadicSolenoid) (N : ℕ)
    (hdist : ∀ m < N, dist (solenoidCoordAngle y (-(m + 1 : ℤ)))
      (solenoidCoordAngle x (-(m + 1 : ℤ))) ≤ s / (2 : ℝ) ^ (m + 1)) :
    ‖(1 / 2 : ℝ) • ∑ m ∈ Finset.range N, solenoidFiberDiffTerm a y x m‖ ≤ (2 / 7 : ℝ) * s := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * ‖∑ m ∈ Finset.range N, solenoidFiberDiffTerm a y x m‖
      ≤ (1 / 2 : ℝ) * ∑ m ∈ Finset.range N, ‖solenoidFiberDiffTerm a y x m‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ = ∑ m ∈ Finset.range N, ‖solenoidFiberDiffTerm a y x m‖ / 2 := by
        rw [Finset.mul_sum]; simp [div_eq_inv_mul]
    _ ≤ ∑ m ∈ Finset.range N, a ^ m * (s / (2 : ℝ) ^ (m + 1)) / 2 := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hdm := hdist m (Finset.mem_range.mp hm)
        have hfm : ‖solenoidFiberDiffTerm a y x m‖ ≤ a ^ m * (s / (2 : ℝ) ^ (m + 1)) := by
          dsimp only [solenoidFiberDiffTerm]
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ha0.le m)]
          exact mul_le_mul_of_nonneg_left
            ((norm_solenoidUnitVec_sub_le _ _).trans hdm) (pow_nonneg ha0.le m)
        linarith only [hfm]
    _ ≤ (2 / 7 : ℝ) * s := sum_geom_head_bound ha0 ha4 hs0 N

/-- Exact ball measure of `solenoidMeasure a` at radii $s \in [\frac{19}{20} r_k, r_k]$ where
$r_k = \frac{1}{2} a^k < \frac{1}{100}$. -/
theorem solenoidMeasure_ball_eq {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4)
    (x : Dynamics.dyadicSolenoid) {k : ℕ} (hk : (1 / 2 : ℝ) * a ^ k < 1 / 100)
    {s : ℝ} (hs_lo : (19 / 20 : ℝ) * ((1 / 2 : ℝ) * a ^ k) ≤ s)
    (hs_hi : s ≤ (1 / 2 : ℝ) * a ^ k) :
    solenoidMeasure a (Metric.ball (solenoidEmbed a x) s) =
      ENNReal.ofReal (s / (Real.pi * (2 : ℝ) ^ (k + 1))) := by
  have ha1 : |a| < 1 := by rw [abs_of_pos ha0]; linarith
  have ha_lt1 : a < 1 := by linarith
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_lo
  have hs_lt : s < 1 / 100 := lt_of_le_of_lt hs_hi hk
  let ε : ℝ := s / (2 * Real.pi * (2 : ℝ) ^ (k + 1))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < 1 / 2 := by
    have hden : 2 * Real.pi * (2 : ℝ) ^ (k + 1) > 1 := by
      have h2p : 2 * Real.pi > 2 := by linarith [Real.two_le_pi]
      have hpow : (2 : ℝ) ^ (k + 1) ≥ 2 := by
        calc (2 : ℝ) ^ (k + 1) ≥ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos k)
          _ = 2 := by norm_num
      nlinarith
    calc ε < (1 / 100) / 1 := div_lt_div₀ hs_lt hden.le (by positivity) (by norm_num)
      _ < 1 / 2 := by norm_num
  have hpre_eq : solenoidEmbed a ⁻¹' Metric.ball (solenoidEmbed a x) s =
      (Dynamics.dyadicSolenoidShift.symm^[k + 1]) ⁻¹'
        (Dynamics.dyadicSolenoidProj ⁻¹' Metric.ball (x.1 (-(k + 1 : ℤ))) ε) := by
    ext y
    simp only [mem_preimage, Metric.mem_ball, Dynamics.dyadicSolenoidProj_apply,
      Dynamics.dyadicSolenoidShift_symm_iterate_apply_coe, zero_sub, dist_eq_norm]
    have hprod_lt : dist (solenoidEmbed a y) (solenoidEmbed a x) < s ↔
        dist (solenoidCoordAngle y 0) (solenoidCoordAngle x 0) < s ∧
          dist (solenoidFiberSum a y) (solenoidFiberSum a x) < s := by
      rw [solenoidEmbed_def, solenoidEmbed_def]
      exact max_lt_iff
    rw [← dist_eq_norm, hprod_lt]
    constructor
    · rintro ⟨hφ0, hv⟩
      have hunit0 : ‖y.1 0 - x.1 0‖ < s / (2 * Real.pi) := by
        rw [← dist_eq_norm, ← mul_lt_mul_iff_right₀ Real.two_pi_pos]
        calc 2 * Real.pi * dist (y.1 0) (x.1 0)
            = dist (solenoidCoordAngle y 0) (solenoidCoordAngle x 0) :=
              (dist_solenoidAngleFromUnit (y.1 0) (x.1 0)).symm
          _ < s := hφ0
          _ = 2 * Real.pi * (s / (2 * Real.pi)) := by
              rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
      obtain ⟨t, ht_coe, hnorm_t⟩ := unitAddCircle_exists_rep_norm (y.1 0 - x.1 0)
      have ht_lt : |t| < s / (2 * Real.pi) := hnorm_t.symm ▸ hunit0
      have ht_half : |t| < 1 / 2 := by
        have hpi : 2 * Real.pi > 2 := by linarith [Real.two_le_pi]
        calc |t| < s / (2 * Real.pi) := ht_lt
          _ < (1 / 100) / 2 := div_lt_div₀ hs_lt hpi.le (by positivity) (by norm_num)
          _ < 1 / 2 := by norm_num
      let d : ℕ → UnitAddCircle := fun j ↦ y.1 (-(j : ℤ)) - x.1 (-(j : ℤ))
      let tSeq : ℕ → UnitAddCircle := fun j ↦ ((t / (2 : ℝ) ^ j : ℝ) : UnitAddCircle)
      have hd0 : d 0 = tSeq 0 := by simp [d, tSeq, ht_coe]
      have hd_step : ∀ j : ℕ, 2 • d (j + 1) = d j := fun j ↦ by
        have hy := (Dynamics.mem_dyadicSolenoid_iff.mp y.2) (-((j + 1 : ℕ) : ℤ))
        have hx := (Dynamics.mem_dyadicSolenoid_iff.mp x.2) (-((j + 1 : ℕ) : ℤ))
        have hidx : (-((j + 1 : ℕ) : ℤ)) + 1 = -(j : ℤ) := by omega
        dsimp only [d]
        rw [smul_sub, ← hy, ← hx, hidx]
      have htSeq_step : ∀ j : ℕ, 2 • tSeq (j + 1) = tSeq j := fun j ↦ by
        dsimp only [tSeq]
        rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
        congr 1
        rw [pow_succ']
        push_cast
        ring
      by_contra hge
      rw [not_lt] at hge
      have hne_k1 : d (k + 1) ≠ tSeq (k + 1) := by
        intro heq
        have hnorm_eq : ‖d (k + 1)‖ = |t| / (2 : ℝ) ^ (k + 1) := by
          rw [heq]
          dsimp only [tSeq]
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
          have hle : |t / (2 : ℝ) ^ (k + 1)| ≤ |(1 : ℝ)| / 2 := by
            rw [abs_div, abs_of_pos h2k_pos, abs_one]
            calc |t| / (2 : ℝ) ^ (k + 1) ≤ |t| / 1 :=
                  div_le_div_of_nonneg_left (abs_nonneg t) (by norm_num) (one_le_pow₀ (by norm_num))
              _ ≤ 1 / 2 := by linarith only [ht_half]
          rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hle, abs_div,
            abs_of_pos h2k_pos]
        have hlt_eps : ‖d (k + 1)‖ < ε := by
          rw [hnorm_eq]
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
          calc |t| / (2 : ℝ) ^ (k + 1)
              < (s / (2 * Real.pi)) / (2 : ℝ) ^ (k + 1) :=
                div_lt_div_of_pos_right ht_lt h2k_pos
            _ = ε := by dsimp only [ε]; ring
        exact absurd hlt_eps (not_lt.mpr hge)
      classical
      have hex : ∃ m : ℕ, d m ≠ tSeq m := ⟨k + 1, hne_k1⟩
      let m₁ : ℕ := Nat.find hex
      have hm₁_ne : d m₁ ≠ tSeq m₁ := Nat.find_spec hex
      have hm₁_le : m₁ ≤ k + 1 := Nat.find_min' hex hne_k1
      have hm₁_pos : 0 < m₁ := by
        by_contra h0
        have hm0 : m₁ = 0 := by omega
        rw [hm0] at hm₁_ne
        exact hm₁_ne hd0
      let m₀ : ℕ := m₁ - 1
      have hm₀_succ : m₀ + 1 = m₁ := Nat.sub_add_cancel hm₁_pos
      have hm₀_le : m₀ ≤ k := by omega
      have hagree : ∀ j ≤ m₀, d j = tSeq j := fun j hj ↦ by
        by_contra hne
        exact absurd (Nat.find_min' hex hne) (by omega)
      have hdiff_m₀ : d (m₀ + 1) - tSeq (m₀ + 1) = ((1 / 2 : ℝ) : UnitAddCircle) := by
        apply unitAddCircle_two_nsmul_eq_zero_of_ne_zero
        · rw [smul_sub, hd_step m₀, htSeq_step m₀, hagree m₀ le_rfl, sub_self]
        · exact sub_ne_zero.mpr (hm₀_succ ▸ hm₁_ne)
      have hf_sum := summable_solenoidFiberDiffTerm ha0.le ha_lt1 y x
      have hv_eq := solenoidFiberSum_sub_eq ha0.le ha_lt1 y x
      have hsplit : ∑' m : ℕ, solenoidFiberDiffTerm a y x m =
          (∑ m ∈ Finset.range m₀, solenoidFiberDiffTerm a y x m) +
            solenoidFiberDiffTerm a y x m₀ +
            ∑' m : ℕ, solenoidFiberDiffTerm a y x (m + (m₀ + 1)) := by
        have h1 := (hf_sum.sum_add_tsum_nat_add m₀).symm
        have htail_sum : Summable (fun m : ℕ ↦ solenoidFiberDiffTerm a y x (m + m₀)) :=
          (summable_nat_add_iff m₀).mpr hf_sum
        rw [htail_sum.tsum_eq_zero_add, zero_add] at h1
        rw [h1, add_assoc]
        congr 1
        congr 1
        refine tsum_congr fun m ↦ ?_
        rw [add_assoc, add_comm 1 m₀]
      have h2pi_t : 2 * Real.pi * |t| ≤ s := by
        have hmul := mul_le_mul_of_nonneg_left ht_lt.le Real.two_pi_pos.le
        rwa [mul_div_cancel₀ _ Real.two_pi_pos.ne'] at hmul
      have hhead_bound :
          ‖(1 / 2 : ℝ) • ∑ m ∈ Finset.range m₀, solenoidFiberDiffTerm a y x m‖ ≤
            (2 / 7 : ℝ) * s := by
        refine norm_solenoidFiberDiff_head_le ha0 ha4 hs_pos.le y x m₀ fun m hm ↦ ?_
        have hm_lt : m + 1 ≤ m₀ := Nat.succ_le_of_lt hm
        rw [dist_eq_norm, solenoidCoordAngle_def, solenoidCoordAngle_def, ← map_sub]
        have hm_eq : y.1 (-(m + 1 : ℤ)) - x.1 (-(m + 1 : ℤ)) = tSeq (m + 1) := by
          simpa [d, Nat.cast_succ] using hagree (m + 1) hm_lt
        rw [hm_eq, norm_solenoidAngleFromUnit]
        calc 2 * Real.pi * ‖tSeq (m + 1)‖
            ≤ 2 * Real.pi * |t / (2 : ℝ) ^ (m + 1)| :=
              mul_le_mul_of_nonneg_left (norm_unitAddCircle_coe_le _) Real.two_pi_pos.le
          _ = (2 * Real.pi * |t|) / (2 : ℝ) ^ (m + 1) := by
              rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1))]
              ring
          _ ≤ s / (2 : ℝ) ^ (m + 1) := div_le_div_of_nonneg_right h2pi_t (by positivity)
      have htail_bound := norm_solenoidFiberDiff_tail_le ha0.le ha_lt1 y x (m₀ + 1)
      have hmid_bound :
          a ^ m₀ * (1 - s / 2) ≤ ‖(1 / 2 : ℝ) • solenoidFiberDiffTerm a y x m₀‖ := by
        let φ₁ : AddCircle (2 * Real.pi) :=
          solenoidCoordAngle x (-(m₀ + 1 : ℤ)) +
            ((2 * Real.pi * (t / (2 : ℝ) ^ (m₀ + 1)) : ℝ) : AddCircle (2 * Real.pi))
        have hangle : solenoidCoordAngle y (-(m₀ + 1 : ℤ)) =
            φ₁ + (Real.pi : AddCircle (2 * Real.pi)) := by
          have hd_eq : y.1 (-(m₀ + 1 : ℤ)) - x.1 (-(m₀ + 1 : ℤ)) - tSeq (m₀ + 1) =
              ((1 / 2 : ℝ) : UnitAddCircle) := by
            simpa [d, Nat.cast_succ] using hdiff_m₀
          have hy_eq : y.1 (-(m₀ + 1 : ℤ)) =
              x.1 (-(m₀ + 1 : ℤ)) + tSeq (m₀ + 1) + ((1 / 2 : ℝ) : UnitAddCircle) := by
            rw [← hd_eq]
            abel
          rw [solenoidCoordAngle_def, hy_eq, map_add, map_add, solenoidAngleFromUnit_coe]
          have hpi : solenoidAngleFromUnit ((1 / 2 : ℝ) : UnitAddCircle) =
              (Real.pi : AddCircle (2 * Real.pi)) := by
            rw [solenoidAngleFromUnit_coe]
            congr 1
            ring
          rw [hpi]
          rfl
        have hdist_φ₁ : dist φ₁ (solenoidCoordAngle x (-(m₀ + 1 : ℤ))) ≤ s := by
          dsimp only [φ₁]
          rw [dist_eq_norm, add_sub_cancel_left]
          have hcoe : ((2 * Real.pi * (t / (2 : ℝ) ^ (m₀ + 1)) : ℝ) : AddCircle (2 * Real.pi)) =
              solenoidAngleFromUnit (tSeq (m₀ + 1)) :=
            (solenoidAngleFromUnit_coe (t / (2 : ℝ) ^ (m₀ + 1))).symm
          rw [hcoe, norm_solenoidAngleFromUnit]
          calc 2 * Real.pi * ‖tSeq (m₀ + 1)‖
              ≤ 2 * Real.pi * |t / (2 : ℝ) ^ (m₀ + 1)| :=
                mul_le_mul_of_nonneg_left (norm_unitAddCircle_coe_le _) Real.two_pi_pos.le
            _ = (2 * Real.pi * |t|) / (2 : ℝ) ^ (m₀ + 1) := by
                rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m₀ + 1))]
                ring
            _ ≤ s / 1 := div_le_div₀ hs_pos.le h2pi_t (by norm_num) (one_le_pow₀ (by norm_num))
            _ = s := div_one s
        have hchord := two_sub_dist_le_norm_solenoidUnitVec_add_pi_sub φ₁
          (solenoidCoordAngle x (-(m₀ + 1 : ℤ)))
        rw [← hangle] at hchord
        have hfm₀ : ‖solenoidFiberDiffTerm a y x m₀‖ ≥ a ^ m₀ * (2 - s) := by
          dsimp only [solenoidFiberDiffTerm]
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ha0.le m₀)]
          exact mul_le_mul_of_nonneg_left (by linarith only [hchord, hdist_φ₁])
            (pow_nonneg ha0.le m₀)
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith only [hfm₀]
      have htri : ‖(1 / 2 : ℝ) • solenoidFiberDiffTerm a y x m₀‖ ≤
          ‖solenoidFiberSum a y - solenoidFiberSum a x‖ +
            ‖(1 / 2 : ℝ) • ∑ m ∈ Finset.range m₀, solenoidFiberDiffTerm a y x m‖ +
            ‖(1 / 2 : ℝ) • ∑' m : ℕ, solenoidFiberDiffTerm a y x (m + (m₀ + 1))‖ := by
        rw [hv_eq, hsplit, smul_add, smul_add]
        set A := (1 / 2 : ℝ) • ∑ m ∈ Finset.range m₀, solenoidFiberDiffTerm a y x m
        set B := (1 / 2 : ℝ) • solenoidFiberDiffTerm a y x m₀
        set C := (1 / 2 : ℝ) • ∑' m : ℕ, solenoidFiberDiffTerm a y x (m + (m₀ + 1))
        calc ‖B‖ = ‖(A + B + C) - A - C‖ := by congr 1; abel
          _ ≤ ‖(A + B + C) - A‖ + ‖C‖ := norm_sub_le _ _
          _ ≤ ‖A + B + C‖ + ‖A‖ + ‖C‖ := by linarith only [norm_sub_le (A + B + C) A]
      have ha1a : a / (1 - a) < 1 / 3 := by
        rw [div_lt_iff₀ (by linarith only [ha4])]
        linarith only [ha4]
      have hlow_pos : 0 < 1 - a / (1 - a) - s / 2 := by
        linarith only [ha1a, hs_lt]
      have hpow_ge : a ^ k ≤ a ^ m₀ := pow_le_pow_of_le_one ha0.le ha_lt1.le hm₀_le
      have h1 : a ^ k * (2 / 3 - s / 2) ≤ a ^ m₀ * (1 - a / (1 - a) - s / 2) := by
        have hcoef : 2 / 3 - s / 2 ≤ 1 - a / (1 - a) - s / 2 := by linarith only [ha1a]
        exact (mul_le_mul_of_nonneg_left hcoef (pow_nonneg ha0.le k)).trans
          (mul_le_mul_of_nonneg_right hpow_ge hlow_pos.le)
      have h2 : a ^ m₀ * (1 - a / (1 - a) - s / 2) =
          a ^ m₀ * (1 - s / 2) - a ^ (m₀ + 1) / (1 - a) := by
        rw [pow_succ']
        ring
      have h3 : (1 / 2 : ℝ) * a ^ k < a ^ k * (2 / 3 - s / 2) - (2 / 7 : ℝ) * s := by
        have hak_pos : 0 < a ^ k := pow_pos ha0 k
        have hs_prod : a ^ k * (s / 2) ≤ a ^ k * (1 / 200 : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith only [hs_lt]) hak_pos.le
        have h27 : (2 / 7 : ℝ) * s ≤ (2 / 7 : ℝ) * ((1 / 2 : ℝ) * a ^ k) :=
          mul_le_mul_of_nonneg_left hs_hi (by norm_num)
        calc (1 / 2 : ℝ) * a ^ k
            < (2179 / 4200 : ℝ) * a ^ k := by linarith only [hak_pos]
          _ = a ^ k * (2 / 3) - a ^ k * (1 / 200 : ℝ) -
                (2 / 7 : ℝ) * ((1 / 2 : ℝ) * a ^ k) := by ring
          _ ≤ a ^ k * (2 / 3 - s / 2) - (2 / 7 : ℝ) * s := by linarith only [hs_prod, h27]
      rw [dist_eq_norm] at hv
      linarith only [h1, h2, h3, hs_hi, htri, hhead_bound, htail_bound, hmid_bound, hv]
    · intro hk1
      obtain ⟨τ, hτ_coe, hτ_norm⟩ :=
        unitAddCircle_exists_rep_norm (y.1 (-(k + 1 : ℤ)) - x.1 (-(k + 1 : ℤ)))
      have hτ_lt : |τ| < ε := hτ_norm.symm ▸ hk1
      have h2pi_τ : 2 * Real.pi * (2 : ℝ) ^ (k + 1) * |τ| < s := by
        have hmul := mul_lt_mul_of_pos_left hτ_lt
          (by positivity : 0 < 2 * Real.pi * (2 : ℝ) ^ (k + 1))
        have hrhs : 2 * Real.pi * (2 : ℝ) ^ (k + 1) * ε = s := by
          dsimp only [ε]
          field_simp
        rwa [hrhs] at hmul
      have hdiff_j : ∀ j : ℕ, j ≤ k + 1 →
          y.1 (-(j : ℤ)) - x.1 (-(j : ℤ)) =
            (((2 : ℝ) ^ (k + 1 - j) * τ : ℝ) : UnitAddCircle) := by
        intro j hj
        have hstep : ∀ d : ℕ, d ≤ k + 1 →
            y.1 (-((k + 1 - d : ℕ) : ℤ)) - x.1 (-((k + 1 - d : ℕ) : ℤ)) =
              (((2 : ℝ) ^ d * τ : ℝ) : UnitAddCircle) := by
          intro d hd
          induction d with
          | zero => simpa using hτ_coe.symm
          | succ d ih =>
            have hy := (Dynamics.mem_dyadicSolenoid_iff.mp y.2) (-((k + 1 - d : ℕ) : ℤ))
            have hx := (Dynamics.mem_dyadicSolenoid_iff.mp x.2) (-((k + 1 - d : ℕ) : ℤ))
            have hidx : (-((k + 1 - d : ℕ) : ℤ)) + 1 = -((k + 1 - (d + 1) : ℕ) : ℤ) := by omega
            rw [← hidx, hy, hx, ← smul_sub, ih (by omega),
              ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
            congr 1
            rw [pow_succ']
            push_cast
            ring
        have hd_eq : k + 1 - (k + 1 - j) = j := by omega
        have hres := hstep (k + 1 - j) (by omega)
        rwa [hd_eq] at hres
      have hdist_j : ∀ j : ℕ, j ≤ k + 1 →
          dist (solenoidCoordAngle y (-(j : ℤ))) (solenoidCoordAngle x (-(j : ℤ))) <
            s / (2 : ℝ) ^ j := by
        intro j hj
        rw [dist_eq_norm, solenoidCoordAngle_def, solenoidCoordAngle_def, ← map_sub,
          norm_solenoidAngleFromUnit, hdiff_j j hj]
        have hle_norm : ‖(((2 : ℝ) ^ (k + 1 - j) * τ : ℝ) : UnitAddCircle)‖ ≤
            (2 : ℝ) ^ (k + 1 - j) * |τ| := by
          have h1 := norm_unitAddCircle_coe_le ((2 : ℝ) ^ (k + 1 - j) * τ)
          rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1 - j))] at h1
        have hpow_split : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ j * (2 : ℝ) ^ (k + 1 - j) := by
          rw [← pow_add]
          congr 1
          omega
        calc 2 * Real.pi * ‖(((2 : ℝ) ^ (k + 1 - j) * τ : ℝ) : UnitAddCircle)‖
            ≤ 2 * Real.pi * ((2 : ℝ) ^ (k + 1 - j) * |τ|) :=
              mul_le_mul_of_nonneg_left hle_norm Real.two_pi_pos.le
          _ = (2 * Real.pi * (2 : ℝ) ^ (k + 1) * |τ|) / (2 : ℝ) ^ j := by
              rw [hpow_split]
              field_simp
          _ < s / (2 : ℝ) ^ j := div_lt_div_of_pos_right h2pi_τ (by positivity)
      refine ⟨?_, ?_⟩
      · have h0 := hdist_j 0 (Nat.zero_le _)
        simpa using h0
      · rw [dist_eq_norm]
        have hf_sum := summable_solenoidFiberDiffTerm ha0.le ha_lt1 y x
        have hv_eq := solenoidFiberSum_sub_eq ha0.le ha_lt1 y x
        have hsplit : ∑' m : ℕ, solenoidFiberDiffTerm a y x m =
            (∑ m ∈ Finset.range (k + 1), solenoidFiberDiffTerm a y x m) +
              ∑' m : ℕ, solenoidFiberDiffTerm a y x (m + (k + 1)) :=
          (hf_sum.sum_add_tsum_nat_add (k + 1)).symm
        have hhead :
            ‖(1 / 2 : ℝ) • ∑ m ∈ Finset.range (k + 1), solenoidFiberDiffTerm a y x m‖ ≤
              (2 / 7 : ℝ) * s :=
          norm_solenoidFiberDiff_head_le ha0 ha4 hs_pos.le y x (k + 1) fun m hm ↦
            (hdist_j (m + 1) (Nat.succ_le_of_lt hm)).le
        have htail := norm_solenoidFiberDiff_tail_le ha0.le ha_lt1 y x (k + 1)
        have hnorm_total : ‖solenoidFiberSum a y - solenoidFiberSum a x‖ ≤
            (2 / 7 : ℝ) * s + a ^ (k + 1) / (1 - a) := by
          rw [hv_eq, hsplit, smul_add]
          exact (norm_add_le _ _).trans (add_le_add hhead htail)
        have ha1a : a / (1 - a) < 1 / 3 := by
          rw [div_lt_iff₀ (by linarith only [ha4])]
          linarith only [ha4]
        have htail_s : a ^ (k + 1) / (1 - a) < (5 / 7 : ℝ) * s := by
          calc a ^ (k + 1) / (1 - a) = (a / (1 - a)) * a ^ k := by rw [pow_succ']; ring
            _ < (1 / 3 : ℝ) * a ^ k := mul_lt_mul_of_pos_right ha1a (pow_pos ha0 k)
            _ < (5 / 7 : ℝ) * ((19 / 20 : ℝ) * ((1 / 2 : ℝ) * a ^ k)) := by
                nlinarith only [pow_pos ha0 k]
            _ ≤ (5 / 7 : ℝ) * s := mul_le_mul_of_nonneg_left hs_lo (by norm_num)
        linarith only [hnorm_total, htail_s]
  have hBorel : BorelSpace (AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2)) := inferInstance
  rw [solenoidMeasure_def, Measure.map_apply (continuous_solenoidEmbed ha1).measurable
    measurableSet_ball, hpre_eq,
    (Dynamics.measurePreserving_dyadicSolenoidShift_symm.iterate (k + 1)).measure_preimage
      (measurableSet_ball.preimage
        Dynamics.continuous_dyadicSolenoidProj.measurable).nullMeasurableSet,
    Dynamics.measurePreserving_dyadicSolenoidProj.measure_preimage
      measurableSet_ball.nullMeasurableSet,
    haarAddCircle_unit_ball_eq _ hε_pos hε_lt]
  congr 1
  dsimp only [ε]
  field_simp

/-- For every $0 < a < 1/4$, every point $\zeta \in A_S$ in the solenoid attractor, and every
exponent $\gamma \in \mathbb{R}$, the invariant measure `solenoidMeasure a` is not regularly
varying at $\zeta$ with index $\gamma$. -/
theorem not_isRegularlyVaryingMeasureAt_solenoidMeasure {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4)
    {ζ : AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2)} (hζ : ζ ∈ solenoidAttractor a)
    (γ : ℝ) : ¬ IsRegularlyVaryingMeasureAt (solenoidMeasure a) ζ γ := by
  intro hrv
  rw [← range_solenoidEmbed ha0 ha4] at hζ
  obtain ⟨x, rfl⟩ := hζ
  let r : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) * a ^ k
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by dsimp only [r]; positivity
  have hr_tendsto : Tendsto r atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hr_pos)
    have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * a ^ k) atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le (by linarith))
    rwa [mul_zero] at h0
  have hr_small : ∀ᶠ k : ℕ in atTop, r k < 1 / 100 :=
    (tendsto_nhds_of_tendsto_nhdsWithin hr_tendsto).eventually (eventually_lt_nhds (by norm_num))
  have h19 : Tendsto (fun k : ℕ ↦
      (solenoidMeasure a).real (Metric.ball (solenoidEmbed a x) ((19 / 20 : ℝ) * r k)) /
        (solenoidMeasure a).real (Metric.ball (solenoidEmbed a x) (r k)))
      atTop (𝓝 ((19 / 20 : ℝ) ^ γ)) :=
    (hrv.2 (19 / 20) (by norm_num) (by norm_num)).comp hr_tendsto
  have h19_const : ∀ᶠ k : ℕ in atTop,
      (solenoidMeasure a).real (Metric.ball (solenoidEmbed a x) ((19 / 20 : ℝ) * r k)) /
        (solenoidMeasure a).real (Metric.ball (solenoidEmbed a x) (r k)) = 19 / 20 := by
    filter_upwards [hr_small] with k hk
    have hk' : (1 / 2 : ℝ) * a ^ k < 1 / 100 := hk
    have hrk_pos : 0 < (1 / 2 : ℝ) * a ^ k := hr_pos k
    have hm1 := solenoidMeasure_ball_eq ha0 ha4 x hk' (le_refl _)
      (by linarith only [hrk_pos])
    have hm2 := solenoidMeasure_ball_eq ha0 ha4 x hk'
      (by linarith only [hrk_pos]) (le_refl _)
    rw [Measure.real, Measure.real, hm1, hm2, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    have hrk_ne : (1 / 2 : ℝ) * a ^ k ≠ 0 := hrk_pos.ne'
    have hden_ne : Real.pi * (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    field_simp [hrk_ne, hden_ne]
  have hpow19 : (19 / 20 : ℝ) ^ γ = 19 / 20 :=
    tendsto_nhds_unique h19 (tendsto_const_nhds.congr' (h19_const.mono fun _ h ↦ h.symm))
  have hγ_one : γ = 1 := by
    have hlog := congrArg Real.log hpow19
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 19 / 20)] at hlog
    have hlog_ne : Real.log (19 / 20 : ℝ) ≠ 0 :=
      (Real.log_neg (by norm_num) (by norm_num)).ne
    exact mul_right_cancel₀ hlog_ne (by simpa using hlog)
  have ha_lim : Tendsto (fun k : ℕ ↦
      (solenoidMeasure a).real (Metric.ball (solenoidEmbed a x) (a * r k)) /
        (solenoidMeasure a).real (Metric.ball (solenoidEmbed a x) (r k)))
      atTop (𝓝 (a ^ γ)) :=
    (hrv.2 a ha0 (by linarith)).comp hr_tendsto
  have ha_const : ∀ᶠ k : ℕ in atTop,
      (solenoidMeasure a).real (Metric.ball (solenoidEmbed a x) (a * r k)) /
        (solenoidMeasure a).real (Metric.ball (solenoidEmbed a x) (r k)) = a / 2 := by
    filter_upwards [hr_small] with k hk
    have hk' : (1 / 2 : ℝ) * a ^ k < 1 / 100 := hk
    have hk1 : (1 / 2 : ℝ) * a ^ (k + 1) < 1 / 100 := by
      have h1 : (1 / 2 : ℝ) * (a ^ k * a) ≤ (1 / 2 : ℝ) * a ^ k :=
        mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (pow_nonneg ha0.le k) (by linarith only [ha4])) (by norm_num)
      rw [pow_succ']
      linarith only [hk', h1]
    have hark : a * r k = r (k + 1) := by dsimp only [r]; rw [pow_succ']; ring
    have hrk_pos : 0 < (1 / 2 : ℝ) * a ^ k := hr_pos k
    have hrk1_pos : 0 < (1 / 2 : ℝ) * a ^ (k + 1) := hr_pos (k + 1)
    have hm_num := solenoidMeasure_ball_eq ha0 ha4 x hk1
      (by linarith only [hrk1_pos]) (le_refl _)
    have hm_den := solenoidMeasure_ball_eq ha0 ha4 x hk'
      (by linarith only [hrk_pos]) (le_refl _)
    rw [hark, Measure.real, Measure.real, hm_num, hm_den,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have hak_ne : a ^ k ≠ 0 := (pow_pos ha0 k).ne'
    have h2_ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    rw [pow_succ', show (k + 1 + 1 : ℕ) = (k + 1) + 1 by rfl, pow_succ']
    field_simp [ha0.ne', hak_ne, h2_ne, Real.pi_ne_zero]
  have hpowa : a ^ γ = a / 2 :=
    tendsto_nhds_unique ha_lim (tendsto_const_nhds.congr' (ha_const.mono fun _ h ↦ h.symm))
  rw [hγ_one, Real.rpow_one] at hpowa
  linarith

end DimensionAndCounterexample

end

end Papers.arxiv_2411_14297
