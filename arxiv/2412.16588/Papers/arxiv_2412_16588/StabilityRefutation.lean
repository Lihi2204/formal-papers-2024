module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonghyeon Lee, Boumediene Hamzi, Boya Hou,
   Houman Owhadi, Gabriele Santin, Umesh Vaidya, "Kernel Methods for the Approximation of the
   Eigenfunctions of the Koopman Operator", arXiv:2412.16588, https://arxiv.org/abs/2412.16588,
   DOI: https://doi.org/10.1016/j.physd.2025.134662. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Eigenspace.Defective
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_16588.Defs
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2412_16588.Koopman
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# Section 4: Refutations of Theorem 5

Formalizes the non-vacuity check and counterexamples refuting Theorem 5
(`\label{theorem_stability_validity}`, `main_122024.tex:589-615`,
`\eqref{linear_nonlinear_eig2}`, `\eqref{boundary_conditions}`, `\eqref{stability_bound}`) under
standard Lean axioms. Downstream Theorem 6 and the ensuing remark (`L781-783`)
depend strictly on Theorem 5 and are omitted with zero conditional wrappers.

## Main declarations

* `Papers.arxiv_2412_16588.theorem_stability_validity_hypotheses_nonvacuous`: joint
  inhabitation of all standing and local hypotheses of Theorem 5 (including nonzero
  `nonlinearPart` and `TauCeti.Wkp` membership for every `m`) on a genuine 2D nonlinear ODE.
* `Papers.arxiv_2412_16588.theorem_stability_validity_false_operator_bound`: 1D family
  `h_ε(x) = x^3 / (ε^2 + x^2)` violating the operator-level stability inequality
  `\eqref{stability_bound}` for all `m ≥ 1`, all `p, q ∈ [1, ∞]`, and all constants
  `C_D, C_0, C'_0 > 0`.
* `Papers.arxiv_2412_16588.theorem_stability_validity_false_single_solution`: 2D `C^∞` example
  showing `\eqref{stability_bound}` fails even for a single fixed PDE solution
  `h(x₁, x₂) = x₁^2` satisfying `h(0) = 0`, `∇h(0) = 0`, and `D h = 0`.
* `Papers.arxiv_2412_16588.theorem_stability_validity_false_regularity_c1_1d`,
  `Papers.arxiv_2412_16588.theorem_stability_validity_false_regularity_smooth_2d`,
  `Papers.arxiv_2412_16588.theorem_stability_validity_false_regularity`: counterexamples to the
  Sobolev regularity conclusion `h ∈ W_2^{m+1}(Ω)` for both a 1D `C^1` nonlinear system (`m = 1`)
  and a 2D `C^∞` system (`∀ m ≥ 1`).
* `Papers.arxiv_2412_16588.theorem_stability_validity_refuted`: combined literal negation of
  Theorem 5 showing that both regularity (`h ∈ W_2^{m+1}(Ω)`) and the stability bound
  `\eqref{stability_bound}` fail simultaneously under all standing and local hypotheses.

## Source correspondence

* `main_122024.tex` (`arXiv:2412.16588`):
  * §4 Theorem 5, `L589-615`
  * §4 Equations `\eqref{linear_nonlinear_eig2}`, `\eqref{boundary_conditions}`,
    `\eqref{stability_bound}` (`L593-608`, `L771`)

## Formalization Notes

Theorem 5 is false as stated under all standing and local
hypotheses (both Sobolev regularity `h ∈ W_2^{m+1}(Ω)` and the stability bound
`\eqref{stability_bound}` fail); see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16588

open InnerProductSpace MeasureTheory Metric Polynomial Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology

section StabilityHelpers

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma charpoly_id_real :
    ((ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).charpoly =
      Polynomial.X - Polynomial.C (1 : ℝ) := by
  let b : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  rw [← LinearMap.charpoly_toMatrix _ b]
  have hmat : LinearMap.toMatrix b b
      ((ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) =
      Matrix.diagonal (fun _ : Unit ↦ (1 : ℝ)) := by
    ext i j
    simp [b, LinearMap.toMatrix_apply]
  rw [hmat, Matrix.charpoly_diagonal]
  simp

private lemma fderiv_eq_id_of_hasDerivAt_one {f : ℝ → ℝ} (hderiv : HasDerivAt f 1 0) :
    fderiv ℝ f 0 = ContinuousLinearMap.id ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro v
  rw [hderiv.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_one,
    ContinuousLinearMap.id_apply]

private lemma isHyperbolic_of_hasDerivAt_one {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : HasDerivAt f 1 0) : IsHyperbolicEquilibrium f 0 := by
  rw [isHyperbolicEquilibrium_iff]
  refine ⟨hf0, hderiv.differentiableAt, fun z hz ↦ ?_⟩
  rw [fderiv_eq_id_of_hasDerivAt_one hderiv, charpoly_id_real, map_sub, aeval_X, aeval_C,
    map_one] at hz
  rw [sub_eq_zero.mp hz, Complex.one_re]
  exact one_ne_zero

private lemma isSimpleRealEigenvalue_of_hasDerivAt_one {f : ℝ → ℝ} (hderiv : HasDerivAt f 1 0) :
    Module.End.IsSimpleEigenvalue (linearPart f 0).toLinearMap 1 := by
  rw [Module.End.isSimpleEigenvalue_iff]
  change ((linearPart f 0 : ℝ →L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).charpoly.rootMultiplicity 1 = 1
  rw [linearPart_def, fderiv_eq_id_of_hasDerivAt_one hderiv, charpoly_id_real]
  exact Polynomial.rootMultiplicity_X_sub_C_self

private lemma isLeftEigenvector_of_hasDerivAt_one {f : ℝ → ℝ} (hderiv : HasDerivAt f 1 0) :
    IsLeftEigenvector (linearPart f 0) (1 : ℝ) 1 := by
  rw [isLeftEigenvector_iff]
  refine ⟨one_ne_zero, fun v ↦ ?_⟩
  rw [linearPart_apply, fderiv_eq_id_of_hasDerivAt_one hderiv]
  simp

private lemma charpoly_diag_plane {A : Plane →L[ℝ] Plane} {a d : ℝ}
    (hA : ∀ v : Plane, A v = WithLp.toLp 2 ![a * v 0, d * v 1]) :
    ((A : Plane →ₗ[ℝ] Plane)).charpoly =
      (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C d) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.charpoly_toMatrix _ b]
  have hmat : LinearMap.toMatrix b b (A : Plane →ₗ[ℝ] Plane) = Matrix.diagonal ![a, d] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr, hA]
  rw [hmat, Matrix.charpoly_diagonal, Fin.prod_univ_two]
  rfl

private lemma isHyperbolic_diag_plane {f : Plane → Plane} {a d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    (hf0 : f 0 = 0) (hf_diff : DifferentiableAt ℝ f 0)
    (hlin : ∀ v : Plane, linearPart f 0 v = WithLp.toLp 2 ![a * v 0, d * v 1]) :
    IsHyperbolicEquilibrium f 0 := by
  rw [isHyperbolicEquilibrium_iff]
  refine ⟨hf0, hf_diff, fun z hz ↦ ?_⟩
  have hcp := charpoly_diag_plane hlin
  rw [linearPart_def] at hcp
  rw [hcp, map_mul, map_sub, map_sub, aeval_X, aeval_C, aeval_C,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hz
  rcases mul_eq_zero.mp hz with hza | hzd
  · have hzeq : z = (a : ℂ) := by simpa [Complex.real_smul] using sub_eq_zero.mp hza
    rw [hzeq, Complex.ofReal_re]
    exact ha
  · have hzeq : z = (d : ℂ) := by simpa [Complex.real_smul] using sub_eq_zero.mp hzd
    rw [hzeq, Complex.ofReal_re]
    exact hd

private lemma isSimpleRealEigenvalue_diag_plane {A : Plane →L[ℝ] Plane} {a d : ℝ} (had : a ≠ d)
    (hA : ∀ v : Plane, A v = WithLp.toLp 2 ![a * v 0, d * v 1]) :
    Module.End.IsSimpleEigenvalue A.toLinearMap d := by
  rw [Module.End.isSimpleEigenvalue_iff]
  change ((A : Plane →ₗ[ℝ] Plane)).charpoly.rootMultiplicity d = 1
  rw [charpoly_diag_plane hA]
  have hpq : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C d) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero a) (Polynomial.X_sub_C_ne_zero d)
  rw [Polynomial.rootMultiplicity_mul hpq, Polynomial.rootMultiplicity_X_sub_C,
    Polynomial.rootMultiplicity_X_sub_C_self]
  simp [had.symm]

private lemma isLeftEigenvector_diag_plane {A : Plane →L[ℝ] Plane} {a d : ℝ}
    (hA : ∀ v : Plane, A v = WithLp.toLp 2 ![a * v 0, d * v 1]) :
    IsLeftEigenvector A (EuclideanSpace.single 1 (1 : ℝ)) d := by
  rw [isLeftEigenvector_iff]
  refine ⟨?_, fun v ↦ ?_⟩
  · intro hzero
    have h1 : (EuclideanSpace.single 1 (1 : ℝ) : Plane) 1 = 0 := by rw [hzero]; rfl
    simp at h1
  · rw [hA v, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp

private lemma hasFDerivAt_coord0_sq (x : Plane) :
    HasFDerivAt (fun y : Plane ↦ y 0 ^ 2)
      ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) x := by
  have hp := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x)).pow 2
  refine hp.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, EuclideanSpace.coe_proj]
  ring

private def linearDiag2CLM (a d : ℝ) : Plane →L[ℝ] Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ match i with
      | 0 => a • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)
      | 1 => d • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ))

private lemma linearDiag2CLM_apply (a d : ℝ) (v : Plane) :
    linearDiag2CLM a d v = WithLp.toLp 2 ![a * v 0, d * v 1] := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [linearDiag2CLM]

private lemma linearDiag2_linearPart (a d : ℝ) (v : Plane) :
    linearPart (linearDiag2CLM a d) 0 v = WithLp.toLp 2 ![a * v 0, d * v 1] := by
  rw [linearPart_apply, (linearDiag2CLM a d).fderiv]
  exact linearDiag2CLM_apply a d v

private lemma linearDiag2_nonlinearPart_zero (a d : ℝ) (x : Plane) :
    nonlinearPart (linearDiag2CLM a d) 0 x = 0 := by
  rw [nonlinearPart_apply, sub_zero, (linearDiag2CLM a d).fderiv, sub_self]

private lemma exists_wkp_two_of_le {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ {k : ℕ}, 2 ≤ k → ∀ u : TauCeti.Wkp μ Ω p k,
      ∃ v : TauCeti.Wkp μ Ω p 2, TauCeti.Wkp.value 2 v = TauCeti.Wkp.value k u
  | 0, hk, _ => by omega
  | 1, hk, _ => by omega
  | 2, _, u => ⟨u, rfl⟩
  | k + 3, _, u => by
    obtain ⟨v, hv⟩ := exists_wkp_two_of_le (by omega : 2 ≤ k + 2)
      (TauCeti.Wkp.lowerOrder (k + 2) u)
    exact ⟨v, hv.trans (TauCeti.Wkp.value_succ (k + 2) u).symm⟩

private lemma eLpNorm_toReal_pos_of_lower {E : Type*} [MeasureSpace E]
    {Ω B : Set E} {h : E → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hmB : MeasurableSet B) (hBΩ : B ⊆ Ω) (hB_pos : 0 < volume B) (hB_top : volume B < ⊤)
    (hh_mem : MemLp h p (volume.restrict Ω)) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ x ∈ B, c ≤ ‖h x‖) :
    0 < (eLpNorm h p (volume.restrict Ω)).toReal := by
  have hB_ne : volume.restrict B ≠ 0 := by
    intro hzero
    have : (volume.restrict B) Set.univ = 0 := by rw [hzero]; rfl
    rw [Measure.restrict_apply_univ] at this
    exact hB_pos.ne' this
  have hconst_pos : 0 < eLpNorm (fun _ : E ↦ c) p (volume.restrict B) := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    rw [MeasureTheory.eLpNorm_const c hp0 hB_ne]
    refine ENNReal.mul_pos (by simp [hc.ne']) ?_
    rw [Measure.restrict_apply_univ]
    exact (ENNReal.rpow_pos hB_pos hB_top.ne).ne'
  have hle_B : eLpNorm (fun _ : E ↦ c) p (volume.restrict B) ≤
      eLpNorm h p (volume.restrict B) := by
    refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem hmB] with x hx
    simpa [Real.norm_of_nonneg hc.le] using hlower x hx
  have hle_Ω : eLpNorm h p (volume.restrict B) ≤ eLpNorm h p (volume.restrict Ω) :=
    eLpNorm_mono_measure h (Measure.restrict_mono_set volume hBΩ)
  have hpos : 0 < eLpNorm h p (volume.restrict Ω) :=
    lt_of_lt_of_le hconst_pos (hle_B.trans hle_Ω)
  exact ENNReal.toReal_pos hpos.ne' hh_mem.eLpNorm_ne_top

private lemma memLp_of_bounded {E : Type*} [MeasureSpace E]
    (Ω : Set E) (hΩm : MeasurableSet Ω) (hΩ_fin : volume Ω < ⊤)
    {h : E → ℝ} (hh_meas : AEStronglyMeasurable h (volume.restrict Ω))
    (M : ℝ) (hM : ∀ x ∈ Ω, |h x| ≤ M) (p : ℝ≥0∞) :
    MemLp h p (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_fin⟩
  exact MemLp.of_bound hh_meas M (by
    filter_upwards [ae_restrict_mem hΩm] with x hx
    simpa only [Real.norm_eq_abs] using hM x hx)

private lemma unitBall_memLp_of_coord0_le {h : Plane → ℝ} (hc : Continuous h)
    (hle : ∀ x : Plane, |x 0| ≤ 1 → |h x| ≤ 1) (p : ℝ≥0∞) :
    MemLp h p (volume.restrict (Metric.ball (0 : Plane) 1)) := by
  refine memLp_of_bounded (Metric.ball (0 : Plane) 1) measurableSet_ball
    measure_ball_lt_top hc.aestronglyMeasurable 1 (fun x hx ↦ ?_) p
  have hcoord : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  exact hle x (hcoord.trans (mem_ball_zero_iff.mp hx).le)

private lemma quarter_ball_subset_unitBall :
    Metric.ball (WithLp.toLp 2 ![(1 / 2 : ℝ), 0]) (1 / 4 : ℝ) ⊆ Metric.ball (0 : Plane) 1 := by
  intro x hx
  let ctr : Plane := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hctr : ‖ctr‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [ctr, Fin.sum_univ_two]
  change ‖x - 0‖ < 1
  rw [sub_zero]
  calc ‖x‖ = ‖(x - ctr) + ctr‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - ctr‖ + ‖ctr‖ := norm_add_le _ _
    _ < 1 / 4 + 1 / 2 := add_lt_add_of_lt_of_le hx hctr.le
    _ < 1 := by norm_num

private lemma unitBall_eLpNorm_pos_of_coord0_lower {h : Plane → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hh_mem : MemLp h p (volume.restrict (Metric.ball (0 : Plane) 1)))
    {c : ℝ} (hc : 0 < c) (hlower : ∀ x : Plane, 1 / 4 < x 0 → c ≤ ‖h x‖) :
    0 < (eLpNorm h p (volume.restrict (Metric.ball (0 : Plane) 1))).toReal := by
  let ctr : Plane := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  refine eLpNorm_toReal_pos_of_lower hp measurableSet_ball quarter_ball_subset_unitBall
    (Metric.measure_ball_pos volume ctr (by norm_num)) measure_ball_lt_top hh_mem hc
    fun x hx ↦ hlower x ?_
  have hle : |x 0 - ctr 0| ≤ ‖x - ctr‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - ctr) 0
  have hctr0 : ctr 0 = 1 / 2 := by simp [ctr]
  rw [hctr0] at hle
  linarith [(abs_lt.mp (hle.trans_lt (Metric.mem_ball.mp hx))).1]

end StabilityHelpers

section NonVacuity

private def nonvacVecField (x : Plane) : Plane :=
  WithLp.toLp 2 ![-x 0, 3 * x 1 - 3 * x 0 ^ 2]

private lemma nonvacVecField_contDiff : ContDiff ℝ ⊤ nonvacVecField := by
  unfold nonvacVecField
  have h0 : ContDiff ℝ ⊤ (fun x : Plane ↦ -x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.neg
  have h1 : ContDiff ℝ ⊤ (fun x : Plane ↦ 3 * x 1 - 3 * x 0 ^ 2) :=
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff).sub
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.pow 2))
  have hpi : ContDiff ℝ ⊤ (fun x : Plane ↦ ![-x 0, 3 * x 1 - 3 * x 0 ^ 2]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi

private lemma nonvacVecField_fderiv (x : Plane) :
    HasFDerivAt nonvacVecField
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ match i with
          | 0 => -(EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)
          | 1 => (3 : ℝ) • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ) -
              (6 * x 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ))) x := by
  have h0 : HasFDerivAt (fun y : Plane ↦ -y 0)
      (-(EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.neg
  have h1 : HasFDerivAt (fun y : Plane ↦ 3 * y 1 - 3 * y 0 ^ 2)
      ((3 : ℝ) • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ) -
        (6 * x 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) x := by
    have ha := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := x)).const_mul
      (3 : ℝ)
    have hb : HasFDerivAt (fun y : Plane ↦ 3 * y 0 ^ 2)
        ((6 * x 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) x := by
      refine ((hasFDerivAt_coord0_sq x).const_mul (3 : ℝ)).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp only [smul_apply, smul_eq_mul]
      ring
    exact ha.sub hb
  have hpi : HasFDerivAt (fun y : Plane ↦ ![-y 0, 3 * y 1 - 3 * y 0 ^ 2])
      (ContinuousLinearMap.pi fun i ↦ match i with
        | 0 => -(EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)
        | 1 => (3 : ℝ) • (EuclideanSpace.proj 1 : Plane →L[ℝ] ℝ) -
            (6 * x 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp x hpi

/-- Joint non-vacuity of all standing and local hypotheses of Theorem 5, including nonzero
`nonlinearPart` and membership in
`TauCeti.Wkp volume Ω 2 (m + 1)` for every `m ≥ 1`, realized on the 2D nonlinear ODE
`f(x₁, x₂) = (-x₁, 3 x₂ - 3 x₁²)`. -/
theorem theorem_stability_validity_hypotheses_nonvacuous :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xₑ w : EuclideanSpace ℝ (Fin 2)) (lam : ℝ)
      (h : EuclideanSpace ℝ (Fin 2) → ℝ),
      xₑ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsHyperbolicEquilibrium f xₑ ∧
      Module.End.IsSimpleEigenvalue (linearPart f xₑ).toLinearMap lam ∧
      IsLeftEigenvector (linearPart f xₑ) w lam ∧
      (∀ m : ℕ, 1 ≤ m → ContDiffOn ℝ m f (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      nonlinearPart f xₑ ≠ 0 ∧
      ContDiff ℝ ⊤ h ∧
      h xₑ = 0 ∧
      gradient h xₑ = 0 ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        koopmanDiffOp f lam h x = -⟪w, nonlinearPart f xₑ x⟫_ℝ) ∧
      (∀ m : ℕ, 1 ≤ m → ∃ u : TauCeti.Wkp volume Ω 2 (m + 1),
        (TauCeti.Wkp.value (m + 1) u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
          (Ω : Set (EuclideanSpace ℝ (Fin 2)))] h) := by
  let Ω : Opens Plane := ⟨Metric.ball (0 : Plane) 1, Metric.isOpen_ball⟩
  let w : Plane := EuclideanSpace.single 1 (1 : ℝ)
  let h : Plane → ℝ := fun x ↦ -(3 / 5 : ℝ) * x 0 ^ 2
  have hf0 : nonvacVecField 0 = 0 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [nonvacVecField]
  have hlin : ∀ v : Plane, linearPart nonvacVecField 0 v = WithLp.toLp 2 ![-1 * v 0, 3 * v 1] := by
    intro v
    rw [linearPart_apply, (nonvacVecField_fderiv 0).fderiv]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  have hG_ne : nonlinearPart nonvacVecField 0 ≠ 0 := by
    intro hzero
    have h1 : nonlinearPart nonvacVecField 0 (EuclideanSpace.single 0 (1 : ℝ)) 1 = 0 := by
      rw [congrFun hzero (EuclideanSpace.single 0 (1 : ℝ))]; rfl
    rw [nonlinearPart_apply, ← linearPart_apply, sub_zero, hlin] at h1
    simp [nonvacVecField] at h1
  have hh_cont : ContDiff ℝ ⊤ h :=
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.pow 2)
  have hh_deriv : ∀ x : Plane, HasFDerivAt h
      ((-(6 / 5 : ℝ) * x 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) x := by
    intro x
    refine ((hasFDerivAt_coord0_sq x).const_mul (-(3 / 5 : ℝ))).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hh0 : h 0 = 0 := by simp [h]
  have hgrad0 : gradient h 0 = 0 := by
    have hf0_deriv : fderiv ℝ h 0 = 0 := by rw [(hh_deriv 0).fderiv]; simp
    rw [gradient, hf0_deriv, map_zero]
  have hleft : IsLeftEigenvector (linearPart nonvacVecField 0) w 3 :=
    isLeftEigenvector_diag_plane hlin
  have hpde : ∀ x ∈ (Ω : Set Plane),
      koopmanDiffOp nonvacVecField 3 h x = -⟪w, nonlinearPart nonvacVecField 0 x⟫_ℝ := by
    intro x _
    refine (eigenDecomp_pde_iff_zero hleft (hh_deriv x).differentiableAt).mp ?_
    rw [Dynamics.koopmanLieDeriv_apply]
    have hφ_deriv : HasFDerivAt (fun y ↦ ⟪w, y⟫_ℝ + h y)
        (innerSL ℝ w + (-(6 / 5 : ℝ) * x 0) • (EuclideanSpace.proj 0 : Plane →L[ℝ] ℝ)) x :=
      (innerSL ℝ w).hasFDerivAt.fun_add (hh_deriv x)
    rw [hφ_deriv.fderiv]
    simp only [add_apply, innerSL_apply_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj,
      w, EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul, nonvacVecField,
      h, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  refine ⟨Ω, nonvacVecField, 0, w, 3, h, Metric.mem_ball_self zero_lt_one,
    isHyperbolic_diag_plane (by norm_num) (by norm_num) hf0
      (nonvacVecField_fderiv 0).differentiableAt hlin,
    isSimpleRealEigenvalue_diag_plane (by norm_num) hlin, hleft,
    fun m _ ↦ (nonvacVecField_contDiff.of_le le_top).contDiffOn, hG_ne, hh_cont, hh0, hgrad0,
    hpde, fun m _ ↦ TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (m + 1) isOpen_univ
      (hh_cont.of_le le_top).contDiffOn (isCompact_closedBall (0 : Plane) 1)
      Metric.ball_subset_closedBall (Set.subset_univ _)⟩

end NonVacuity

section OperatorStabilityRefutation

private lemma operatorFun_contDiff (ε : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ 3 / (ε ^ 2 + x ^ 2)) := by
  by_cases hε : ε = 0
  · subst hε
    have : (fun x : ℝ ↦ x ^ 3 / (0 ^ 2 + x ^ 2)) = id := by
      funext x
      by_cases hx : x = 0 <;> simp [hx, pow_succ]
    simpa only [this] using contDiff_id
  · exact (contDiff_id.pow 3).div (contDiff_const.add (contDiff_id.pow 2))
      fun x ↦ by positivity

private lemma operatorFun_hasDerivAt_zero (ε : ℝ) (hε : 0 < ε) :
    HasDerivAt (fun x : ℝ ↦ x ^ 3 / (ε ^ 2 + x ^ 2)) 0 0 := by
  have hnum : HasDerivAt (fun x : ℝ ↦ x ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
  have hden : HasDerivAt (fun x : ℝ ↦ ε ^ 2 + x ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add (ε ^ 2)
  simpa using hnum.fun_div hden (by positivity)

private lemma operatorFun_diffOp_eq (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    koopmanDiffOp id 1 (fun t : ℝ ↦ t ^ 3 / (ε ^ 2 + t ^ 2)) x =
      2 * ε ^ 2 * x ^ 3 / (ε ^ 2 + x ^ 2) ^ 2 := by
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
  have hden : HasDerivAt (fun t : ℝ ↦ ε ^ 2 + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (ε ^ 2)
  have hderiv := hnum.fun_div hden (by positivity)
  rw [koopmanDiffOp_apply, id_eq, hderiv.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
  have hne : ε ^ 2 + x ^ 2 ≠ 0 := by positivity
  field_simp [hne]
  ring

private lemma operatorFun_diffOp_bound (ε : ℝ) (hε : 0 < ε) (x : ℝ) :
    |koopmanDiffOp id 1 (fun t : ℝ ↦ t ^ 3 / (ε ^ 2 + t ^ 2)) x| ≤ ε := by
  rw [operatorFun_diffOp_eq ε hε x, abs_div, abs_of_pos (by positivity : 0 < (ε ^ 2 + x ^ 2) ^ 2),
    div_le_iff₀ (by positivity : 0 < (ε ^ 2 + x ^ 2) ^ 2)]
  have habs : |2 * ε ^ 2 * x ^ 3| = 2 * ε ^ 2 * |x| ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos (sq_pos_of_pos hε), abs_pow]
  rw [habs]
  have hnonneg : 0 ≤ ε * (ε ^ 4 + ε ^ 2 * x ^ 2 + x ^ 2 * (ε - |x|) ^ 2) := by positivity
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  have h3 : |x| ^ 3 = |x| * x ^ 2 := by rw [show |x| ^ 3 = |x| * |x| ^ 2 by ring, hsq]
  rw [h3]
  have hcalc : 2 * ε ^ 2 * (|x| * x ^ 2) =
      ε * (ε ^ 2 + x ^ 2) ^ 2 -
        ε * (ε ^ 4 + ε ^ 2 * x ^ 2 + x ^ 2 * (ε ^ 2 - 2 * ε * |x| + |x| ^ 2)) := by
    rw [hsq]
    ring
  rw [show ε ^ 2 - 2 * ε * |x| + |x| ^ 2 = (ε - |x|) ^ 2 by ring] at hcalc
  linarith [hnonneg]

/-- Refutation of the operator-level stability inequality `\eqref{stability_bound}`
(used at `main_122024.tex:771` and claimed in Step 3 `L646-651`): on `d = 1`, `Ω = (-1, 1)`,
`f(x) = x`, `xₑ = 0`, `λ = 1`, `w = 1`, for every `m ≥ 1`, every `p, q ∈ [1, ∞]`, and every
`C_D, C_0, C'_0 > 0`, the smooth family `h_ε(x) = x^3 / (ε^2 + x^2)` satisfies `h_ε ∈ W_2^{m+1}(Ω)`,
`h_ε(0) = 0`, `∇h_ε(0) = 0`, `h_ε ∈ L^p(Ω)`, `D h_ε ∈ L^q(Ω)`, and violates
`\eqref{stability_bound}`. -/
theorem theorem_stability_validity_false_operator_bound :
    let Ω : Opens ℝ := ⟨Set.Ioo (-1) 1, isOpen_Ioo⟩
    let f : ℝ → ℝ := id
    let xₑ : ℝ := 0
    let lam : ℝ := 1
    let w : ℝ := 1
    xₑ ∈ (Ω : Set ℝ) ∧
    IsHyperbolicEquilibrium f xₑ ∧
    Module.End.IsSimpleEigenvalue (linearPart f xₑ).toLinearMap lam ∧
    IsLeftEigenvector (linearPart f xₑ) w lam ∧
    (∀ m : ℕ, 1 ≤ m → ContDiffOn ℝ m f (Ω : Set ℝ)) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ (p q : ℝ≥0∞), 1 ≤ p → 1 ≤ q →
      ∀ (C_D C_0 C'_0 : ℝ), 0 < C_D → 0 < C_0 → 0 < C'_0 →
        ∃ ε : ℝ, 0 < ε ∧
          let h : ℝ → ℝ := fun x ↦ x ^ 3 / (ε ^ 2 + x ^ 2)
          ContDiff ℝ ⊤ h ∧
          (∃ u : TauCeti.Wkp volume Ω 2 (m + 1),
            (TauCeti.Wkp.value (m + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ω : Set ℝ)] h) ∧
          h xₑ = 0 ∧
          gradient h xₑ = 0 ∧
          MemLp h p (volume.restrict (Ω : Set ℝ)) ∧
          MemLp (koopmanDiffOp f lam h) q (volume.restrict (Ω : Set ℝ)) ∧
          ¬ ((eLpNorm h p (volume.restrict (Ω : Set ℝ))).toReal ≤
            C_D * (eLpNorm (koopmanDiffOp f lam h) q
              (volume.restrict (Ω : Set ℝ))).toReal +
            C_0 * |h xₑ| + C'_0 * ‖gradient h xₑ‖)) := by
  let Ω : Opens ℝ := ⟨Set.Ioo (-1) 1, isOpen_Ioo⟩
  have hid_deriv : HasDerivAt (id : ℝ → ℝ) 1 0 := hasDerivAt_id 0
  refine ⟨by norm_num [Ω], isHyperbolic_of_hasDerivAt_one rfl hid_deriv,
    isSimpleRealEigenvalue_of_hasDerivAt_one hid_deriv,
    isLeftEigenvector_of_hasDerivAt_one hid_deriv,
    fun m _ ↦ contDiff_id.contDiffOn, ?_⟩
  intro m _ p q hp hq C_D C_0 C'_0 hCD _ _
  let ε : ℝ := min (1 / 2 : ℝ) (1 / (128 * C_D))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_CD : ε ≤ 1 / (128 * C_D) := min_le_right _ _
  let h : ℝ → ℝ := fun x ↦ x ^ 3 / (ε ^ 2 + x ^ 2)
  have hh_cont : ContDiff ℝ ⊤ h := operatorFun_contDiff ε
  have hh_wkp : ∃ u : TauCeti.Wkp volume Ω 2 (m + 1),
      (TauCeti.Wkp.value (m + 1) u : ℝ → ℝ) =ᵐ[volume.restrict (Ω : Set ℝ)] h :=
    TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (m + 1) isOpen_univ
      (hh_cont.of_le le_top).contDiffOn isCompact_Icc Set.Ioo_subset_Icc_self (Set.subset_univ _)
  have hh0 : h 0 = 0 := by simp [h]
  have hgrad0 : gradient h 0 = 0 := by
    rw [gradient_eq_deriv', (operatorFun_hasDerivAt_zero ε hε_pos).deriv]
  have hΩ_fin : volume (Ω : Set ℝ) < ⊤ := by simp [Ω]
  have hh_mem_p : MemLp h p (volume.restrict (Ω : Set ℝ)) := by
    refine memLp_of_bounded (Ω : Set ℝ) Ω.isOpen.measurableSet hΩ_fin
      hh_cont.continuous.aestronglyMeasurable 1 (fun x hx ↦ ?_) p
    have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
    rw [abs_div, abs_of_pos (by positivity : 0 < ε ^ 2 + x ^ 2), abs_pow]
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
      calc |x| ^ 3 / (ε ^ 2 + x ^ 2)
          ≤ |x| ^ 3 / x ^ 2 := div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg x) 3)
            hx2_pos (le_add_of_nonneg_left (sq_nonneg ε))
        _ = |x| := by rw [← sq_abs x]; field_simp [abs_ne_zero.mpr hx0]
        _ ≤ 1 := hx_abs
  have hDh_cont : Continuous (koopmanDiffOp id 1 h) := by
    have heq : koopmanDiffOp id 1 h = fun x : ℝ ↦ 2 * ε ^ 2 * x ^ 3 / (ε ^ 2 + x ^ 2) ^ 2 :=
      funext (operatorFun_diffOp_eq ε hε_pos)
    rw [heq]
    exact (continuous_const.mul (continuous_id.pow 3)).div
      ((continuous_const.add (continuous_id.pow 2)).pow 2) fun x ↦ by positivity
  have hDh_mem_q : MemLp (koopmanDiffOp id 1 h) q (volume.restrict (Ω : Set ℝ)) :=
    memLp_of_bounded (Ω : Set ℝ) Ω.isOpen.measurableSet hΩ_fin
      hDh_cont.aestronglyMeasurable ε (fun x _ ↦ operatorFun_diffOp_bound ε hε_pos x) q
  have h_lhs_lower : (1 / 32 : ℝ) ≤ (eLpNorm h p (volume.restrict (Ω : Set ℝ))).toReal := by
    let B : Set ℝ := Set.Ioo (1 / 2) 1
    have hvolB : volume B = ENNReal.ofReal (1 / 2 : ℝ) := by
      dsimp only [B]
      rw [Real.volume_Ioo]
      norm_num
    have hB_ne : volume.restrict B ≠ 0 := by
      intro hzero
      have : (volume.restrict B) Set.univ = 0 := by rw [hzero]; rfl
      rw [Measure.restrict_apply_univ, hvolB] at this
      simp at this
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hconst_B : eLpNorm (fun _ : ℝ ↦ (1 / 16 : ℝ)) p (volume.restrict B) ≤
        eLpNorm h p (volume.restrict B) := by
      refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx_pos : (1 / 2 : ℝ) < x := hx.1
      have hx_lt : x < 1 := hx.2
      have hden_le : ε ^ 2 + x ^ 2 ≤ 2 := by nlinarith [sq_nonneg (1 / 2 - ε)]
      have hnum_ge : (1 / 8 : ℝ) ≤ x ^ 3 := by nlinarith [sq_nonneg x]
      have hh_ge : (1 / 16 : ℝ) ≤ h x := by
        dsimp only [h]
        rw [le_div_iff₀ (by positivity : 0 < ε ^ 2 + x ^ 2)]
        linarith
      simpa only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16),
        abs_of_nonneg (le_trans (by norm_num) hh_ge)] using hh_ge
    have hle_Ω : eLpNorm h p (volume.restrict B) ≤ eLpNorm h p (volume.restrict (Ω : Set ℝ)) :=
      eLpNorm_mono_measure h (Measure.restrict_mono_set volume (Set.Ioo_subset_Ioo (by norm_num)
        le_rfl))
    have hconst_ge : ENNReal.ofReal (1 / 32 : ℝ) ≤
        eLpNorm (fun _ : ℝ ↦ (1 / 16 : ℝ)) p (volume.restrict B) := by
      rw [MeasureTheory.eLpNorm_const (1 / 16 : ℝ) hp0 hB_ne, Measure.restrict_apply_univ, hvolB,
        Real.eNorm_of_nonneg (by norm_num)]
      by_cases hptop : p = ⊤
      · simp only [hptop, ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
        have hinv_le : 1 / p.toReal ≤ 1 := (div_le_one hp_pos).2 (ENNReal.toReal_mono hptop hp)
        have hrpow_ge : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / p.toReal) := by
          simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num : (1 / 2 : ℝ) ≤ 1) hinv_le
        rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity),
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    have h_toReal := ENNReal.toReal_mono hh_mem_p.eLpNorm_ne_top (hconst_ge.trans (hconst_B.trans
      hle_Ω))
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h_toReal
  have h_rhs_upper : (eLpNorm (koopmanDiffOp id 1 h) q (volume.restrict (Ω : Set ℝ))).toReal ≤
      2 * ε := by
    have hle_const : eLpNorm (koopmanDiffOp id 1 h) q (volume.restrict (Ω : Set ℝ)) ≤
        eLpNorm (fun _ : ℝ ↦ ε) q (volume.restrict (Ω : Set ℝ)) := by
      refine eLpNorm_mono hDh_cont.aestronglyMeasurable fun x ↦ ?_
      simpa only [Real.norm_eq_abs, abs_of_pos hε_pos] using operatorFun_diffOp_bound ε hε_pos x
    have hvolΩ : volume (Ω : Set ℝ) = ENNReal.ofReal 2 := by
      change volume (Set.Ioo (-1 : ℝ) 1) = ENNReal.ofReal 2
      rw [Real.volume_Ioo]
      norm_num
    have hΩ_ne : volume.restrict (Ω : Set ℝ) ≠ 0 := by
      intro hzero
      have : (volume.restrict (Ω : Set ℝ)) Set.univ = 0 := by rw [hzero]; rfl
      rw [Measure.restrict_apply_univ, hvolΩ] at this
      simp at this
    have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hconst_le : eLpNorm (fun _ : ℝ ↦ ε) q (volume.restrict (Ω : Set ℝ)) ≤
        ENNReal.ofReal (2 * ε) := by
      rw [MeasureTheory.eLpNorm_const ε hq0 hΩ_ne, Measure.restrict_apply_univ,
        Real.eNorm_of_nonneg hε_pos.le, hvolΩ]
      by_cases hqtop : q = ⊤
      · simp only [hqtop, ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
        have hinv_le : 1 / q.toReal ≤ 1 := (div_le_one hq_pos).2 (ENNReal.toReal_mono hqtop hq)
        have hrpow_le : (2 : ℝ) ^ (1 / q.toReal) ≤ 2 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hinv_le
        rw [ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity),
          ← ENNReal.ofReal_mul hε_pos.le]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have h_toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_const.trans hconst_le)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h_toReal
  refine ⟨ε, hε_pos, hh_cont, hh_wkp, hh0, hgrad0, hh_mem_p, hDh_mem_q, ?_⟩
  intro hineq
  have hineq' : (eLpNorm h p (volume.restrict (Ω : Set ℝ))).toReal ≤
      C_D * (eLpNorm (koopmanDiffOp id 1 h) q (volume.restrict (Ω : Set ℝ))).toReal +
        C_0 * |h 0| + C'_0 * ‖gradient h 0‖ := hineq
  rw [hh0, hgrad0, abs_zero, norm_zero, mul_zero, mul_zero, add_zero, add_zero] at hineq'
  have hCD_bound : C_D * (2 * ε) ≤ 1 / 64 := by
    calc C_D * (2 * ε) ≤ C_D * (2 * (1 / (128 * C_D))) := by gcongr
      _ = 1 / 64 := by field_simp [hCD.ne']; norm_num
  linarith [mul_le_mul_of_nonneg_left h_rhs_upper hCD.le]

end OperatorStabilityRefutation

section SingleSolutionRefutation

/-- Refutation of the stability bound `\eqref{stability_bound}` even when constants may depend on a
single fixed PDE solution: on `E = EuclideanSpace ℝ (Fin 2)`, `Ω = ball 0 1`,
`f(x₁, x₂) = (x₁, 2 x₂)`, `xₑ = 0`, `λ = 2`, `w = (0, 1)`, the smooth solution `h(x₁, x₂) = x₁^2`
satisfies all hypotheses of Theorem 5 (including `h ∈ W_2^{m+1}(Ω)` for every `m ≥ 1`, `h(0) = 0`,
`∇h(0) = 0`, and `D h = -⟪w, G⟫`), yet for every `p, q, r ∈ [1, ∞]` and every
`C_D, C_0, C'_0 > 0`, `0 < ‖h‖_{L^p(Ω)}` while the right-hand side of `\eqref{stability_bound}`
is `0`. -/
theorem theorem_stability_validity_false_single_solution :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0, 2 * x 1]
    let xₑ : EuclideanSpace ℝ (Fin 2) := 0
    let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let lam : ℝ := 2
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2
    xₑ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsHyperbolicEquilibrium f xₑ ∧
    Module.End.IsSimpleEigenvalue (linearPart f xₑ).toLinearMap lam ∧
    IsLeftEigenvector (linearPart f xₑ) w lam ∧
    (∀ m : ℕ, 1 ≤ m → ContDiffOn ℝ m f (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    ContDiff ℝ ⊤ h ∧
    (∀ m : ℕ, 1 ≤ m → ∃ u : TauCeti.Wkp volume Ω 2 (m + 1),
      (TauCeti.Wkp.value (m + 1) u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
        (Ω : Set (EuclideanSpace ℝ (Fin 2)))] h) ∧
    h xₑ = 0 ∧
    gradient h xₑ = 0 ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      koopmanDiffOp f lam h x = -⟪w, nonlinearPart f xₑ x⟫_ℝ) ∧
    (∀ (p q r : ℝ≥0∞), 1 ≤ p → 1 ≤ q → 1 ≤ r →
      ∀ (C_D C_0 C'_0 : ℝ), 0 < C_D → 0 < C_0 → 0 < C'_0 →
        MemLp h p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        MemLp (koopmanDiffOp f lam h) q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        0 < (eLpNorm h p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).toReal ∧
        C_D * (eLpNorm (koopmanDiffOp f lam h) q
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).toReal +
          C_0 * |h xₑ| + C'_0 * ‖WithLp.toLp r (fun i ↦ gradient h xₑ i)‖ = 0 ∧
        ¬ ((eLpNorm h p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).toReal ≤
          C_D * (eLpNorm (koopmanDiffOp f lam h) q
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).toReal +
            C_0 * |h xₑ| + C'_0 * ‖WithLp.toLp r (fun i ↦ gradient h xₑ i)‖)) := by
  let Ω : Opens Plane := ⟨Metric.ball (0 : Plane) 1, Metric.isOpen_ball⟩
  let f : Plane → Plane := linearDiag2CLM 1 2
  have hf_eq : (fun x : Plane ↦ WithLp.toLp 2 ![x 0, 2 * x 1]) = f := by
    funext x
    dsimp only [f]
    rw [linearDiag2CLM_apply, one_mul]
  rw [hf_eq]
  have hlin : ∀ v : Plane, linearPart f 0 v = WithLp.toLp 2 ![1 * v 0, 2 * v 1] :=
    linearDiag2_linearPart 1 2
  let h : Plane → ℝ := fun x ↦ x 0 ^ 2
  have hh_cont : ContDiff ℝ ⊤ h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.pow 2
  have hh0 : h 0 = 0 := by simp [h]
  have hgrad0 : gradient h 0 = 0 := by
    have hf0 : fderiv ℝ h 0 = 0 := by rw [(hasFDerivAt_coord0_sq 0).fderiv]; simp
    rw [gradient, hf0, map_zero]
  have hpde_all : ∀ x : Plane, koopmanDiffOp f 2 h x = 0 := by
    intro x
    rw [koopmanDiffOp_apply, (hasFDerivAt_coord0_sq x).fderiv]
    simp only [f, linearDiag2CLM_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj,
      Matrix.cons_val_zero, one_mul, h]
    ring
  have hpde : ∀ x ∈ (Ω : Set Plane),
      koopmanDiffOp f 2 h x = -⟪EuclideanSpace.single 1 (1 : ℝ), nonlinearPart f 0 x⟫_ℝ := by
    intro x _
    rw [hpde_all x, linearDiag2_nonlinearPart_zero, inner_zero_right, neg_zero]
  refine ⟨Metric.mem_ball_self zero_lt_one,
    isHyperbolic_diag_plane (by norm_num) (by norm_num) (map_zero _)
      (linearDiag2CLM 1 2).differentiableAt hlin,
    isSimpleRealEigenvalue_diag_plane (by norm_num) hlin,
    isLeftEigenvector_diag_plane hlin,
    fun m _ ↦ ((linearDiag2CLM 1 2).contDiff.of_le le_top).contDiffOn,
    hh_cont,
    fun m _ ↦ TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (m + 1) isOpen_univ
      (hh_cont.of_le le_top).contDiffOn (isCompact_closedBall (0 : Plane) 1)
      Metric.ball_subset_closedBall (Set.subset_univ _),
    hh0, hgrad0, hpde, ?_⟩
  intro p q r hp hq hr C_D C_0 C'_0 _ _ _
  have : Fact (1 ≤ r) := ⟨hr⟩
  have hh_mem_p : MemLp h p (volume.restrict (Ω : Set Plane)) :=
    unitBall_memLp_of_coord0_le hh_cont.continuous (fun x hx ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (x 0), sq_abs (x 0)]) p
  have hDh_zero : koopmanDiffOp f 2 h = 0 := funext hpde_all
  have hDh_mem_q : MemLp (koopmanDiffOp f 2 h) q (volume.restrict (Ω : Set Plane)) := by
    rw [hDh_zero]
    exact MemLp.zero
  have h_pos : 0 < (eLpNorm h p (volume.restrict (Ω : Set Plane))).toReal :=
    unitBall_eLpNorm_pos_of_coord0_lower hp hh_mem_p (c := 1 / 16) (by norm_num) fun x hx ↦ by
      have hsq : 1 / 16 ≤ x 0 ^ 2 := by nlinarith
      simpa only [h, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (x 0))] using hsq
  have hrhs_zero : C_D * (eLpNorm (koopmanDiffOp f 2 h) q
        (volume.restrict (Ω : Set Plane))).toReal +
      C_0 * |h 0| + C'_0 * ‖WithLp.toLp r (fun i ↦ gradient h 0 i)‖ = 0 := by
    rw [hDh_zero, eLpNorm_zero, ENNReal.toReal_zero, hh0, hgrad0]
    have hpi0 : WithLp.toLp r (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := rfl
    simp [hpi0]
  refine ⟨hh_mem_p, hDh_mem_q, h_pos, hrhs_zero, ?_⟩
  rw [hrhs_zero]
  exact not_le_of_gt h_pos

end SingleSolutionRefutation

section RegularityRefutation1D

private lemma hasDerivAt_one_add_sqrt_abs_mul (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t + t * Real.sqrt |t|) (1 + (3 / 2 : ℝ) * Real.sqrt |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ t + t * Real.sqrt |t|) =ᶠ[𝓝 x]
        fun t : ℝ ↦ t - (-t) ^ (3 / 2 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
      have hnt : 0 < -t := neg_pos.mpr ht
      rw [abs_of_neg ht, Real.sqrt_eq_rpow]
      have hpow : (-t) ^ (3 / 2 : ℝ) = (-t) * (-t) ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hnt,
          Real.rpow_one]
      rw [hpow]
      ring
    have hr := Real.hasDerivAt_rpow_const (x := -x) (p := 3 / 2) (Or.inl (neg_pos.mpr hx).ne')
    have hrpow : HasDerivAt (fun t : ℝ ↦ (-t) ^ (3 / 2 : ℝ))
        ((3 / 2 : ℝ) * (-x) ^ (3 / 2 - 1 : ℝ) * (-1)) x := by
      simpa [Function.comp_def, smul_eq_mul, mul_assoc] using hr.comp x (hasDerivAt_id x).neg
    refine (((hasDerivAt_id x).fun_sub hrpow).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hx, Real.sqrt_eq_rpow, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]
    ring
  · rw [abs_zero, Real.sqrt_zero, mul_zero, add_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • ((0 + t) + (0 + t) * Real.sqrt |0 + t| - 0)) =ᶠ[𝓝[≠] 0]
        fun t : ℝ ↦ 1 + Real.sqrt |t| := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      calc t⁻¹ • ((0 + t) + (0 + t) * Real.sqrt |0 + t| - 0)
          = (t⁻¹ * t) * (1 + Real.sqrt |t|) := by simp only [zero_add, sub_zero, smul_eq_mul]; ring
        _ = 1 + Real.sqrt |t| := by rw [inv_mul_cancel₀ ht, one_mul]
    have htend : Filter.Tendsto (fun t : ℝ ↦ 1 + Real.sqrt |t|) (𝓝[≠] 0) (𝓝 (1 + 0)) := by
      refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have hc : Continuous fun t : ℝ ↦ 1 + Real.sqrt |t| :=
        continuous_const.add continuous_abs.sqrt
      simpa using (hc.continuousAt (x := 0)).tendsto
    simpa using htend.congr' hslope.symm
  · have hev : (fun t : ℝ ↦ t + t * Real.sqrt |t|) =ᶠ[𝓝 x]
        fun t : ℝ ↦ t + t ^ (3 / 2 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      rw [abs_of_pos ht, Real.sqrt_eq_rpow]
      have hpow : t ^ (3 / 2 : ℝ) = t * t ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one]
      rw [hpow]
    have hrpow := Real.hasDerivAt_rpow_const (x := x) (p := 3 / 2) (Or.inl hx.ne')
    refine (((hasDerivAt_id x).fun_add hrpow).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hx, Real.sqrt_eq_rpow, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]

private lemma c1_1d_eigen_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / (1 + Real.sqrt |t|) ^ 2) ((1 + Real.sqrt |x|) ^ (-3 : ℤ)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : 0 < -x := neg_pos.mpr hx
    have hev : (fun t : ℝ ↦ t / (1 + Real.sqrt |t|) ^ 2) =ᶠ[𝓝 x]
        fun t : ℝ ↦ t / (1 + Real.sqrt (-t)) ^ 2 := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
      rw [abs_of_neg ht]
    have hsqrt : HasDerivAt (fun t : ℝ ↦ 1 + Real.sqrt (-t)) (-(2 * Real.sqrt (-x))⁻¹) x := by
      have h := (Real.hasDerivAt_sqrt hnx.ne').comp x (hasDerivAt_id x).neg
      simpa [Function.comp_def] using h.const_add 1
    have hden := hsqrt.fun_pow 2
    have hq := (hasDerivAt_id x).fun_div hden (by positivity)
    refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hx, zpow_neg]
    have hs_pos : 0 < Real.sqrt (-x) := Real.sqrt_pos.mpr hnx
    have hsq : Real.sqrt (-x) ^ 2 = -x := Real.sq_sqrt hnx.le
    have h1_pos : 0 < 1 + Real.sqrt (-x) := by positivity
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hs_pos.ne', h1_pos.ne']
    nlinarith [hsq]
  · rw [abs_zero, Real.sqrt_zero, add_zero, one_zpow, hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun t : ℝ ↦ t⁻¹ • ((0 + t) / (1 + Real.sqrt |0 + t|) ^ 2 - 0 / (1 : ℝ) ^ 2))
        =ᶠ[𝓝[≠] 0] fun t : ℝ ↦ (1 + Real.sqrt |t|)⁻¹ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      calc t⁻¹ • ((0 + t) / (1 + Real.sqrt |0 + t|) ^ 2 - 0 / (1 : ℝ) ^ 2)
          = (t⁻¹ * t) * (1 + Real.sqrt |t|)⁻¹ ^ 2 := by
            simp only [zero_add, smul_eq_mul, inv_pow, div_eq_mul_inv]
            ring
        _ = (1 + Real.sqrt |t|)⁻¹ ^ 2 := by rw [inv_mul_cancel₀ ht, one_mul]
    have htend : Filter.Tendsto (fun t : ℝ ↦ (1 + Real.sqrt |t|)⁻¹ ^ 2) (𝓝[≠] 0) (𝓝 1) := by
      refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have hc : ContinuousAt (fun t : ℝ ↦ (1 + Real.sqrt |t|)⁻¹ ^ 2) 0 :=
        ((continuousAt_const.add continuous_abs.sqrt.continuousAt).inv₀ (by norm_num)).pow 2
      simpa using hc.tendsto
    simpa using htend.congr' hslope.symm
  · have hev : (fun t : ℝ ↦ t / (1 + Real.sqrt |t|) ^ 2) =ᶠ[𝓝 x]
        fun t : ℝ ↦ t / (1 + Real.sqrt t) ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      rw [abs_of_pos ht]
    have hsqrt : HasDerivAt (fun t : ℝ ↦ 1 + Real.sqrt t) ((2 * Real.sqrt x)⁻¹) x := by
      simpa using (Real.hasDerivAt_sqrt hx.ne').const_add 1
    have hq := (hasDerivAt_id x).fun_div (hsqrt.fun_pow 2) (by positivity)
    refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hx, zpow_neg]
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    have h1_pos : 0 < 1 + Real.sqrt x := by positivity
    simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hs_pos.ne', h1_pos.ne']
    nlinarith [hsq]

private lemma c1_1d_h_contDiffOn_Ioo :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ t / (1 + Real.sqrt |t|) ^ 2 - t) (Set.Ioo 0 1) := by
  have heq : Set.EqOn (fun t : ℝ ↦ t / (1 + Real.sqrt |t|) ^ 2 - t)
      (fun t : ℝ ↦ t / (1 + t ^ (1 / 2 : ℝ)) ^ 2 - t) (Set.Ioo 0 1) := fun t ht ↦ by
    dsimp only
    rw [abs_of_pos ht.1, Real.sqrt_eq_rpow]
  refine ContDiffOn.congr (fun t ht ↦ ?_) heq
  have ht0 : 0 ≤ t := ht.1.le
  have hpow : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ (1 / 2 : ℝ)) t :=
    Real.contDiffAt_rpow_const_of_ne ht.1.ne'
  have hden : ContDiffAt ℝ 2 (fun s : ℝ ↦ (1 + s ^ (1 / 2 : ℝ)) ^ 2) t :=
    (contDiffAt_const.add hpow).pow 2
  have hdiv : ContDiffAt ℝ 2 (fun s : ℝ ↦ s / (1 + s ^ (1 / 2 : ℝ)) ^ 2) t :=
    contDiffAt_id.fun_div hden (by positivity)
  exact (hdiv.sub contDiffAt_id).contDiffWithinAt

/-- Refutation of Conclusion (1) (`h ∈ W_2^{m+1}(Ω)`) of Theorem 5 at `d = 1`, `m = 1` on a genuine
`C^1` nonlinear vector field `f(x) = x + x √|x|` with nonzero `nonlinearPart`: the `C^1` function
`h(x) = x / (1 + √|x|)^2 - x` satisfies all hypotheses of Theorem 5 (`h(0) = 0`, `∇h(0) = 0`,
`D h = -⟪w, G⟫`), yet `h ∉ W_2^2(Ω)`. -/
theorem theorem_stability_validity_false_regularity_c1_1d :
    let Ω : Opens ℝ := ⟨Set.Ioo (-1) 1, isOpen_Ioo⟩
    let f : ℝ → ℝ := fun x ↦ x + x * Real.sqrt |x|
    let xₑ : ℝ := 0
    let lam : ℝ := 1
    let w : ℝ := 1
    let h : ℝ → ℝ := fun x ↦ x / (1 + Real.sqrt |x|) ^ 2 - x
    xₑ ∈ (Ω : Set ℝ) ∧
    IsHyperbolicEquilibrium f xₑ ∧
    Module.End.IsSimpleEigenvalue (linearPart f xₑ).toLinearMap lam ∧
    IsLeftEigenvector (linearPart f xₑ) w lam ∧
    ContDiffOn ℝ 1 f (Ω : Set ℝ) ∧
    nonlinearPart f xₑ ≠ 0 ∧
    Differentiable ℝ h ∧
    Continuous (gradient h) ∧
    h xₑ = 0 ∧
    gradient h xₑ = 0 ∧
    (∀ x ∈ (Ω : Set ℝ), koopmanDiffOp f lam h x = -⟪w, nonlinearPart f xₑ x⟫_ℝ) ∧
    ¬ ∃ u : TauCeti.Wkp volume Ω 2 2,
      (TauCeti.Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ω : Set ℝ)] h := by
  let Ω : Opens ℝ := ⟨Set.Ioo (-1) 1, isOpen_Ioo⟩
  let f : ℝ → ℝ := fun x ↦ x + x * Real.sqrt |x|
  let h : ℝ → ℝ := fun x ↦ x / (1 + Real.sqrt |x|) ^ 2 - x
  have hf0 : f 0 = 0 := by simp [f]
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (1 + (3 / 2 : ℝ) * Real.sqrt |x|) x :=
    hasDerivAt_one_add_sqrt_abs_mul
  have hf_deriv0 : HasDerivAt f 1 0 := by simpa using hf_deriv 0
  have hf_cont1 : ContDiff ℝ 1 f := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (hf_deriv x).differentiableAt, ?_⟩
    have heq : deriv f = fun x : ℝ ↦ 1 + (3 / 2 : ℝ) * Real.sqrt |x| :=
      funext fun x ↦ (hf_deriv x).deriv
    rw [heq]
    exact continuous_const.add (continuous_const.mul continuous_abs.sqrt)
  have hG_ne : nonlinearPart f 0 ≠ 0 := by
    intro hzero
    have hv := congrFun hzero 1
    rw [nonlinearPart_apply, sub_zero, fderiv_eq_id_of_hasDerivAt_one hf_deriv0] at hv
    simp [f] at hv
  have hh_deriv : ∀ x : ℝ, HasDerivAt h ((1 + Real.sqrt |x|) ^ (-3 : ℤ) - 1) x := fun x ↦
    (c1_1d_eigen_hasDerivAt x).fun_sub (hasDerivAt_id x)
  have hh_diff : Differentiable ℝ h := fun x ↦ (hh_deriv x).differentiableAt
  have hh_grad_cont : Continuous (gradient h) := by
    have heq : gradient h = fun x : ℝ ↦ (1 + Real.sqrt |x|) ^ (-3 : ℤ) - 1 := by
      funext x
      rw [gradient_eq_deriv', (hh_deriv x).deriv]
    rw [heq]
    have hbase : Continuous fun x : ℝ ↦ 1 + Real.sqrt |x| :=
      continuous_const.add continuous_abs.sqrt
    exact (hbase.zpow₀ (-3) fun x ↦ Or.inl (by positivity)).sub continuous_const
  have hh0 : h 0 = 0 := by simp [h]
  have hgrad0 : gradient h 0 = 0 := by
    rw [gradient_eq_deriv', (hh_deriv 0).deriv]
    simp
  have hleft : IsLeftEigenvector (linearPart f 0) (1 : ℝ) 1 :=
    isLeftEigenvector_of_hasDerivAt_one hf_deriv0
  have hpde : ∀ x ∈ (Ω : Set ℝ), koopmanDiffOp f 1 h x = -⟪(1 : ℝ), nonlinearPart f 0 x⟫_ℝ := by
    intro x _
    refine (eigenDecomp_pde_iff_zero hleft (hh_diff x)).mp ?_
    have hsum : (fun y : ℝ ↦ ⟪(1 : ℝ), y⟫_ℝ + h y) = fun y ↦ y / (1 + Real.sqrt |y|) ^ 2 := by
      funext y
      simp only [RCLike.inner_apply, conj_trivial, mul_one, h]
      ring
    rw [hsum, Dynamics.koopmanLieDeriv_apply, (c1_1d_eigen_hasDerivAt x).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    have h1_pos : 0 < 1 + Real.sqrt |x| := by positivity
    simp only [zpow_neg, RCLike.inner_apply, conj_trivial, mul_one, one_mul, h, f]
    field_simp [h1_pos.ne']
    ring
  refine ⟨by norm_num [Ω], isHyperbolic_of_hasDerivAt_one hf0 hf_deriv0,
    isSimpleRealEigenvalue_of_hasDerivAt_one hf_deriv0, hleft,
    hf_cont1.contDiffOn, hG_ne, hh_diff, hh_grad_cont, hh0, hgrad0, hpde, ?_⟩
  rintro ⟨u, hu⟩
  let U : Opens ℝ := ⟨Set.Ioo 0 1, isOpen_Ioo⟩
  have hUΩ : U ≤ Ω := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  let v := TauCeti.Wkp.restrictL hUΩ 2 u
  have hv_ae : (TauCeti.Wkp.value 2 v : ℝ → ℝ) =ᵐ[volume.restrict (U : Set ℝ)] h :=
    (TauCeti.Wkp.value_restrictL_ae hUΩ 2 u).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hUΩ) hu)
  have hmem2 : MemLp (iteratedFDeriv ℝ 2 h) 2 (volume.restrict (U : Set ℝ)) :=
    TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 v c1_1d_h_contDiffOn_Ioo hv_ae 2 le_rfl
  have hint2 : IntegrableOn (fun x : ℝ ↦ ‖iteratedFDeriv ℝ 2 h x‖ ^ 2) (Set.Ioo 0 1) :=
    (memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2
  have hderiv_on : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 h x‖ = 3 / (2 * Real.sqrt x * (1 + Real.sqrt x) ^ 4) := by
    intro x hx
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one]
    have hdh_eq : deriv h = fun t : ℝ ↦ (1 + Real.sqrt |t|) ^ (-3 : ℤ) - 1 :=
      funext fun t ↦ (hh_deriv t).deriv
    have hdh_ev : deriv h =ᶠ[𝓝 x] fun t : ℝ ↦ ((1 + Real.sqrt t) ^ 3)⁻¹ - 1 := by
      filter_upwards [isOpen_Ioi.mem_nhds hx.1] with t ht
      rw [hdh_eq]
      dsimp only
      rw [abs_of_pos ht, zpow_neg]
      rfl
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.sqrt t) (2 * Real.sqrt x)⁻¹ x := by
      simpa using (Real.hasDerivAt_sqrt hx.1.ne').const_add 1
    have hinv : HasDerivAt (fun t : ℝ ↦ ((1 + Real.sqrt t) ^ 3)⁻¹ - 1)
        (-(3 * (1 + Real.sqrt x) ^ 2 * (2 * Real.sqrt x)⁻¹) / ((1 + Real.sqrt x) ^ 3) ^ 2) x :=
      ((h1.fun_pow 3).fun_inv (by positivity)).sub_const 1
    rw [(hinv.congr_of_eventuallyEq hdh_ev).deriv, Real.norm_eq_abs, abs_div, abs_neg]
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have h1_pos : 0 < 1 + Real.sqrt x := by positivity
    rw [abs_of_pos (by positivity : 0 < 3 * (1 + Real.sqrt x) ^ 2 * (2 * Real.sqrt x)⁻¹),
      abs_of_pos (by positivity : 0 < ((1 + Real.sqrt x) ^ 3) ^ 2)]
    field_simp [hs_pos.ne', h1_pos.ne']
  have hint_inv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo 0 1) := by
    refine Integrable.mono' (hint2.smul (1024 / 9 : ℝ))
      measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    dsimp only [Pi.smul_apply]
    rw [hderiv_on x hx, smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx.1)]
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have hs_lt : Real.sqrt x < 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hx.1.le hx.2
    have h1_lt : 1 + Real.sqrt x < 2 := by linarith
    have hpow_lt : (1 + Real.sqrt x) ^ 4 < 16 := by
      calc (1 + Real.sqrt x) ^ 4 < (2 : ℝ) ^ 4 := by gcongr
        _ = 16 := by norm_num
    have hden_lt : 2 * Real.sqrt x * (1 + Real.sqrt x) ^ 4 < 32 * Real.sqrt x := by nlinarith
    have hfrac_gt : 3 / (32 * Real.sqrt x) < 3 / (2 * Real.sqrt x * (1 + Real.sqrt x) ^ 4) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) hden_lt
    have hsq_ge : (3 / (32 * Real.sqrt x)) ^ 2 ≤
        (3 / (2 * Real.sqrt x * (1 + Real.sqrt x) ^ 4)) ^ 2 := by
      have : 0 ≤ 3 / (32 * Real.sqrt x) := by positivity
      nlinarith
    have hleft_eq : (3 / (32 * Real.sqrt x)) ^ 2 = (9 / 1024 : ℝ) * x⁻¹ := by
      rw [div_pow, mul_pow, Real.sq_sqrt hx.1.le]
      field_simp [hx.1.ne']
      norm_num
    rw [hleft_eq] at hsq_ge
    linarith
  have hinterval : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_inv
  rw [intervalIntegrable_inv_iff] at hinterval
  rcases hinterval with h01 | hnot
  · norm_num at h01
  · exact hnot Set.left_mem_uIcc

end RegularityRefutation1D

section RegularityRefutation2D

private lemma rpow32_abs_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ))
      (if 0 ≤ t then (3 / 2 : ℝ) * Real.sqrt t else -(3 / 2 : ℝ) * Real.sqrt (-t)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ)) =ᶠ[𝓝 t] fun s : ℝ ↦ (-s) ^ (3 / 2 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      rw [abs_of_neg hs]
    have hr := Real.hasDerivAt_rpow_const (x := -t) (p := 3 / 2) (Or.inl (neg_pos.mpr ht).ne')
    have hrpow : HasDerivAt (fun s : ℝ ↦ (-s) ^ (3 / 2 : ℝ))
        ((3 / 2 : ℝ) * (-t) ^ (3 / 2 - 1 : ℝ) * (-1)) t := by
      simpa [Function.comp_def, smul_eq_mul, mul_assoc] using hr.comp t (hasDerivAt_id t).neg
    refine (hrpow.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [ht.not_ge, ↓reduceIte, Real.sqrt_eq_rpow, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]
    ring
  · simp only [le_refl, ↓reduceIte, Real.sqrt_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope : (fun s : ℝ ↦ s⁻¹ • (|0 + s| ^ (3 / 2 : ℝ) - |0| ^ (3 / 2 : ℝ))) =ᶠ[𝓝[≠] 0]
        fun s : ℝ ↦ (if 0 ≤ s then (1 : ℝ) else -1) * Real.sqrt |s| := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [zero_add, abs_zero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), sub_zero,
        smul_eq_mul, Real.sqrt_eq_rpow]
      have hpow : |s| ^ (3 / 2 : ℝ) = |s| * |s| ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (abs_pos.mpr hs), Real.rpow_one]
      rw [hpow]
      rcases lt_or_gt_of_ne hs with hneg | hpos
      · simp only [hneg.not_ge, ↓reduceIte, abs_of_neg hneg]
        field_simp [hneg.ne]
      · simp only [hpos.le, ↓reduceIte, abs_of_pos hpos]
        field_simp [hpos.ne']
    have htend : Filter.Tendsto
        (fun s : ℝ ↦ (if 0 ≤ s then (1 : ℝ) else -1) * Real.sqrt |s|) (𝓝[≠] 0) (𝓝 0) := by
      have hnorm : Filter.Tendsto (fun s : ℝ ↦ Real.sqrt |s|) (𝓝[≠] 0) (𝓝 0) := by
        refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
        simpa using (continuous_abs.sqrt.continuousAt (x := 0)).tendsto
      refine squeeze_zero_norm' (Filter.Eventually.of_forall fun s ↦ ?_) hnorm
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      by_cases hs : 0 ≤ s <;> simp [hs]
    exact htend.congr' hslope.symm
  · have hev : (fun s : ℝ ↦ |s| ^ (3 / 2 : ℝ)) =ᶠ[𝓝 t] fun s : ℝ ↦ s ^ (3 / 2 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      rw [abs_of_pos hs]
    have hrpow := Real.hasDerivAt_rpow_const (x := t) (p := 3 / 2) (Or.inl ht.ne')
    refine (hrpow.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [ht.le, ↓reduceIte, Real.sqrt_eq_rpow, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]

private lemma rpow32_abs_deriv_continuous :
    Continuous (fun t : ℝ ↦
      if 0 ≤ t then (3 / 2 : ℝ) * Real.sqrt t else -(3 / 2 : ℝ) * Real.sqrt (-t)) := by
  have heq : (fun t : ℝ ↦
        if 0 ≤ t then (3 / 2 : ℝ) * Real.sqrt t else -(3 / 2 : ℝ) * Real.sqrt (-t)) =
      fun t : ℝ ↦ if t ≤ 0 then -(3 / 2 : ℝ) * Real.sqrt (-t) else (3 / 2 : ℝ) * Real.sqrt t := by
    funext t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simp [ht.not_ge, ht.le]
    · simp
    · simp [ht.le, ht.not_ge]
  rw [heq]
  exact Continuous.if_le (continuous_const.mul continuous_neg.sqrt)
    (continuous_const.mul Real.continuous_sqrt) continuous_id continuous_const
    fun t ht ↦ by simp [ht]

private lemma smooth2d_h_contDiffOn (U : Opens Plane)
    (hU : ∀ x ∈ (U : Set Plane), 0 < x 0) :
    ContDiffOn ℝ 2 (fun x : Plane ↦ |x 0| ^ (3 / 2 : ℝ)) (U : Set Plane) := by
  have heq : Set.EqOn (fun x : Plane ↦ |x 0| ^ (3 / 2 : ℝ))
      (fun x : Plane ↦ (x 0) ^ (3 / 2 : ℝ)) (U : Set Plane) := fun x hx ↦ by
    dsimp only
    rw [abs_of_pos (hU x hx)]
  refine ContDiffOn.congr (fun x hx ↦ ?_) heq
  have hr : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (3 / 2 : ℝ)) (x 0) :=
    Real.contDiffAt_rpow_const_of_ne (hU x hx).ne'
  have hcomp : ContDiffAt ℝ 2 (fun y : Plane ↦ y 0 ^ (3 / 2 : ℝ)) x :=
    hr.comp x (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contDiffAt
  exact hcomp.contDiffWithinAt

private lemma smooth2d_not_wkp_two
    (Ω : Opens Plane)
    (hrect : {x : Plane | x 0 ∈ Set.Ioo 0 (1 / 2) ∧ x 1 ∈ Set.Ioo (-1 / 2) (1 / 2)} ⊆
      (Ω : Set Plane))
    (u : TauCeti.Wkp volume Ω 2 2) :
    ¬ ((TauCeti.Wkp.value 2 u : Plane → ℝ) =ᵐ[volume.restrict (Ω : Set Plane)]
      fun x : Plane ↦ |x 0| ^ (3 / 2 : ℝ)) := by
  intro hu
  let Uset : Set Plane := {x : Plane | x 0 ∈ Set.Ioo 0 (1 / 2) ∧ x 1 ∈ Set.Ioo (-1 / 2) (1 / 2)}
  have hUopen : IsOpen Uset :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous)
  let U : Opens Plane := ⟨Uset, hUopen⟩
  have hUΩ : U ≤ Ω := hrect
  let v := TauCeti.Wkp.restrictL hUΩ 2 u
  have hv_ae : (TauCeti.Wkp.value 2 v : Plane → ℝ) =ᵐ[volume.restrict (U : Set Plane)]
      fun x : Plane ↦ |x 0| ^ (3 / 2 : ℝ) :=
    (TauCeti.Wkp.value_restrictL_ae hUΩ 2 u).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hUΩ) hu)
  have hmem2 : MemLp (iteratedFDeriv ℝ 2 (fun x : Plane ↦ |x 0| ^ (3 / 2 : ℝ)))
      2 (volume.restrict (U : Set Plane)) :=
    TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 v
      (smooth2d_h_contDiffOn U fun x hx ↦ hx.1.1) hv_ae 2 le_rfl
  have hint2 : IntegrableOn
      (fun x : Plane ↦ ‖iteratedFDeriv ℝ 2 (fun y : Plane ↦ |y 0| ^ (3 / 2 : ℝ)) x‖ ^ 2)
      Uset :=
    (memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2
  have hnorm2_ge : ∀ x ∈ Uset,
      (9 / 16 : ℝ) * (x 0)⁻¹ ≤
        ‖iteratedFDeriv ℝ 2 (fun y : Plane ↦ |y 0| ^ (3 / 2 : ℝ)) x‖ ^ 2 := by
    intro x hx
    have hx0_pos : 0 < x 0 := hx.1.1
    have hfd_eq : ∀ y ∈ Uset, fderiv ℝ (fun z : Plane ↦ |z 0| ^ (3 / 2 : ℝ)) y =
        ((3 / 2 : ℝ) * (y 0) ^ (1 / 2 : ℝ)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) := by
      intro y hy
      have hdrv := (rpow32_abs_hasDerivAt (y 0)).comp_hasFDerivAt y
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
      simp only [hy.1.1.le, ↓reduceIte, Real.sqrt_eq_rpow] at hdrv
      exact hdrv.fderiv
    have hfd_ev : fderiv ℝ (fun z : Plane ↦ |z 0| ^ (3 / 2 : ℝ)) =ᶠ[𝓝 x]
        fun y : Plane ↦ ((3 / 2 : ℝ) * (y 0) ^ (1 / 2 : ℝ)) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) :=
      Filter.eventually_of_mem (hUopen.mem_nhds hx) hfd_eq
    have hcoeff : HasFDerivAt (fun y : Plane ↦ (3 / 2 : ℝ) * (y 0) ^ (1 / 2 : ℝ))
        (((3 / 4 : ℝ) * (x 0) ^ (-(1 / 2 : ℝ))) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) x := by
      have hr := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
        (Or.inl hx0_pos.ne')).const_mul (3 / 2 : ℝ)
      have hc := hr.comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
      refine hc.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro v
      simp only [smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
      rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num]
      ring
    have h2nd := hcoeff.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)
    have h2nd_fderiv : fderiv ℝ (fderiv ℝ (fun z : Plane ↦ |z 0| ^ (3 / 2 : ℝ))) x =
        (((3 / 4 : ℝ) * (x 0) ^ (-(1 / 2 : ℝ))) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)).smulRight
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) := by
      rw [hfd_ev.fderiv_eq, h2nd.fderiv]
    let e₀ : Plane := EuclideanSpace.single 0 (1 : ℝ)
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have heval : fderiv ℝ (fderiv ℝ (fun z : Plane ↦ |z 0| ^ (3 / 2 : ℝ))) x e₀ e₀ =
        (3 / 4 : ℝ) * (x 0) ^ (-(1 / 2 : ℝ)) := by
      rw [h2nd_fderiv]
      simp [e₀]
    have hle_op : |(3 / 4 : ℝ) * (x 0) ^ (-(1 / 2 : ℝ))| ≤
        ‖iteratedFDeriv ℝ 2 (fun z : Plane ↦ |z 0| ^ (3 / 2 : ℝ)) x‖ := by
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      have h1 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fderiv ℝ (fun z : Plane ↦ |z 0| ^ (3 / 2 : ℝ))) x e₀) e₀
      have h2 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fderiv ℝ (fun z : Plane ↦ |z 0| ^ (3 / 2 : ℝ))) x) e₀
      rw [heval, Real.norm_eq_abs] at h1
      rw [he₀_norm, mul_one] at h1 h2
      exact h1.trans h2
    have hsq_eq : ((3 / 4 : ℝ) * (x 0) ^ (-(1 / 2 : ℝ))) ^ 2 = (9 / 16 : ℝ) * (x 0)⁻¹ := by
      rw [mul_pow, Real.rpow_neg hx0_pos.le, inv_pow,
        ← Real.rpow_natCast (x 0 ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx0_pos.le]
      norm_num
    rw [← hsq_eq, ← sq_abs]
    have habs_nn : 0 ≤ |(3 / 4 : ℝ) * (x 0) ^ (-(1 / 2 : ℝ))| := abs_nonneg _
    nlinarith [norm_nonneg (iteratedFDeriv ℝ 2 (fun z : Plane ↦ |z 0| ^ (3 / 2 : ℝ)) x)]
  have hint_x0 : IntegrableOn (fun x : Plane ↦ (x 0)⁻¹) Uset := by
    have hmeas : AEStronglyMeasurable (fun x : Plane ↦ (x 0)⁻¹) (volume.restrict Uset) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous.measurable.inv.aestronglyMeasurable
    refine Integrable.mono' (hint2.smul (16 / 9 : ℝ)) hmeas ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet] with x hx
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx.1.1)]
    linarith [hnorm2_ge x hx]
  let e : Plane ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let R : Set (ℝ × ℝ) := Set.Ioo 0 (1 / 2) ×ˢ Set.Ioo (-1 / 2) (1 / 2)
  have hpre : e ⁻¹' R = Uset := by
    ext x
    simp [e, R, Uset, MeasurableEquiv.finTwoArrow]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ p.1⁻¹) R := by
    refine (he.integrableOn_comp_preimage e.measurableEmbedding).mp ?_
    rwa [hpre]
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod
  have hne_zero : (volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) ≠ 0 := by
    intro hzero
    have : (volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) Set.univ = 0 := by rw [hzero]; rfl
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at this
    norm_num at this
  have : NeZero (volume.restrict (Set.Ioo (-1 / 2 : ℝ) (1 / 2))) := ⟨hne_zero⟩
  obtain ⟨_, hy⟩ := hint_prod.prod_left_ae.exists
  have hinterval : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hy
  rw [intervalIntegrable_inv_iff] at hinterval
  rcases hinterval with h0h | hnot
  · norm_num at h0h
  · exact hnot Set.left_mem_uIcc

/-- Refutation of Conclusion (1) (`h ∈ W_2^{m+1}(Ω)`) of Theorem 5 for ALL `m ≥ 1` on a 2D `C^∞`
vector field `f(x₁, x₂) = (2 x₁, 3 x₂)`: the `C^1` solution `h(x₁, x₂) = |x₁|^(3/2)` satisfies
every hypothesis of Theorem 5, yet `h ∉ W_2^{m+1}(Ω)` for every `m ≥ 1`. -/
theorem theorem_stability_validity_false_regularity_smooth_2d :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![2 * x 0, 3 * x 1]
    let xₑ : EuclideanSpace ℝ (Fin 2) := 0
    let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let lam : ℝ := 3
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0| ^ (3 / 2 : ℝ)
    xₑ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsHyperbolicEquilibrium f xₑ ∧
    Module.End.IsSimpleEigenvalue (linearPart f xₑ).toLinearMap lam ∧
    IsLeftEigenvector (linearPart f xₑ) w lam ∧
    ContDiff ℝ ⊤ f ∧
    Differentiable ℝ h ∧
    Continuous (gradient h) ∧
    h xₑ = 0 ∧
    gradient h xₑ = 0 ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      koopmanDiffOp f lam h x = -⟪w, nonlinearPart f xₑ x⟫_ℝ) ∧
    (∀ m : ℕ, 1 ≤ m →
      ContDiffOn ℝ m f (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ ∃ u : TauCeti.Wkp volume Ω 2 (m + 1),
        (TauCeti.Wkp.value (m + 1) u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
          (Ω : Set (EuclideanSpace ℝ (Fin 2)))] h) := by
  let Ω : Opens Plane := ⟨Metric.ball (0 : Plane) 1, Metric.isOpen_ball⟩
  let f : Plane → Plane := linearDiag2CLM 2 3
  have hf_eq : (fun x : Plane ↦ WithLp.toLp 2 ![2 * x 0, 3 * x 1]) = f := by
    funext x
    dsimp only [f]
    rw [linearDiag2CLM_apply]
  rw [hf_eq]
  have hlin : ∀ v : Plane, linearPart f 0 v = WithLp.toLp 2 ![2 * v 0, 3 * v 1] :=
    linearDiag2_linearPart 2 3
  let h : Plane → ℝ := fun x ↦ |x 0| ^ (3 / 2 : ℝ)
  let h' : ℝ → ℝ := fun t ↦
    if 0 ≤ t then (3 / 2 : ℝ) * Real.sqrt t else -(3 / 2 : ℝ) * Real.sqrt (-t)
  have hh_deriv : ∀ x : Plane, HasFDerivAt h
      ((h' (x 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) x := by
    intro x
    refine ((rpow32_abs_hasDerivAt (x 0)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt).congr_fderiv ?_
    by_cases h0 : 0 ≤ x 0 <;> simp [h', h0, neg_smul]
  have hh_diff : Differentiable ℝ h := fun x ↦ (hh_deriv x).differentiableAt
  have hh_grad_cont : Continuous (gradient h) := by
    have heq : gradient h = fun x : Plane ↦
        (h' (x 0)) • (EuclideanSpace.single 0 (1 : ℝ)) := by
      funext x
      apply ext_inner_right ℝ
      intro v
      rw [inner_gradient_left, (hh_deriv x).fderiv]
      simp [EuclideanSpace.inner_single_left, inner_smul_left]
    rw [heq]
    exact (rpow32_abs_deriv_continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).smul continuous_const
  have hh0 : h 0 = 0 := by simp [h]
  have hgrad0 : gradient h 0 = 0 := by
    have hf0 : fderiv ℝ h 0 = 0 := by rw [(hh_deriv 0).fderiv]; simp [h']
    rw [gradient, hf0, map_zero]
  have hpde : ∀ x ∈ (Ω : Set Plane),
      koopmanDiffOp f 3 h x = -⟪EuclideanSpace.single 1 (1 : ℝ), nonlinearPart f 0 x⟫_ℝ := by
    intro x _
    rw [koopmanDiffOp_apply, (hh_deriv x).fderiv, linearDiag2_nonlinearPart_zero,
      inner_zero_right, neg_zero]
    simp only [f, linearDiag2CLM_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj,
      Matrix.cons_val_zero, h, h']
    rcases lt_trichotomy (x 0) 0 with ht | h0 | ht
    · simp only [ht.not_ge, ↓reduceIte, abs_of_neg ht, Real.sqrt_eq_rpow]
      have hpow : (-x 0) ^ (3 / 2 : ℝ) = (-x 0) * (-x 0) ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add (neg_pos.mpr ht), Real.rpow_one]
      rw [hpow]
      ring
    · simp [h0]
    · simp only [ht.le, ↓reduceIte, abs_of_pos ht, Real.sqrt_eq_rpow]
      have hpow : (x 0) ^ (3 / 2 : ℝ) = (x 0) * (x 0) ^ (1 / 2 : ℝ) := by
        conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one]
      rw [hpow]
      ring
  have hrect : {x : Plane | x 0 ∈ Set.Ioo 0 (1 / 2) ∧ x 1 ∈ Set.Ioo (-1 / 2) (1 / 2)} ⊆
      (Ω : Set Plane) := by
    intro x hx
    change ‖x - 0‖ < 1
    rw [sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0sq : x 0 ^ 2 < 1 / 4 := by nlinarith [hx.1.1, hx.1.2]
    have h1sq : x 1 ^ 2 < 1 / 4 := by nlinarith [hx.2.1, hx.2.2]
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt (by positivity)
      (by linarith : x 0 ^ 2 + x 1 ^ 2 < 1)
  refine ⟨Metric.mem_ball_self zero_lt_one,
    isHyperbolic_diag_plane (by norm_num) (by norm_num) (map_zero _)
      (linearDiag2CLM 2 3).differentiableAt hlin,
    isSimpleRealEigenvalue_diag_plane (by norm_num) hlin,
    isLeftEigenvector_diag_plane hlin,
    (linearDiag2CLM 2 3).contDiff, hh_diff, hh_grad_cont, hh0, hgrad0, hpde, ?_⟩
  refine fun m hm ↦ ⟨((linearDiag2CLM 2 3).contDiff.of_le le_top).contDiffOn, ?_⟩
  rintro ⟨u, hu⟩
  obtain ⟨v, hv⟩ := exists_wkp_two_of_le (by omega : 2 ≤ m + 1) u
  have hv_ae : (TauCeti.Wkp.value 2 v : Plane → ℝ) =ᵐ[volume.restrict (Ω : Set Plane)] h := by
    rw [hv]
    exact hu
  exact smooth2d_not_wkp_two Ω hrect v hv_ae

/-- Combined refutation of Conclusion (1) (`h ∈ W_2^{m+1}(Ω)`) of Theorem 5 in both 1D (`m = 1`,
`C^1` nonlinear `f` with
`nonlinearPart f 0 ≠ 0`) and 2D (`∀ m ≥ 1`, `C^∞` `f`). -/
theorem theorem_stability_validity_false_regularity :
    (∃ (Ω : Opens ℝ) (f : ℝ → ℝ) (xₑ w : ℝ) (lam : ℝ) (h : ℝ → ℝ),
      xₑ ∈ (Ω : Set ℝ) ∧ IsHyperbolicEquilibrium f xₑ ∧
      Module.End.IsSimpleEigenvalue (linearPart f xₑ).toLinearMap lam ∧
      IsLeftEigenvector (linearPart f xₑ) w lam ∧
      ContDiffOn ℝ 1 f (Ω : Set ℝ) ∧ nonlinearPart f xₑ ≠ 0 ∧
      Differentiable ℝ h ∧ Continuous (gradient h) ∧ h xₑ = 0 ∧ gradient h xₑ = 0 ∧
      (∀ x ∈ (Ω : Set ℝ), koopmanDiffOp f lam h x = -⟪w, nonlinearPart f xₑ x⟫_ℝ) ∧
      ¬ ∃ u : TauCeti.Wkp volume Ω 2 2,
        (TauCeti.Wkp.value 2 u : ℝ → ℝ) =ᵐ[volume.restrict (Ω : Set ℝ)] h) ∧
    (∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xₑ w : EuclideanSpace ℝ (Fin 2)) (lam : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ),
      xₑ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsHyperbolicEquilibrium f xₑ ∧
      Module.End.IsSimpleEigenvalue (linearPart f xₑ).toLinearMap lam ∧
      IsLeftEigenvector (linearPart f xₑ) w lam ∧
      ContDiff ℝ ⊤ f ∧ Differentiable ℝ h ∧ Continuous (gradient h) ∧
      h xₑ = 0 ∧ gradient h xₑ = 0 ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        koopmanDiffOp f lam h x = -⟪w, nonlinearPart f xₑ x⟫_ℝ) ∧
      ∀ m : ℕ, 1 ≤ m →
        ContDiffOn ℝ m f (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ ∃ u : TauCeti.Wkp volume Ω 2 (m + 1),
          (TauCeti.Wkp.value (m + 1) u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
            (Ω : Set (EuclideanSpace ℝ (Fin 2)))] h) :=
  ⟨⟨_, _, _, _, _, _, theorem_stability_validity_false_regularity_c1_1d⟩,
    ⟨_, _, _, _, _, _, theorem_stability_validity_false_regularity_smooth_2d⟩⟩

end RegularityRefutation2D

section CombinedRefutation

/-- Combined literal negation of Theorem 5 (`\label{theorem_stability_validity}`,
`main_122024.tex:589-615`): exhibits `Ω`, `f`, `xₑ`, `w`, `lam`, and `h` on
`EuclideanSpace ℝ (Fin 2)` satisfying all standing and local hypotheses of Theorem 5 for every
`m ≥ 1` (`IsHyperbolicEquilibrium`, `Module.End.IsSimpleEigenvalue`, `IsLeftEigenvector`,
`ContDiffOn ℝ m f Ω`, `Differentiable ℝ h`, `Continuous (gradient h)`, `h xₑ = 0`,
`gradient h xₑ = 0`, and `koopmanDiffOp f lam h x = -⟪w, nonlinearPart f xₑ x⟫_ℝ`), such that
BOTH `h ∉ W_2^{m+1}(Ω)` for every `m ≥ 1` AND the stability inequality `\eqref{stability_bound}`
fails for every `p, q, r ∈ [1, ∞]` and every `C_D, C_0, C'_0 > 0`. -/
theorem theorem_stability_validity_refuted :
    ∃ (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xₑ w : EuclideanSpace ℝ (Fin 2)) (lam : ℝ)
      (h : EuclideanSpace ℝ (Fin 2) → ℝ),
      xₑ ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsHyperbolicEquilibrium f xₑ ∧
      Module.End.IsSimpleEigenvalue (linearPart f xₑ).toLinearMap lam ∧
      IsLeftEigenvector (linearPart f xₑ) w lam ∧
      ContDiff ℝ ⊤ f ∧
      Differentiable ℝ h ∧
      Continuous (gradient h) ∧
      h xₑ = 0 ∧
      gradient h xₑ = 0 ∧
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
        koopmanDiffOp f lam h x = -⟪w, nonlinearPart f xₑ x⟫_ℝ) ∧
      (∀ m : ℕ, 1 ≤ m →
        ContDiffOn ℝ m f (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ ∃ u : TauCeti.Wkp volume Ω 2 (m + 1),
          (TauCeti.Wkp.value (m + 1) u : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
            (Ω : Set (EuclideanSpace ℝ (Fin 2)))] h) ∧
      (∀ (p q r : ℝ≥0∞), 1 ≤ p → 1 ≤ q → 1 ≤ r →
        ∀ (C_D C_0 C'_0 : ℝ), 0 < C_D → 0 < C_0 → 0 < C'_0 →
          MemLp h p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
          MemLp (koopmanDiffOp f lam h) q
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
          ¬ ((eLpNorm h p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).toReal ≤
            C_D * (eLpNorm (koopmanDiffOp f lam h) q
                (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))).toReal +
              C_0 * |h xₑ| + C'_0 * ‖WithLp.toLp r (fun i ↦ gradient h xₑ i)‖)) := by
  obtain ⟨hx0, hhyp, hsimple, hleft, hf_cont, hh_diff, hh_grad_cont, hh0, hgrad0, hpde, hreg⟩ :=
    theorem_stability_validity_false_regularity_smooth_2d
  let Ω : Opens Plane := ⟨Metric.ball (0 : Plane) 1, Metric.isOpen_ball⟩
  let f : Plane → Plane := fun x ↦ WithLp.toLp 2 ![2 * x 0, 3 * x 1]
  let w : Plane := EuclideanSpace.single 1 (1 : ℝ)
  let h : Plane → ℝ := fun x ↦ |x 0| ^ (3 / 2 : ℝ)
  refine ⟨Ω, f, 0, w, 3, h, hx0, hhyp, hsimple, hleft, hf_cont, hh_diff, hh_grad_cont,
    hh0, hgrad0, hpde, hreg, ?_⟩
  intro p q r hp hq hr C_D C_0 C'_0 _ _ _
  have : Fact (1 ≤ r) := ⟨hr⟩
  have hh_mem_p : MemLp h p (volume.restrict (Ω : Set Plane)) :=
    unitBall_memLp_of_coord0_le hh_diff.continuous (fun x hx ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      calc |x 0| ^ (3 / 2 : ℝ) ≤ (1 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) hx (by norm_num)
        _ = 1 := Real.one_rpow _) p
  have hDh_ae_zero : koopmanDiffOp f 3 h =ᵐ[volume.restrict (Ω : Set Plane)] 0 := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    have hf_eq : f = linearDiag2CLM 2 3 := by
      funext y
      dsimp only [f]
      rw [linearDiag2CLM_apply]
    have hG0 : nonlinearPart f 0 x = 0 := by
      rw [hf_eq, linearDiag2_nonlinearPart_zero]
    rw [hpde x hx, hG0, inner_zero_right, neg_zero]
    rfl
  have hDh_mem_q : MemLp (koopmanDiffOp f 3 h) q (volume.restrict (Ω : Set Plane)) :=
    MemLp.zero.ae_eq hDh_ae_zero.symm
  have h_pos : 0 < (eLpNorm h p (volume.restrict (Ω : Set Plane))).toReal :=
    unitBall_eLpNorm_pos_of_coord0_lower hp hh_mem_p (c := 1 / 8) (by norm_num) fun x hx ↦ by
      have hsq : (1 / 8 : ℝ) = (1 / 4 : ℝ) ^ (3 / 2 : ℝ) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
          ← Real.rpow_natCast (1 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hpow : (1 / 8 : ℝ) ≤ |x 0| ^ (3 / 2 : ℝ) := by
        rw [hsq]
        exact Real.rpow_le_rpow (by norm_num) (hx.le.trans (le_abs_self _)) (by norm_num)
      simpa only [h, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        using hpow
  refine ⟨hh_mem_p, hDh_mem_q, ?_⟩
  have hh0' : h 0 = 0 := hh0
  have hgrad0' : gradient h 0 = 0 := hgrad0
  have hrhs_zero :
      C_D * (eLpNorm (koopmanDiffOp f 3 h) q (volume.restrict (Ω : Set Plane))).toReal +
        C_0 * |h 0| + C'_0 * ‖WithLp.toLp r (fun i ↦ gradient h 0 i)‖ = 0 := by
    rw [eLpNorm_congr_ae hDh_ae_zero, eLpNorm_zero, ENNReal.toReal_zero, hh0', hgrad0']
    have hpi0 : WithLp.toLp r (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := rfl
    simp [hpi0]
  rw [hrhs_zero]
  exact not_le_of_gt h_pos

end CombinedRefutation

end Papers.arxiv_2412_16588
