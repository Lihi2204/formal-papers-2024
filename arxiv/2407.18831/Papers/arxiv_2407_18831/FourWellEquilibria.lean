module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Jiménez López and Víctor José García Garrido, "Learning the Chaotic and Regular Nature of
Trajectories in Hamiltonian Systems with Lagrangian descriptors", arXiv:2407.18831 (2024),
https://arxiv.org/abs/2407.18831. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2407_18831.FourWellHamiltonian

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.SecondOrderExpansion

/-!
# Four-Well Hamiltonian System: Equilibria, Hessians, and Table 1 Regimes (`arXiv:2407.18831`)

This module formalizes the equilibrium, Hessian, Morse-index, Lyapunov-stability, and Table 1
regime analysis for the four-well Hamiltonian system of Appendix A in Javier Jiménez López and
Víctor José García Garrido, *Learning the Chaotic and Regular Nature of Trajectories in Hamiltonian
Systems with Lagrangian descriptors* (`arXiv:2407.18831v1`, lines 501–540), building on
`Papers.arxiv_2407_18831.FourWellHamiltonian`.

## Main declarations

* `fourWellHessianMatrix`, `fderiv_fderiv_fourWellPotential_apply`,
  `hessianQuadraticForm_fourWellPotential_apply`, `det_fourWellHessianMatrix`,
  `trace_fourWellHessianMatrix`: explicit second derivative and `2 × 2` Hessian matrix.
* `lyapunovStable_fourWellHamiltonian_of_strictLocalMin_potential`: general
  Lagrange–Dirichlet Lyapunov stability at any strict local minimum of `fourWellPotential`.
* `fourWellPotential_zero_strictLocalMax`, `fourWellAxialYSaddle`,
  `fourWellAxialXSaddle`, `fourWellAxialYSaddle_morseIndex`,
  `fourWellAxialXSaddle_morseIndex`, `fourWellNonAxialWell`,
  `fourWellNonAxialWell_properties`, `lyapunovStable_fourWellNonAxialWell`,
  `fderiv_fourWellPotential_symm_eq_zero_iff`: full 9-point critical-point and Hessian
  classification at `δ = 0` (`0 < α`, `0 ≤ β`, `β < 2α`, `αβ < 2`).
* `fourWellTableParams`, `fourWellTableParams_case5_well_regime`,
  `fourWellTableParams_case6_bifurcation`,
  `fourWellTableParams_case7_well_regime`,
  `fourWellTableParams_case8_doubleWell_regime`,
  `existsUnique_globalForward_fourWellTable`: all eight parameter cases from Table 1, including
  the Case 6 pitchfork circle bifurcation and the Case 8
  asymmetric regime shift to 3 critical points.
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2407_18831
open Dynamics

/-! ### 1. Hessian Matrix, Second Derivative, and Lagrange–Dirichlet Stability -/

/-- The `2 × 2` Hessian matrix `D²V(x, y)` of `fourWellPotential`. -/
def fourWellHessianMatrix (α β : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 12 * q 0 ^ 2 - 2 * α + 2 * β * q 1 ^ 2
    | 0, 1 => 4 * β * q 0 * q 1
    | 1, 0 => 4 * β * q 0 * q 1
    | 1, 1 => 12 * q 1 ^ 2 - 2 + 2 * β * q 0 ^ 2

theorem fourWellHessianMatrix_def (α β : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    fourWellHessianMatrix α β q =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 12 * q 0 ^ 2 - 2 * α + 2 * β * q 1 ^ 2
        | 0, 1 => 4 * β * q 0 * q 1
        | 1, 0 => 4 * β * q 0 * q 1
        | 1, 1 => 12 * q 1 ^ 2 - 2 + 2 * β * q 0 ^ 2 := rfl

@[simp, grind =] theorem fourWellHessianMatrix_apply_00 (α β : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    fourWellHessianMatrix α β q 0 0 = 12 * q 0 ^ 2 - 2 * α + 2 * β * q 1 ^ 2 := rfl
@[simp, grind =] theorem fourWellHessianMatrix_apply_01 (α β : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    fourWellHessianMatrix α β q 0 1 = 4 * β * q 0 * q 1 := rfl
@[simp, grind =] theorem fourWellHessianMatrix_apply_10 (α β : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    fourWellHessianMatrix α β q 1 0 = 4 * β * q 0 * q 1 := rfl
@[simp, grind =] theorem fourWellHessianMatrix_apply_11 (α β : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    fourWellHessianMatrix α β q 1 1 = 12 * q 1 ^ 2 - 2 + 2 * β * q 0 ^ 2 := rfl

private noncomputable abbrev e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
private noncomputable abbrev e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

private theorem fourWellHessianMatrix_isSymm (α β : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    (fourWellHessianMatrix α β q).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem hasFDerivAt_fourWellGrad (α β δ : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fourWellGrad α β δ)
      (((12 * q 0 ^ 2 - 2 * α + 2 * β * q 1 ^ 2) •
            (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
          (4 * β * q 0 * q 1) •
            (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight e0 +
        ((4 * β * q 0 * q 1) •
            (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
          (12 * q 1 ^ 2 - 2 + 2 * β * q 0 ^ 2) •
            (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight e1) q := by
  have dx := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := q)
  have dy := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := q)
  have dg0 : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        4 * w 0 ^ 3 - 2 * α * w 0 - δ + 2 * β * w 0 * w 1 ^ 2)
      ((12 * q 0 ^ 2 - 2 * α + 2 * β * q 1 ^ 2) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (4 * β * q 0 * q 1) •
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q := by
    refine (((((dx.pow 3).const_mul 4).sub (dx.const_mul (2 * α))).sub_const δ).add
      ((dx.const_mul (2 * β)).mul (dy.pow 2))).congr_fderiv ?_
    ext v; simp only [add_apply, sub_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring
  have dg1 : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        4 * w 1 ^ 3 - 2 * w 1 + 2 * β * w 0 ^ 2 * w 1)
      ((4 * β * q 0 * q 1) •
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (12 * q 1 ^ 2 - 2 + 2 * β * q 0 ^ 2) •
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) q := by
    refine ((((dy.pow 3).const_mul 4).sub (dy.const_mul 2)).add
      (((dx.pow 2).const_mul (2 * β)).mul dy)).congr_fderiv ?_
    ext v; simp only [add_apply, sub_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring
  have hsplit : fourWellGrad α β δ =
      fun w ↦ (4 * w 0 ^ 3 - 2 * α * w 0 - δ + 2 * β * w 0 * w 1 ^ 2) • e0 +
        (4 * w 1 ^ 3 - 2 * w 1 + 2 * β * w 0 ^ 2 * w 1) • e1 := by
    ext w i; fin_cases i <;> simp [e0, e1]
  rw [hsplit]; exact (dg0.smul_const e0).add (dg1.smul_const e1)

/-- Exact second Fréchet derivative of `fourWellPotential`. -/
theorem fderiv_fderiv_fourWellPotential_apply (α β δ : ℝ)
    (q u v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fderiv ℝ (fourWellPotential α β δ)) q u v =
      (12 * q 0 ^ 2 - 2 * α + 2 * β * q 1 ^ 2) * u 0 * v 0 +
        (4 * β * q 0 * q 1) * (u 0 * v 1 + u 1 * v 0) +
        (12 * q 1 ^ 2 - 2 + 2 * β * q 0 ^ 2) * u 1 * v 1 := by
  have heq : fderiv ℝ (fourWellPotential α β δ) =
      fun w ↦ innerSL ℝ (fourWellGrad α β δ w) :=
    funext fun w ↦ ((hasGradientAt_fourWellPotential α β δ w).hasFDerivAt).fderiv
  rw [heq]
  have hL : HasFDerivAt (fun w ↦ innerSL ℝ (fourWellGrad α β δ w)) _ q :=
    (innerSL ℝ : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).hasFDerivAt.comp q (hasFDerivAt_fourWellGrad α β δ q)
  have he0v : ⟪e0, v⟫_ℝ = v 0 := by simp [e0, PiLp.inner_apply]
  have he1v : ⟪e1, v⟫_ℝ = v 1 := by simp [e1, PiLp.inner_apply]
  rw [hL.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
  rw [innerSL_apply_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left, he0v, he1v]
  ring

/-- Exact Hessian quadratic form of `fourWellPotential`. -/
theorem hessianQuadraticForm_fourWellPotential_apply (α β δ : ℝ)
    (q u : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianQuadraticForm (fourWellPotential α β δ) q u =
      (12 * q 0 ^ 2 - 2 * α + 2 * β * q 1 ^ 2) * u 0 ^ 2 +
        (8 * β * q 0 * q 1) * u 0 * u 1 +
        (12 * q 1 ^ 2 - 2 + 2 * β * q 0 ^ 2) * u 1 ^ 2 := by
  rw [TauCeti.hessianQuadraticForm_apply, fderiv_fderiv_fourWellPotential_apply]; ring

/-- The Hessian quadratic form equals the matrix quadratic form of `fourWellHessianMatrix`. -/
theorem hessianQuadraticForm_fourWellPotential_eq_dotProduct_mulVec (α β δ : ℝ)
    (q u : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianQuadraticForm (fourWellPotential α β δ) q u =
      u ⬝ᵥ (fourWellHessianMatrix α β q *ᵥ u) := by
  rw [hessianQuadraticForm_fourWellPotential_apply]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, fourWellHessianMatrix_apply_00,
    fourWellHessianMatrix_apply_01, fourWellHessianMatrix_apply_10,
    fourWellHessianMatrix_apply_11]; ring

/-- Determinant of `fourWellHessianMatrix`. -/
theorem det_fourWellHessianMatrix (α β : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    (fourWellHessianMatrix α β q).det =
      (12 * q 0 ^ 2 - 2 * α + 2 * β * q 1 ^ 2) * (12 * q 1 ^ 2 - 2 + 2 * β * q 0 ^ 2) -
        (4 * β * q 0 * q 1) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [fourWellHessianMatrix_apply_00, fourWellHessianMatrix_apply_01,
    fourWellHessianMatrix_apply_10, fourWellHessianMatrix_apply_11]; ring

/-- Trace of `fourWellHessianMatrix`. -/
theorem trace_fourWellHessianMatrix (α β : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    (fourWellHessianMatrix α β q).trace =
      (12 + 2 * β) * (q 0 ^ 2 + q 1 ^ 2) - 2 * α - 2 := by
  rw [Matrix.trace_fin_two]
  simp only [fourWellHessianMatrix_apply_00, fourWellHessianMatrix_apply_11]; ring

private lemma posDef_quadratic_fin_two {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2)
    {Q : QuadraticForm ℝ (EuclideanSpace ℝ (Fin 2))}
    (hQ : ∀ u, Q u = a * u 0 ^ 2 + 2 * b * u 0 * u 1 + c * u 1 ^ 2) : Q.PosDef := by
  intro u hu; rw [hQ]
  have hsq : a * (a * u 0 ^ 2 + 2 * b * u 0 * u 1 + c * u 1 ^ 2) =
      (a * u 0 + b * u 1) ^ 2 + (a * c - b ^ 2) * u 1 ^ 2 := by ring
  by_contra hle; push Not at hle
  have hprod : a * (a * u 0 ^ 2 + 2 * b * u 0 * u 1 + c * u 1 ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha.le hle
  rw [hsq] at hprod
  have ht1 : 0 ≤ (a * u 0 + b * u 1) ^ 2 := sq_nonneg _
  have ht2 : 0 ≤ (a * c - b ^ 2) * u 1 ^ 2 := mul_nonneg hdet.le (sq_nonneg _)
  have hu1 : u 1 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_left hdet.ne')
  have hu0 : u 0 = 0 := by
    rw [hu1, mul_zero, add_zero] at hprod
    exact (mul_eq_zero.mp
      (sq_eq_zero_iff.mp (by linarith [sq_nonneg (a * u 0)]))).resolve_left ha.ne'
  exact hu (by ext i; fin_cases i <;> [exact hu0; exact hu1])

private lemma isNondegenerate_morseIndex_one_of_diag {V : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hV : ContDiff ℝ ⊤ V) {q : EuclideanSpace ℝ (Fin 2)} (hcrit : fderiv ℝ V q = 0)
    {a b : ℝ} (hab : a * b < 0)
    (hQ : ∀ u, TauCeti.hessianQuadraticForm V q u = a * u 0 ^ 2 + b * u 1 ^ 2) :
    TauCeti.IsNondegenerateCriticalPoint V q ∧ TauCeti.morseIndex V q = 1 := by
  have ha : a ≠ 0 := left_ne_zero_of_mul hab.ne
  have hb : b ≠ 0 := right_ne_zero_of_mul hab.ne
  have hbilin : ∀ u v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ V) q u v = a * u 0 * v 0 + b * u 1 * v 1 := fun u v ↦ by
    have hsym := (hV.contDiffAt (x := q).of_le
      (by simp : (2 : WithTop ℕ∞) ≤ ⊤)).isSymmSndFDerivAt (by simp) u v
    have htot := hQ (u + v); have hu := hQ u; have hv := hQ v
    simp only [TauCeti.hessianQuadraticForm_apply, map_add, add_apply, PiLp.add_apply] at htot hu hv
    linarith
  have hnondeg : TauCeti.IsNondegenerateCriticalPoint V q := by
    rw [TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft]
    refine ⟨hV.contDiffAt.of_le (by simp), hcrit,
      (ContinuousLinearMap.separatingLeft_toBilinForm_iff_injective _).2 fun u v huv ↦ ?_⟩
    rw [← sub_eq_zero]; set w := u - v
    have hw : fderiv ℝ (fderiv ℝ V) q w = 0 := by rw [map_sub, huv, sub_self]
    have hw0 : a * w 0 = 0 := by
      have h0 : fderiv ℝ (fderiv ℝ V) q w e0 = 0 := by rw [hw]; rfl
      rw [hbilin] at h0; simpa [e0] using h0
    have hw1 : b * w 1 = 0 := by
      have h1 : fderiv ℝ (fderiv ℝ V) q w e1 = 0 := by rw [hw]; rfl
      rw [hbilin] at h1; simpa [e1] using h1
    ext i; fin_cases i <;>
      [exact (mul_eq_zero.mp hw0).resolve_left ha; exact (mul_eq_zero.mp hw1).resolve_left hb]
  have hsigns : (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0) := mul_neg_iff.mp hab |>.symm
  have hm0 : TauCeti.morseIndex V q ≠ 0 := fun h0 ↦ by
    have hpd := hnondeg.hessianQuadraticForm_posDef_iff_morseIndex_eq_zero.2 h0
    rcases hsigns with ⟨_, _⟩ | ⟨_, _⟩
    · have := hpd e0 (by simp [e0]); rw [hQ] at this; simp [e0] at this; linarith
    · have := hpd e1 (by simp [e1]); rw [hQ] at this; simp [e1] at this; linarith
  have hm2 : TauCeti.morseIndex V q ≠ 2 := fun h2 ↦ by
    have hnd := (TauCeti.neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank
      (f := V) (x := q)).2 (by rw [h2, finrank_euclideanSpace_fin])
    rcases hsigns with ⟨_, _⟩ | ⟨_, _⟩
    · have := hnd e1 (by simp [e1]); rw [neg_apply, hQ] at this; simp [e1] at this; linarith
    · have := hnd e0 (by simp [e0]); rw [neg_apply, hQ] at this; simp [e0] at this; linarith
  have hle : TauCeti.morseIndex V q ≤ 2 := by
    simpa [finrank_euclideanSpace_fin] using TauCeti.morseIndex_le_finrank (f := V) (x := q)
  exact ⟨hnondeg, by omega⟩

private lemma strictLocalMin_of_fderiv_eq_zero_of_hessian_posDef
    {V : EuclideanSpace ℝ (Fin 2) → ℝ} (hV : ContDiff ℝ ⊤ V) {q : EuclideanSpace ℝ (Fin 2)}
    (hcrit : fderiv ℝ V q = 0) (hpos : (TauCeti.hessianQuadraticForm V q).PosDef) :
    ∀ᶠ q' in 𝓝[≠] q, V q < V q' := by
  have hQ_cont : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (fderiv ℝ V) q u u :=
    (fderiv ℝ (fderiv ℝ V) q).continuous.clm_apply continuous_id
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_isMinOn
      ⟨e0, by simp [e0]⟩ hQ_cont.continuousOn
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    rw [h0, Metric.mem_sphere, dist_self] at hu₀_mem; norm_num at hu₀_mem
  set m : ℝ := fderiv ℝ (fderiv ℝ V) q u₀ u₀
  have hm_pos : 0 < m := by simpa [TauCeti.hessianQuadraticForm_apply] using hpos u₀ hu₀_ne
  have hquad_lb : ∀ v : EuclideanSpace ℝ (Fin 2), m * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) q v v := by
    intro v; rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set w : EuclideanSpace ℝ (Fin 2) := (‖v‖⁻¹) • v
      have hw_mem : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        simp [w, norm_smul, inv_mul_cancel₀ hv_norm.ne']
      have hw_ge : m ≤ fderiv ℝ (fderiv ℝ V) q w w := hu₀_min hw_mem
      have hvw : v = ‖v‖ • w := by simp [w, smul_smul, mul_inv_cancel₀ hv_norm.ne']
      conv_rhs => rw [hvw]
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      nlinarith only [hw_ge, sq_nonneg ‖v‖]
  have htay := (hV.contDiffAt (x := q).of_le
    (by simp : (3 : WithTop ℕ∞) ≤ ⊤)).isBigO_sub_taylor_two
  obtain ⟨C, hC_pos, hC_ev⟩ := Asymptotics.isBigO_iff'.1 htay
  rw [eventually_nhdsWithin_iff]
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.1 hC_ev
  refine Metric.eventually_nhds_iff.2 ⟨min r (m / (4 * C)), lt_min hr_pos (by positivity),
    fun q' hq' hne ↦ ?_⟩
  have hrem := hr_ball (hq'.trans_le (min_le_left _ _))
  have hnorm_pos : 0 < ‖q' - q‖ := norm_sub_pos_iff.mpr hne
  have hnorm_lt : ‖q' - q‖ < m / (4 * C) := by
    rw [← dist_eq_norm]; exact hq'.trans_le (min_le_right _ _)
  rw [hcrit, zero_apply, sub_zero, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity)] at hrem
  have hle_abs := (abs_le.1 hrem).1
  have hcub : C * ‖q' - q‖ ^ 3 < (1 / 4 : ℝ) * m * ‖q' - q‖ ^ 2 := by
    have h1 : C * ‖q' - q‖ < m / 4 := by
      calc C * ‖q' - q‖ < C * (m / (4 * C)) := mul_lt_mul_of_pos_left hnorm_lt hC_pos
        _ = m / 4 := by field_simp
    calc C * ‖q' - q‖ ^ 3 = (C * ‖q' - q‖) * ‖q' - q‖ ^ 2 := by ring
      _ < (m / 4) * ‖q' - q‖ ^ 2 := mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hnorm_pos)
      _ = (1 / 4 : ℝ) * m * ‖q' - q‖ ^ 2 := by ring
  have hlb := hquad_lb (q' - q)
  have hinv_le : (1 / 2 : ℝ) * m * ‖q' - q‖ ^ 2 ≤
      (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ V) q (q' - q) (q' - q) := by
    rw [smul_eq_mul]; nlinarith only [hlb]
  have hm_sq_pos : 0 < (1 / 4 : ℝ) * m * ‖q' - q‖ ^ 2 := by positivity
  linarith

private lemma strictLocalMin_fourWellHamiltonian_of_strictLocalMin_potential
    {α β δ : ℝ} {q₀ : EuclideanSpace ℝ (Fin 2)}
    (hmin : ∀ᶠ q in 𝓝[≠] q₀, fourWellPotential α β δ q₀ < fourWellPotential α β δ q) :
    ∀ᶠ z in 𝓝[≠] (q₀, (0 : EuclideanSpace ℝ (Fin 2))),
      fourWellHamiltonian α β δ (q₀, 0) < fourWellHamiltonian α β δ z := by
  rw [eventually_nhdsWithin_iff] at hmin ⊢
  filter_upwards [(continuous_fst.tendsto (q₀, (0 : EuclideanSpace ℝ (Fin 2)))).eventually hmin]
    with ⟨q, p⟩ hq hne
  simp only [fourWellHamiltonian_apply, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, mul_zero, zero_add]
  have hkin : 0 ≤ (1 / 2 : ℝ) * (p 0 ^ 2 + p 1 ^ 2) := by positivity
  rcases eq_or_ne q q₀ with rfl | hqq₀
  · have hp0 : p ≠ 0 := fun h ↦ hne (Prod.ext rfl h)
    have hp_pos : 0 < p 0 ^ 2 + p 1 ^ 2 := by
      have : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
        by_contra h; rw [not_or, not_not, not_not] at h
        exact hp0 (by ext i; fin_cases i <;> [exact h.1; exact h.2])
      rcases this with h | h <;> positivity
    linarith
  · linarith [hq hqq₀]

/-- **Lagrange–Dirichlet Lyapunov stability** at any strict local minimum of
`fourWellPotential`. -/
theorem lyapunovStable_fourWellHamiltonian_of_strictLocalMin_potential {α β δ : ℝ}
    {q₀ : EuclideanSpace ℝ (Fin 2)}
    (hmin : ∀ᶠ q in 𝓝[≠] q₀, fourWellPotential α β δ q₀ < fourWellPotential α β δ q)
    {U : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hU : U ∈ 𝓝 (q₀, (0 : EuclideanSpace ℝ (Fin 2)))) :
    ∀ᶠ z in 𝓝 (q₀, (0 : EuclideanSpace ℝ (Fin 2))),
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (T : Set ℝ),
        IsOpen T → IsPreconnected T →
        (∀ t ∈ T, HasDerivAt γ (fourWellVectorField α β δ (γ t)) t) →
        ∀ t₀ ∈ T, γ t₀ = z → ∀ t ∈ T, γ t ∈ U := by
  have hH_min := strictLocalMin_fourWellHamiltonian_of_strictLocalMin_potential hmin
  have hH_cont : ContinuousOn (fourWellHamiltonian α β δ) univ :=
    (contDiff_fourWellHamiltonian α β δ).continuous.continuousOn
  filter_upwards [(TauCeti.stdSymplecticForm
      (V := EuclideanSpace ℝ (Fin 2))).eventually_forall_mem_of_strictLocalMin
      univ_mem hH_cont hH_min hU] with z hz γ T hT hT' hγ t₀ ht₀ hγt₀ t ht
  exact hz γ T hT hT'
    (fun s hs ↦ by rw [hamiltonianVectorField_fourWellHamiltonian]; exact hγ s hs)
    (fun s _ ↦ (contDiff_fourWellHamiltonian α β δ).differentiable (by simp) (γ s))
    t₀ ht₀ hγt₀ t ht

/-! ### 2. Symmetric Case `δ = 0`: Origin, Axial Saddles, and Non-Axial Wells -/

theorem fderiv_fourWellPotential_zero (α β : ℝ) :
    fderiv ℝ (fourWellPotential α β 0) 0 = 0 := by rw [fderiv_fourWellPotential_eq_zero_iff]; simp

theorem fourWellHessianMatrix_zero (α β : ℝ) :
    fourWellHessianMatrix α β 0 = Matrix.diagonal ![-2 * α, -2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem hessianQuadraticForm_fourWellPotential_zero (α β : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianQuadraticForm (fourWellPotential α β 0) 0 u =
      -2 * α * u 0 ^ 2 - 2 * u 1 ^ 2 := by
  rw [hessianQuadraticForm_fourWellPotential_apply]
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; ring

/-- When `α > 0` and `δ = 0`, `(0, 0)` has negative-definite Hessian, Morse index `2`, and is a
strict local maximum of `fourWellPotential α β 0`. -/
theorem fourWellPotential_zero_strictLocalMax {α : ℝ} (β : ℝ) (hα : 0 < α) :
    (-TauCeti.hessianQuadraticForm (fourWellPotential α β 0) 0).PosDef ∧
      TauCeti.IsNondegenerateCriticalPoint (fourWellPotential α β 0) 0 ∧
      TauCeti.morseIndex (fourWellPotential α β 0) 0 = 2 ∧
      ∀ᶠ q in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
        fourWellPotential α β 0 q < fourWellPotential α β 0 0 := by
  have hneg_posDef : (-TauCeti.hessianQuadraticForm (fourWellPotential α β 0) 0).PosDef :=
    posDef_quadratic_fin_two (a := 2 * α) (b := 0) (c := 2) (by linarith) (by linarith)
      fun u ↦ by rw [neg_apply, hessianQuadraticForm_fourWellPotential_zero]; ring
  have hmorse : TauCeti.morseIndex (fourWellPotential α β 0) 0 = 2 := by
    conv_rhs => rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)]
    exact TauCeti.neg_hessianQuadraticForm_posDef_iff_morseIndex_eq_finrank.1 hneg_posDef
  have hnondeg : TauCeti.IsNondegenerateCriticalPoint (fourWellPotential α β 0) 0 := by
    rw [TauCeti.isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate]
    refine ⟨(contDiff_fourWellPotential α β 0).contDiffAt.of_le (by simp),
      fderiv_fourWellPotential_zero α β, ?_⟩
    rw [← QuadraticMap.nondegenerate_neg]
    exact QuadraticMap.nondegenerate_iff_radical_eq_bot.2
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).1 hneg_posDef).2
  have hmax : ∀ᶠ q in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
      fourWellPotential α β 0 q < fourWellPotential α β 0 0 := by
    have hcrit_neg : fderiv ℝ (-fourWellPotential α β 0) 0 = 0 := by
      rw [show (-fourWellPotential α β 0) = fun w ↦ -fourWellPotential α β 0 w from rfl,
        fderiv_fun_neg, fderiv_fourWellPotential_zero, neg_zero]
    have hmin := strictLocalMin_of_fderiv_eq_zero_of_hessian_posDef
      (V := -fourWellPotential α β 0) (contDiff_fourWellPotential α β 0).neg hcrit_neg
      (by simpa using hneg_posDef)
    filter_upwards [hmin] with q hq
    simpa only [Pi.neg_apply, neg_lt_neg_iff] using hq
  exact ⟨hneg_posDef, hnondeg, hmorse, hmax⟩

/-- Axial critical points `(0, ± 1 / √2)` on the `y`-axis for `δ = 0`. -/
noncomputable def fourWellAxialYSaddle (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, s / Real.sqrt 2]

theorem fourWellAxialYSaddle_def (s : ℝ) :
    fourWellAxialYSaddle s = WithLp.toLp 2 ![0, s / Real.sqrt 2] := rfl
@[simp, grind =] theorem fourWellAxialYSaddle_zero (s : ℝ) : fourWellAxialYSaddle s 0 = 0 := rfl
@[simp, grind =] theorem fourWellAxialYSaddle_one (s : ℝ) :
    fourWellAxialYSaddle s 1 = s / Real.sqrt 2 := rfl

/-- Axial critical points `(± √(α / 2), 0)` on the `x`-axis for `δ = 0`, `α ≥ 0`. -/
noncomputable def fourWellAxialXSaddle (α s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![s * Real.sqrt (α / 2), 0]

theorem fourWellAxialXSaddle_def (α s : ℝ) :
    fourWellAxialXSaddle α s = WithLp.toLp 2 ![s * Real.sqrt (α / 2), 0] := rfl
@[simp, grind =] theorem fourWellAxialXSaddle_zero (α s : ℝ) :
    fourWellAxialXSaddle α s 0 = s * Real.sqrt (α / 2) := rfl
@[simp, grind =] theorem fourWellAxialXSaddle_one (α s : ℝ) :
    fourWellAxialXSaddle α s 1 = 0 := rfl

/-- At `δ = 0`, `(0, ± 1 / √2)` are critical points with Hessian `diag (β - 2 α, 4)`. -/
theorem fourWellAxialYSaddle_critical_and_hessian (α β : ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    fderiv ℝ (fourWellPotential α β 0) (fourWellAxialYSaddle s) = 0 ∧
      fourWellHessianMatrix α β (fourWellAxialYSaddle s) = Matrix.diagonal ![β - 2 * α, 4] ∧
      ∀ u, TauCeti.hessianQuadraticForm (fourWellPotential α β 0) (fourWellAxialYSaddle s) u =
        (β - 2 * α) * u 0 ^ 2 + 4 * u 1 ^ 2 := by
  have hy2 : (s / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, hs, Real.sq_sqrt zero_le_two]
  refine ⟨?_, ?_, fun u ↦ ?_⟩
  · rw [fderiv_fourWellPotential_eq_zero_iff]
    simp only [fourWellAxialYSaddle_zero, fourWellAxialYSaddle_one]
    have h3 : 4 * (s / Real.sqrt 2) ^ 3 - 2 * (s / Real.sqrt 2) =
        4 * (s / Real.sqrt 2) * ((s / Real.sqrt 2) ^ 2 - 1 / 2) := by ring
    exact ⟨by ring, by rw [h3, hy2]; ring⟩
  · ext i j; fin_cases i <;> fin_cases j <;> dsimp [fourWellHessianMatrix]
    · simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      change 12 * 0 ^ 2 - 2 * α + 2 * β * (s / Real.sqrt 2) ^ 2 = β - 2 * α
      rw [hy2]; ring
    · simp
    · simp
    · simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change 12 * (s / Real.sqrt 2) ^ 2 - 2 + 2 * β * 0 ^ 2 = 4
      rw [hy2]; ring
  · rw [hessianQuadraticForm_fourWellPotential_apply]
    simp only [fourWellAxialYSaddle_zero, fourWellAxialYSaddle_one]; rw [hy2]; ring

/-- When `β < 2 * α` and `δ = 0`, `(0, ± 1 / √2)` are nondegenerate index-1 saddles. -/
theorem fourWellAxialYSaddle_morseIndex {α β : ℝ} (hβα : β < 2 * α) {s : ℝ} (hs : s ^ 2 = 1) :
    TauCeti.IsNondegenerateCriticalPoint (fourWellPotential α β 0) (fourWellAxialYSaddle s) ∧
      TauCeti.morseIndex (fourWellPotential α β 0) (fourWellAxialYSaddle s) = 1 := by
  obtain ⟨hcrit, -, hquad⟩ := fourWellAxialYSaddle_critical_and_hessian α β hs
  exact isNondegenerate_morseIndex_one_of_diag (contDiff_fourWellPotential α β 0) hcrit
    (by nlinarith only [hβα]) hquad

/-- At `δ = 0` and `α ≥ 0`, `(± √(α / 2), 0)` are critical points with Hessian
`diag (4 α, α β - 2)`. -/
theorem fourWellAxialXSaddle_critical_and_hessian {α : ℝ} (hα : 0 ≤ α) (β : ℝ) {s : ℝ}
    (hs : s ^ 2 = 1) :
    fderiv ℝ (fourWellPotential α β 0) (fourWellAxialXSaddle α s) = 0 ∧
      fourWellHessianMatrix α β (fourWellAxialXSaddle α s) =
        Matrix.diagonal ![4 * α, α * β - 2] ∧
      ∀ u, TauCeti.hessianQuadraticForm (fourWellPotential α β 0) (fourWellAxialXSaddle α s) u =
        (4 * α) * u 0 ^ 2 + (α * β - 2) * u 1 ^ 2 := by
  have hx2 : (s * Real.sqrt (α / 2)) ^ 2 = α / 2 := by
    rw [mul_pow, hs, one_mul, Real.sq_sqrt (by positivity)]
  refine ⟨?_, ?_, fun u ↦ ?_⟩
  · rw [fderiv_fourWellPotential_eq_zero_iff]
    simp only [fourWellAxialXSaddle_zero, fourWellAxialXSaddle_one]
    have h3 : 4 * (s * Real.sqrt (α / 2)) ^ 3 - 2 * α * (s * Real.sqrt (α / 2)) =
        4 * (s * Real.sqrt (α / 2)) * ((s * Real.sqrt (α / 2)) ^ 2 - α / 2) := by ring
    exact ⟨by rw [h3, hx2]; ring, by ring⟩
  · ext i j; fin_cases i <;> fin_cases j <;> dsimp [fourWellHessianMatrix]
    · simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      change 12 * (s * Real.sqrt (α / 2)) ^ 2 - 2 * α + 2 * β * 0 ^ 2 = 4 * α
      rw [hx2]; ring
    · simp
    · simp
    · simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      change 12 * 0 ^ 2 - 2 + 2 * β * (s * Real.sqrt (α / 2)) ^ 2 = α * β - 2
      rw [hx2]; ring
  · rw [hessianQuadraticForm_fourWellPotential_apply]
    simp only [fourWellAxialXSaddle_zero, fourWellAxialXSaddle_one]; rw [hx2]; ring

/-- When `α > 0`, `α * β < 2`, and `δ = 0`, `(± √(α / 2), 0)` are nondegenerate index-1 saddles. -/
theorem fourWellAxialXSaddle_morseIndex {α β : ℝ} (hα : 0 < α) (hαβ : α * β < 2)
    {s : ℝ} (hs : s ^ 2 = 1) :
    TauCeti.IsNondegenerateCriticalPoint (fourWellPotential α β 0) (fourWellAxialXSaddle α s) ∧
      TauCeti.morseIndex (fourWellPotential α β 0) (fourWellAxialXSaddle α s) = 1 := by
  obtain ⟨hcrit, -, hquad⟩ := fourWellAxialXSaddle_critical_and_hessian hα.le β hs
  exact isNondegenerate_morseIndex_one_of_diag (contDiff_fourWellPotential α β 0) hcrit
    (by nlinarith only [hα, hαβ]) hquad

/-- The four non-axial wells `(± √((2α - β)/(4 - β^2)), ± √((2 - αβ)/(4 - β^2)))` at `δ = 0`. -/
noncomputable def fourWellNonAxialWell (α β sx sy : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![sx * Real.sqrt ((2 * α - β) / (4 - β ^ 2)),
    sy * Real.sqrt ((2 - α * β) / (4 - β ^ 2))]

theorem fourWellNonAxialWell_def (α β sx sy : ℝ) :
    fourWellNonAxialWell α β sx sy =
      WithLp.toLp 2 ![sx * Real.sqrt ((2 * α - β) / (4 - β ^ 2)),
        sy * Real.sqrt ((2 - α * β) / (4 - β ^ 2))] := rfl
@[simp, grind =] theorem fourWellNonAxialWell_zero (α β sx sy : ℝ) :
    fourWellNonAxialWell α β sx sy 0 = sx * Real.sqrt ((2 * α - β) / (4 - β ^ 2)) := rfl
@[simp, grind =] theorem fourWellNonAxialWell_one (α β sx sy : ℝ) :
    fourWellNonAxialWell α β sx sy 1 = sy * Real.sqrt ((2 - α * β) / (4 - β ^ 2)) := rfl

theorem sq_lt_four_of_fourWell_regime {α β : ℝ} (hβ0 : 0 ≤ β) (hβα : β < 2 * α)
    (hαβ : α * β < 2) : β ^ 2 < 4 := by
  have h1 : β ^ 2 ≤ β * (2 * α) := by rw [sq]; exact mul_le_mul_of_nonneg_left hβα.le hβ0
  linarith

private lemma nonAxialWell_sq {α β sx sy : ℝ} (hβ0 : 0 ≤ β) (hβα : β < 2 * α)
    (hαβ : α * β < 2) (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1) :
    fourWellNonAxialWell α β sx sy 0 ^ 2 = (2 * α - β) / (4 - β ^ 2) ∧
      fourWellNonAxialWell α β sx sy 1 ^ 2 = (2 - α * β) / (4 - β ^ 2) ∧
      0 < fourWellNonAxialWell α β sx sy 0 ^ 2 ∧
      0 < fourWellNonAxialWell α β sx sy 1 ^ 2 := by
  have h4 : 0 < 4 - β ^ 2 := sub_pos.mpr (sq_lt_four_of_fourWell_regime hβ0 hβα hαβ)
  have hx_pos : 0 < (2 * α - β) / (4 - β ^ 2) := div_pos (sub_pos.mpr hβα) h4
  have hy_pos : 0 < (2 - α * β) / (4 - β ^ 2) := div_pos (sub_pos.mpr hαβ) h4
  have hx2 : fourWellNonAxialWell α β sx sy 0 ^ 2 = (2 * α - β) / (4 - β ^ 2) := by
    simp only [fourWellNonAxialWell_zero, mul_pow, hsx, one_mul, Real.sq_sqrt hx_pos.le]
  have hy2 : fourWellNonAxialWell α β sx sy 1 ^ 2 = (2 - α * β) / (4 - β ^ 2) := by
    simp only [fourWellNonAxialWell_one, mul_pow, hsy, one_mul, Real.sq_sqrt hy_pos.le]
  exact ⟨hx2, hy2, hx2 ▸ hx_pos, hy2 ▸ hy_pos⟩

/-- At `δ = 0` in the four-well regime (`0 < α`, `0 ≤ β`, `β < 2α`, `αβ < 2`), each of the four
non-axial points has vanishing gradient, positive-definite Hessian (`det = (4 - β^2)*16*x^2*y^2`,
`trace = 8*(x^2+y^2)`), Morse index `0`, and a strict local minimum. -/
theorem fourWellNonAxialWell_properties {α β sx sy : ℝ} (hβ0 : 0 ≤ β) (hβα : β < 2 * α)
    (hαβ : α * β < 2) (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1) :
    let q := fourWellNonAxialWell α β sx sy
    fderiv ℝ (fourWellPotential α β 0) q = 0 ∧
      (fourWellHessianMatrix α β q).det = (4 - β ^ 2) * 16 * q 0 ^ 2 * q 1 ^ 2 ∧
      0 < (fourWellHessianMatrix α β q).det ∧
      (fourWellHessianMatrix α β q).trace = 8 * (q 0 ^ 2 + q 1 ^ 2) ∧
      0 < (fourWellHessianMatrix α β q).trace ∧
      (fourWellHessianMatrix α β q).PosDef ∧
      (TauCeti.hessianQuadraticForm (fourWellPotential α β 0) q).PosDef ∧
      TauCeti.IsNondegenerateCriticalPoint (fourWellPotential α β 0) q ∧
      TauCeti.morseIndex (fourWellPotential α β 0) q = 0 ∧
      ∀ᶠ q' in 𝓝[≠] q, fourWellPotential α β 0 q < fourWellPotential α β 0 q' := by
  intro q
  obtain ⟨hx2, hy2, hx2_pos, hy2_pos⟩ := nonAxialWell_sq hβ0 hβα hαβ hsx hsy
  have h4 : 0 < 4 - β ^ 2 := sub_pos.mpr (sq_lt_four_of_fourWell_regime hβ0 hβα hαβ)
  have h4ne : 4 - β ^ 2 ≠ 0 := h4.ne'
  have hq0 : q 0 ^ 2 = (2 * α - β) / (4 - β ^ 2) := hx2
  have hq1 : q 1 ^ 2 = (2 - α * β) / (4 - β ^ 2) := hy2
  have hlin1 : 2 * q 0 ^ 2 + β * q 1 ^ 2 = α := by rw [hq0, hq1]; field_simp [h4ne]; ring
  have hlin2 : 2 * q 1 ^ 2 + β * q 0 ^ 2 = 1 := by rw [hq0, hq1]; field_simp [h4ne]; ring
  have hcrit : fderiv ℝ (fourWellPotential α β 0) q = 0 := by
    rw [fderiv_fourWellPotential_eq_zero_iff]
    refine ⟨?_, ?_⟩
    · calc 4 * q 0 ^ 3 - 2 * α * q 0 - 0 + 2 * β * q 0 * q 1 ^ 2
          = 2 * q 0 * (2 * q 0 ^ 2 + β * q 1 ^ 2 - α) := by ring
        _ = 0 := by rw [hlin1, sub_self, mul_zero]
    · calc 4 * q 1 ^ 3 - 2 * q 1 + 2 * β * q 0 ^ 2 * q 1
          = 2 * q 1 * (2 * q 1 ^ 2 + β * q 0 ^ 2 - 1) := by ring
        _ = 0 := by rw [hlin2, sub_self, mul_zero]
  have hxx : 12 * q 0 ^ 2 - 2 * α + 2 * β * q 1 ^ 2 = 8 * q 0 ^ 2 := by linarith
  have hyy : 12 * q 1 ^ 2 - 2 + 2 * β * q 0 ^ 2 = 8 * q 1 ^ 2 := by linarith
  have hdet_eq : (fourWellHessianMatrix α β q).det = (4 - β ^ 2) * 16 * q 0 ^ 2 * q 1 ^ 2 := by
    rw [det_fourWellHessianMatrix, hxx, hyy]; ring
  have hdet_pos : 0 < (fourWellHessianMatrix α β q).det := by rw [hdet_eq]; positivity
  have htr_eq : (fourWellHessianMatrix α β q).trace = 8 * (q 0 ^ 2 + q 1 ^ 2) := by
    rw [Matrix.trace_fin_two]
    simp only [fourWellHessianMatrix_apply_00, fourWellHessianMatrix_apply_11, hxx, hyy]; ring
  have htr_pos : 0 < (fourWellHessianMatrix α β q).trace := by rw [htr_eq]; positivity
  have hpos_ac : 0 < (8 * q 0 ^ 2) * (8 * q 1 ^ 2) - (4 * β * q 0 * q 1) ^ 2 := by
    calc 0 < (4 - β ^ 2) * 16 * q 0 ^ 2 * q 1 ^ 2 := by positivity
      _ = (8 * q 0 ^ 2) * (8 * q 1 ^ 2) - (4 * β * q 0 * q 1) ^ 2 := by ring
  have hposDef_Q : (TauCeti.hessianQuadraticForm (fourWellPotential α β 0) q).PosDef :=
    posDef_quadratic_fin_two (a := 8 * q 0 ^ 2) (b := 4 * β * q 0 * q 1) (c := 8 * q 1 ^ 2)
      (by positivity) hpos_ac
      fun u ↦ by rw [hessianQuadraticForm_fourWellPotential_apply, hxx, hyy]; ring
  have hposDef_M : (fourWellHessianMatrix α β q).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (fourWellHessianMatrix_isSymm α β q)
      fun x hx ↦ ?_
    set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 x
    have hu : u ≠ 0 :=
      fun h ↦ hx (funext fun i ↦ congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w i) h)
    have hpos := hposDef_Q u hu
    rw [hessianQuadraticForm_fourWellPotential_eq_dotProduct_mulVec] at hpos
    simpa [u] using hpos
  have hnondeg : TauCeti.IsNondegenerateCriticalPoint (fourWellPotential α β 0) q := by
    rw [TauCeti.isNondegenerateCriticalPoint_iff_hessianQuadraticForm_nondegenerate]
    exact ⟨(contDiff_fourWellPotential α β 0).contDiffAt.of_le (by simp), hcrit,
      QuadraticMap.nondegenerate_iff_radical_eq_bot.2
        ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).1 hposDef_Q).2⟩
  exact ⟨hcrit, hdet_eq, hdet_pos, htr_eq, htr_pos, hposDef_M, hposDef_Q, hnondeg,
    TauCeti.morseIndex_eq_zero_of_posDef hposDef_Q,
    strictLocalMin_of_fderiv_eq_zero_of_hessian_posDef (contDiff_fourWellPotential α β 0) hcrit
      hposDef_Q⟩

/-- **Lyapunov stability of the four non-axial wells** for forward trajectories on `[0, ∞)`. -/
theorem lyapunovStable_fourWellNonAxialWell {α β sx sy : ℝ} (hβ0 : 0 ≤ β) (hβα : β < 2 * α)
    (hαβ : α * β < 2) (hsx : sx ^ 2 = 1) (hsy : sy ^ 2 = 1)
    {U : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hU : U ∈ 𝓝 (fourWellNonAxialWell α β sx sy, (0 : EuclideanSpace ℝ (Fin 2)))) :
    ∀ᶠ z in 𝓝 (fourWellNonAxialWell α β sx sy, (0 : EuclideanSpace ℝ (Fin 2))),
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        γ 0 = z →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (fourWellVectorField α β 0 (γ t)) (Ici 0) t) →
        ∀ t ∈ Ici (0 : ℝ), γ t ∈ U := by
  have hmin := (fourWellNonAxialWell_properties hβ0 hβα hαβ hsx hsy).2.2.2.2.2.2.2.2.2
  have hH_min := strictLocalMin_fourWellHamiltonian_of_strictLocalMin_potential hmin
  have hH_cont : ContinuousOn (fourWellHamiltonian α β 0) univ :=
    (contDiff_fourWellHamiltonian α β 0).continuous.continuousOn
  filter_upwards [TauCeti.eventually_forall_isPreconnected_subset_of_strictLocalMin
      univ_mem hH_cont hH_min hU] with z hz γ hγ0 hγ t ht
  refine hz (γ '' Ici 0)
    (isPreconnected_Ici.image γ fun s hs ↦ (hγ s hs).continuousWithinAt)
    ⟨0, le_rfl, hγ0⟩ ?_ (mem_image_of_mem γ ht)
  rintro _ ⟨s, hs, rfl⟩; rw [← hγ0]
  exact (fourWellHamiltonian_eq_of_hasDerivWithinAt α β 0 isPreconnected_Ici hγ
    (le_rfl : (0 : ℝ) ∈ Ici 0) hs).le

/-- Complete classification of the 9 critical points in the symmetric four-well regime. -/
theorem fderiv_fourWellPotential_symm_eq_zero_iff {α β : ℝ} (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβα : β < 2 * α) (hαβ : α * β < 2) (q : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fourWellPotential α β 0) q = 0 ↔
      q = 0 ∨
        (∃ s, (s = 1 ∨ s = -1) ∧ q = fourWellAxialYSaddle s) ∨
        (∃ s, (s = 1 ∨ s = -1) ∧ q = fourWellAxialXSaddle α s) ∨
        (∃ sx sy, (sx = 1 ∨ sx = -1) ∧ (sy = 1 ∨ sy = -1) ∧
          q = fourWellNonAxialWell α β sx sy) := by
  constructor
  · intro hcrit
    rw [fderiv_fourWellPotential_eq_zero_iff] at hcrit
    have hx_eq : q 0 * (2 * q 0 ^ 2 - α + β * q 1 ^ 2) = 0 := by linarith [hcrit.1]
    have hy_eq : q 1 * (2 * q 1 ^ 2 - 1 + β * q 0 ^ 2) = 0 := by linarith [hcrit.2]
    rcases eq_or_ne (q 0) 0 with hq0 | hq0
    · rcases eq_or_ne (q 1) 0 with hq1 | hq1
      · left; ext i; fin_cases i <;> assumption
      · right; left
        have hq1sq : q 1 ^ 2 = (1 / Real.sqrt 2) ^ 2 := by
          rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
          have := (mul_eq_zero.mp hy_eq).resolve_left hq1; rw [hq0] at this; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq1sq with h | h
        · exact ⟨1, Or.inl rfl, by ext i; fin_cases i <;> simp [hq0, h]⟩
        · exact ⟨-1, Or.inr rfl, by ext i; fin_cases i <;> simp [hq0, h, neg_div]⟩
    · rcases eq_or_ne (q 1) 0 with hq1 | hq1
      · right; right; left
        have hq0sq : q 0 ^ 2 = (Real.sqrt (α / 2)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          have := (mul_eq_zero.mp hx_eq).resolve_left hq0; rw [hq1] at this; linarith
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq0sq with h | h
        · exact ⟨1, Or.inl rfl, by ext i; fin_cases i <;> simp [hq1, h]⟩
        · exact ⟨-1, Or.inr rfl, by ext i; fin_cases i <;> simp [hq1, h]⟩
      · right; right; right
        have hlin1 := (mul_eq_zero.mp hx_eq).resolve_left hq0
        have hlin2 := (mul_eq_zero.mp hy_eq).resolve_left hq1
        have h4 : 0 < 4 - β ^ 2 := sub_pos.mpr (sq_lt_four_of_fourWell_regime hβ0 hβα hαβ)
        have h4ne : 4 - β ^ 2 ≠ 0 := h4.ne'
        have hxpos : 0 < (2 * α - β) / (4 - β ^ 2) := div_pos (sub_pos.mpr hβα) h4
        have hypos : 0 < (2 - α * β) / (4 - β ^ 2) := div_pos (sub_pos.mpr hαβ) h4
        have hq0sq : q 0 ^ 2 = (Real.sqrt ((2 * α - β) / (4 - β ^ 2))) ^ 2 := by
          rw [Real.sq_sqrt hxpos.le]
          have hmul : q 0 ^ 2 * (4 - β ^ 2) = 2 * α - β := by
            calc q 0 ^ 2 * (4 - β ^ 2)
                = 2 * (2 * q 0 ^ 2 + β * q 1 ^ 2) - β * (2 * q 1 ^ 2 + β * q 0 ^ 2) := by ring
              _ = 2 * α - β := by rw [show 2 * q 0 ^ 2 + β * q 1 ^ 2 = α by linarith,
                  show 2 * q 1 ^ 2 + β * q 0 ^ 2 = 1 by linarith]; ring
          exact eq_div_of_mul_eq h4ne hmul
        have hq1sq : q 1 ^ 2 = (Real.sqrt ((2 - α * β) / (4 - β ^ 2))) ^ 2 := by
          rw [Real.sq_sqrt hypos.le]
          have hmul : q 1 ^ 2 * (4 - β ^ 2) = 2 - α * β := by
            calc q 1 ^ 2 * (4 - β ^ 2)
                = 2 * (2 * q 1 ^ 2 + β * q 0 ^ 2) - β * (2 * q 0 ^ 2 + β * q 1 ^ 2) := by ring
              _ = 2 - α * β := by rw [show 2 * q 0 ^ 2 + β * q 1 ^ 2 = α by linarith,
                  show 2 * q 1 ^ 2 + β * q 0 ^ 2 = 1 by linarith]; ring
          exact eq_div_of_mul_eq h4ne hmul
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq0sq with hx | hx <;>
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq1sq with hy | hy
        · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by ext i; fin_cases i <;> simp [hx, hy]⟩
        · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by ext i; fin_cases i <;> simp [hx, hy]⟩
        · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by ext i; fin_cases i <;> simp [hx, hy]⟩
        · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by ext i; fin_cases i <;> simp [hx, hy]⟩
  · rintro (rfl | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨sx, sy, hsx, hsy, rfl⟩)
    · exact fderiv_fourWellPotential_zero α β
    · exact (fourWellAxialYSaddle_critical_and_hessian α β
        (by rcases hs with rfl | rfl <;> norm_num)).1
    · exact (fourWellAxialXSaddle_critical_and_hessian hα.le β
        (by rcases hs with rfl | rfl <;> norm_num)).1
    · exact (fourWellNonAxialWell_properties hβ0 hβα hαβ
        (by rcases hsx with rfl | rfl <;> norm_num)
        (by rcases hsy with rfl | rfl <;> norm_num)).1

/-! ### 3. Table 1 Cases 1–8, Bifurcation, and Regime Shift -/

/-- The eight parameter triples `(α, β, δ)` of Table 1. -/
noncomputable def fourWellTableParams : Fin 8 → ℝ × ℝ × ℝ
  | 0 => (3 / 4, 1 / 4, 1 / 2)
  | 1 => (1, 1 / 4, 1 / 10)
  | 2 => (1, 1, 1 / 10)
  | 3 => (2, 1 / 10, 1 / 10)
  | 4 => (1 / 2, 3 / 4, 0)
  | 5 => (1, 2, 0)
  | 6 => (1 / 100, 1 / 100, 0)
  | 7 => (1 / 100, 1 / 100, 3 / 4)

theorem fourWellTableParams_def (k : Fin 8) :
    fourWellTableParams k = match k with
      | 0 => (3 / 4, 1 / 4, 1 / 2)
      | 1 => (1, 1 / 4, 1 / 10)
      | 2 => (1, 1, 1 / 10)
      | 3 => (2, 1 / 10, 1 / 10)
      | 4 => (1 / 2, 3 / 4, 0)
      | 5 => (1, 2, 0)
      | 6 => (1 / 100, 1 / 100, 0)
      | 7 => (1 / 100, 1 / 100, 3 / 4) := by fin_cases k <;> rfl

@[simp, grind =] theorem fourWellTableParams_zero :
    fourWellTableParams 0 = (0.75, 0.25, 0.5) := by rw [fourWellTableParams_def]; norm_num
@[simp, grind =] theorem fourWellTableParams_one :
    fourWellTableParams 1 = (1, 0.25, 0.1) := by rw [fourWellTableParams_def]; norm_num
@[simp, grind =] theorem fourWellTableParams_two :
    fourWellTableParams 2 = (1, 1, 0.1) := by rw [fourWellTableParams_def]; norm_num
@[simp, grind =] theorem fourWellTableParams_three :
    fourWellTableParams 3 = (2, 0.1, 0.1) := by rw [fourWellTableParams_def]; norm_num
@[simp, grind =] theorem fourWellTableParams_four :
    fourWellTableParams 4 = (0.5, 0.75, 0) := by rw [fourWellTableParams_def]; norm_num
@[simp, grind =] theorem fourWellTableParams_five :
    fourWellTableParams 5 = (1, 2, 0) := by rw [fourWellTableParams_def]
@[simp, grind =] theorem fourWellTableParams_six :
    fourWellTableParams 6 = (0.01, 0.01, 0) := by rw [fourWellTableParams_def]; norm_num
@[simp, grind =] theorem fourWellTableParams_seven :
    fourWellTableParams 7 = (0.01, 0.01, 0.75) := by rw [fourWellTableParams_def]; norm_num

theorem fourWellTableParams_pos_cases_one_to_four {k : Fin 8} (hk : k.val < 4) :
    0 < (fourWellTableParams k).1 ∧ 0 < (fourWellTableParams k).2.1 ∧
      0 < (fourWellTableParams k).2.2 := by fin_cases k <;> simp at hk ⊢ <;> norm_num

theorem fourWellTableParams_symm_cases_five_to_seven {k : Fin 8}
    (hk : k = 4 ∨ k = 5 ∨ k = 6) :
    0 < (fourWellTableParams k).1 ∧ 0 < (fourWellTableParams k).2.1 ∧
      (fourWellTableParams k).2.2 = 0 := by rcases hk with rfl | rfl | rfl <;> norm_num

theorem fourWellTableParams_case5_well_regime :
    let p := fourWellTableParams 4
    0 < p.1 ∧ 0 ≤ p.2.1 ∧ p.2.1 < 2 * p.1 ∧ p.1 * p.2.1 < 2 ∧ p.2.2 = 0 := by norm_num

theorem fourWellTableParams_case7_well_regime :
    let p := fourWellTableParams 6
    0 < p.1 ∧ 0 ≤ p.2.1 ∧ p.2.1 < 2 * p.1 ∧ p.1 * p.2.1 < 2 ∧ p.2.2 = 0 := by norm_num

/-- Case 6 (`α = 1, β = 2, δ = 0`) sits on the pitchfork bifurcation `β = 2α, αβ = 2`:
`V(x, y) = (x^2 + y^2 - 1 / 2)^2 - 1 / 4` has critical locus `{0} ∪ {x^2 + y^2 = 1 / 2}`. -/
theorem fourWellTableParams_case6_bifurcation (q : EuclideanSpace ℝ (Fin 2)) :
    let p := fourWellTableParams 5
    p.2.1 = 2 * p.1 ∧ p.1 * p.2.1 = 2 ∧
      fourWellPotential p.1 p.2.1 p.2.2 q = (q 0 ^ 2 + q 1 ^ 2 - 1 / 2) ^ 2 - 1 / 4 ∧
      (fderiv ℝ (fourWellPotential p.1 p.2.1 p.2.2) q = 0 ↔
        q = 0 ∨ q 0 ^ 2 + q 1 ^ 2 = 1 / 2) := by
  simp only [fourWellTableParams_five]
  refine ⟨by norm_num, by norm_num, by rw [fourWellPotential_apply]; ring, ?_⟩
  rw [fderiv_fourWellPotential_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1⟩
    by_cases hq : q 0 = 0 ∧ q 1 = 0
    · left; ext i; fin_cases i <;> [exact hq.1; exact hq.2]
    · right
      rcases not_and_or.mp hq with hx | hy
      · have h : 4 * q 0 * (q 0 ^ 2 + q 1 ^ 2 - 1 / 2) = 0 := by linarith
        linarith [(mul_eq_zero.mp h).resolve_left (mul_ne_zero four_ne_zero hx)]
      · have h : 4 * q 1 * (q 0 ^ 2 + q 1 ^ 2 - 1 / 2) = 0 := by linarith
        linarith [(mul_eq_zero.mp h).resolve_left (mul_ne_zero four_ne_zero hy)]
  · rintro (rfl | hcirc)
    · norm_num
    · constructor
      · calc 4 * q 0 ^ 3 - 2 * 1 * q 0 - 0 + 2 * 2 * q 0 * q 1 ^ 2
            = 4 * q 0 * (q 0 ^ 2 + q 1 ^ 2 - 1 / 2) := by ring
          _ = 0 := by rw [hcirc]; ring
      · calc 4 * q 1 ^ 3 - 2 * q 1 + 2 * 2 * q 0 ^ 2 * q 1
            = 4 * q 1 * (q 0 ^ 2 + q 1 ^ 2 - 1 / 2) := by ring
          _ = 0 := by rw [hcirc]; ring

private lemma cubic_strictMono_half_one {a b c d : ℝ} (ha : 1 / 2 ≤ a) (hab : a < b)
    (hc : 3 ≤ c) (hd : d ≤ 1 / 2) : c * a ^ 3 - d * a < c * b ^ 3 - d * b := by
  have hdiff : c * b ^ 3 - d * b - (c * a ^ 3 - d * a) =
      (b - a) * (c * (b ^ 2 + a * b + a ^ 2) - d) := by ring
  have hba : 0 < b - a := sub_pos.mpr hab
  have hb : 1 / 2 ≤ b := by linarith
  have hquad : 3 / 4 ≤ b ^ 2 + a * b + a ^ 2 := by nlinarith only [ha, hb]
  have hpos : 0 < c * (b ^ 2 + a * b + a ^ 2) - d := by nlinarith only [hc, hd, hquad]
  linarith [mul_pos hba hpos]

private lemma case8_critical_box {q : EuclideanSpace ℝ (Fin 2)}
    (hcrit : fderiv ℝ (fourWellPotential (1 / 100) (1 / 100) (3 / 4)) q = 0) :
    1 / 2 < q 0 ∧ q 0 < 1 := by
  rw [fderiv_fourWellPotential_eq_zero_iff] at hcrit
  rcases hcrit with ⟨h0, h1⟩
  have hy2 : q 1 ^ 2 ≤ 1 / 2 := by
    have hy_fac : q 1 * (4 * q 1 ^ 2 - 2 + 2 * (1 / 100) * q 0 ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hy_fac with hy0 | hy1
    · rw [hy0]; norm_num
    · nlinarith only [hy1, sq_nonneg (q 0)]
  refine ⟨?_, ?_⟩
  · by_contra! hle
    rcases le_or_gt (q 0) (-1 / 2) with hneg | hmid
    · have h1' : q 0 * (4 * q 0 ^ 2 - 1 / 50) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith only [hneg])
      have hc : (1 / 50 : ℝ) * q 0 * q 1 ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith)) (sq_nonneg _)
      linarith
    · rcases le_or_gt (q 0) 0 with hnonpos | hpos
      · have h1' : 4 * q 0 ^ 3 ≤ 0 := by nlinarith only [hnonpos, sq_nonneg (q 0)]
        have hc : (1 / 50 : ℝ) * q 0 * q 1 ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hnonpos) (sq_nonneg _)
        linarith
      · have h1' : 4 * q 0 ^ 3 ≤ 4 * (1 / 2 : ℝ) ^ 3 := by
          nlinarith only [hpos, hle, sq_nonneg (q 0)]
        have hc : (1 / 50 : ℝ) * q 0 * q 1 ^ 2 ≤ (1 / 50 : ℝ) * (1 / 2) * (1 / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hle (by norm_num)) hy2 (sq_nonneg _) (by positivity)
        linarith
  · by_contra! hge
    have hq_prod : 1 * (4 - 1 / 50) ≤ q 0 * (4 * q 0 ^ 2 - 1 / 50) := by nlinarith only [hge]
    have hc : 0 ≤ (1 / 50 : ℝ) * q 0 * q 1 ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
    linarith

private lemma case8_unique_branches :
    (∃! q, q 1 = 0 ∧ fderiv ℝ (fourWellPotential (1 / 100) (1 / 100) (3 / 4)) q = 0) ∧
      (∃! q, 0 < q 1 ∧ fderiv ℝ (fourWellPotential (1 / 100) (1 / 100) (3 / 4)) q = 0) ∧
      (∃! q, q 1 < 0 ∧ fderiv ℝ (fourWellPotential (1 / 100) (1 / 100) (3 / 4)) q = 0) := by
  have huniq0 : ∃! q, q 1 = 0 ∧
      fderiv ℝ (fourWellPotential (1 / 100) (1 / 100) (3 / 4)) q = 0 := by
    let f : ℝ → ℝ := fun x ↦ 4 * x ^ 3 - (1 / 50) * x - 3 / 4
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by fun_prop : Continuous f).continuousOn
      (⟨by dsimp [f]; norm_num, by dsimp [f]; norm_num⟩ : (0 : ℝ) ∈ Icc (f (1 / 2)) (f 1))
    refine ⟨WithLp.toLp 2 ![x₀, 0], ⟨rfl, ?_⟩, fun q ⟨hq1, hcrit⟩ ↦ ?_⟩
    · rw [fderiv_fourWellPotential_eq_zero_iff]; dsimp [f] at hx₀_eq
      exact ⟨by simp; linarith, by simp⟩
    · have hqbox := case8_critical_box hcrit
      rw [fderiv_fourWellPotential_eq_zero_iff] at hcrit
      have hfq : f (q 0) = 0 := by dsimp [f]; rw [hq1] at hcrit; linarith [hcrit.1]
      have hx_eq : q 0 = x₀ := by
        rcases lt_trichotomy (q 0) x₀ with hlt | heq | hgt
        · exfalso
          have h := cubic_strictMono_half_one hqbox.1.le hlt (by norm_num : (3 : ℝ) ≤ 4)
            (by norm_num : (1 / 50 : ℝ) ≤ 1 / 2)
          dsimp [f] at hfq hx₀_eq; linarith
        · exact heq
        · exfalso
          have h := cubic_strictMono_half_one hx₀_mem.1 hgt (by norm_num : (3 : ℝ) ≤ 4)
            (by norm_num : (1 / 50 : ℝ) ≤ 1 / 2)
          dsimp [f] at hfq hx₀_eq; linarith
      ext i; fin_cases i <;> assumption
  have hy_pos : ∃! q, 0 < q 1 ∧
      fderiv ℝ (fourWellPotential (1 / 100) (1 / 100) (3 / 4)) q = 0 := by
    let g : ℝ → ℝ := fun x ↦ (4 - 1 / 10000) * x ^ 3 - (1 / 100) * x - 3 / 4
    obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by fun_prop : Continuous g).continuousOn
      (⟨by dsimp [g]; norm_num, by dsimp [g]; norm_num⟩ : (0 : ℝ) ∈ Icc (g (1 / 2)) (g 1))
    have hy1_pos : 0 < 1 / 2 - x₁ ^ 2 / 200 := by
      have : x₁ ^ 2 ≤ 1 := by nlinarith only [hx₁_mem.1, hx₁_mem.2]
      linarith
    set y₁ : ℝ := Real.sqrt (1 / 2 - x₁ ^ 2 / 200)
    have hy1_sq : y₁ ^ 2 = 1 / 2 - x₁ ^ 2 / 200 := Real.sq_sqrt hy1_pos.le
    refine ⟨WithLp.toLp 2 ![x₁, y₁], ⟨Real.sqrt_pos.mpr hy1_pos, ?_⟩, fun q ⟨hq1_pos, hcrit⟩ ↦ ?_⟩
    · rw [fderiv_fourWellPotential_eq_zero_iff]; dsimp [g] at hx₁_eq
      refine ⟨?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hy1_sq]; linarith
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hfac : 4 * y₁ ^ 3 - 2 * y₁ + 2 * (1 / 100) * x₁ ^ 2 * y₁ =
            4 * y₁ * (y₁ ^ 2 - (1 / 2 - x₁ ^ 2 / 200)) := by ring
        rw [hfac, hy1_sq, sub_self, mul_zero]
    · have hqbox := case8_critical_box hcrit
      rw [fderiv_fourWellPotential_eq_zero_iff] at hcrit
      have hqy_sq : q 1 ^ 2 = 1 / 2 - q 0 ^ 2 / 200 := by
        have hfac : 4 * q 1 * (q 1 ^ 2 - (1 / 2 - q 0 ^ 2 / 200)) = 0 := by linarith [hcrit.2]
        linarith [(mul_eq_zero.mp hfac).resolve_left (mul_ne_zero four_ne_zero hq1_pos.ne')]
      have hgq : g (q 0) = 0 := by
        dsimp [g]; have h0 := hcrit.1; rw [hqy_sq] at h0; linarith
      have hx_eq : q 0 = x₁ := by
        rcases lt_trichotomy (q 0) x₁ with hlt | heq | hgt
        · exfalso
          have h := cubic_strictMono_half_one hqbox.1.le hlt
            (by norm_num : (3 : ℝ) ≤ 4 - 1 / 10000) (by norm_num : (1 / 100 : ℝ) ≤ 1 / 2)
          dsimp [g] at hgq hx₁_eq; linarith
        · exact heq
        · exfalso
          have h := cubic_strictMono_half_one hx₁_mem.1 hgt
            (by norm_num : (3 : ℝ) ≤ 4 - 1 / 10000) (by norm_num : (1 / 100 : ℝ) ≤ 1 / 2)
          dsimp [g] at hgq hx₁_eq; linarith
      have hy_eq : q 1 = y₁ := by
        have hsq : q 1 ^ 2 = y₁ ^ 2 := by rw [hqy_sq, hy1_sq, hx_eq]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact h
        · exfalso; linarith [Real.sqrt_pos.mpr hy1_pos]
      ext i; fin_cases i <;> [exact hx_eq; exact hy_eq]
  have hy_neg : ∃! q, q 1 < 0 ∧
      fderiv ℝ (fourWellPotential (1 / 100) (1 / 100) (3 / 4)) q = 0 := by
    obtain ⟨q₀, ⟨hq₀_pos, hq₀_crit⟩, hq₀_uniq⟩ := hy_pos
    let refl : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun q ↦ WithLp.toLp 2 ![q 0, -q 1]
    have hrefl : ∀ q, fderiv ℝ (fourWellPotential (1 / 100) (1 / 100) (3 / 4)) (refl q) = 0 ↔
        fderiv ℝ (fourWellPotential (1 / 100) (1 / 100) (3 / 4)) q = 0 := fun q ↦ by
      rw [fderiv_fourWellPotential_eq_zero_iff, fderiv_fourWellPotential_eq_zero_iff]
      simp only [refl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith
    refine ⟨refl q₀, ⟨by simpa [refl] using hq₀_pos, (hrefl q₀).2 hq₀_crit⟩,
      fun q ⟨hq_neg, hq_crit⟩ ↦ ?_⟩
    have hq_refl := hq₀_uniq (refl q) ⟨by simpa [refl] using hq_neg, (hrefl q).2 hq_crit⟩
    rw [← hq_refl]; ext i; fin_cases i <;> simp [refl]
  exact ⟨huniq0, hy_pos, hy_neg⟩

/-- **Case 8 regime shift** (`α = 0.01, β = 0.01, δ = 0.75 > 0`): every critical point satisfies
`1 / 2 < q 0 < 1` (none in `q 0 ≤ 1 / 2`), and there are exactly three critical points: one
index-1 saddle on `y = 0` and two strict local minima in `y > 0` and `y < 0`. -/
theorem fourWellTableParams_case8_doubleWell_regime :
    let p := fourWellTableParams 7
    (∀ q, fderiv ℝ (fourWellPotential p.1 p.2.1 p.2.2) q = 0 → 1 / 2 < q 0 ∧ q 0 < 1) ∧
      (∃! q, q 1 = 0 ∧ fderiv ℝ (fourWellPotential p.1 p.2.1 p.2.2) q = 0) ∧
      (∃! q, 0 < q 1 ∧ fderiv ℝ (fourWellPotential p.1 p.2.1 p.2.2) q = 0) ∧
      (∃! q, q 1 < 0 ∧ fderiv ℝ (fourWellPotential p.1 p.2.1 p.2.2) q = 0) ∧
      (∀ q, q 1 = 0 → fderiv ℝ (fourWellPotential p.1 p.2.1 p.2.2) q = 0 →
        TauCeti.morseIndex (fourWellPotential p.1 p.2.1 p.2.2) q = 1) ∧
      (∀ q, q 1 ≠ 0 → fderiv ℝ (fourWellPotential p.1 p.2.1 p.2.2) q = 0 →
        (TauCeti.hessianQuadraticForm (fourWellPotential p.1 p.2.1 p.2.2) q).PosDef ∧
          TauCeti.morseIndex (fourWellPotential p.1 p.2.1 p.2.2) q = 0 ∧
          ∀ᶠ q' in 𝓝[≠] q,
            fourWellPotential p.1 p.2.1 p.2.2 q < fourWellPotential p.1 p.2.1 p.2.2 q') := by
  have hp : fourWellTableParams 7 = (1 / 100, 1 / 100, 3 / 4) := by rw [fourWellTableParams_def]
  rw [hp]; dsimp only
  refine ⟨fun _ h ↦ case8_critical_box h, case8_unique_branches.1, case8_unique_branches.2.1,
    case8_unique_branches.2.2, ?_, ?_⟩
  · intro q hq1 hcrit
    have hqbox := case8_critical_box hcrit
    have ha : 0 < 12 * q 0 ^ 2 - 1 / 50 := by nlinarith only [hqbox.1]
    have hb : -2 + 1 / 50 * q 0 ^ 2 < 0 := by nlinarith only [hqbox.1, hqbox.2]
    exact (isNondegenerate_morseIndex_one_of_diag (contDiff_fourWellPotential _ _ _) hcrit
      (mul_neg_of_pos_of_neg ha hb) fun u ↦ by
        rw [hessianQuadraticForm_fourWellPotential_apply, hq1]; ring).2
  · intro q hq1 hcrit
    have hqbox := case8_critical_box hcrit
    have hcrit' := hcrit
    rw [fderiv_fourWellPotential_eq_zero_iff] at hcrit'
    have hqy_sq : q 1 ^ 2 = 1 / 2 - q 0 ^ 2 / 200 := by
      have hfac : 4 * q 1 * (q 1 ^ 2 - (1 / 2 - q 0 ^ 2 / 200)) = 0 := by linarith [hcrit'.2]
      linarith [(mul_eq_zero.mp hfac).resolve_left (mul_ne_zero four_ne_zero hq1)]
    have hq0_sq1 : q 0 ^ 2 < 1 := by nlinarith only [hqbox.1, hqbox.2]
    have hqy_lb : 99 / 200 < q 1 ^ 2 := by linarith
    set A : ℝ := 12 * q 0 ^ 2 - 1 / 50 + (1 / 50) * q 1 ^ 2
    set B : ℝ := (1 / 25) * q 0 * q 1
    set C : ℝ := 12 * q 1 ^ 2 - 2 + (1 / 50) * q 0 ^ 2
    have hA2 : 2 < A := by
      have hq0_lb : 1 / 4 < q 0 ^ 2 := by nlinarith only [hqbox.1]
      dsimp [A]; linarith [sq_nonneg (q 1)]
    have hC_eq : C = 8 * q 1 ^ 2 := by dsimp [C]; linarith
    have hB2 : B ^ 2 ≤ (1 / 625) * q 1 ^ 2 := by
      have h : B ^ 2 = (1 / 625) * q 0 ^ 2 * q 1 ^ 2 := by dsimp [B]; ring
      rw [h]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hq0_sq1.le)
        (sq_nonneg _)
    have hAC_B : 0 < A * C - B ^ 2 := by
      have hq1_pos : 0 < q 1 ^ 2 := by linarith
      have hAC : 16 * q 1 ^ 2 < A * C := by rw [hC_eq]; nlinarith only [hA2, hq1_pos]
      linarith
    have hposDef : (TauCeti.hessianQuadraticForm
        (fourWellPotential (1 / 100) (1 / 100) (3 / 4)) q).PosDef :=
      posDef_quadratic_fin_two (by linarith) hAC_B fun u ↦ by
        rw [hessianQuadraticForm_fourWellPotential_apply]; dsimp [A, B, C]; ring
    exact ⟨hposDef, TauCeti.morseIndex_eq_zero_of_posDef hposDef,
      strictLocalMin_of_fderiv_eq_zero_of_hessian_posDef (contDiff_fourWellPotential _ _ _)
        hcrit hposDef⟩

/-- All eight cases of Table 1 admit unique global forward solutions
with energy conservation on `[0, ∞)` for every initial condition. -/
theorem existsUnique_globalForward_fourWellTable (k : Fin 8)
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    let p := fourWellTableParams k
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      γ 0 = z₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        fourWellHamiltonian p.1 p.2.1 p.2.2 (γ t) = fourWellHamiltonian p.1 p.2.1 p.2.2 z₀ ∧
          HasDerivAt γ (fourWellVectorField p.1 p.2.1 p.2.2 (γ t)) t) ∧
      ∀ η : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        η 0 = z₀ →
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt η (fourWellVectorField p.1 p.2.1 p.2.2 (η t)) (Ici 0) t) →
        EqOn η γ (Ici 0) := by
  have hβ : 0 ≤ (fourWellTableParams k).2.1 := by fin_cases k <;> simp <;> norm_num
  exact existsUnique_globalForward_fourWell hβ z₀

end Papers.arxiv_2407_18831
