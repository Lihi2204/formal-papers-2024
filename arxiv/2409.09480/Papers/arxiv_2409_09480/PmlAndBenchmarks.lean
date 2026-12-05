module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Liu, Fukai Chen, Junqing Chen,
   Lingyun Qiu, Zuoqiang Shi, "Neumann Series-based Neural Operator for Solving Inverse Medium
   Problem", arXiv:2409.09480 (v1), https://arxiv.org/abs/2409.09480v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09480.AdjointTheorem

import Mathlib.Topology.Order.Basic

/-!
# Perfectly Matched Layer Stretching Functions and Non-Degenerate Domain Witness

Formalization of Appendix B (`\section{Implementation for forward problem}`,
eq. `\eqref{PML_eq}`) of `arXiv:2409.09480v1` together with a concrete non-degenerate
intended-domain witness on the two-dimensional unit square `Ω = (0, 1) × (0, 1)`:
1. **PML Coordinate Stretching (`pmlStretch`)**: Complex coordinate stretching `e_x(x)` and `e_y(y)`
   with thickness `L_PML > 0` (set to `0.05` in the paper), proving interior identity `e_x = 1` on
   `(0, 1]`, unit real part `Re(e_x(x)) = 1`, non-vanishing `e_x(x) ≠ 0`, continuity across the
   interfaces `x = 0` and `x = 1` on `(-L_PML, 1 + L_PML)`, and interior reduction of the PML
   coefficients `e_y / e_x`, `e_x / e_y`, and `e_x e_y k^2 (1 + q)`.
2. **Joint Non-Vacuity on `Ω = (0, 1) × (0, 1)`**: Construction of an explicit non-zero real
   scatterer `q_0 ≠ 0`, non-zero incident plane wave `u^i_0 ≠ 0`, and non-zero receiver operator
   `T_0 ≠ 0` on `Ω = (0, 1) × (0, 1)` simultaneously satisfying Lippmann–Schwinger invertibility,
   weak-scattering Neumann series convergence, Theorem A.1 (`S(q_0)† = conjOp (S(q_0))`), and
   Algorithm 1 Fréchet differentiability.

## Main declarations

* `Papers.arxiv_2409_09480.pmlStretch`: PML complex stretching function `e_x(x)` (Appendix B,
  eq. `\eqref{PML_eq}`).
* `Papers.arxiv_2409_09480.pmlStretch_eq_one_of_mem_Ioc`, `re_pmlStretch`, `pmlStretch_ne_zero`,
  `continuousOn_pmlStretch`: interior reduction, non-vanishing, and interface continuity of `e_x`.
* `Papers.arxiv_2409_09480.pmlCoeffX`, `pmlCoeffY`, `pmlCoeffMass`: anisotropic PML Helmholtz
  coefficients `e_y / e_x`, `e_x / e_y`, and `e_x e_y k^2 (1 + q)`.
* `Papers.arxiv_2409_09480.unitSquare`, `unitSquareMeasure`: canonical two-dimensional physical
  domain `Ω = (0, 1) × (0, 1)` with finite non-zero Lebesgue measure.
* `Papers.arxiv_2409_09480.exists_nondegenerate_scattering_model`: joint non-vacuity witness
  inhabiting weak-scattering Neumann convergence, Theorem A.1, and Algorithm 1 on `Ω`.

## Source correspondence

* `main.tex` (`arXiv:2409.09480v1`):
  - Appendix B (`\section{Implementation for forward problem}`),
    eq. `\eqref{PML_eq}` and Fig. `\ref{PML}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology
open scoped ENNReal NNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2409_09480

/-! ### 1. Perfectly Matched Layer (PML) Stretching Functions (`eq. \eqref{PML_eq}`) -/

section PML

/-- Perfectly Matched Layer (PML) complex coordinate stretching function
`e_x(x)` on `(-L_PML, 1 + L_PML)` (Appendix B, eq. `\eqref{PML_eq}`):
- `1 - i k (x / L_PML)^2` on `(-L_PML, 0]`,
- `1` on `(0, 1]`,
- `1 - i k ((x - 1) / L_PML)^2` on `(1, 1 + L_PML)`. -/
@[expose] def pmlStretch (k L_PML x : ℝ) : ℂ :=
  if -L_PML < x ∧ x ≤ 0 then
    1 - Complex.I * (k : ℂ) * ((x / L_PML : ℝ) : ℂ) ^ 2
  else if 0 < x ∧ x ≤ 1 then
    1
  else if 1 < x ∧ x < 1 + L_PML then
    1 - Complex.I * (k : ℂ) * (((x - 1) / L_PML : ℝ) : ℂ) ^ 2
  else
    1

/-- Inside the physical domain `(0, 1]`, the PML stretching function equals `1`. -/
theorem pmlStretch_eq_one_of_mem_Ioc {k L_PML x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    pmlStretch k L_PML x = 1 := by
  have hnot1 : ¬(-L_PML < x ∧ x ≤ 0) := fun h ↦ not_lt_of_ge h.2 hx.1
  have h2 : 0 < x ∧ x ≤ 1 := hx
  simp [pmlStretch, hnot1, h2]

/-- At the left physical interface `x = 0` (`L_PML > 0`), `pmlStretch k L_PML 0 = 1`. -/
@[simp, grind =]
theorem pmlStretch_zero {k L_PML : ℝ} (hL : 0 < L_PML) : pmlStretch k L_PML 0 = 1 := by
  have h1 : -L_PML < (0 : ℝ) ∧ (0 : ℝ) ≤ 0 := ⟨neg_lt_zero.mpr hL, le_rfl⟩
  simp [pmlStretch, h1]

/-- At the right physical interface `x = 1`, `pmlStretch k L_PML 1 = 1`. -/
@[simp, grind =]
theorem pmlStretch_one (k L_PML : ℝ) : pmlStretch k L_PML 1 = 1 := by
  have hnot1 : ¬(-L_PML < (1 : ℝ) ∧ (1 : ℝ) ≤ 0) := fun h ↦ by linarith [h.2]
  have h2 : (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 := ⟨zero_lt_one, le_rfl⟩
  simp [pmlStretch, hnot1, h2]

/-- The real part of `pmlStretch k L_PML x` is identically `1` everywhere. -/
@[simp, grind =]
theorem re_pmlStretch (k L_PML x : ℝ) : (pmlStretch k L_PML x).re = 1 := by
  unfold pmlStretch
  split_ifs
  · simp [Complex.mul_re, sq]
  · simp
  · simp [Complex.mul_re, sq]
  · simp

/-- The PML stretching function `pmlStretch k L_PML x` never vanishes. -/
theorem pmlStretch_ne_zero (k L_PML x : ℝ) : pmlStretch k L_PML x ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [re_pmlStretch] at hre

/-- Continuity of `pmlStretch k L_PML` across the interior interfaces `x = 0` and `x = 1` on the
entire computational interval `(-L_PML, 1 + L_PML)`. -/
theorem continuousOn_pmlStretch (k L_PML : ℝ) :
    ContinuousOn (pmlStretch k L_PML) (Set.Ioo (-L_PML) (1 + L_PML)) := by
  let fL : ℝ → ℂ := fun x ↦ 1 - Complex.I * (k : ℂ) * ((x / L_PML : ℝ) : ℂ) ^ 2
  let fM : ℝ → ℂ := fun _ ↦ 1
  let fR : ℝ → ℂ := fun x ↦ 1 - Complex.I * (k : ℂ) * (((x - 1) / L_PML : ℝ) : ℂ) ^ 2
  have hfL : Continuous fL := by fun_prop
  have hfM : Continuous fM := continuous_const
  have hfR : Continuous fR := by fun_prop
  let g₁ : ℝ → ℂ := fun x ↦ if x ≤ 0 then fL x else fM x
  have hg₁ : Continuous g₁ :=
    hfL.if_le hfM continuous_id continuous_const (by simp [fL, fM])
  let g : ℝ → ℂ := fun x ↦ if x ≤ 1 then g₁ x else fR x
  have hg : Continuous g :=
    hg₁.if_le hfR continuous_id continuous_const (by simp [g₁, fM, fR])
  refine hg.continuousOn.congr fun x hx ↦ ?_
  rcases le_or_gt x 0 with hx0 | hx0
  · have hcond1 : -L_PML < x ∧ x ≤ 0 := ⟨hx.1, hx0⟩
    simp [pmlStretch, g, g₁, fL, hcond1, show x ≤ 1 by linarith]
  · rcases le_or_gt x 1 with hx1 | hx1
    · have h1 : pmlStretch k L_PML x = 1 := pmlStretch_eq_one_of_mem_Ioc ⟨hx0, hx1⟩
      simp [h1, g, g₁, fM, not_le.mpr hx0, hx1]
    · have hnot1 : ¬(-L_PML < x ∧ x ≤ 0) := fun h ↦ by linarith [h.2, hx0]
      have hcond3 : 1 < x ∧ x < 1 + L_PML := ⟨hx1, hx.2⟩
      simp [pmlStretch, g, fR, hnot1, hcond3, not_le.mpr hx1]

/-- Horizontal PML anisotropy coefficient `e_y(y) / e_x(x)` in eq. `\eqref{PML_eq}`. -/
@[expose] def pmlCoeffX (k L_PML x y : ℝ) : ℂ :=
  pmlStretch k L_PML y / pmlStretch k L_PML x

/-- Vertical PML anisotropy coefficient `e_x(x) / e_y(y)` in eq. `\eqref{PML_eq}`. -/
@[expose] def pmlCoeffY (k L_PML x y : ℝ) : ℂ :=
  pmlStretch k L_PML x / pmlStretch k L_PML y

/-- PML mass coefficient `e_x(x) e_y(y) k^2 (1 + q)` in eq. `\eqref{PML_eq}`. -/
@[expose] def pmlCoeffMass (k L_PML x y : ℝ) (q : ℂ) : ℂ :=
  pmlStretch k L_PML x * pmlStretch k L_PML y * (k : ℂ) ^ 2 * (1 + q)

/-- Inside the physical domain `(0, 1] × (0, 1]`, eq. `\eqref{PML_eq}` reduces to the standard
Helmholtz coefficients `e_y / e_x = 1`, `e_x / e_y = 1`, and `e_x e_y k^2 (1 + q) = k^2 (1 + q)`. -/
theorem pmlCoeff_interior {k L_PML x y : ℝ}
    (hx : x ∈ Set.Ioc 0 1) (hy : y ∈ Set.Ioc 0 1) (q : ℂ) :
    pmlCoeffX k L_PML x y = 1 ∧
      pmlCoeffY k L_PML x y = 1 ∧
      pmlCoeffMass k L_PML x y q = (k : ℂ) ^ 2 * (1 + q) := by
  simp [pmlCoeffX, pmlCoeffY, pmlCoeffMass,
    pmlStretch_eq_one_of_mem_Ioc hx, pmlStretch_eq_one_of_mem_Ioc hy]

end PML

/-! ### 2. Non-Degenerate Intended-Domain Witness on `Ω = (0, 1) × (0, 1)` -/

section NonVacuityWitness

/-- Two-dimensional unit-square physical domain `Ω = (0, 1) × (0, 1) ⊆ ℝ²`. -/
@[expose] def unitSquare : Set E2 :=
  {x : E2 | x 0 ∈ Set.Ioo 0 1 ∧ x 1 ∈ Set.Ioo 0 1}

/-- Lebesgue measure restricted to the unit-square physical domain `Ω = (0, 1) × (0, 1)`. -/
def unitSquareMeasure : Measure E2 :=
  volume.restrict unitSquare

theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  (measurableSet_Ioo.preimage (by fun_prop : Continuous fun x : E2 ↦ x 0).measurable).inter
    (measurableSet_Ioo.preimage (by fun_prop : Continuous fun x : E2 ↦ x 1).measurable)

theorem unitSquare_subset_closedBall : unitSquare ⊆ Metric.closedBall (0 : E2) 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0 : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1.1], le_of_lt hx.1.2⟩
  have h1 : |x 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2.1], le_of_lt hx.2.2⟩
  have hnorm : ‖x‖ ≤ |x 0| + |x 1| := by
    rw [EuclideanSpace.norm_eq]
    calc √(∑ i : Fin 2, ‖x i‖ ^ 2)
        = √(|x 0| ^ 2 + |x 1| ^ 2) := by
          simp [Fin.sum_univ_two, Real.norm_eq_abs]
      _ ≤ √((|x 0| + |x 1|) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
      _ = |x 0| + |x 1| := Real.sqrt_sq (by positivity)
  linarith

instance instIsFiniteMeasureUnitSquare : IsFiniteMeasure unitSquareMeasure := by
  refine ⟨?_⟩
  rw [unitSquareMeasure, Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono unitSquare_subset_closedBall) measure_closedBall_lt_top

theorem unitSquareMeasure_ne_zero : unitSquareMeasure Set.univ ≠ 0 := by
  rw [unitSquareMeasure, Measure.restrict_apply_univ]
  have hopen : IsOpen unitSquare :=
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : E2 ↦ x 0)).inter
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : E2 ↦ x 1))
  have hne : unitSquare.Nonempty := by
    refine ⟨!₂[1 / 2, 1 / 2], ?_⟩
    simp [unitSquare]
    norm_num
  exact (hopen.measure_pos volume hne).ne'

/-- **Joint Non-Vacuity Witness**: On the physical unit-square domain `Ω = (0, 1) × (0, 1)` with
wavenumber `k = 1`, for any bounded Helmholtz operator `Shat : H2 unitSquareMeasure →L[ℂ]
H2 unitSquareMeasure` satisfying `‖Shat‖ ≤ C₁` and `Shat† = conjOp Shat`, there exist a
non-zero real scatterer `q₀ ≠ 0`, a non-zero incident plane wave `u^i₀ ≠ 0`, and a non-zero
receiver operator `T₀ ≠ 0` simultaneously satisfying:
1. Lippmann–Schwinger invertibility (`IsLippmannSchwingerInvertible Shat (ofRealLInf q₀)`),
2. Geometric Neumann series convergence `U^{(L)} → S(q₀)(q₀ u^i₀)`,
3. Theorem A.1 conjugate-adjoint symmetry `(scatteringOp Shat (ofRealLInf q₀))† = conjOp (...)`,
4. Algorithm 1 Fréchet differentiability of the data misfit functional at `q₀`. -/
theorem exists_nondegenerate_scattering_model
    (Shat : H2 unitSquareMeasure →L[ℂ] H2 unitSquareMeasure)
    (hShat : Shat† = conjOp Shat) {C₁ : ℝ} (hC₁ : ‖Shat‖ ≤ C₁) :
    ∃ (q₀ : LInfReal unitSquareMeasure) (uᵢ₀ : H2 unitSquareMeasure)
      (T₀ : H2 unitSquareMeasure →L[ℂ] EuclideanSpace ℂ (Fin 1))
      (d₀ : EuclideanSpace ℂ (Fin 1)),
      q₀ ≠ 0 ∧
      uᵢ₀ ≠ 0 ∧
      T₀ ≠ 0 ∧
      IsLippmannSchwingerInvertible Shat (ofRealLInf q₀) ∧
      Tendsto (fun L ↦ neumannPartialSum Shat (ofRealLInf q₀) uᵢ₀ L) atTop
        (𝓝 (scatteringOp Shat (ofRealLInf q₀) (mulOp (ofRealLInf q₀) uᵢ₀))) ∧
      (scatteringOp Shat (ofRealLInf q₀))† = conjOp (scatteringOp Shat (ofRealLInf q₀)) ∧
      HasFDerivAt (singleSourceMisfit Shat T₀ uᵢ₀ d₀)
        (LInfRealPairingCLM (integrable_adjointStateGradientFn Shat T₀ q₀ uᵢ₀ d₀)) q₀ := by
  let C : ℝ := max C₁ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₁ 1)
  let c_q : ℝ := 1 / (4 * C)
  have hcq_pos : 0 < c_q := by positivity
  let q₀ : LInfReal unitSquareMeasure := (memLp_const c_q).toLp (fun _ ↦ c_q)
  let dir : E2 := !₂[1, 0]
  have hu_mem : MemLp (incidentPlaneWave 1 dir) 2 unitSquareMeasure := by
    refine MemLp.of_bound ?_ 1 (Filter.Eventually.of_forall fun x ↦ ?_)
    · have heq : incidentPlaneWave 1 dir =
          fun x ↦ Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (@inner ℝ E2 _ dir x : ℂ)) :=
        funext fun x ↦ incidentPlaneWave_def 1 dir x
      rw [heq]
      fun_prop
    · simp [incidentPlaneWave_def, Complex.norm_exp]
  let uᵢ₀ : H2 unitSquareMeasure := hu_mem.toLp (incidentPlaneWave 1 dir)
  let T₀ : H2 unitSquareMeasure →L[ℂ] EuclideanSpace ℂ (Fin 1) :=
    (innerSL ℂ uᵢ₀).smulRight (PiLp.single 2 (0 : Fin 1) (1 : ℂ))
  have hq_ne : q₀ ≠ 0 := by
    intro h0
    have hae : (q₀ : E2 → ℝ) =ᵐ[unitSquareMeasure] (0 : E2 → ℝ) := by
      rw [h0]
      exact Lp.coeFn_zero ℝ ⊤ unitSquareMeasure
    have hae2 := (memLp_const c_q).coeFn_toLp.symm.trans hae
    have hzero_set : unitSquareMeasure {x : E2 | c_q ≠ 0} = 0 := hae2
    have huniv : {x : E2 | c_q ≠ 0} = Set.univ := Set.eq_univ_of_forall fun _ ↦ hcq_pos.ne'
    rw [huniv] at hzero_set
    exact unitSquareMeasure_ne_zero hzero_set
  have hu_ne : uᵢ₀ ≠ 0 := by
    intro h0
    have hae : (uᵢ₀ : E2 → ℂ) =ᵐ[unitSquareMeasure] (0 : E2 → ℂ) := by
      rw [h0]
      exact Lp.coeFn_zero ℂ 2 unitSquareMeasure
    have hae2 := hu_mem.coeFn_toLp.symm.trans hae
    have hzero_set : unitSquareMeasure {x | incidentPlaneWave 1 dir x ≠ 0} = 0 := hae2
    have huniv : {x : E2 | incidentPlaneWave 1 dir x ≠ 0} = Set.univ := by
      ext x
      simp [incidentPlaneWave_def, Complex.exp_ne_zero]
    rw [huniv] at hzero_set
    exact unitSquareMeasure_ne_zero hzero_set
  have hT_ne : T₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun L ↦ L uᵢ₀ 0) h0
    simp only [T₀, zero_apply, PiLp.zero_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.smul_apply, PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one,
      innerSL_apply_apply] at hval
    exact hu_ne (inner_self_eq_zero.mp hval)
  have hq_norm : ‖ofRealLInf q₀‖ < 1 / (2 * C) := by
    rw [norm_ofRealLInf]
    have hle : ‖q₀‖ ≤ c_q := by
      simpa using Lp.norm_le_of_ae_bound (f := q₀) (le_of_lt hcq_pos) (by
        filter_upwards [(memLp_const c_q).coeFn_toLp] with x hx
        rw [hx, Real.norm_eq_abs, abs_of_pos hcq_pos])
    calc ‖q₀‖ ≤ 1 / (4 * C) := hle
      _ < 1 / (2 * C) := by
          apply div_lt_div_of_pos_left zero_lt_one (by positivity)
          linarith
  have hShat_C : ‖Shat‖ ≤ C := le_trans hC₁ (le_max_left C₁ 1)
  have hlt : ‖Shat ∘L mulOp (ofRealLInf q₀)‖ < 1 :=
    (opNorm_Shat_comp_mulOp_lt_half hC_pos hShat_C hq_norm).trans (by norm_num)
  have hinv : IsLippmannSchwingerInvertible Shat (ofRealLInf q₀) :=
    isLippmannSchwingerInvertible_of_weak_scattering hC_pos hShat_C hq_norm
  refine ⟨q₀, uᵢ₀, T₀, 0, hq_ne, hu_ne, hT_ne, hinv,
    tendsto_neumannPartialSum uᵢ₀ hlt,
    scatteringOp_adjoint hShat hinv,
    hasFDerivAt_singleSourceMisfit hShat T₀ hinv uᵢ₀ 0⟩

end NonVacuityWitness

end Papers.arxiv_2409_09480
