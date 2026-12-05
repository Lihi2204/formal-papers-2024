module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, M. Paul Laiu, Martin
   Frank, Cory D. Hauck, "Structure-preserving neural networks for the regularized entropy-based
   closure of the Boltzmann moment system", arXiv:2404.14312 (v1),
   https://arxiv.org/abs/2404.14312v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Core Definitions for Partially Regularized Entropy-Based Moment Closures

This module introduces the basic Euclidean moment operators, kinetic entropy densities, realizable
sets, primal/dual optimization functionals, reduced dual functionals, and canonical velocity
measure spaces for the partially regularized Maxwell–Boltzmann moment closure.

## Main declarations

- `headCoord`, `frunc`, `consVec`, `normalizeVec`: decomposition, fruncation, reconstruction, and
  normalization operators on `EuclideanSpace ℝ (Fin (n + 1))`.
- `mbEntropy`, `mbDual`: Maxwell–Boltzmann kinetic entropy density `η(x) = x log x - x` and its
  Legendre dual `η_*(z) = exp z`, together with the Fenchel–Young inequality.
- `momentVec`, `realizableSet`, `normRealizableSet`, `reducedRealizableSet`: moment integrals and
  realizable sets `R`, `\overline{R}`, `\widetilde{R}`.
- `primalObj`, `dualObj`, `thetaMap`, `reducedDualObj`, `psiMap`: primal, dual, and reduced
  partially regularized optimization objectives and formal moment reconstruction map.
- `multiplierBall`: Euclidean open ball `B_M` in multiplier space.
- `unitSphere3`, `sphereMeasure3`, `slabMeasure`: canonical 3D spherical and 1D slab velocity
  measure spaces.

## Source correspondence

Corresponds to Sections 2.1–2.3 (`def_fruncation_operator`, `eq_MB_entropy`,
`eq_reduced_normalizer_realizable_set`), Section 3.2 (`def_entropy`, `eq_entropyOCP_part_reg`,
`eq_entropyDualOCP_part_reg_objectF`, `eq_ref_alpha_reduction`, `def_reduced_values`),
Section 3.3.1 (Definition of `B_M`), and Section 4.1 (`eq_u_from_alpha`) of `arXiv:2404.14312v1`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in later sections.
-/

@[expose] public section

namespace Papers.arxiv_2404_14312

open MeasureTheory Set
open scoped RealInnerProductSpace

/-! ### Moment vector decomposition, fruncation, and normalization -/

section VectorOps

variable {n : ℕ}

/-- The zeroth (scalar density) component `u₀` of a moment vector `u ∈ ℝ^{n+1}`. -/
def headCoord (u : EuclideanSpace ℝ (Fin (n + 1))) : ℝ := u 0

/-- The fruncation operator `u ↦ u_# ∈ ℝ^n` dropping the zeroth component of `u ∈ ℝ^{n+1}`
(Definition `def_fruncation_operator`). -/
def frunc (u : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ u i.succ)

/-- Reconstruct `[a, wᵀ]ᵀ ∈ ℝ^{n+1}` from a scalar head `a ∈ ℝ` and a tail `w ∈ ℝ^n`. -/
def consVec (a : ℝ) (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cases a (fun i : Fin n ↦ w i))

/-- The normalization operator `u ↦ u / u₀` on `ℝ^{n+1}`
(Definition `def_fruncation_operator`, Eq. `eq_normalization_operator`). -/
noncomputable def normalizeVec (u : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (u 0)⁻¹ • u

/-- Continuous linear map corresponding to `headCoord`. -/
noncomputable def headCoordCLM : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin (n + 1))

/-- Continuous linear map corresponding to `frunc`. -/
noncomputable def fruncCLM :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := frunc
      map_add' := fun u v ↦ by ext i; rfl
      map_smul' := fun c u ↦ by ext i; rfl }

/-- Continuous linear map `(a, w) ↦ [a, wᵀ]ᵀ`. -/
noncomputable def consVecCLM :
    (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ consVec p.1 p.2
      map_add' := fun p q ↦ by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
      map_smul' := fun c p ↦ by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl }

@[simp]
theorem headCoord_apply (u : EuclideanSpace ℝ (Fin (n + 1))) : headCoord u = u 0 := rfl

@[simp]
theorem frunc_apply (u : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    frunc u i = u i.succ := rfl

@[simp]
theorem consVec_zero (a : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    consVec a w 0 = a := rfl

@[simp]
theorem consVec_succ (a : ℝ) (w : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    consVec a w i.succ = w i := rfl

@[simp]
theorem headCoord_consVec (a : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    headCoord (consVec a w) = a := rfl

@[simp]
theorem frunc_consVec (a : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    frunc (consVec a w) = w := by
  ext i; rfl

@[simp]
theorem consVec_head_frunc (u : EuclideanSpace ℝ (Fin (n + 1))) :
    consVec (u 0) (frunc u) = u := by
  ext i
  refine Fin.cases rfl (fun j ↦ rfl) i

@[simp]
theorem headCoordCLM_apply (u : EuclideanSpace ℝ (Fin (n + 1))) :
    headCoordCLM u = u 0 := rfl

@[simp]
theorem fruncCLM_apply (u : EuclideanSpace ℝ (Fin (n + 1))) :
    fruncCLM u = frunc u := rfl

@[simp]
theorem consVecCLM_apply (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    consVecCLM p = consVec p.1 p.2 := rfl

theorem consVec_add (a b : ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    consVec (a + b) (v + w) = consVec a v + consVec b w := by
  ext i
  refine Fin.cases rfl (fun j ↦ rfl) i

theorem consVec_sub (a b : ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    consVec (a - b) (v - w) = consVec a v - consVec b w := by
  ext i
  refine Fin.cases rfl (fun j ↦ rfl) i

theorem consVec_smul (c a : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    consVec (c * a) (c • w) = c • consVec a w := by
  ext i
  refine Fin.cases rfl (fun j ↦ rfl) i

@[simp]
theorem consVec_zero_zero :
    consVec (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i
  refine Fin.cases rfl (fun j ↦ rfl) i

theorem frunc_add (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    frunc (u + v) = frunc u + frunc v := by
  ext i; rfl

theorem frunc_sub (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    frunc (u - v) = frunc u - frunc v := by
  ext i; rfl

theorem frunc_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    frunc (c • u) = c • frunc u := by
  ext i; rfl

@[simp]
theorem frunc_zero : frunc (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
  ext i; rfl

theorem inner_consVec (a b : ℝ) (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪consVec a v, consVec b w⟫ = a * b + ⟪v, w⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]
  simp [consVec, mul_comm]

theorem inner_eq_head_add_frunc (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪u, v⟫ = u 0 * v 0 + ⟪frunc u, frunc v⟫ := by
  conv_lhs => rw [← consVec_head_frunc u, ← consVec_head_frunc v]
  exact inner_consVec (u 0) (v 0) (frunc u) (frunc v)

theorem norm_sq_consVec (a : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    ‖consVec a w‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_consVec, real_inner_self_eq_norm_sq]
  ring

theorem norm_consVec_zero_left (w : EuclideanSpace ℝ (Fin n)) :
    ‖consVec 0 w‖ = ‖w‖ := by
  have h1 : 0 ≤ ‖consVec 0 w‖ := norm_nonneg _
  have h2 : 0 ≤ ‖w‖ := norm_nonneg _
  nlinarith [norm_sq_consVec 0 w]

theorem norm_frunc_le (u : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖frunc u‖ ≤ ‖u‖ := by
  have hsq : ‖frunc u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have h := norm_sq_consVec (u 0) (frunc u)
    rw [consVec_head_frunc] at h
    nlinarith [sq_nonneg (u 0)]
  nlinarith [norm_nonneg (frunc u), norm_nonneg u]

theorem normalizeVec_def (u : EuclideanSpace ℝ (Fin (n + 1))) :
    normalizeVec u = (u 0)⁻¹ • u := rfl

@[simp]
theorem normalizeVec_zero_coord {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u 0 ≠ 0) :
    normalizeVec u 0 = 1 := by
  simp [normalizeVec, inv_mul_cancel₀ hu]

theorem frunc_normalizeVec (u : EuclideanSpace ℝ (Fin (n + 1))) :
    frunc (normalizeVec u) = (u 0)⁻¹ • frunc u := rfl

theorem normalizeVec_eq_consVec {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u 0 ≠ 0) :
    normalizeVec u = consVec 1 (frunc (normalizeVec u)) := by
  conv_lhs => rw [← consVec_head_frunc (normalizeVec u)]
  rw [normalizeVec_zero_coord hu]

theorem smul_normalizeVec {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u 0 ≠ 0) :
    u 0 • normalizeVec u = u := by
  simp [normalizeVec, smul_smul, mul_inv_cancel₀ hu]

/-- Open Euclidean ball `B_M = {β ∈ ℝ^n : ‖β‖ < M}` in multiplier space (Section 3.3.1). -/
noncomputable def multiplierBall (n : ℕ) (M : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball 0 M

theorem mem_multiplierBall_iff {M : ℝ} {β : EuclideanSpace ℝ (Fin n)} :
    β ∈ multiplierBall n M ↔ ‖β‖ < M := by
  simp [multiplierBall, dist_zero_right]

end VectorOps

/-! ### Maxwell–Boltzmann kinetic entropy and Legendre dual -/

section KineticEntropy

/-- Maxwell–Boltzmann kinetic entropy density `η(x) = x log x - x` (Eq. `eq_MB_entropy`).
Note that Lean's `Real.log 0 = 0` matches the standard continuous extension `0 log 0 = 0`. -/
noncomputable def mbEntropy (x : ℝ) : ℝ := x * Real.log x - x

/-- Legendre dual of the Maxwell–Boltzmann kinetic entropy `η_*(z) = exp z`
(Eq. `eq_MB_entropy`). -/
noncomputable def mbDual (z : ℝ) : ℝ := Real.exp z

theorem mbEntropy_def (x : ℝ) : mbEntropy x = x * Real.log x - x := rfl

theorem mbDual_def (z : ℝ) : mbDual z = Real.exp z := rfl

@[simp]
theorem mbEntropy_zero : mbEntropy 0 = 0 := by
  simp [mbEntropy]

theorem mbEntropy_ge_neg_one {x : ℝ} (hx : 0 ≤ x) : -1 ≤ mbEntropy x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · have h := Real.add_one_le_exp (-Real.log x)
    rw [Real.exp_neg, Real.exp_log hpos] at h
    have hmul : x * (-Real.log x + 1) ≤ x * x⁻¹ :=
      mul_le_mul_of_nonneg_left h hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at hmul
    unfold mbEntropy
    linarith

/-- Fenchel–Young inequality for the Maxwell–Boltzmann entropy:
`η(x) + η_*(z) ≥ x z` for all `x ≥ 0` and `z ∈ ℝ`. -/
theorem mbEntropy_add_mbDual_ge {x : ℝ} (hx : 0 ≤ x) (z : ℝ) :
    x * z ≤ mbEntropy x + mbDual z := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [mbDual, (Real.exp_pos z).le]
  · have h := Real.add_one_le_exp (z - Real.log x)
    rw [Real.exp_sub, Real.exp_log hpos] at h
    have hmul : x * (z - Real.log x + 1) ≤ x * (Real.exp z / x) :=
      mul_le_mul_of_nonneg_left h hpos.le
    rw [mul_div_cancel₀ _ hpos.ne'] at hmul
    unfold mbEntropy mbDual
    linarith

/-- Exact equality in the Maxwell–Boltzmann Fenchel–Young inequality at `x = exp z`. -/
theorem mbEntropy_exp_add_mbDual (z : ℝ) :
    mbEntropy (Real.exp z) + mbDual z = Real.exp z * z := by
  simp [mbEntropy, mbDual, Real.log_exp]

/-- Strict Fenchel–Young inequality when `x ≠ exp z`. -/
theorem mbEntropy_add_mbDual_gt {x : ℝ} (hx : 0 ≤ x) {z : ℝ} (hne : x ≠ Real.exp z) :
    x * z < mbEntropy x + mbDual z := by
  rcases hx.eq_or_lt with rfl | hpos
  · simpa [mbDual] using Real.exp_pos z
  · have hne' : z - Real.log x ≠ 0 := by
      intro h
      apply hne
      have : z = Real.log x := sub_eq_zero.mp h
      rw [this, Real.exp_log hpos]
    have h := Real.add_one_lt_exp hne'
    rw [Real.exp_sub, Real.exp_log hpos] at h
    have hmul : x * (z - Real.log x + 1) < x * (Real.exp z / x) :=
      mul_lt_mul_of_pos_left h hpos
    rw [mul_div_cancel₀ _ hpos.ne'] at hmul
    unfold mbEntropy mbDual
    linarith

end KineticEntropy

/-! ### Moment integrals, realizable sets, and partially regularized objectives -/

section Objectives

variable {V : Type*} [MeasurableSpace V] {n : ℕ}

/-- Moment vector `⟨m g⟩ = ∫_V g(v) m(v) dμ(v)` associated with a kinetic density `g : V → ℝ`
(Eq. `eq_momentDef`). -/
noncomputable def momentVec (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (g : V → ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ∫ v, g v • m v ∂μ

/-- Fruncated moment vector `⟨m_# g⟩ = ∫_V g(v) m_#(v) dμ(v)`. -/
noncomputable def fruncMomentVec (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (g : V → ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∫ v, g v • frunc (m v) ∂μ

theorem momentVec_apply {μ : Measure V} {m : V → EuclideanSpace ℝ (Fin (n + 1))} {g : V → ℝ}
    (hg : Integrable (fun v ↦ g v • m v) μ) (i : Fin (n + 1)) :
    momentVec μ m g i = ∫ v, g v * m v i ∂μ := by
  have h := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hg
  simpa [momentVec] using h.symm

theorem frunc_momentVec {μ : Measure V} {m : V → EuclideanSpace ℝ (Fin (n + 1))} {g : V → ℝ}
    (hg : Integrable (fun v ↦ g v • m v) μ) :
    frunc (momentVec μ m g) = fruncMomentVec μ m g := by
  have h := ContinuousLinearMap.integral_comp_comm (fruncCLM (n := n)) hg
  simpa [momentVec, fruncMomentVec] using h.symm

theorem momentVec_smul (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (c : ℝ) (g : V → ℝ) :
    momentVec μ m (fun v ↦ c * g v) = c • momentVec μ m g := by
  unfold momentVec
  simp_rw [mul_smul]
  exact integral_smul c _

/-- Admissible nonnegative kinetic densities `F_m` with integrable moments and finite entropy. -/
def IsAdmissibleDensity (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (g : V → ℝ) : Prop :=
  (∀ v, 0 ≤ g v) ∧ Integrable (fun v ↦ g v • m v) μ ∧ Integrable (fun v ↦ mbEntropy (g v)) μ

/-- The realizable moment set `R = {⟨m g⟩ : g ∈ F_m}` (Section 2.2). -/
def realizableSet (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {u | ∃ g, IsAdmissibleDensity μ m g ∧ momentVec μ m g = u}

/-- The normalized realizable set `\overline{R} = {u ∈ R : u₀ = 1}` (Eq. `eq:Rbar`). -/
def normRealizableSet (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {u ∈ realizableSet μ m | u 0 = 1}

/-- The reduced normalized realizable set `\widetilde{R} = {w ∈ ℝ^n : [1, wᵀ]ᵀ ∈ \overline{R}}`
(Eq. `eq_reduced_normalizer_realizable_set`). -/
def reducedRealizableSet (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {w | consVec 1 w ∈ normRealizableSet μ m}

/-- Positive scaling preserves admissibility of kinetic densities. -/
theorem IsAdmissibleDensity.smul_pos {μ : Measure V}
    {m : V → EuclideanSpace ℝ (Fin (n + 1))} {g : V → ℝ}
    (hg : IsAdmissibleDensity μ m g) {m₀ c : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    (hc : 0 < c) :
    IsAdmissibleDensity μ m (fun v ↦ c * g v) := by
  rcases hg with ⟨hnn, hmg, hent⟩
  refine ⟨fun v ↦ mul_nonneg hc.le (hnn v), ?_, ?_⟩
  · have hsmul : (fun v ↦ (c * g v) • m v) = fun v ↦ c • (g v • m v) := by
      funext v; exact mul_smul c (g v) (m v)
    rw [hsmul]
    exact hmg.smul c
  · have hg_int : Integrable g μ := by
      have h0 : Integrable (fun v ↦ g v * m v 0) μ := by
        have hc0 := (headCoordCLM (n := n)).integrable_comp hmg
        simpa [headCoordCLM] using hc0
      have heq : (fun v ↦ m₀⁻¹ * (g v * m v 0)) = g := by
        ext v; rw [hm₀_eq v]; field_simp [hm₀.ne']
      rw [← heq]
      exact h0.const_mul m₀⁻¹
    have hfun : (fun v ↦ mbEntropy (c * g v)) =
        fun v ↦ c * mbEntropy (g v) + (c * Real.log c) * g v := by
      ext v
      rcases (hnn v).eq_or_lt with h0 | hpos
      · simp [← h0, mbEntropy]
      · simp only [mbEntropy, Real.log_mul hc.ne' hpos.ne']
        ring
    rw [hfun]
    exact (hent.const_mul c).add (hg_int.const_mul (c * Real.log c))

/-- Equivalence of realizability under normalization and fruncation for `u₀ > 0`
(Section 2.3, lines 336–337). -/
theorem mem_realizableSet_iff_norm_and_reduced {μ : Measure V}
    {m : V → EuclideanSpace ℝ (Fin (n + 1))} {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hm₀_eq : ∀ v, m v 0 = m₀) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    u ∈ realizableSet μ m ↔
      normalizeVec u ∈ normRealizableSet μ m ∧
        frunc (normalizeVec u) ∈ reducedRealizableSet μ m := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hinv : 0 < (momentVec μ m g 0)⁻¹ := inv_pos.mpr hu
    have hnorm : normalizeVec (momentVec μ m g) ∈ normRealizableSet μ m := by
      refine ⟨⟨fun v ↦ (momentVec μ m g 0)⁻¹ * g v, hg.smul_pos hm₀ hm₀_eq hinv, ?_⟩,
        normalizeVec_zero_coord hu.ne'⟩
      rw [momentVec_smul, normalizeVec_def]
    refine ⟨hnorm, ?_⟩
    change consVec 1 (frunc (normalizeVec (momentVec μ m g))) ∈ normRealizableSet μ m
    rwa [← normalizeVec_eq_consVec hu.ne']
  · rintro ⟨⟨⟨g, hg, hmg⟩, _⟩, _⟩
    refine ⟨fun v ↦ u 0 * g v, hg.smul_pos hm₀ hm₀_eq hu, ?_⟩
    rw [momentVec_smul, hmg, smul_normalizeVec hu.ne']

/-- The partially regularized primal objective functional
`⟨η(g)⟩ + (1 / (2 u₀ γ)) ‖⟨m_# g⟩ - u_#‖²` (Eq. `eq_entropyOCP_part_reg`). -/
noncomputable def primalObj (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1))) (g : V → ℝ) : ℝ :=
  (∫ v, mbEntropy (g v) ∂μ) +
    (1 / (2 * u 0 * γ)) * ‖fruncMomentVec μ m g - frunc u‖ ^ 2

/-- The partially regularized dual objective functional
`φ^γ(α; u) = ⟨exp(α · m)⟩ - α · u + (u₀ γ / 2) ‖α_#‖²`
(Eq. `eq_entropyDualOCP_part_reg_objectF`). -/
noncomputable def dualObj (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (γ : ℝ) (u α : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (∫ v, Real.exp ⟪α, m v⟫ ∂μ) - ⟪α, u⟫ + (u 0 * γ / 2) * ‖frunc α‖ ^ 2

/-- The multiplier head reconstruction function
`ϑ(β) = -(1 / m₀)(log m₀ + log ⟨exp(β · m_#)⟩)` (Eq. `eq_ref_alpha_reduction`). -/
noncomputable def thetaMap (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (m₀ : ℝ) (β : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(1 / m₀) * (Real.log m₀ + Real.log (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ))

/-- The reduced dual objective functional
`\hat{φ}^γ(β; w) := φ^γ([ϑ(β), βᵀ]ᵀ; [1, wᵀ]ᵀ)` (Definition `def_reduced_values`). -/
noncomputable def reducedDualObj (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (m₀ γ : ℝ) (w β : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dualObj μ m γ (consVec 1 w) (consVec (thetaMap μ m m₀ β) β)

/-- Formal normalized moment reconstruction map
`ψ^γ(β) = ⟨m_# exp([ϑ(β), βᵀ]ᵀ · m)⟩ + γ β` (Eq. `eq_u_from_alpha`). -/
noncomputable def psiMap (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (m₀ γ : ℝ) (β : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (∫ v, Real.exp ⟪consVec (thetaMap μ m m₀ β) β, m v⟫ • frunc (m v) ∂μ) + γ • β

theorem primalObj_def (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1))) (g : V → ℝ) :
    primalObj μ m γ u g =
      (∫ v, mbEntropy (g v) ∂μ) +
        (1 / (2 * u 0 * γ)) * ‖fruncMomentVec μ m g - frunc u‖ ^ 2 := rfl

theorem dualObj_def (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (γ : ℝ) (u α : EuclideanSpace ℝ (Fin (n + 1))) :
    dualObj μ m γ u α =
      (∫ v, Real.exp ⟪α, m v⟫ ∂μ) - ⟪α, u⟫ + (u 0 * γ / 2) * ‖frunc α‖ ^ 2 := rfl

theorem thetaMap_def (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (m₀ : ℝ) (β : EuclideanSpace ℝ (Fin n)) :
    thetaMap μ m m₀ β =
      -(1 / m₀) * (Real.log m₀ + Real.log (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)) := rfl

theorem reducedDualObj_def (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (m₀ γ : ℝ) (w β : EuclideanSpace ℝ (Fin n)) :
    reducedDualObj μ m m₀ γ w β =
      dualObj μ m γ (consVec 1 w) (consVec (thetaMap μ m m₀ β) β) := rfl

theorem psiMap_def (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (m₀ γ : ℝ) (β : EuclideanSpace ℝ (Fin n)) :
    psiMap μ m m₀ γ β =
      (∫ v, Real.exp ⟪consVec (thetaMap μ m m₀ β) β, m v⟫ • frunc (m v) ∂μ) + γ • β := rfl

end Objectives

/-! ### Canonical 3D spherical and 1D slab velocity measure spaces -/

section CanonicalVelocitySpaces

/-- The 2-sphere `𝕊² = {v ∈ ℝ³ : ‖v‖ = 1}` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable abbrev unitSphere3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Standard surface area measure on `𝕊² ⊂ ℝ³` (total measure `4π`). -/
noncomputable def sphereMeasure3 : Measure unitSphere3 :=
  (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- The total surface measure `|𝕊²|` equals `4π`. -/
theorem sphereMeasure3_real_univ : sphereMeasure3.real Set.univ = 4 * Real.pi := by
  rw [sphereMeasure3, Measure.toSphere_real_apply_univ]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  rw [hdim, Measure.real_def, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

theorem sphereMeasure3_real_univ_pos : 0 < sphereMeasure3.real Set.univ := by
  rw [sphereMeasure3_real_univ]
  positivity

/-- Finite measure instance for `sphereMeasure3`. -/
theorem isFiniteMeasure_sphereMeasure3 : IsFiniteMeasure sphereMeasure3 := by
  refine ⟨?_⟩
  rw [sphereMeasure3, Measure.toSphere_apply_univ, EuclideanSpace.volume_ball_fin_three]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top)

/-- Nonzero measure instance for `sphereMeasure3`. -/
theorem neZero_sphereMeasure3 : NeZero sphereMeasure3 :=
  ⟨by
    rw [sphereMeasure3]
    exact Measure.toSphere_ne_zero (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))⟩

/-- Standard Lebesgue measure restricted to the 1D slab velocity interval `[-1, 1]`. -/
noncomputable def slabMeasure : Measure ℝ :=
  (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)

theorem slabMeasure_real_univ : slabMeasure.real Set.univ = 2 := by
  rw [slabMeasure, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

theorem isFiniteMeasure_slabMeasure : IsFiniteMeasure slabMeasure := by
  refine ⟨?_⟩
  rw [slabMeasure, Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

theorem neZero_slabMeasure : NeZero slabMeasure := by
  refine ⟨fun h ↦ ?_⟩
  have h2 := slabMeasure_real_univ
  have h0 : (0 : Measure ℝ).real Set.univ = 0 := by simp
  rw [h, h0] at h2
  norm_num at h2

end CanonicalVelocitySpaces

end Papers.arxiv_2404_14312
