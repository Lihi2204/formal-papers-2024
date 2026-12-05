module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samantha J. Brozak, Sophia Peralta, Tin
   Phan, John D. Nagy, Yang Kuang, "Dynamics of an LPAA model for Tribolium Growth: Insights
   into Population Chaos", arXiv:2411.14603, https://arxiv.org/abs/2411.14603, DOI:
   https://doi.org/10.1137/24M1633881. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# LPA and LPAA Discrete Matrix Models for *Tribolium* Population Dynamics

This module formalizes the discrete-time stage-structured *Tribolium* population models, absorbing
box bounds, and steady-state classifications from Sections 1, 2, and 4 of Samantha J. Brozak,
Sophia Peralta, Tin Phan, John D. Nagy, and Yang Kuang, *Dynamics of an LPAA model for Tribolium
growth: Insights into population chaos* (`main.tex`).

1. **Classical 3-stage LPA model**: the nonlinear discrete-time map
   `Papers.arxiv_2411_14603.lpaStep` on `Fin 3 → ℝ` tracking larvae $L$, pupae $P$, and adults $A$,
   preservation of the nonnegative octant, and reduction in the cannibalism-free regime
   ($c_1 = c_2 = c_3 = 0$) to multiplication by the constant $3 \times 3$ projection matrix
   `Papers.arxiv_2411_14603.lpaLinearMatrix`.
2. **4-stage LPAA model and projection matrix**: the discrete-time map
   `Papers.arxiv_2411_14603.lpaaStep` on `Fin 4 → ℝ` stratifying adults into callow/newly emerged
   adults $A_1$ and reproductively mature adults $A_2$, its fourth-order delay identity
   `Papers.arxiv_2411_14603.iterate_add_four_lpaaStep_three`, and the state-dependent projection
   matrix `Papers.arxiv_2411_14603.lpaaProjMatrix` satisfying
   `lpaaProjMatrix b μl μp μa c₁ c₂ x *ᵥ x = lpaaStep b μl μp μa c₁ c₂ x` along with entrywise
   domination by the inherent projection matrix at extinction.
3. **Ricker unimodal ceiling, compact absorbing box, and global boundedness**: the sharp Ricker
   bound $u e^{-c u} \le (e c)^{-1}$ attained uniquely at $u = c^{-1}$, the stage ceilings
   `Papers.arxiv_2411_14603.lpaaMaxLarvae`, `Papers.arxiv_2411_14603.lpaaMaxPupae`, and
   `Papers.arxiv_2411_14603.lpaaMaxCallow`, compactness and forward invariance of the absorbing box
   `Papers.arxiv_2411_14603.lpaaInvariantRegion`, finite-time absorption after three steps, global
   boundedness of all nonnegative orbits when $c_1 > 0$, and supercritical unboundedness of every
   nonzero nonnegative orbit when $c_1 = c_2 = 0$ and $R_0 > 1$.
4. **Net reproductive number and steady-state classification**: the net reproductive threshold
   `Papers.arxiv_2411_14603.lpaaReproductionNumber`, the extinction equilibrium
   `Papers.arxiv_2411_14603.lpaaExtinctionState`, the interior equilibrium
   `Papers.arxiv_2411_14603.lpaaPositiveState` with mature adult coordinate
   `Papers.arxiv_2411_14603.lpaaPositiveMature`, and full `↔` classifications of arbitrary,
   nonnegative, nonzero, and strictly positive fixed points across the subcritical/critical
   ($R_0 \le 1$) and supercritical ($R_0 > 1$) regimes.

## Main declarations

- **Classical LPA model**:
  - `Papers.arxiv_2411_14603.lpaStep`, `Papers.arxiv_2411_14603.lpaStep_def`,
    `Papers.arxiv_2411_14603.lpaStep_zero`, `Papers.arxiv_2411_14603.lpaStep_one`,
    `Papers.arxiv_2411_14603.lpaStep_two`, `Papers.arxiv_2411_14603.lpaStep_zero_state`,
    `Papers.arxiv_2411_14603.continuous_lpaStep`, `Papers.arxiv_2411_14603.lpaStep_nonneg`,
    `Papers.arxiv_2411_14603.iterate_lpaStep_nonneg`.
  - `Papers.arxiv_2411_14603.lpaLinearMatrix`, `Papers.arxiv_2411_14603.lpaLinearMatrix_def`,
    `Papers.arxiv_2411_14603.lpaLinearMatrix_mulVec`,
    `Papers.arxiv_2411_14603.lpaStep_zero_cannibalism_eq_mulVecLin`.
- **4-stage LPAA model and state-dependent projection matrix**:
  - `Papers.arxiv_2411_14603.lpaaStep`, `Papers.arxiv_2411_14603.lpaaStep_def`,
    `Papers.arxiv_2411_14603.lpaaStep_zero`, `Papers.arxiv_2411_14603.lpaaStep_one`,
    `Papers.arxiv_2411_14603.lpaaStep_two`, `Papers.arxiv_2411_14603.lpaaStep_three`,
    `Papers.arxiv_2411_14603.lpaaStep_zero_state`, `Papers.arxiv_2411_14603.continuous_lpaaStep`,
    `Papers.arxiv_2411_14603.lpaaStep_nonneg`, `Papers.arxiv_2411_14603.iterate_lpaaStep_nonneg`,
    `Papers.arxiv_2411_14603.iterate_add_four_lpaaStep_three`.
  - `Papers.arxiv_2411_14603.lpaaProjMatrix`, `Papers.arxiv_2411_14603.lpaaProjMatrix_def`,
    `Papers.arxiv_2411_14603.continuous_lpaaProjMatrix`,
    `Papers.arxiv_2411_14603.lpaaProjMatrix_nonneg`,
    `Papers.arxiv_2411_14603.lpaaProjMatrix_le_zero`,
    `Papers.arxiv_2411_14603.lpaaProjMatrix_mulVec`,
    `Papers.arxiv_2411_14603.lpaaStep_le_lpaaProjMatrix_zero_mulVec`,
    `Papers.arxiv_2411_14603.iterate_lpaaStep_le_pow_lpaaProjMatrix_zero_mulVec`,
    `Papers.arxiv_2411_14603.lpaaProjMatrix_zero_cannibalism`,
    `Papers.arxiv_2411_14603.lpaaStep_zero_cannibalism_eq_mulVecLin`.
- **Ricker ceiling, compact absorbing region, and orbit boundedness**:
  - `Papers.arxiv_2411_14603.mul_exp_neg_mul_le`,
    `Papers.arxiv_2411_14603.mul_exp_neg_mul_at_inv`,
    `Papers.arxiv_2411_14603.mul_exp_neg_mul_eq_iff`,
    `Papers.arxiv_2411_14603.isMaxOn_mul_exp_neg_mul`.
  - `Papers.arxiv_2411_14603.lpaaMaxLarvae`, `Papers.arxiv_2411_14603.lpaaMaxPupae`,
    `Papers.arxiv_2411_14603.lpaaMaxCallow`,
    `Papers.arxiv_2411_14603.mul_mul_exp_neg_mul_le_lpaaMaxLarvae`.
  - `Papers.arxiv_2411_14603.lpaaInvariantRegion`,
    `Papers.arxiv_2411_14603.lpaaInvariantRegion_def`,
    `Papers.arxiv_2411_14603.mem_lpaaInvariantRegion_iff`,
    `Papers.arxiv_2411_14603.zero_mem_lpaaInvariantRegion`,
    `Papers.arxiv_2411_14603.lpaaInvariantRegion_mono`,
    `Papers.arxiv_2411_14603.isCompact_lpaaInvariantRegion`,
    `Papers.arxiv_2411_14603.isClosed_lpaaInvariantRegion`,
    `Papers.arxiv_2411_14603.isBounded_lpaaInvariantRegion`.
  - `Papers.arxiv_2411_14603.mapsTo_lpaaInvariantRegion`,
    `Papers.arxiv_2411_14603.iterate_mem_lpaaInvariantRegion`,
    `Papers.arxiv_2411_14603.iterate_lpaaStep_zero_le_maxLarvae`,
    `Papers.arxiv_2411_14603.iterate_lpaaStep_one_le_maxPupae`,
    `Papers.arxiv_2411_14603.iterate_lpaaStep_two_le_maxCallow`,
    `Papers.arxiv_2411_14603.iterate_three_mem_lpaaInvariantRegion`,
    `Papers.arxiv_2411_14603.iterate_mem_lpaaInvariantRegion_of_three_le`,
    `Papers.arxiv_2411_14603.isBounded_range_iterate_lpaaStep`.
- **Net reproductive number, equilibria, and unboundedness at $c_1 = c_2 = 0$**:
  - `Papers.arxiv_2411_14603.lpaaReproductionNumber`,
    `Papers.arxiv_2411_14603.lpaaReproductionNumber_def`,
    `Papers.arxiv_2411_14603.lpaaReproductionNumber_nonneg`,
    `Papers.arxiv_2411_14603.lpaaReproductionNumber_pos`,
    `Papers.arxiv_2411_14603.one_lt_lpaaReproductionNumber_iff`,
    `Papers.arxiv_2411_14603.lpaaReproductionNumber_lt_one_iff`,
    `Papers.arxiv_2411_14603.lpaaReproductionNumber_le_one_iff`,
    `Papers.arxiv_2411_14603.lpaaMaxCallow_div_eq_reproductionNumber_div`.
  - `Papers.arxiv_2411_14603.not_isBounded_range_iterate_lpaaStep_of_c_eq_zero`,
    `Papers.arxiv_2411_14603.exists_not_isBounded_range_iterate_lpaaStep_zero_cannibalism`.
  - `Papers.arxiv_2411_14603.lpaaExtinctionState`,
    `Papers.arxiv_2411_14603.lpaaExtinctionState_def`,
    `Papers.arxiv_2411_14603.lpaaExtinctionState_apply`,
    `Papers.arxiv_2411_14603.lpaaStep_lpaaExtinctionState`,
    `Papers.arxiv_2411_14603.isFixedPt_lpaaExtinctionState`.
  - `Papers.arxiv_2411_14603.lpaaPositiveMature`,
    `Papers.arxiv_2411_14603.lpaaPositiveMature_def`,
    `Papers.arxiv_2411_14603.lpaaPositiveMature_pos_iff`,
    `Papers.arxiv_2411_14603.lpaaPositiveMature_pos`,
    `Papers.arxiv_2411_14603.exp_neg_add_mul_lpaaPositiveMature`.
  - `Papers.arxiv_2411_14603.lpaaPositiveState`,
    `Papers.arxiv_2411_14603.lpaaPositiveState_def`,
    `Papers.arxiv_2411_14603.lpaaPositiveState_zero`,
    `Papers.arxiv_2411_14603.lpaaPositiveState_one`,
    `Papers.arxiv_2411_14603.lpaaPositiveState_two`,
    `Papers.arxiv_2411_14603.lpaaPositiveState_three`,
    `Papers.arxiv_2411_14603.lpaaPositiveState_one_eq`,
    `Papers.arxiv_2411_14603.lpaaPositiveState_two_eq`,
    `Papers.arxiv_2411_14603.lpaaPositiveState_two_mul_exp`,
    `Papers.arxiv_2411_14603.forall_lpaaPositiveState_pos_iff`,
    `Papers.arxiv_2411_14603.lpaaPositiveState_pos`,
    `Papers.arxiv_2411_14603.lpaaPositiveState_ne_zero`,
    `Papers.arxiv_2411_14603.isFixedPt_lpaaPositiveState`.
  - `Papers.arxiv_2411_14603.isFixedPt_lpaaStep_iff`,
    `Papers.arxiv_2411_14603.isFixedPt_lpaaStep_nonneg_iff_eq_zero`,
    `Papers.arxiv_2411_14603.isFixedPt_lpaaStep_of_ne_zero_iff`,
    `Papers.arxiv_2411_14603.isFixedPt_lpaaStep_pos_iff`,
    `Papers.arxiv_2411_14603.exists_pos_isFixedPt_lpaaStep_iff`,
    `Papers.arxiv_2411_14603.existsUnique_pos_isFixedPt_lpaaStep`,
    `Papers.arxiv_2411_14603.lpaaPositiveState_mem_lpaaInvariantRegion`.

## Source correspondence

Corresponds to `main.tex`:

- Section 1, Eq. (1.1): `Papers.arxiv_2411_14603.lpaStep`,
  `Papers.arxiv_2411_14603.lpaLinearMatrix`, `Papers.arxiv_2411_14603.lpaLinearMatrix_mulVec`,
  `Papers.arxiv_2411_14603.lpaStep_zero_cannibalism_eq_mulVecLin`.
- Section 2, Eq. (2.1) and Section 7, Eq. (7.1) reduction step:
  `Papers.arxiv_2411_14603.lpaaStep`, `Papers.arxiv_2411_14603.lpaaStep_nonneg`,
  `Papers.arxiv_2411_14603.iterate_lpaaStep_nonneg`,
  `Papers.arxiv_2411_14603.iterate_add_four_lpaaStep_three`.
- Section 4 (projection matrix) and Section 5 comparison bound:
  `Papers.arxiv_2411_14603.lpaaProjMatrix`, `Papers.arxiv_2411_14603.lpaaProjMatrix_nonneg`,
  `Papers.arxiv_2411_14603.lpaaProjMatrix_le_zero`,
  `Papers.arxiv_2411_14603.lpaaProjMatrix_mulVec`,
  `Papers.arxiv_2411_14603.lpaaStep_le_lpaaProjMatrix_zero_mulVec`,
  `Papers.arxiv_2411_14603.iterate_lpaaStep_le_pow_lpaaProjMatrix_zero_mulVec`.
- Section 4, Lemma 4.1: `Papers.arxiv_2411_14603.mul_exp_neg_mul_le`,
  `Papers.arxiv_2411_14603.mul_exp_neg_mul_eq_iff`, `Papers.arxiv_2411_14603.lpaaMaxLarvae`,
  `Papers.arxiv_2411_14603.lpaaMaxPupae`, `Papers.arxiv_2411_14603.lpaaMaxCallow`,
  `Papers.arxiv_2411_14603.lpaaInvariantRegion`,
  `Papers.arxiv_2411_14603.isCompact_lpaaInvariantRegion`,
  `Papers.arxiv_2411_14603.mapsTo_lpaaInvariantRegion`,
  `Papers.arxiv_2411_14603.iterate_mem_lpaaInvariantRegion`,
  `Papers.arxiv_2411_14603.iterate_mem_lpaaInvariantRegion_of_three_le`,
  `Papers.arxiv_2411_14603.isBounded_range_iterate_lpaaStep`,
  `Papers.arxiv_2411_14603.not_isBounded_range_iterate_lpaaStep_of_c_eq_zero`.
- Section 4 (steady states and net reproductive number):
  `Papers.arxiv_2411_14603.lpaaReproductionNumber`, `Papers.arxiv_2411_14603.lpaaExtinctionState`,
  `Papers.arxiv_2411_14603.lpaaPositiveMature`, `Papers.arxiv_2411_14603.lpaaPositiveState`,
  `Papers.arxiv_2411_14603.isFixedPt_lpaaPositiveState`,
  `Papers.arxiv_2411_14603.isFixedPt_lpaaStep_iff`,
  `Papers.arxiv_2411_14603.isFixedPt_lpaaStep_nonneg_iff_eq_zero`,
  `Papers.arxiv_2411_14603.isFixedPt_lpaaStep_pos_iff`,
  `Papers.arxiv_2411_14603.existsUnique_pos_isFixedPt_lpaaStep`,
  `Papers.arxiv_2411_14603.lpaaPositiveState_mem_lpaaInvariantRegion`.
-/

@[expose] public section

open Filter Function Matrix Set
open scoped Topology

namespace Papers.arxiv_2411_14603

/-! ### Classical 3-Stage LPA Model -/

section LPA

/-- One-step update map of the classical 3-stage larvae-pupae-adult (*Tribolium*) discrete-time
population model on `Fin 3 → ℝ`, with state components `(L, P, A) = (x 0, x 1, x 2)`, larval
recruitment rate `b`, larval and adult natural mortality probabilities `μl` and `μa`, and
cannibalism coefficients `c₁` (larvae on eggs), `c₂` (adults on eggs), and `c₃` (adults on
pupae). -/
noncomputable def lpaStep (b μl μa c₁ c₂ c₃ : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ match i with
  | ⟨0, _⟩ => b * x 2 * Real.exp (-c₁ * x 0 - c₂ * x 2)
  | ⟨1, _⟩ => (1 - μl) * x 0
  | ⟨2, _⟩ => x 1 * Real.exp (-c₃ * x 2) + (1 - μa) * x 2

theorem lpaStep_def (b μl μa c₁ c₂ c₃ : ℝ) (x : Fin 3 → ℝ) :
    lpaStep b μl μa c₁ c₂ c₃ x = fun i ↦ match i with
      | ⟨0, _⟩ => b * x 2 * Real.exp (-c₁ * x 0 - c₂ * x 2)
      | ⟨1, _⟩ => (1 - μl) * x 0
      | ⟨2, _⟩ => x 1 * Real.exp (-c₃ * x 2) + (1 - μa) * x 2 :=
  rfl

@[simp, grind =]
theorem lpaStep_zero (b μl μa c₁ c₂ c₃ : ℝ) (x : Fin 3 → ℝ) :
    lpaStep b μl μa c₁ c₂ c₃ x 0 = b * x 2 * Real.exp (-c₁ * x 0 - c₂ * x 2) :=
  rfl

@[simp, grind =]
theorem lpaStep_one (b μl μa c₁ c₂ c₃ : ℝ) (x : Fin 3 → ℝ) :
    lpaStep b μl μa c₁ c₂ c₃ x 1 = (1 - μl) * x 0 :=
  rfl

@[simp, grind =]
theorem lpaStep_two (b μl μa c₁ c₂ c₃ : ℝ) (x : Fin 3 → ℝ) :
    lpaStep b μl μa c₁ c₂ c₃ x 2 = x 1 * Real.exp (-c₃ * x 2) + (1 - μa) * x 2 :=
  rfl

@[simp]
theorem lpaStep_zero_state (b μl μa c₁ c₂ c₃ : ℝ) :
    lpaStep b μl μa c₁ c₂ c₃ 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The 3-stage LPA one-step map is continuous on `Fin 3 → ℝ` for all real parameters. -/
theorem continuous_lpaStep (b μl μa c₁ c₂ c₃ : ℝ) :
    Continuous (lpaStep b μl μa c₁ c₂ c₃) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    lpaStep_zero, lpaStep_one, lpaStep_two] <;> fun_prop

/-- The 3-stage LPA map preserves componentwise nonnegativity whenever `0 ≤ b`, `μl ≤ 1`, and
`μa ≤ 1`. -/
theorem lpaStep_nonneg {b μl μa c₁ c₂ c₃ : ℝ} {x : Fin 3 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμa : μa ≤ 1) (hx : ∀ i, 0 ≤ x i) (i : Fin 3) :
    0 ≤ lpaStep b μl μa c₁ c₂ c₃ x i := by
  fin_cases i
  · simp only [Fin.zero_eta, lpaStep_zero]
    have hx₂ := hx 2
    positivity
  · simp only [Fin.mk_one, lpaStep_one]
    exact mul_nonneg (sub_nonneg.mpr hμl) (hx 0)
  · simp only [Fin.reduceFinMk, lpaStep_two]
    exact add_nonneg (mul_nonneg (hx 1) (Real.exp_pos _).le)
      (mul_nonneg (sub_nonneg.mpr hμa) (hx 2))

/-- All forward iterates of the 3-stage LPA map remain componentwise nonnegative from any
nonnegative initial state when `0 ≤ b`, `μl ≤ 1`, and `μa ≤ 1`. -/
theorem iterate_lpaStep_nonneg {b μl μa c₁ c₂ c₃ : ℝ} {x : Fin 3 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμa : μa ≤ 1) (hx : ∀ i, 0 ≤ x i) (n : ℕ) (i : Fin 3) :
    0 ≤ (lpaStep b μl μa c₁ c₂ c₃)^[n] x i := by
  induction n generalizing i with
  | zero => exact hx i
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact lpaStep_nonneg hb hμl hμa ih i

/-- Constant $3 \times 3$ Leslie-type projection matrix governing the classical LPA model in the
absence of cannibalism ($c_1 = c_2 = c_3 = 0$). -/
noncomputable def lpaLinearMatrix (b μl μa : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | ⟨0, _⟩, ⟨2, _⟩ => b
  | ⟨1, _⟩, ⟨0, _⟩ => 1 - μl
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1 - μa
  | _, _ => 0

theorem lpaLinearMatrix_def (b μl μa : ℝ) :
    lpaLinearMatrix b μl μa = Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨2, _⟩ => b
      | ⟨1, _⟩, ⟨0, _⟩ => 1 - μl
      | ⟨2, _⟩, ⟨1, _⟩ => 1
      | ⟨2, _⟩, ⟨2, _⟩ => 1 - μa
      | _, _ => 0 :=
  rfl

@[simp, grind =] theorem lpaLinearMatrix_zero_zero (b μl μa : ℝ) :
    lpaLinearMatrix b μl μa 0 0 = 0 := rfl

@[simp, grind =] theorem lpaLinearMatrix_zero_one (b μl μa : ℝ) :
    lpaLinearMatrix b μl μa 0 1 = 0 := rfl

@[simp, grind =] theorem lpaLinearMatrix_zero_two (b μl μa : ℝ) :
    lpaLinearMatrix b μl μa 0 2 = b := rfl

@[simp, grind =] theorem lpaLinearMatrix_one_zero (b μl μa : ℝ) :
    lpaLinearMatrix b μl μa 1 0 = 1 - μl := rfl

@[simp, grind =] theorem lpaLinearMatrix_one_one (b μl μa : ℝ) :
    lpaLinearMatrix b μl μa 1 1 = 0 := rfl

@[simp, grind =] theorem lpaLinearMatrix_one_two (b μl μa : ℝ) :
    lpaLinearMatrix b μl μa 1 2 = 0 := rfl

@[simp, grind =] theorem lpaLinearMatrix_two_zero (b μl μa : ℝ) :
    lpaLinearMatrix b μl μa 2 0 = 0 := rfl

@[simp, grind =] theorem lpaLinearMatrix_two_one (b μl μa : ℝ) :
    lpaLinearMatrix b μl μa 2 1 = 1 := rfl

@[simp, grind =] theorem lpaLinearMatrix_two_two (b μl μa : ℝ) :
    lpaLinearMatrix b μl μa 2 2 = 1 - μa := rfl

/-- In the absence of cannibalism ($c_1 = c_2 = c_3 = 0$), the classical 3-stage LPA update map is
given by matrix-vector multiplication by `lpaLinearMatrix b μl μa`. -/
theorem lpaLinearMatrix_mulVec (b μl μa : ℝ) (x : Fin 3 → ℝ) :
    lpaLinearMatrix b μl μa *ᵥ x = lpaStep b μl μa 0 0 0 x := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- In the absence of cannibalism ($c_1 = c_2 = c_3 = 0$), the classical 3-stage LPA map coincides
with the $\mathbb{R}$-linear endomorphism `Matrix.mulVecLin (lpaLinearMatrix b μl μa)`. -/
theorem lpaStep_zero_cannibalism_eq_mulVecLin (b μl μa : ℝ) :
    lpaStep b μl μa 0 0 0 = ⇑(Matrix.mulVecLin (lpaLinearMatrix b μl μa)) := by
  ext x i
  rw [Matrix.mulVecLin_apply, lpaLinearMatrix_mulVec]

end LPA

/-! ### 4-Stage LPAA Model and State-Dependent Projection Matrix -/

section LPAA

/-- One-step update map of the 4-stage LPAA (*Tribolium*) discrete-time population model on
`Fin 4 → ℝ`, with state components `(L, P, A₁, A₂) = (x 0, x 1, x 2, x 3)` representing larvae,
pupae, callow/newly emerged adults, and mature adults, larval recruitment rate `b`, stage mortality
probabilities `μl`, `μp`, `μa`, and cannibalism coefficients `c₁` (mature adults on eggs) and `c₂`
(mature adults on callow adults). -/
noncomputable def lpaaStep (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ match i with
  | ⟨0, _⟩ => b * x 3 * Real.exp (-c₁ * x 3)
  | ⟨1, _⟩ => (1 - μl) * x 0
  | ⟨2, _⟩ => (1 - μp) * x 1
  | ⟨3, _⟩ => x 2 * Real.exp (-c₂ * x 3) + (1 - μa) * x 3

theorem lpaaStep_def (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaStep b μl μp μa c₁ c₂ x = fun i ↦ match i with
      | ⟨0, _⟩ => b * x 3 * Real.exp (-c₁ * x 3)
      | ⟨1, _⟩ => (1 - μl) * x 0
      | ⟨2, _⟩ => (1 - μp) * x 1
      | ⟨3, _⟩ => x 2 * Real.exp (-c₂ * x 3) + (1 - μa) * x 3 :=
  rfl

@[simp, grind =]
theorem lpaaStep_zero (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaStep b μl μp μa c₁ c₂ x 0 = b * x 3 * Real.exp (-c₁ * x 3) :=
  rfl

@[simp, grind =]
theorem lpaaStep_one (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaStep b μl μp μa c₁ c₂ x 1 = (1 - μl) * x 0 :=
  rfl

@[simp, grind =]
theorem lpaaStep_two (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaStep b μl μp μa c₁ c₂ x 2 = (1 - μp) * x 1 :=
  rfl

@[simp, grind =]
theorem lpaaStep_three (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaStep b μl μp μa c₁ c₂ x 3 = x 2 * Real.exp (-c₂ * x 3) + (1 - μa) * x 3 :=
  rfl

@[simp]
theorem lpaaStep_zero_state (b μl μp μa c₁ c₂ : ℝ) :
    lpaaStep b μl μp μa c₁ c₂ 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- The 4-stage LPAA one-step map is continuous on `Fin 4 → ℝ` for all real parameters. -/
theorem continuous_lpaaStep (b μl μp μa c₁ c₂ : ℝ) :
    Continuous (lpaaStep b μl μp μa c₁ c₂) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    lpaaStep_zero, lpaaStep_one, lpaaStep_two, lpaaStep_three] <;> fun_prop

/-- The 4-stage LPAA map preserves componentwise nonnegativity whenever `0 ≤ b`, `μl ≤ 1`,
`μp ≤ 1`, and `μa ≤ 1`. -/
theorem lpaaStep_nonneg {b μl μp μa c₁ c₂ : ℝ} {x : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa : μa ≤ 1) (hx : ∀ i, 0 ≤ x i)
    (i : Fin 4) :
    0 ≤ lpaaStep b μl μp μa c₁ c₂ x i := by
  fin_cases i
  · simp only [Fin.zero_eta, lpaaStep_zero]
    have hx₃ := hx 3
    positivity
  · simp only [Fin.mk_one, lpaaStep_one]
    exact mul_nonneg (sub_nonneg.mpr hμl) (hx 0)
  · simp only [Fin.reduceFinMk, lpaaStep_two]
    exact mul_nonneg (sub_nonneg.mpr hμp) (hx 1)
  · simp only [Fin.reduceFinMk, lpaaStep_three]
    exact add_nonneg (mul_nonneg (hx 2) (Real.exp_pos _).le)
      (mul_nonneg (sub_nonneg.mpr hμa) (hx 3))

/-- All forward iterates of the 4-stage LPAA map remain componentwise nonnegative from any
nonnegative initial state when `0 ≤ b`, `μl ≤ 1`, `μp ≤ 1`, and `μa ≤ 1`. -/
theorem iterate_lpaaStep_nonneg {b μl μp μa c₁ c₂ : ℝ} {x : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa : μa ≤ 1) (hx : ∀ i, 0 ≤ x i)
    (n : ℕ) (i : Fin 4) :
    0 ≤ (lpaaStep b μl μp μa c₁ c₂)^[n] x i := by
  induction n generalizing i with
  | zero => exact hx i
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact lpaaStep_nonneg hb hμl hμp hμa ih i

/-- Scalar fourth-order delay recurrence satisfied by the mature-adult coordinate along every orbit
of `lpaaStep`. -/
theorem iterate_add_four_lpaaStep_three (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) (t : ℕ) :
    (lpaaStep b μl μp μa c₁ c₂)^[t + 4] x 3 =
      (1 - μa) * (lpaaStep b μl μp μa c₁ c₂)^[t + 3] x 3 +
        b * (1 - μl) * (1 - μp) * (lpaaStep b μl μp μa c₁ c₂)^[t] x 3 *
          Real.exp (-c₁ * (lpaaStep b μl μp μa c₁ c₂)^[t] x 3 -
            c₂ * (lpaaStep b μl μp μa c₁ c₂)^[t + 3] x 3) := by
  have h1 : (lpaaStep b μl μp μa c₁ c₂)^[t + 1] x 0 =
      b * (lpaaStep b μl μp μa c₁ c₂)^[t] x 3 *
        Real.exp (-c₁ * (lpaaStep b μl μp μa c₁ c₂)^[t] x 3) := by
    rw [Function.iterate_succ_apply', lpaaStep_zero]
  have h2 : (lpaaStep b μl μp μa c₁ c₂)^[t + 2] x 1 =
      (1 - μl) * (lpaaStep b μl μp μa c₁ c₂)^[t + 1] x 0 := by
    rw [show t + 2 = (t + 1) + 1 by omega, Function.iterate_succ_apply', lpaaStep_one]
  have h3 : (lpaaStep b μl μp μa c₁ c₂)^[t + 3] x 2 =
      (1 - μp) * (lpaaStep b μl μp μa c₁ c₂)^[t + 2] x 1 := by
    rw [show t + 3 = (t + 2) + 1 by omega, Function.iterate_succ_apply', lpaaStep_two]
  have h4 : (lpaaStep b μl μp μa c₁ c₂)^[t + 4] x 3 =
      (lpaaStep b μl μp μa c₁ c₂)^[t + 3] x 2 *
        Real.exp (-c₂ * (lpaaStep b μl μp μa c₁ c₂)^[t + 3] x 3) +
      (1 - μa) * (lpaaStep b μl μp μa c₁ c₂)^[t + 3] x 3 := by
    rw [show t + 4 = (t + 3) + 1 by omega, Function.iterate_succ_apply', lpaaStep_three]
  have hexp :
      Real.exp (-c₁ * (lpaaStep b μl μp μa c₁ c₂)^[t] x 3 -
          c₂ * (lpaaStep b μl μp μa c₁ c₂)^[t + 3] x 3) =
        Real.exp (-c₁ * (lpaaStep b μl μp μa c₁ c₂)^[t] x 3) *
          Real.exp (-c₂ * (lpaaStep b μl μp μa c₁ c₂)^[t + 3] x 3) := by
    rw [sub_eq_add_neg, Real.exp_add]
    ring_nf
  rw [h4, h3, h2, h1, hexp]
  ring

/-- State-dependent $4 \times 4$ population projection matrix $P(x)$ of the LPAA model, satisfying
`lpaaProjMatrix b μl μp μa c₁ c₂ x *ᵥ x = lpaaStep b μl μp μa c₁ c₂ x`. -/
noncomputable def lpaaProjMatrix (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | ⟨0, _⟩, ⟨3, _⟩ => b * Real.exp (-c₁ * x 3)
  | ⟨1, _⟩, ⟨0, _⟩ => 1 - μl
  | ⟨2, _⟩, ⟨1, _⟩ => 1 - μp
  | ⟨3, _⟩, ⟨2, _⟩ => Real.exp (-c₂ * x 3)
  | ⟨3, _⟩, ⟨3, _⟩ => 1 - μa
  | _, _ => 0

theorem lpaaProjMatrix_def (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x = Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨3, _⟩ => b * Real.exp (-c₁ * x 3)
      | ⟨1, _⟩, ⟨0, _⟩ => 1 - μl
      | ⟨2, _⟩, ⟨1, _⟩ => 1 - μp
      | ⟨3, _⟩, ⟨2, _⟩ => Real.exp (-c₂ * x 3)
      | ⟨3, _⟩, ⟨3, _⟩ => 1 - μa
      | _, _ => 0 :=
  rfl

@[simp, grind =] theorem lpaaProjMatrix_zero_zero (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 0 0 = 0 := rfl

@[simp, grind =] theorem lpaaProjMatrix_zero_one (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 0 1 = 0 := rfl

@[simp, grind =] theorem lpaaProjMatrix_zero_two (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 0 2 = 0 := rfl

@[simp, grind =] theorem lpaaProjMatrix_zero_three (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 0 3 = b * Real.exp (-c₁ * x 3) := rfl

@[simp, grind =] theorem lpaaProjMatrix_one_zero (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 1 0 = 1 - μl := rfl

@[simp, grind =] theorem lpaaProjMatrix_one_one (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 1 1 = 0 := rfl

@[simp, grind =] theorem lpaaProjMatrix_one_two (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 1 2 = 0 := rfl

@[simp, grind =] theorem lpaaProjMatrix_one_three (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 1 3 = 0 := rfl

@[simp, grind =] theorem lpaaProjMatrix_two_zero (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 2 0 = 0 := rfl

@[simp, grind =] theorem lpaaProjMatrix_two_one (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 2 1 = 1 - μp := rfl

@[simp, grind =] theorem lpaaProjMatrix_two_two (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 2 2 = 0 := rfl

@[simp, grind =] theorem lpaaProjMatrix_two_three (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 2 3 = 0 := rfl

@[simp, grind =] theorem lpaaProjMatrix_three_zero (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 3 0 = 0 := rfl

@[simp, grind =] theorem lpaaProjMatrix_three_one (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 3 1 = 0 := rfl

@[simp, grind =] theorem lpaaProjMatrix_three_two (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 3 2 = Real.exp (-c₂ * x 3) := rfl

@[simp, grind =] theorem lpaaProjMatrix_three_three (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x 3 3 = 1 - μa := rfl

private lemma forall_lpaaProjMatrix_entries {b μl μp μa c₁ c₂ : ℝ}
    {P : ((Fin 4 → ℝ) → ℝ) → Prop}
    (h0 : P (fun _ ↦ 0))
    (h03 : P (fun x ↦ b * Real.exp (-c₁ * x 3)))
    (h10 : P (fun _ ↦ 1 - μl))
    (h21 : P (fun _ ↦ 1 - μp))
    (h32 : P (fun x ↦ Real.exp (-c₂ * x 3)))
    (h33 : P (fun _ ↦ 1 - μa))
    (i j : Fin 4) :
    P (fun x ↦ lpaaProjMatrix b μl μp μa c₁ c₂ x i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      lpaaProjMatrix_zero_zero, lpaaProjMatrix_zero_one, lpaaProjMatrix_zero_two,
      lpaaProjMatrix_zero_three, lpaaProjMatrix_one_zero, lpaaProjMatrix_one_one,
      lpaaProjMatrix_one_two, lpaaProjMatrix_one_three, lpaaProjMatrix_two_zero,
      lpaaProjMatrix_two_one, lpaaProjMatrix_two_two, lpaaProjMatrix_two_three,
      lpaaProjMatrix_three_zero, lpaaProjMatrix_three_one, lpaaProjMatrix_three_two,
      lpaaProjMatrix_three_three] <;> assumption

/-- The state-dependent LPAA projection matrix depends continuously on the state vector `x`. -/
theorem continuous_lpaaProjMatrix (b μl μp μa c₁ c₂ : ℝ) :
    Continuous (lpaaProjMatrix b μl μp μa c₁ c₂) :=
  continuous_matrix fun i j ↦
    forall_lpaaProjMatrix_entries (P := Continuous)
      continuous_const (by fun_prop) continuous_const continuous_const (by fun_prop)
      continuous_const i j

/-- Every entry of `lpaaProjMatrix` is nonnegative whenever `0 ≤ b`, `μl ≤ 1`, `μp ≤ 1`, and
`μa ≤ 1`. -/
theorem lpaaProjMatrix_nonneg {b μl μp μa : ℝ} (c₁ c₂ : ℝ) (x : Fin 4 → ℝ)
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa : μa ≤ 1) (i j : Fin 4) :
    0 ≤ lpaaProjMatrix b μl μp μa c₁ c₂ x i j :=
  forall_lpaaProjMatrix_entries (P := fun f ↦ 0 ≤ f x)
    le_rfl (by positivity) (sub_nonneg.mpr hμl) (sub_nonneg.mpr hμp) (Real.exp_pos _).le
    (sub_nonneg.mpr hμa) i j

/-- Whenever `0 ≤ b`, `0 ≤ c₁`, `0 ≤ c₂`, and `0 ≤ x 3`, the state-dependent projection matrix
`lpaaProjMatrix b μl μp μa c₁ c₂ x` is bounded above entrywise by the inherent projection matrix
`lpaaProjMatrix b μl μp μa c₁ c₂ 0` at the extinction state. -/
theorem lpaaProjMatrix_le_zero {b c₁ c₂ : ℝ} (μl μp μa : ℝ) {x : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hx₃ : 0 ≤ x 3) (i j : Fin 4) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x i j ≤ lpaaProjMatrix b μl μp μa c₁ c₂ 0 i j :=
  forall_lpaaProjMatrix_entries (P := fun f ↦ f x ≤ f 0)
    le_rfl
    (by
      simp only [Pi.zero_apply, mul_zero, Real.exp_zero, mul_one]
      exact mul_le_of_le_one_right hb (Real.exp_le_one_iff.mpr (by nlinarith)))
    le_rfl le_rfl
    (by
      simp only [Pi.zero_apply, mul_zero, Real.exp_zero]
      exact Real.exp_le_one_iff.mpr (by nlinarith))
    le_rfl i j

/-- Fundamental matrix-vector factorization of the LPAA model: applying `lpaaProjMatrix` at state
`x` to `x` yields `lpaaStep` at `x`. -/
theorem lpaaProjMatrix_mulVec (b μl μp μa c₁ c₂ : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa c₁ c₂ x *ᵥ x = lpaaStep b μl μp μa c₁ c₂ x := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Componentwise one-step upper bound of the nonlinear LPAA map by the linear inherent projection
matrix `lpaaProjMatrix b μl μp μa c₁ c₂ 0` on the nonnegative orthant. -/
theorem lpaaStep_le_lpaaProjMatrix_zero_mulVec {b c₁ c₂ : ℝ} (μl μp μa : ℝ) {x : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hx : ∀ i, 0 ≤ x i) (i : Fin 4) :
    lpaaStep b μl μp μa c₁ c₂ x i ≤ (lpaaProjMatrix b μl μp μa c₁ c₂ 0 *ᵥ x) i := by
  rw [← lpaaProjMatrix_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (lpaaProjMatrix_le_zero μl μp μa hb hc₁ hc₂ (hx 3) i j) (hx j)

/-- All iterates of the nonlinear LPAA map from a nonnegative initial state `x` are bounded above
componentwise by matrix powers of the inherent projection matrix `lpaaProjMatrix b μl μp μa c₁ c₂ 0`
applied to `x`. -/
theorem iterate_lpaaStep_le_pow_lpaaProjMatrix_zero_mulVec {b μl μp μa c₁ c₂ : ℝ} {x : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa : μa ≤ 1)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hx : ∀ i, 0 ≤ x i) (n : ℕ) (i : Fin 4) :
    (lpaaStep b μl μp μa c₁ c₂)^[n] x i ≤
      ((lpaaProjMatrix b μl μp μa c₁ c₂ 0 ^ n) *ᵥ x) i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec]
    have hnonneg : ∀ j, 0 ≤ (lpaaStep b μl μp μa c₁ c₂)^[n] x j :=
      iterate_lpaaStep_nonneg hb hμl hμp hμa hx n
    have hstep := lpaaStep_le_lpaaProjMatrix_zero_mulVec μl μp μa hb hc₁ hc₂ hnonneg i
    refine hstep.trans ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (ih j) (lpaaProjMatrix_nonneg c₁ c₂ 0 hb hμl hμp hμa i j)

/-- In the absence of cannibalism ($c_1 = c_2 = 0$), `lpaaProjMatrix` is independent of the state
vector `x`. -/
theorem lpaaProjMatrix_zero_cannibalism (b μl μp μa : ℝ) (x : Fin 4 → ℝ) :
    lpaaProjMatrix b μl μp μa 0 0 x = lpaaProjMatrix b μl μp μa 0 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- In the absence of cannibalism ($c_1 = c_2 = 0$), the 4-stage LPAA map coincides with the
$\mathbb{R}$-linear endomorphism `Matrix.mulVecLin (lpaaProjMatrix b μl μp μa 0 0 0)`. -/
theorem lpaaStep_zero_cannibalism_eq_mulVecLin (b μl μp μa : ℝ) :
    lpaaStep b μl μp μa 0 0 = ⇑(Matrix.mulVecLin (lpaaProjMatrix b μl μp μa 0 0 0)) := by
  ext x i
  rw [Matrix.mulVecLin_apply, ← lpaaProjMatrix_zero_cannibalism b μl μp μa x,
    lpaaProjMatrix_mulVec]

end LPAA

/-! ### Ricker Unimodal Ceiling, Compact Absorbing Box, and Orbit Boundedness -/

section InvariantRegion

/-- Sharp global Ricker upper bound: for `0 < c` and every real `u`, one has
`u * Real.exp (-c * u) ≤ 1 / (Real.exp 1 * c)`. -/
theorem mul_exp_neg_mul_le {c : ℝ} (hc : 0 < c) (u : ℝ) :
    u * Real.exp (-c * u) ≤ 1 / (Real.exp 1 * c) := by
  have h1 : c * u ≤ Real.exp (c * u - 1) := by
    have := Real.add_one_le_exp (c * u - 1)
    linarith
  have h2 : c * (u * Real.exp (-c * u)) ≤ Real.exp (-1) := by
    calc
      c * (u * Real.exp (-c * u)) = c * u * Real.exp (-c * u) := by ring
      _ ≤ Real.exp (c * u - 1) * Real.exp (-c * u) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-1) := by
        rw [← Real.exp_add]
        ring_nf
  rw [Real.exp_neg] at h2
  rw [one_div, mul_inv]
  exact (le_mul_inv_iff₀' hc).mpr h2

/-- The Ricker function `u ↦ u * Real.exp (-c * u)` attains the ceiling `1 / (Real.exp 1 * c)` at
`u = 1 / c` whenever `c ≠ 0`. -/
theorem mul_exp_neg_mul_at_inv {c : ℝ} (hc : c ≠ 0) :
    (1 / c) * Real.exp (-c * (1 / c)) = 1 / (Real.exp 1 * c) := by
  have hmul : -c * (1 / c) = -1 := by field_simp
  rw [hmul, Real.exp_neg]
  field_simp

/-- For `0 < c`, the Ricker function `u ↦ u * Real.exp (-c * u)` equals its global ceiling
`1 / (Real.exp 1 * c)` if and only if `u = 1 / c`. -/
theorem mul_exp_neg_mul_eq_iff {c : ℝ} (hc : 0 < c) (u : ℝ) :
    u * Real.exp (-c * u) = 1 / (Real.exp 1 * c) ↔ u = 1 / c := by
  refine ⟨fun heq ↦ ?_, fun hu ↦ hu ▸ mul_exp_neg_mul_at_inv hc.ne'⟩
  by_contra hne
  have hcu : c * u - 1 ≠ 0 := by
    intro h0
    apply hne
    rw [sub_eq_zero] at h0
    exact (eq_one_div_of_mul_eq_one_right h0)
  have hlt : c * u < Real.exp (c * u - 1) := by
    have := Real.add_one_lt_exp hcu
    linarith
  have hlt2 : c * (u * Real.exp (-c * u)) < Real.exp (-1) := by
    calc
      c * (u * Real.exp (-c * u)) = c * u * Real.exp (-c * u) := by ring
      _ < Real.exp (c * u - 1) * Real.exp (-c * u) :=
        mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
      _ = Real.exp (-1) := by
        rw [← Real.exp_add]
        ring_nf
  rw [heq, Real.exp_neg] at hlt2
  have hge : (Real.exp 1)⁻¹ ≤ c * (1 / (Real.exp 1 * c)) := by
    have hcne : c ≠ 0 := hc.ne'
    have hene : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    exact le_of_eq (by field_simp)
  linarith

/-- For `0 < c`, the Ricker function `u ↦ u * Real.exp (-c * u)` achieves its global maximum over
`ℝ` at `1 / c`. -/
theorem isMaxOn_mul_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    IsMaxOn (fun u : ℝ ↦ u * Real.exp (-c * u)) Set.univ (1 / c) := by
  intro u _
  change u * Real.exp (-c * u) ≤ (1 / c) * Real.exp (-c * (1 / c))
  rw [mul_exp_neg_mul_at_inv hc.ne']
  exact mul_exp_neg_mul_le hc u

/-- Maximum one-step larval recruitment ceiling $\hat{L} = b / (e c_1)$ of the LPAA model. -/
noncomputable def lpaaMaxLarvae (b c₁ : ℝ) : ℝ :=
  b / (Real.exp 1 * c₁)

theorem lpaaMaxLarvae_def (b c₁ : ℝ) :
    lpaaMaxLarvae b c₁ = b / (Real.exp 1 * c₁) :=
  rfl

theorem lpaaMaxLarvae_nonneg {b c₁ : ℝ} (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) :
    0 ≤ lpaaMaxLarvae b c₁ := by
  rw [lpaaMaxLarvae_def]
  positivity

theorem lpaaMaxLarvae_pos {b c₁ : ℝ} (hb : 0 < b) (hc₁ : 0 < c₁) :
    0 < lpaaMaxLarvae b c₁ := by
  rw [lpaaMaxLarvae_def]
  positivity

/-- Scaled Ricker upper bound: for `0 ≤ b`, `0 < c₁`, and every `u : ℝ`, one has
`b * u * Real.exp (-c₁ * u) ≤ lpaaMaxLarvae b c₁`. -/
theorem mul_mul_exp_neg_mul_le_lpaaMaxLarvae {b c₁ : ℝ} (hb : 0 ≤ b) (hc₁ : 0 < c₁) (u : ℝ) :
    b * u * Real.exp (-c₁ * u) ≤ lpaaMaxLarvae b c₁ := by
  rw [lpaaMaxLarvae_def, mul_assoc]
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (mul_exp_neg_mul_le hc₁ u) hb

/-- Maximum two-step pupal ceiling $\hat{P} = (1 - \mu_l) \hat{L}$ of the LPAA model. -/
noncomputable def lpaaMaxPupae (b μl c₁ : ℝ) : ℝ :=
  (1 - μl) * lpaaMaxLarvae b c₁

theorem lpaaMaxPupae_def (b μl c₁ : ℝ) :
    lpaaMaxPupae b μl c₁ = (1 - μl) * lpaaMaxLarvae b c₁ :=
  rfl

theorem lpaaMaxPupae_eq (b μl c₁ : ℝ) :
    lpaaMaxPupae b μl c₁ = b * (1 - μl) / (Real.exp 1 * c₁) := by
  rw [lpaaMaxPupae_def, lpaaMaxLarvae_def]
  ring

theorem lpaaMaxPupae_nonneg {b μl c₁ : ℝ} (hb : 0 ≤ b) (hμl : μl ≤ 1) (hc₁ : 0 ≤ c₁) :
    0 ≤ lpaaMaxPupae b μl c₁ :=
  mul_nonneg (sub_nonneg.mpr hμl) (lpaaMaxLarvae_nonneg hb hc₁)

theorem lpaaMaxPupae_pos {b μl c₁ : ℝ} (hb : 0 < b) (hμl : μl < 1) (hc₁ : 0 < c₁) :
    0 < lpaaMaxPupae b μl c₁ :=
  mul_pos (sub_pos.mpr hμl) (lpaaMaxLarvae_pos hb hc₁)

/-- Maximum three-step callow-adult ceiling $\hat{A}_1 = (1 - \mu_p) \hat{P}$ of the LPAA model. -/
noncomputable def lpaaMaxCallow (b μl μp c₁ : ℝ) : ℝ :=
  (1 - μp) * lpaaMaxPupae b μl c₁

theorem lpaaMaxCallow_def (b μl μp c₁ : ℝ) :
    lpaaMaxCallow b μl μp c₁ = (1 - μp) * lpaaMaxPupae b μl c₁ :=
  rfl

theorem lpaaMaxCallow_eq (b μl μp c₁ : ℝ) :
    lpaaMaxCallow b μl μp c₁ = b * (1 - μl) * (1 - μp) / (Real.exp 1 * c₁) := by
  rw [lpaaMaxCallow_def, lpaaMaxPupae_eq]
  ring

theorem lpaaMaxCallow_nonneg {b μl μp c₁ : ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hc₁ : 0 ≤ c₁) :
    0 ≤ lpaaMaxCallow b μl μp c₁ :=
  mul_nonneg (sub_nonneg.mpr hμp) (lpaaMaxPupae_nonneg hb hμl hc₁)

theorem lpaaMaxCallow_pos {b μl μp c₁ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hc₁ : 0 < c₁) :
    0 < lpaaMaxCallow b μl μp c₁ :=
  mul_pos (sub_pos.mpr hμp) (lpaaMaxPupae_pos hb hμl hc₁)

/-- Positively invariant compact absorbing box
$\Omega(M) = \{x \in \mathbb{R}_+^4 : x_0 \le \hat{L},\, x_1 \le \hat{P},\, x_2 \le \hat{A}_1,\,
x_3 \le \hat{A}_1 / \mu_a + M\}$ of the LPAA model. -/
def lpaaInvariantRegion (b μl μp μa c₁ M : ℝ) : Set (Fin 4 → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧
    x 0 ≤ lpaaMaxLarvae b c₁ ∧
    x 1 ≤ lpaaMaxPupae b μl c₁ ∧
    x 2 ≤ lpaaMaxCallow b μl μp c₁ ∧
    x 3 ≤ lpaaMaxCallow b μl μp c₁ / μa + M}

theorem lpaaInvariantRegion_def (b μl μp μa c₁ M : ℝ) :
    lpaaInvariantRegion b μl μp μa c₁ M =
      {x | (∀ i, 0 ≤ x i) ∧
        x 0 ≤ lpaaMaxLarvae b c₁ ∧
        x 1 ≤ lpaaMaxPupae b μl c₁ ∧
        x 2 ≤ lpaaMaxCallow b μl μp c₁ ∧
        x 3 ≤ lpaaMaxCallow b μl μp c₁ / μa + M} :=
  rfl

@[simp, grind =]
theorem mem_lpaaInvariantRegion_iff {b μl μp μa c₁ M : ℝ} {x : Fin 4 → ℝ} :
    x ∈ lpaaInvariantRegion b μl μp μa c₁ M ↔
      (∀ i, 0 ≤ x i) ∧
      x 0 ≤ lpaaMaxLarvae b c₁ ∧
      x 1 ≤ lpaaMaxPupae b μl c₁ ∧
      x 2 ≤ lpaaMaxCallow b μl μp c₁ ∧
      x 3 ≤ lpaaMaxCallow b μl μp c₁ / μa + M :=
  Iff.rfl

private noncomputable def lpaaBoxUpper (b μl μp μa c₁ M : ℝ) : Fin 4 → ℝ :=
  fun i ↦ match i with
  | ⟨0, _⟩ => lpaaMaxLarvae b c₁
  | ⟨1, _⟩ => lpaaMaxPupae b μl c₁
  | ⟨2, _⟩ => lpaaMaxCallow b μl μp c₁
  | ⟨3, _⟩ => lpaaMaxCallow b μl μp c₁ / μa + M

private theorem lpaaInvariantRegion_eq_Icc (b μl μp μa c₁ M : ℝ) :
    lpaaInvariantRegion b μl μp μa c₁ M = Set.Icc 0 (lpaaBoxUpper b μl μp μa c₁ M) := by
  ext x
  simp only [mem_lpaaInvariantRegion_iff, Set.mem_Icc, Pi.le_def, Pi.zero_apply]
  refine ⟨fun ⟨h0, hx0, hx1, hx2, hx3⟩ ↦ ⟨h0, fun i ↦ ?_⟩,
    fun ⟨h0, hu⟩ ↦ ⟨h0, hu 0, hu 1, hu 2, hu 3⟩⟩
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2
  · exact hx3

/-- The extinction state `0` belongs to `lpaaInvariantRegion b μl μp μa c₁ M` whenever `0 ≤ b`,
`μl ≤ 1`, `μp ≤ 1`, `0 ≤ μa`, `0 ≤ c₁`, and `0 ≤ M`. -/
theorem zero_mem_lpaaInvariantRegion {b μl μp μa c₁ M : ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa : 0 ≤ μa) (hc₁ : 0 ≤ c₁) (hM : 0 ≤ M) :
    (0 : Fin 4 → ℝ) ∈ lpaaInvariantRegion b μl μp μa c₁ M := by
  have hA₁ := lpaaMaxCallow_nonneg hb hμl hμp hc₁
  refine ⟨fun _ ↦ le_rfl, lpaaMaxLarvae_nonneg hb hc₁, lpaaMaxPupae_nonneg hb hμl hc₁, hA₁, ?_⟩
  simp only [Pi.zero_apply]
  exact add_nonneg (div_nonneg hA₁ hμa) hM

/-- `lpaaInvariantRegion` is monotone with respect to the mature-adult slack parameter `M`. -/
theorem lpaaInvariantRegion_mono {b μl μp μa c₁ M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) :
    lpaaInvariantRegion b μl μp μa c₁ M₁ ⊆ lpaaInvariantRegion b μl μp μa c₁ M₂ := by
  intro x ⟨h0, hx0, hx1, hx2, hx3⟩
  exact ⟨h0, hx0, hx1, hx2, hx3.trans (by linarith)⟩

/-- The absorbing box `lpaaInvariantRegion b μl μp μa c₁ M` is compact in `Fin 4 → ℝ`. -/
theorem isCompact_lpaaInvariantRegion (b μl μp μa c₁ M : ℝ) :
    IsCompact (lpaaInvariantRegion b μl μp μa c₁ M) := by
  rw [lpaaInvariantRegion_eq_Icc]
  exact isCompact_Icc

/-- The absorbing box `lpaaInvariantRegion b μl μp μa c₁ M` is closed in `Fin 4 → ℝ`. -/
theorem isClosed_lpaaInvariantRegion (b μl μp μa c₁ M : ℝ) :
    IsClosed (lpaaInvariantRegion b μl μp μa c₁ M) :=
  (isCompact_lpaaInvariantRegion b μl μp μa c₁ M).isClosed

/-- The absorbing box `lpaaInvariantRegion b μl μp μa c₁ M` is bounded in `Fin 4 → ℝ`. -/
theorem isBounded_lpaaInvariantRegion (b μl μp μa c₁ M : ℝ) :
    Bornology.IsBounded (lpaaInvariantRegion b μl μp μa c₁ M) :=
  (isCompact_lpaaInvariantRegion b μl μp μa c₁ M).isBounded

/-- Positive invariance of `lpaaInvariantRegion`: when `0 ≤ b`, `μl ≤ 1`, `μp ≤ 1`, `0 < μa`,
`μa ≤ 1`, `0 < c₁`, `0 ≤ c₂`, and `0 ≤ M`, `lpaaStep` maps `lpaaInvariantRegion` into itself. -/
theorem mapsTo_lpaaInvariantRegion {b μl μp μa c₁ c₂ M : ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hM : 0 ≤ M) :
    Set.MapsTo (lpaaStep b μl μp μa c₁ c₂)
      (lpaaInvariantRegion b μl μp μa c₁ M)
      (lpaaInvariantRegion b μl μp μa c₁ M) := by
  rintro x ⟨hx, hx0, hx1, hx2, hx3⟩
  refine ⟨lpaaStep_nonneg hb hμl hμp hμa₁ hx, ?_, ?_, ?_, ?_⟩
  · simpa only [lpaaStep_zero] using mul_mul_exp_neg_mul_le_lpaaMaxLarvae hb hc₁ (x 3)
  · simp only [lpaaStep_one, lpaaMaxPupae_def]
    exact mul_le_mul_of_nonneg_left hx0 (sub_nonneg.mpr hμl)
  · simp only [lpaaStep_two, lpaaMaxCallow_def]
    exact mul_le_mul_of_nonneg_left hx1 (sub_nonneg.mpr hμp)
  · simp only [lpaaStep_three]
    have hexp : Real.exp (-c₂ * x 3) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := hx 3; nlinarith)
    have hterm1 : x 2 * Real.exp (-c₂ * x 3) ≤ lpaaMaxCallow b μl μp c₁ :=
      (mul_le_of_le_one_right (hx 2) hexp).trans hx2
    have hterm2 : (1 - μa) * x 3 ≤
        (1 - μa) * (lpaaMaxCallow b μl μp c₁ / μa) + (1 - μa) * M := by
      have := mul_le_mul_of_nonneg_left hx3 (sub_nonneg.mpr hμa₁)
      linarith
    have hdiv : lpaaMaxCallow b μl μp c₁ + (1 - μa) * (lpaaMaxCallow b μl μp c₁ / μa) =
        lpaaMaxCallow b μl μp c₁ / μa := by
      have hne : μa ≠ 0 := hμa₀.ne'
      field_simp
      ring
    have hMle : (1 - μa) * M ≤ M := by nlinarith
    linarith

/-- Every forward iterate of `lpaaStep` starting in `lpaaInvariantRegion b μl μp μa c₁ M` remains
in `lpaaInvariantRegion b μl μp μa c₁ M`. -/
theorem iterate_mem_lpaaInvariantRegion {b μl μp μa c₁ c₂ M : ℝ} {x : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hM : 0 ≤ M)
    (hx : x ∈ lpaaInvariantRegion b μl μp μa c₁ M) (n : ℕ) :
    (lpaaStep b μl μp μa c₁ c₂)^[n] x ∈ lpaaInvariantRegion b μl μp μa c₁ M :=
  (mapsTo_lpaaInvariantRegion hb hμl hμp hμa₀ hμa₁ hc₁ hc₂ hM).iterate n hx

/-- After at least one step (`1 ≤ n`), the larval coordinate of any `lpaaStep` orbit is bounded
above by `lpaaMaxLarvae b c₁` whenever `0 ≤ b` and `0 < c₁`. -/
theorem iterate_lpaaStep_zero_le_maxLarvae {b c₁ : ℝ} (μl μp μa c₂ : ℝ) (x₀ : Fin 4 → ℝ)
    (hb : 0 ≤ b) (hc₁ : 0 < c₁) {n : ℕ} (hn : 1 ≤ n) :
    (lpaaStep b μl μp μa c₁ c₂)^[n] x₀ 0 ≤ lpaaMaxLarvae b c₁ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 m, Function.iterate_succ_apply', lpaaStep_zero]
  exact mul_mul_exp_neg_mul_le_lpaaMaxLarvae hb hc₁ _

/-- After at least two steps (`2 ≤ n`), the pupal coordinate of any `lpaaStep` orbit is bounded
above by `lpaaMaxPupae b μl c₁` whenever `0 ≤ b`, `μl ≤ 1`, and `0 < c₁`. -/
theorem iterate_lpaaStep_one_le_maxPupae {b μl c₁ : ℝ} (μp μa c₂ : ℝ) (x₀ : Fin 4 → ℝ)
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hc₁ : 0 < c₁) {n : ℕ} (hn : 2 ≤ n) :
    (lpaaStep b μl μp μa c₁ c₂)^[n] x₀ 1 ≤ lpaaMaxPupae b μl c₁ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hstep : (lpaaStep b μl μp μa c₁ c₂)^[2 + m] x₀ 1 =
      (1 - μl) * (lpaaStep b μl μp μa c₁ c₂)^[1 + m] x₀ 0 := by
    rw [show 2 + m = (1 + m) + 1 by omega, Function.iterate_succ_apply', lpaaStep_one]
  rw [hstep, lpaaMaxPupae_def]
  exact mul_le_mul_of_nonneg_left
    (iterate_lpaaStep_zero_le_maxLarvae μl μp μa c₂ x₀ hb hc₁ (by omega))
    (sub_nonneg.mpr hμl)

/-- After at least three steps (`3 ≤ n`), the callow-adult coordinate of any `lpaaStep` orbit is
bounded above by `lpaaMaxCallow b μl μp c₁` whenever `0 ≤ b`, `μl ≤ 1`, `μp ≤ 1`, and `0 < c₁`. -/
theorem iterate_lpaaStep_two_le_maxCallow {b μl μp c₁ : ℝ} (μa c₂ : ℝ) (x₀ : Fin 4 → ℝ)
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hc₁ : 0 < c₁) {n : ℕ} (hn : 3 ≤ n) :
    (lpaaStep b μl μp μa c₁ c₂)^[n] x₀ 2 ≤ lpaaMaxCallow b μl μp c₁ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hstep : (lpaaStep b μl μp μa c₁ c₂)^[3 + m] x₀ 2 =
      (1 - μp) * (lpaaStep b μl μp μa c₁ c₂)^[2 + m] x₀ 1 := by
    rw [show 3 + m = (2 + m) + 1 by omega, Function.iterate_succ_apply', lpaaStep_two]
  rw [hstep, lpaaMaxCallow_def]
  exact mul_le_mul_of_nonneg_left
    (iterate_lpaaStep_one_le_maxPupae μp μa c₂ x₀ hb hμl hc₁ (by omega))
    (sub_nonneg.mpr hμp)

/-- For any nonnegative initial state `x₀`, the third iterate `(lpaaStep b μl μp μa c₁ c₂)^[3] x₀`
lies in `lpaaInvariantRegion b μl μp μa c₁ ((lpaaStep b μl μp μa c₁ c₂)^[3] x₀ 3)`. -/
theorem iterate_three_mem_lpaaInvariantRegion {b μl μp μa c₁ : ℝ} (c₂ : ℝ) {x₀ : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa₀ : 0 ≤ μa) (hμa₁ : μa ≤ 1)
    (hc₁ : 0 < c₁) (hx₀ : ∀ i, 0 ≤ x₀ i) :
    (lpaaStep b μl μp μa c₁ c₂)^[3] x₀ ∈
      lpaaInvariantRegion b μl μp μa c₁ ((lpaaStep b μl μp μa c₁ c₂)^[3] x₀ 3) := by
  refine ⟨iterate_lpaaStep_nonneg hb hμl hμp hμa₁ hx₀ 3,
    iterate_lpaaStep_zero_le_maxLarvae μl μp μa c₂ x₀ hb hc₁ (by omega),
    iterate_lpaaStep_one_le_maxPupae μp μa c₂ x₀ hb hμl hc₁ (by omega),
    iterate_lpaaStep_two_le_maxCallow μa c₂ x₀ hb hμl hμp hc₁ (by omega), ?_⟩
  have hdiv : 0 ≤ lpaaMaxCallow b μl μp c₁ / μa :=
    div_nonneg (lpaaMaxCallow_nonneg hb hμl hμp hc₁.le) hμa₀
  linarith

/-- Finite-time absorption of nonnegative orbits: for every nonnegative initial state `x₀` and all
`n ≥ 3`, the `n`-th iterate of `lpaaStep` belongs to the compact invariant box with slack parameter
`M = (lpaaStep b μl μp μa c₁ c₂)^[3] x₀ 3`. -/
theorem iterate_mem_lpaaInvariantRegion_of_three_le {b μl μp μa c₁ c₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hx₀ : ∀ i, 0 ≤ x₀ i) {n : ℕ} (hn : 3 ≤ n) :
    (lpaaStep b μl μp μa c₁ c₂)^[n] x₀ ∈
      lpaaInvariantRegion b μl μp μa c₁ ((lpaaStep b μl μp μa c₁ c₂)^[3] x₀ 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 3 m, Function.iterate_add_apply]
  exact iterate_mem_lpaaInvariantRegion hb hμl hμp hμa₀ hμa₁ hc₁ hc₂
    (iterate_lpaaStep_nonneg hb hμl hμp hμa₁ hx₀ 3 3)
    (iterate_three_mem_lpaaInvariantRegion c₂ hb hμl hμp hμa₀.le hμa₁ hc₁ hx₀) m

/-- Global boundedness of nonnegative LPAA orbits: when `0 ≤ b`, `μl ≤ 1`, `μp ≤ 1`, `0 < μa`,
`μa ≤ 1`, `0 < c₁`, and `0 ≤ c₂`, the forward orbit of every nonnegative initial state `x₀` is
bounded in `Fin 4 → ℝ`. -/
theorem isBounded_range_iterate_lpaaStep {b μl μp μa c₁ c₂ : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hx₀ : ∀ i, 0 ≤ x₀ i) :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[n] x₀) := by
  let f := lpaaStep b μl μp μa c₁ c₂
  let initSet : Set (Fin 4 → ℝ) := {x₀, f^[1] x₀, f^[2] x₀}
  have hinit : Bornology.IsBounded initSet :=
    (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _))).isBounded
  have hbox : Bornology.IsBounded (lpaaInvariantRegion b μl μp μa c₁ (f^[3] x₀ 3)) :=
    isBounded_lpaaInvariantRegion b μl μp μa c₁ (f^[3] x₀ 3)
  refine (hinit.union hbox).subset ?_
  rintro _ ⟨n, rfl⟩
  by_cases hn : 3 ≤ n
  · exact Or.inr (iterate_mem_lpaaInvariantRegion_of_three_le hb hμl hμp hμa₀ hμa₁ hc₁ hc₂ hx₀ hn)
  · rcases n with _ | _ | _ | n
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · omega

end InvariantRegion

/-! ### Net Reproductive Number, Supercritical Unboundedness at $c_1 = c_2 = 0$, and Equilibria -/

section Equilibria

/-- Net reproductive number $R_0 = b (1 - \mu_l) (1 - \mu_p) / \mu_a$ of the 4-stage LPAA model,
giving the expected number of surviving mature-adult offspring produced per mature adult over its
lifetime in the absence of cannibalism. -/
noncomputable def lpaaReproductionNumber (b μl μp μa : ℝ) : ℝ :=
  b * (1 - μl) * (1 - μp) / μa

theorem lpaaReproductionNumber_def (b μl μp μa : ℝ) :
    lpaaReproductionNumber b μl μp μa = b * (1 - μl) * (1 - μp) / μa :=
  rfl

theorem lpaaReproductionNumber_nonneg {b μl μp μa : ℝ}
    (hb : 0 ≤ b) (hμl : μl ≤ 1) (hμp : μp ≤ 1) (hμa : 0 ≤ μa) :
    0 ≤ lpaaReproductionNumber b μl μp μa := by
  rw [lpaaReproductionNumber_def]
  exact div_nonneg (mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hμl)) (sub_nonneg.mpr hμp)) hμa

theorem lpaaReproductionNumber_pos {b μl μp μa : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) :
    0 < lpaaReproductionNumber b μl μp μa := by
  rw [lpaaReproductionNumber_def]
  exact div_pos (mul_pos (mul_pos hb (sub_pos.mpr hμl)) (sub_pos.mpr hμp)) hμa

theorem one_lt_lpaaReproductionNumber_iff {b μl μp μa : ℝ} (hμa : 0 < μa) :
    1 < lpaaReproductionNumber b μl μp μa ↔ μa < b * (1 - μl) * (1 - μp) := by
  rw [lpaaReproductionNumber_def, one_lt_div hμa]

theorem lpaaReproductionNumber_lt_one_iff {b μl μp μa : ℝ} (hμa : 0 < μa) :
    lpaaReproductionNumber b μl μp μa < 1 ↔ b * (1 - μl) * (1 - μp) < μa := by
  rw [lpaaReproductionNumber_def, div_lt_one hμa]

theorem lpaaReproductionNumber_le_one_iff {b μl μp μa : ℝ} (hμa : 0 < μa) :
    lpaaReproductionNumber b μl μp μa ≤ 1 ↔ b * (1 - μl) * (1 - μp) ≤ μa := by
  rw [lpaaReproductionNumber_def, div_le_one hμa]

/-- The asymptotic mature-adult ceiling $\hat{A}_1 / \mu_a$ equals $R_0 / (e c_1)$. -/
theorem lpaaMaxCallow_div_eq_reproductionNumber_div (b μl μp μa c₁ : ℝ) :
    lpaaMaxCallow b μl μp c₁ / μa = lpaaReproductionNumber b μl μp μa / (Real.exp 1 * c₁) := by
  rw [lpaaMaxCallow_eq, lpaaReproductionNumber_def, div_div, div_div, mul_comm (Real.exp 1 * c₁)]

/-- Sharpness of the $c_1 > 0$ boundedness hypothesis: in the cannibalism-free supercritical regime
($c_1 = c_2 = 0$ and $R_0 > 1$), the forward orbit of every nonzero nonnegative initial state `x₀`
is unbounded. -/
theorem not_isBounded_range_iterate_lpaaStep_of_c_eq_zero {b μl μp μa : ℝ} {x₀ : Fin 4 → ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa ≤ 1)
    (hR₀ : 1 < lpaaReproductionNumber b μl μp μa) (hx₀ : ∀ i, 0 ≤ x₀ i) (hne : x₀ ≠ 0) :
    ¬ Bornology.IsBounded (Set.range fun n : ℕ ↦ (lpaaStep b μl μp μa 0 0)^[n] x₀) := by
  have hβ : μa < b * (1 - μl) * (1 - μp) :=
    (one_lt_lpaaReproductionNumber_iff hμa₀).mp hR₀
  have hcont : Continuous (fun r : ℝ ↦ r ^ 3 * (r - 1 + μa)) := by fun_prop
  have htend : Tendsto (fun r : ℝ ↦ r ^ 3 * (r - 1 + μa)) (𝓝[>] 1) (𝓝 μa) := by
    have ht0 : Tendsto (fun r : ℝ ↦ r ^ 3 * (r - 1 + μa)) (𝓝[>] 1)
        (𝓝 ((1 : ℝ) ^ 3 * (1 - 1 + μa))) :=
      (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [show (1 : ℝ) ^ 3 * (1 - 1 + μa) = μa by ring] at ht0
  have hev : ∀ᶠ r in 𝓝[>] (1 : ℝ), r ^ 3 * (r - 1 + μa) < b * (1 - μl) * (1 - μp) :=
    htend.eventually (gt_mem_nhds hβ)
  obtain ⟨r, hr_lt, hr_gt⟩ := (hev.and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := zero_lt_one.trans hr_gt
  let w0 : ℝ := (1 - μl) * (1 - μp) / r ^ 3
  let w1 : ℝ := (1 - μp) / r ^ 2
  let w2 : ℝ := 1 / r
  let W : (Fin 4 → ℝ) → ℝ := fun y ↦ w0 * y 0 + w1 * y 1 + w2 * y 2 + y 3
  have hw0 : 0 < w0 := div_pos (mul_pos (sub_pos.mpr hμl) (sub_pos.mpr hμp)) (pow_pos hr0 3)
  have hw1 : 0 < w1 := div_pos (sub_pos.mpr hμp) (pow_pos hr0 2)
  have hw2 : 0 < w2 := div_pos one_pos hr0
  have hcoeff : r ≤ b * w0 + (1 - μa) := by
    have hdiv : r - 1 + μa ≤ b * (1 - μl) * (1 - μp) / r ^ 3 :=
      (le_div_iff₀' (pow_pos hr0 3)).mpr hr_lt.le
    have heq : b * w0 = b * (1 - μl) * (1 - μp) / r ^ 3 := by
      dsimp only [w0]
      ring
    linarith
  have hstep : ∀ y : Fin 4 → ℝ, (∀ i, 0 ≤ y i) → r * W y ≤ W (lpaaStep b μl μp μa 0 0 y) := by
    intro y hy
    have hrne : r ≠ 0 := hr0.ne'
    have hid : W (lpaaStep b μl μp μa 0 0 y) =
        r * (w0 * y 0 + w1 * y 1 + w2 * y 2) + (b * w0 + (1 - μa)) * y 3 := by
      dsimp only [W, w0, w1, w2]
      simp only [lpaaStep_zero, lpaaStep_one, lpaaStep_two, lpaaStep_three,
        neg_zero, zero_mul, Real.exp_zero, mul_one]
      field_simp
      ring
    rw [hid]
    have hy3 : r * y 3 ≤ (b * w0 + (1 - μa)) * y 3 :=
      mul_le_mul_of_nonneg_right hcoeff (hy 3)
    dsimp only [W]
    linarith
  have hiter : ∀ n : ℕ, r ^ n * W x₀ ≤ W ((lpaaStep b μl μp μa 0 0)^[n] x₀) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc
        r * r ^ n * W x₀ = r * (r ^ n * W x₀) := by ring
        _ ≤ r * W ((lpaaStep b μl μp μa 0 0)^[n] x₀) := mul_le_mul_of_nonneg_left ih hr0.le
        _ ≤ W (lpaaStep b μl μp μa 0 0 ((lpaaStep b μl μp μa 0 0)^[n] x₀)) :=
          hstep _ (iterate_lpaaStep_nonneg hb.le hμl.le hμp.le hμa₁ hx₀ n)
  have hWx₀ : 0 < W x₀ := by
    have hex : ∃ i : Fin 4, 0 < x₀ i := by
      by_contra! hall
      apply hne
      ext i
      exact le_antisymm (hall i) (hx₀ i)
    obtain ⟨i, hi⟩ := hex
    have h0 := mul_nonneg hw0.le (hx₀ 0)
    have h1 := mul_nonneg hw1.le (hx₀ 1)
    have h2 := mul_nonneg hw2.le (hx₀ 2)
    have h3 := hx₀ 3
    dsimp only [W]
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      have := mul_pos hw0 hi
      linarith
    · simp only [Fin.mk_one] at hi
      have := mul_pos hw1 hi
      linarith
    · simp only [Fin.reduceFinMk] at hi
      have := mul_pos hw2 hi
      linarith
    · simp only [Fin.reduceFinMk] at hi
      linarith
  intro hbdd
  rw [Metric.isBounded_iff_subset_closedBall 0] at hbdd
  obtain ⟨B, hB⟩ := hbdd
  have hWle : ∀ y : Fin 4 → ℝ, W y ≤ (w0 + w1 + w2 + 1) * ‖y‖ := by
    intro y
    have hy0 : y 0 ≤ ‖y‖ := (Real.le_norm_self (y 0)).trans (norm_le_pi_norm y 0)
    have hy1 : y 1 ≤ ‖y‖ := (Real.le_norm_self (y 1)).trans (norm_le_pi_norm y 1)
    have hy2 : y 2 ≤ ‖y‖ := (Real.le_norm_self (y 2)).trans (norm_le_pi_norm y 2)
    have hy3 : y 3 ≤ ‖y‖ := (Real.le_norm_self (y 3)).trans (norm_le_pi_norm y 3)
    have m0 := mul_le_mul_of_nonneg_left hy0 hw0.le
    have m1 := mul_le_mul_of_nonneg_left hy1 hw1.le
    have m2 := mul_le_mul_of_nonneg_left hy2 hw2.le
    dsimp only [W]
    linarith
  have hbound : ∀ n : ℕ, r ^ n * W x₀ ≤ (w0 + w1 + w2 + 1) * max B 0 := by
    intro n
    have hmem : (lpaaStep b μl μp μa 0 0)^[n] x₀ ∈ Metric.closedBall (0 : Fin 4 → ℝ) B :=
      hB ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hnorm : ‖(lpaaStep b μl μp μa 0 0)^[n] x₀‖ ≤ max B 0 := hmem.trans (le_max_left B 0)
    exact (hiter n).trans ((hWle _).trans
      (mul_le_mul_of_nonneg_left hnorm (by positivity)))
  have htend_top : Tendsto (fun n : ℕ ↦ r ^ n * W x₀) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr_gt).atTop_mul_const hWx₀
  obtain ⟨n, hn⟩ := (htend_top.eventually_gt_atTop ((w0 + w1 + w2 + 1) * max B 0)).exists
  exact (hn.not_ge (hbound n))

/-- Concrete witness demonstrating that nonnegative LPAA orbits can be unbounded when $c_1 = 0$:
at `(b, μl, μp, μa, c₁, c₂) = (2, 0, 0, 1, 0, 0)` and initial state `fun _ ↦ 1`, the forward orbit
is unbounded. -/
theorem exists_not_isBounded_range_iterate_lpaaStep_zero_cannibalism :
    ¬ Bornology.IsBounded
      (Set.range fun n : ℕ ↦ (lpaaStep 2 0 0 1 0 0)^[n] (fun _ ↦ 1)) := by
  refine not_isBounded_range_iterate_lpaaStep_of_c_eq_zero
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    (fun _ ↦ by norm_num) ?_
  · rw [lpaaReproductionNumber_def]
    norm_num
  · intro h
    have : (1 : ℝ) = 0 := congr_fun h 0
    norm_num at this

/-- Extinction (trivial) steady state $E^0 = (0, 0, 0, 0)$ of the 4-stage LPAA model. -/
def lpaaExtinctionState : Fin 4 → ℝ := 0

theorem lpaaExtinctionState_def : lpaaExtinctionState = 0 :=
  rfl

@[simp, grind =]
theorem lpaaExtinctionState_apply (i : Fin 4) :
    lpaaExtinctionState i = 0 :=
  rfl

@[simp]
theorem lpaaStep_lpaaExtinctionState (b μl μp μa c₁ c₂ : ℝ) :
    lpaaStep b μl μp μa c₁ c₂ lpaaExtinctionState = lpaaExtinctionState :=
  lpaaStep_zero_state b μl μp μa c₁ c₂

/-- The extinction state `lpaaExtinctionState` is a fixed point of `lpaaStep` for all parameter
values. -/
theorem isFixedPt_lpaaExtinctionState (b μl μp μa c₁ c₂ : ℝ) :
    Function.IsFixedPt (lpaaStep b μl μp μa c₁ c₂) lpaaExtinctionState :=
  lpaaStep_lpaaExtinctionState b μl μp μa c₁ c₂

/-- Mature-adult coordinate $A_2^* = \ln(R_0) / (c_1 + c_2)$ of the interior steady state of the
4-stage LPAA model. -/
noncomputable def lpaaPositiveMature (b μl μp μa c₁ c₂ : ℝ) : ℝ :=
  Real.log (lpaaReproductionNumber b μl μp μa) / (c₁ + c₂)

theorem lpaaPositiveMature_def (b μl μp μa c₁ c₂ : ℝ) :
    lpaaPositiveMature b μl μp μa c₁ c₂ =
      Real.log (lpaaReproductionNumber b μl μp μa) / (c₁ + c₂) :=
  rfl

/-- Under `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, and `0 < c₁ + c₂`, the mature-adult equilibrium
value `lpaaPositiveMature` is strictly positive if and only if `1 < lpaaReproductionNumber`. -/
theorem lpaaPositiveMature_pos_iff {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : 0 < c₁ + c₂) :
    0 < lpaaPositiveMature b μl μp μa c₁ c₂ ↔ 1 < lpaaReproductionNumber b μl μp μa := by
  rw [lpaaPositiveMature_def, div_pos_iff_of_pos_right hc,
    Real.log_pos_iff (lpaaReproductionNumber_pos hb hμl hμp hμa).le]

theorem lpaaPositiveMature_pos {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : 0 < c₁ + c₂)
    (hR₀ : 1 < lpaaReproductionNumber b μl μp μa) :
    0 < lpaaPositiveMature b μl μp μa c₁ c₂ :=
  (lpaaPositiveMature_pos_iff hb hμl hμp hμa hc).mpr hR₀

/-- Exponential cannibalism-survival identity at `lpaaPositiveMature`:
$\exp(-(c_1 + c_2) A_2^*) = R_0^{-1}$ whenever $R_0 > 0$ and $c_1 + c_2 \ne 0$. -/
theorem exp_neg_add_mul_lpaaPositiveMature {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : c₁ + c₂ ≠ 0) :
    Real.exp (-(c₁ + c₂) * lpaaPositiveMature b μl μp μa c₁ c₂) =
      (lpaaReproductionNumber b μl μp μa)⁻¹ := by
  have hRpos := lpaaReproductionNumber_pos hb hμl hμp hμa
  have hmul : -(c₁ + c₂) * lpaaPositiveMature b μl μp μa c₁ c₂ =
      -Real.log (lpaaReproductionNumber b μl μp μa) := by
    rw [lpaaPositiveMature_def]
    field_simp
  rw [hmul, Real.exp_neg, Real.exp_log hRpos]

/-- Closed-form interior steady state $E^* = (L^*, P^*, A_1^*, A_2^*)$ of the 4-stage LPAA model. -/
noncomputable def lpaaPositiveState (b μl μp μa c₁ c₂ : ℝ) : Fin 4 → ℝ :=
  let a₂ := lpaaPositiveMature b μl μp μa c₁ c₂
  fun i ↦ match i with
  | ⟨0, _⟩ => b * a₂ * Real.exp (-c₁ * a₂)
  | ⟨1, _⟩ => (1 - μl) * (b * a₂ * Real.exp (-c₁ * a₂))
  | ⟨2, _⟩ => (1 - μp) * (1 - μl) * (b * a₂ * Real.exp (-c₁ * a₂))
  | ⟨3, _⟩ => a₂

theorem lpaaPositiveState_def (b μl μp μa c₁ c₂ : ℝ) :
    lpaaPositiveState b μl μp μa c₁ c₂ =
      let a₂ := lpaaPositiveMature b μl μp μa c₁ c₂
      fun i ↦ match i with
      | ⟨0, _⟩ => b * a₂ * Real.exp (-c₁ * a₂)
      | ⟨1, _⟩ => (1 - μl) * (b * a₂ * Real.exp (-c₁ * a₂))
      | ⟨2, _⟩ => (1 - μp) * (1 - μl) * (b * a₂ * Real.exp (-c₁ * a₂))
      | ⟨3, _⟩ => a₂ :=
  rfl

@[simp, grind =]
theorem lpaaPositiveState_zero (b μl μp μa c₁ c₂ : ℝ) :
    lpaaPositiveState b μl μp μa c₁ c₂ 0 =
      b * lpaaPositiveMature b μl μp μa c₁ c₂ *
        Real.exp (-c₁ * lpaaPositiveMature b μl μp μa c₁ c₂) :=
  rfl

@[simp, grind =]
theorem lpaaPositiveState_one (b μl μp μa c₁ c₂ : ℝ) :
    lpaaPositiveState b μl μp μa c₁ c₂ 1 =
      (1 - μl) * (b * lpaaPositiveMature b μl μp μa c₁ c₂ *
        Real.exp (-c₁ * lpaaPositiveMature b μl μp μa c₁ c₂)) :=
  rfl

@[simp, grind =]
theorem lpaaPositiveState_two (b μl μp μa c₁ c₂ : ℝ) :
    lpaaPositiveState b μl μp μa c₁ c₂ 2 =
      (1 - μp) * (1 - μl) * (b * lpaaPositiveMature b μl μp μa c₁ c₂ *
        Real.exp (-c₁ * lpaaPositiveMature b μl μp μa c₁ c₂)) :=
  rfl

@[simp, grind =]
theorem lpaaPositiveState_three (b μl μp μa c₁ c₂ : ℝ) :
    lpaaPositiveState b μl μp μa c₁ c₂ 3 = lpaaPositiveMature b μl μp μa c₁ c₂ :=
  rfl

theorem lpaaPositiveState_one_eq (b μl μp μa c₁ c₂ : ℝ) :
    lpaaPositiveState b μl μp μa c₁ c₂ 1 = (1 - μl) * lpaaPositiveState b μl μp μa c₁ c₂ 0 :=
  rfl

theorem lpaaPositiveState_two_eq (b μl μp μa c₁ c₂ : ℝ) :
    lpaaPositiveState b μl μp μa c₁ c₂ 2 = (1 - μp) * lpaaPositiveState b μl μp μa c₁ c₂ 1 := by
  simp only [lpaaPositiveState_two, lpaaPositiveState_one, mul_assoc]

/-- Equilibrium mature-adult recruitment balance $A_1^* \exp(-c_2 A_2^*) = \mu_a A_2^*$. -/
theorem lpaaPositiveState_two_mul_exp {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : c₁ + c₂ ≠ 0) :
    lpaaPositiveState b μl μp μa c₁ c₂ 2 *
      Real.exp (-c₂ * lpaaPositiveState b μl μp μa c₁ c₂ 3) =
      μa * lpaaPositiveState b μl μp μa c₁ c₂ 3 := by
  let a₂ := lpaaPositiveMature b μl μp μa c₁ c₂
  have hexp : Real.exp (-c₁ * a₂) * Real.exp (-c₂ * a₂) =
      (lpaaReproductionNumber b μl μp μa)⁻¹ := by
    rw [← Real.exp_add, show -c₁ * a₂ + -c₂ * a₂ = -(c₁ + c₂) * a₂ by ring]
    exact exp_neg_add_mul_lpaaPositiveMature hb hμl hμp hμa hc
  calc
    lpaaPositiveState b μl μp μa c₁ c₂ 2 *
        Real.exp (-c₂ * lpaaPositiveState b μl μp μa c₁ c₂ 3) =
        b * (1 - μl) * (1 - μp) * a₂ * (Real.exp (-c₁ * a₂) * Real.exp (-c₂ * a₂)) := by
      simp only [lpaaPositiveState_two, lpaaPositiveState_three]
      ring
    _ = b * (1 - μl) * (1 - μp) * a₂ * (lpaaReproductionNumber b μl μp μa)⁻¹ := by rw [hexp]
    _ = μa * a₂ := by
      rw [lpaaReproductionNumber_def, inv_div]
      have hbne : b ≠ 0 := hb.ne'
      have hμlne : 1 - μl ≠ 0 := (sub_pos.mpr hμl).ne'
      have hμpne : 1 - μp ≠ 0 := (sub_pos.mpr hμp).ne'
      field_simp
    _ = μa * lpaaPositiveState b μl μp μa c₁ c₂ 3 := rfl

/-- Under `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, and `0 < c₁ + c₂`, every component of
`lpaaPositiveState` is strictly positive if and only if `1 < lpaaReproductionNumber`. -/
theorem forall_lpaaPositiveState_pos_iff {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : 0 < c₁ + c₂) :
    (∀ i, 0 < lpaaPositiveState b μl μp μa c₁ c₂ i) ↔ 1 < lpaaReproductionNumber b μl μp μa := by
  refine ⟨fun hall ↦ (lpaaPositiveMature_pos_iff hb hμl hμp hμa hc).mp (hall 3), fun hR₀ i ↦ ?_⟩
  have ha₂ : 0 < lpaaPositiveMature b μl μp μa c₁ c₂ :=
    lpaaPositiveMature_pos hb hμl hμp hμa hc hR₀
  have h0 : 0 < b * lpaaPositiveMature b μl μp μa c₁ c₂ *
      Real.exp (-c₁ * lpaaPositiveMature b μl μp μa c₁ c₂) :=
    mul_pos (mul_pos hb ha₂) (Real.exp_pos _)
  fin_cases i
  · exact h0
  · exact mul_pos (sub_pos.mpr hμl) h0
  · exact mul_pos (mul_pos (sub_pos.mpr hμp) (sub_pos.mpr hμl)) h0
  · exact ha₂

theorem lpaaPositiveState_pos {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : 0 < c₁ + c₂)
    (hR₀ : 1 < lpaaReproductionNumber b μl μp μa) (i : Fin 4) :
    0 < lpaaPositiveState b μl μp μa c₁ c₂ i :=
  (forall_lpaaPositiveState_pos_iff hb hμl hμp hμa hc).mpr hR₀ i

theorem lpaaPositiveState_ne_zero {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : 0 < c₁ + c₂)
    (hR₀ : 1 < lpaaReproductionNumber b μl μp μa) :
    lpaaPositiveState b μl μp μa c₁ c₂ ≠ 0 := by
  intro h0
  have := lpaaPositiveState_pos hb hμl hμp hμa hc hR₀ 3
  rw [h0, Pi.zero_apply] at this
  exact lt_irrefl 0 this

/-- Whenever `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, and `c₁ + c₂ ≠ 0`, `lpaaPositiveState` is a
fixed point of `lpaaStep`. -/
theorem isFixedPt_lpaaPositiveState {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : c₁ + c₂ ≠ 0) :
    Function.IsFixedPt (lpaaStep b μl μp μa c₁ c₂) (lpaaPositiveState b μl μp μa c₁ c₂) := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · simp only [Fin.reduceFinMk, lpaaStep_two, lpaaPositiveState_two_eq]
  · simp only [Fin.reduceFinMk, lpaaStep_three, lpaaPositiveState_three]
    have hbal := lpaaPositiveState_two_mul_exp hb hμl hμp hμa hc
    rw [lpaaPositiveState_three] at hbal
    linarith

/-- Full fixed-point classification on `Fin 4 → ℝ`: whenever `0 < b`, `μl < 1`, `μp < 1`,
`0 < μa`, and `c₁ + c₂ ≠ 0`, a vector `x : Fin 4 → ℝ` is a fixed point of `lpaaStep` if and only if
`x = 0` or `x = lpaaPositiveState b μl μp μa c₁ c₂`. -/
theorem isFixedPt_lpaaStep_iff {b μl μp μa c₁ c₂ : ℝ} {x : Fin 4 → ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : c₁ + c₂ ≠ 0) :
    Function.IsFixedPt (lpaaStep b μl μp μa c₁ c₂) x ↔
      x = 0 ∨ x = lpaaPositiveState b μl μp μa c₁ c₂ := by
  refine ⟨fun hfix ↦ ?_, fun h ↦ ?_⟩
  · have hx0 : b * x 3 * Real.exp (-c₁ * x 3) = x 0 := congr_fun hfix 0
    have hx1 : (1 - μl) * x 0 = x 1 := congr_fun hfix 1
    have hx2 : (1 - μp) * x 1 = x 2 := congr_fun hfix 2
    have hx3 : x 2 * Real.exp (-c₂ * x 3) + (1 - μa) * x 3 = x 3 := congr_fun hfix 3
    by_cases hx3_zero : x 3 = 0
    · left
      ext i
      fin_cases i
      · simp [← hx0, hx3_zero]
      · simp [← hx1, ← hx0, hx3_zero]
      · simp [← hx2, ← hx1, ← hx0, hx3_zero]
      · exact hx3_zero
    · right
      have hsub : b * (1 - μl) * (1 - μp) * x 3 * Real.exp (-(c₁ + c₂) * x 3) = μa * x 3 := by
        have hexp : Real.exp (-c₁ * x 3) * Real.exp (-c₂ * x 3) =
            Real.exp (-(c₁ + c₂) * x 3) := by
          rw [← Real.exp_add]
          ring_nf
        have h2exp : x 2 * Real.exp (-c₂ * x 3) =
            b * (1 - μl) * (1 - μp) * x 3 * (Real.exp (-c₁ * x 3) * Real.exp (-c₂ * x 3)) := by
          rw [← hx2, ← hx1, ← hx0]
          ring
        rw [hexp] at h2exp
        linarith
      have hprod_pos : 0 < b * (1 - μl) * (1 - μp) :=
        mul_pos (mul_pos hb (sub_pos.mpr hμl)) (sub_pos.mpr hμp)
      have hexp_eq : Real.exp (-(c₁ + c₂) * x 3) = (lpaaReproductionNumber b μl μp μa)⁻¹ := by
        have hcancel : b * (1 - μl) * (1 - μp) * Real.exp (-(c₁ + c₂) * x 3) = μa :=
          mul_right_cancel₀ hx3_zero (by linarith)
        rw [lpaaReproductionNumber_def, inv_div]
        exact eq_div_of_mul_eq hprod_pos.ne' (by linarith)
      have hlog : -(c₁ + c₂) * x 3 = -Real.log (lpaaReproductionNumber b μl μp μa) := by
        have := congr_arg Real.log hexp_eq
        simpa only [Real.log_exp, Real.log_inv] using this
      have ha₂ : x 3 = lpaaPositiveMature b μl μp μa c₁ c₂ := by
        rw [lpaaPositiveMature_def]
        apply eq_div_of_mul_eq hc
        linarith
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, ← hx0, ha₂, lpaaPositiveState_zero]
      · simp only [Fin.mk_one, ← hx1, ← hx0, ha₂, lpaaPositiveState_one]
      · simp only [Fin.reduceFinMk, ← hx2, ← hx1, ← hx0, ha₂, lpaaPositiveState_two, mul_assoc]
      · exact ha₂
  · rcases h with rfl | rfl
    · exact lpaaStep_zero_state b μl μp μa c₁ c₂
    · exact isFixedPt_lpaaPositiveState hb hμl hμp hμa hc

/-- Subcritical and critical uniqueness: when `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `0 < c₁ + c₂`,
and `lpaaReproductionNumber b μl μp μa ≤ 1`, the extinction state `0` is the unique nonnegative
fixed point of `lpaaStep`. -/
theorem isFixedPt_lpaaStep_nonneg_iff_eq_zero {b μl μp μa c₁ c₂ : ℝ} {x : Fin 4 → ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : 0 < c₁ + c₂)
    (hR₀ : lpaaReproductionNumber b μl μp μa ≤ 1) (hx : ∀ i, 0 ≤ x i) :
    Function.IsFixedPt (lpaaStep b μl μp μa c₁ c₂) x ↔ x = 0 := by
  rw [isFixedPt_lpaaStep_iff hb hμl hμp hμa hc.ne']
  refine ⟨fun h ↦ ?_, Or.inl⟩
  rcases h with rfl | rfl
  · rfl
  · have hlog_le : Real.log (lpaaReproductionNumber b μl μp μa) ≤ 0 :=
      Real.log_nonpos (lpaaReproductionNumber_pos hb hμl hμp hμa).le hR₀
    have ha₂_le : lpaaPositiveMature b μl μp μa c₁ c₂ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hlog_le hc.le
    have ha₂_zero : lpaaPositiveMature b μl μp μa c₁ c₂ = 0 :=
      le_antisymm ha₂_le (hx 3)
    ext i
    fin_cases i <;> simp [ha₂_zero]

/-- A nonzero vector `x : Fin 4 → ℝ` is a fixed point of `lpaaStep` if and only if
`x = lpaaPositiveState b μl μp μa c₁ c₂`. -/
theorem isFixedPt_lpaaStep_of_ne_zero_iff {b μl μp μa c₁ c₂ : ℝ} {x : Fin 4 → ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : c₁ + c₂ ≠ 0)
    (hx : x ≠ 0) :
    Function.IsFixedPt (lpaaStep b μl μp μa c₁ c₂) x ↔
      x = lpaaPositiveState b μl μp μa c₁ c₂ := by
  rw [isFixedPt_lpaaStep_iff hb hμl hμp hμa hc]
  exact or_iff_right hx

/-- A strictly positive vector `x : Fin 4 → ℝ` is a fixed point of `lpaaStep` if and only if
`x = lpaaPositiveState b μl μp μa c₁ c₂`. -/
theorem isFixedPt_lpaaStep_pos_iff {b μl μp μa c₁ c₂ : ℝ} {x : Fin 4 → ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : c₁ + c₂ ≠ 0)
    (hx : ∀ i, 0 < x i) :
    Function.IsFixedPt (lpaaStep b μl μp μa c₁ c₂) x ↔
      x = lpaaPositiveState b μl μp μa c₁ c₂ := by
  refine isFixedPt_lpaaStep_of_ne_zero_iff hb hμl hμp hμa hc ?_
  intro h0
  have := hx 0
  rw [h0, Pi.zero_apply] at this
  exact lt_irrefl 0 this

/-- Necessary and sufficient threshold for existence of a strictly positive fixed point: under
`0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, and `0 < c₁ + c₂`, `lpaaStep` admits a strictly positive
fixed point if and only if `1 < lpaaReproductionNumber b μl μp μa`. -/
theorem exists_pos_isFixedPt_lpaaStep_iff {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : 0 < c₁ + c₂) :
    (∃ x : Fin 4 → ℝ, (∀ i, 0 < x i) ∧ Function.IsFixedPt (lpaaStep b μl μp μa c₁ c₂) x) ↔
      1 < lpaaReproductionNumber b μl μp μa := by
  refine ⟨fun ⟨x, hxpos, hfix⟩ ↦ ?_, fun hR₀ ↦
    ⟨lpaaPositiveState b μl μp μa c₁ c₂,
      lpaaPositiveState_pos hb hμl hμp hμa hc hR₀,
      isFixedPt_lpaaPositiveState hb hμl hμp hμa hc.ne'⟩⟩
  have hxeq := (isFixedPt_lpaaStep_pos_iff hb hμl hμp hμa hc.ne' hxpos).mp hfix
  rw [hxeq] at hxpos
  exact (forall_lpaaPositiveState_pos_iff hb hμl hμp hμa hc).mp hxpos

/-- In the supercritical regime (`1 < lpaaReproductionNumber b μl μp μa`), `lpaaPositiveState` is
the unique strictly positive fixed point of `lpaaStep`. -/
theorem existsUnique_pos_isFixedPt_lpaaStep {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa) (hc : 0 < c₁ + c₂)
    (hR₀ : 1 < lpaaReproductionNumber b μl μp μa) :
    ∃! x : Fin 4 → ℝ, (∀ i, 0 < x i) ∧ Function.IsFixedPt (lpaaStep b μl μp μa c₁ c₂) x :=
  ⟨lpaaPositiveState b μl μp μa c₁ c₂,
    ⟨lpaaPositiveState_pos hb hμl hμp hμa hc hR₀,
      isFixedPt_lpaaPositiveState hb hμl hμp hμa hc.ne'⟩,
    fun _ ⟨hypos, hyfix⟩ ↦ (isFixedPt_lpaaStep_pos_iff hb hμl hμp hμa hc.ne' hypos).mp hyfix⟩

/-- In the supercritical regime with `0 < c₁` and `0 ≤ c₂`, the positive equilibrium
`lpaaPositiveState` lies inside the minimal invariant absorbing box
`lpaaInvariantRegion b μl μp μa c₁ 0`. -/
theorem lpaaPositiveState_mem_lpaaInvariantRegion {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hR₀ : 1 < lpaaReproductionNumber b μl μp μa) :
    lpaaPositiveState b μl μp μa c₁ c₂ ∈ lpaaInvariantRegion b μl μp μa c₁ 0 := by
  have hc : 0 < c₁ + c₂ := by linarith
  have hpos := lpaaPositiveState_pos hb hμl hμp hμa hc hR₀
  have hx0 : lpaaPositiveState b μl μp μa c₁ c₂ 0 ≤ lpaaMaxLarvae b c₁ :=
    mul_mul_exp_neg_mul_le_lpaaMaxLarvae hb.le hc₁ _
  have hx1 : lpaaPositiveState b μl μp μa c₁ c₂ 1 ≤ lpaaMaxPupae b μl c₁ := by
    rw [lpaaPositiveState_one_eq, lpaaMaxPupae_def]
    exact mul_le_mul_of_nonneg_left hx0 (sub_pos.mpr hμl).le
  have hx2 : lpaaPositiveState b μl μp μa c₁ c₂ 2 ≤ lpaaMaxCallow b μl μp c₁ := by
    rw [lpaaPositiveState_two_eq, lpaaMaxCallow_def]
    exact mul_le_mul_of_nonneg_left hx1 (sub_pos.mpr hμp).le
  refine ⟨fun i ↦ (hpos i).le, hx0, hx1, hx2, ?_⟩
  rw [add_zero]
  have hbal := lpaaPositiveState_two_mul_exp hb hμl hμp hμa hc.ne'
  have hexp : Real.exp (-c₂ * lpaaPositiveState b μl μp μa c₁ c₂ 3) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := hpos 3; nlinarith)
  have hmul : μa * lpaaPositiveState b μl μp μa c₁ c₂ 3 ≤ lpaaMaxCallow b μl μp c₁ := by
    rw [← hbal]
    exact (mul_le_of_le_one_right (hpos 2).le hexp).trans hx2
  exact (le_div_iff₀' hμa).mpr hmul

end Equilibria

end Papers.arxiv_2411_14603
