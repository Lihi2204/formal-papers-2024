module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Halbig, Alexander Hoen, Ambros
   Gleixner, Jakob Witzig, Dieter Weninger, "A diving heuristic for mixed-integer problems with
   unbounded semi-continuous variables", arXiv:2403.19411 (2024),
   https://arxiv.org/abs/2403.19411. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Performance Metrics for Primal Heuristics on Mixed-Integer Programs

Formalization of the computational performance metrics used in Section 4 (`section_results.tex`,
lines 33–70) of Halbig, Hoen, Gleixner, Witzig, and Weninger, *A diving heuristic for
mixed-integer problems with unbounded semi-continuous variables* (`arXiv:2403.19411`):

1. **Primal gap function (`primalGapVal`, `primalGapObj`)**: relative objective gap in `[0, 1]`
   between an optimal (or best-known) reference solution `(x, y, z)_opt` and a possibly absent
   incumbent solution `(x, y, z)_R` at running time `R`, assigning gap `1` when no incumbent has
   been found or when the reference and incumbent objective values have strictly opposite signs,
   gap `0` when both objective values vanish, and `|v_opt - v_inc| / max |v_opt| |v_inc|`
   otherwise. We establish `[0, 1]` range bounds, exact zero-gap characterization, unconditional
   monotonicity under improving incumbents in minimization across all sign regimes, and positive
   scale invariance.
2. **Primal integral (`primalIntegral`)**: step-function time integral
   `∑_{t=1}^{τ+1} PG(R_{t-1}) · (R_t - R_{t-1})` over incumbent discovery times
   `0 = R_0 ≤ R_1 ≤ ⋯ ≤ R_τ ≤ R_{τ+1} = R_max`. We prove nonnegativity, upper bound `R_max`,
   monotonicity in the primal gap profile, and the early-incumbent reward theorem showing that
   discovering a given incumbent earlier yields a smaller (and strictly smaller when `g < 1`)
   primal integral.
3. **Shifted geometric mean (`shiftedGeomMean`)**: instance-aggregation metric
   `(∏_i (w_i + s))^{1/N} - s` for nonnegative observations `w_i ≥ 0` and shift `s ≥ 0`. We prove
   idempotence on constants, specialization at `s = 0` to the geometric mean, nonnegativity,
   pointwise monotonicity, lower/upper min-max bounds, positive joint scale equivariance, the
   AM–GM upper bound `sgm(w, s) ≤ (∑_i w_i) / N`, monotonicity with respect to the shift `s`
   (via the superadditivity of the geometric mean across `i`), and a concrete strict outlier
   attenuation witness on `![0, 99]` with shift `s = 1`.

## Main declarations

- **Primal gap function**:
  - `Papers.arxiv_2403_19411.primalGapVal`, `Papers.arxiv_2403_19411.primalGapVal_def`.
  - `Papers.arxiv_2403_19411.primalGapObj`, `Papers.arxiv_2403_19411.primalGapObj_def`.
  - `Papers.arxiv_2403_19411.primalGapVal_none`,
    `Papers.arxiv_2403_19411.primalGapVal_zero_zero`,
    `Papers.arxiv_2403_19411.primalGapVal_self`,
    `Papers.arxiv_2403_19411.primalGapVal_of_mul_neg`.
  - `Papers.arxiv_2403_19411.primalGapVal_nonneg`,
    `Papers.arxiv_2403_19411.primalGapVal_le_one`,
    `Papers.arxiv_2403_19411.primalGapVal_mem_Icc`,
    `Papers.arxiv_2403_19411.primalGapObj_mem_Icc`.
  - `Papers.arxiv_2403_19411.primalGapVal_eq_zero_iff`,
    `Papers.arxiv_2403_19411.primalGapVal_le_of_le_of_le`,
    `Papers.arxiv_2403_19411.primalGapVal_some_le_none`,
    `Papers.arxiv_2403_19411.primalGapVal_scale`.
- **Primal integral**:
  - `Papers.arxiv_2403_19411.primalIntegral`, `Papers.arxiv_2403_19411.primalIntegral_def`.
  - `Papers.arxiv_2403_19411.primalIntegral_nonneg`,
    `Papers.arxiv_2403_19411.primalIntegral_le_total_time`,
    `Papers.arxiv_2403_19411.primalIntegral_eq_zero_of_forall_zero`,
    `Papers.arxiv_2403_19411.primalIntegral_mono_pg`.
  - `Papers.arxiv_2403_19411.primalIntegral_single_incumbent_eq`,
    `Papers.arxiv_2403_19411.primalIntegral_single_incumbent_le`,
    `Papers.arxiv_2403_19411.primalIntegral_single_incumbent_lt`.
- **Shifted geometric mean**:
  - `Papers.arxiv_2403_19411.shiftedGeomMean`,
    `Papers.arxiv_2403_19411.shiftedGeomMean_def`.
  - `Papers.arxiv_2403_19411.shiftedGeomMean_const`,
    `Papers.arxiv_2403_19411.shiftedGeomMean_zero_shift`,
    `Papers.arxiv_2403_19411.shiftedGeomMean_nonneg`,
    `Papers.arxiv_2403_19411.shiftedGeomMean_mono`.
  - `Papers.arxiv_2403_19411.shiftedGeomMean_le_arithMean`,
    `Papers.arxiv_2403_19411.le_shiftedGeomMean_of_forall_le`,
    `Papers.arxiv_2403_19411.shiftedGeomMean_le_of_forall_le`,
    `Papers.arxiv_2403_19411.shiftedGeomMean_scale`,
    `Papers.arxiv_2403_19411.shiftedGeomMean_mono_shift`,
    `Papers.arxiv_2403_19411.shiftedGeomMean_lt_arithMean_example`.

## Source correspondence

- `section_results.tex`, lines 37–51 (unnumbered equation for `PG(R)`):
  `Papers.arxiv_2403_19411.primalGapVal`, `Papers.arxiv_2403_19411.primalGapObj`,
  `Papers.arxiv_2403_19411.primalGapVal_mem_Icc`,
  `Papers.arxiv_2403_19411.primalGapVal_eq_zero_iff`,
  `Papers.arxiv_2403_19411.primalGapVal_le_of_le_of_le`,
  `Papers.arxiv_2403_19411.primalGapVal_scale`.
- `section_results.tex`, lines 53–59 (unnumbered equation for `PI` and
  early-discovery discussion): `Papers.arxiv_2403_19411.primalIntegral`,
  `Papers.arxiv_2403_19411.primalIntegral_nonneg`,
  `Papers.arxiv_2403_19411.primalIntegral_le_total_time`,
  `Papers.arxiv_2403_19411.primalIntegral_single_incumbent_le`,
  `Papers.arxiv_2403_19411.primalIntegral_single_incumbent_lt`.
- `section_results.tex`, lines 62–69:
  `Papers.arxiv_2403_19411.shiftedGeomMean`,
  `Papers.arxiv_2403_19411.shiftedGeomMean_le_arithMean`,
  `Papers.arxiv_2403_19411.shiftedGeomMean_mono_shift`,
  `Papers.arxiv_2403_19411.shiftedGeomMean_lt_arithMean_example`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_19411

/-! ### 1. Primal Gap Function -/

/-- The primal gap value in `[0, 1]` comparing a reference optimal objective value `optVal` with an
optional incumbent objective value `incVal`. When `incVal = none` (no incumbent found yet), the gap
is `1`; when both `|optVal| = 0` and `|v| = 0`, the gap is `0`; when `optVal * v < 0` (opposite
strict signs), the gap is `1`; otherwise the gap is `|optVal - v| / max |optVal| |v|`. -/
noncomputable def primalGapVal (optVal : ℝ) (incVal : Option ℝ) : ℝ :=
  match incVal with
  | none => 1
  | some v =>
    if |optVal| = 0 ∧ |v| = 0 then 0
    else if optVal * v < 0 then 1
    else |optVal - v| / max |optVal| |v|

lemma primalGapVal_def (optVal : ℝ) (incVal : Option ℝ) :
    primalGapVal optVal incVal =
      match incVal with
      | none => 1
      | some v =>
        if |optVal| = 0 ∧ |v| = 0 then 0
        else if optVal * v < 0 then 1
        else |optVal - v| / max |optVal| |v| :=
  rfl

/-- The primal gap of an optional incumbent solution `incSol` relative to a reference solution
`optSol` for a mixed-integer linear objective `(x, y, z) ↦ c ⬝ᵥ x + d ⬝ᵥ y + e ⬝ᵥ z` with `η`
general variables and `ν` semi-continuous and binary indicator variables. -/
noncomputable def primalGapObj {η ν : ℕ} (c : Fin η → ℝ) (d e : Fin ν → ℝ)
    (optSol : (Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ))
    (incSol : Option ((Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ))) : ℝ :=
  primalGapVal (c ⬝ᵥ optSol.1 + d ⬝ᵥ optSol.2.1 + e ⬝ᵥ optSol.2.2)
    (incSol.map fun s ↦ c ⬝ᵥ s.1 + d ⬝ᵥ s.2.1 + e ⬝ᵥ s.2.2)

lemma primalGapObj_def {η ν : ℕ} (c : Fin η → ℝ) (d e : Fin ν → ℝ)
    (optSol : (Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ))
    (incSol : Option ((Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ))) :
    primalGapObj c d e optSol incSol =
      primalGapVal (c ⬝ᵥ optSol.1 + d ⬝ᵥ optSol.2.1 + e ⬝ᵥ optSol.2.2)
        (incSol.map fun s ↦ c ⬝ᵥ s.1 + d ⬝ᵥ s.2.1 + e ⬝ᵥ s.2.2) :=
  rfl

@[simp, grind =]
lemma primalGapVal_none (optVal : ℝ) : primalGapVal optVal none = 1 :=
  rfl

@[simp, grind =]
lemma primalGapObj_none {η ν : ℕ} (c : Fin η → ℝ) (d e : Fin ν → ℝ)
    (optSol : (Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ)) :
    primalGapObj c d e optSol none = 1 :=
  rfl

@[simp, grind =]
lemma primalGapObj_some {η ν : ℕ} (c : Fin η → ℝ) (d e : Fin ν → ℝ)
    (optSol sol : (Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ)) :
    primalGapObj c d e optSol (some sol) =
      primalGapVal (c ⬝ᵥ optSol.1 + d ⬝ᵥ optSol.2.1 + e ⬝ᵥ optSol.2.2)
        (some (c ⬝ᵥ sol.1 + d ⬝ᵥ sol.2.1 + e ⬝ᵥ sol.2.2)) :=
  rfl

lemma primalGapVal_some (optVal v : ℝ) :
    primalGapVal optVal (some v) =
      if |optVal| = 0 ∧ |v| = 0 then 0
      else if optVal * v < 0 then 1
      else |optVal - v| / max |optVal| |v| :=
  rfl

/-- When both the reference value and the incumbent value are zero, the primal gap is `0`. -/
lemma primalGapVal_zero_zero : primalGapVal 0 (some 0) = 0 := by
  simp [primalGapVal_some]

@[simp, grind =]
lemma primalGapVal_self (v : ℝ) : primalGapVal v (some v) = 0 := by
  rw [primalGapVal_some]
  split_ifs with h₁ h₂
  · rfl
  · exfalso
    exact lt_irrefl (0 : ℝ) (lt_of_le_of_lt (mul_self_nonneg v) h₂)
  · simp

/-- When `optVal` and `v` have strictly opposite signs (`optVal * v < 0`), the primal gap is `1`. -/
theorem primalGapVal_of_mul_neg {optVal v : ℝ} (h : optVal * v < 0) :
    primalGapVal optVal (some v) = 1 := by
  rw [primalGapVal_some]
  have hnot : ¬ (|optVal| = 0 ∧ |v| = 0) := by
    rintro ⟨ho, _⟩
    rw [abs_eq_zero.mp ho, zero_mul] at h
    exact lt_irrefl 0 h
  rw [ite_eq_right hnot, ite_eq_left h]

private lemma max_abs_pos_of_not_both_zero {a b : ℝ} (h : ¬ (|a| = 0 ∧ |b| = 0)) :
    0 < max |a| |b| := by
  by_contra hle
  push Not at hle
  have ha : |a| = 0 := le_antisymm ((le_max_left |a| |b|).trans hle) (abs_nonneg a)
  have hb : |b| = 0 := le_antisymm ((le_max_right |a| |b|).trans hle) (abs_nonneg b)
  exact h ⟨ha, hb⟩

private lemma abs_sub_le_max_abs_of_mul_nonneg {a b : ℝ} (hmul : 0 ≤ a * b) :
    |a - b| ≤ max |a| |b| := by
  rcases le_or_gt 0 a with ha | ha
  · rcases eq_or_lt_of_le ha with rfl | hapos
    · simp
    · have hb : 0 ≤ b := nonneg_of_mul_nonneg_right hmul hapos
      rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_le]
      constructor <;> [linarith [le_max_right a b]; linarith [le_max_left a b]]
  · have hb : b ≤ 0 := nonpos_of_mul_nonneg_right hmul ha
    rw [abs_of_neg ha, abs_of_nonpos hb, abs_le]
    constructor <;> [linarith [le_max_left (-a) (-b)]; linarith [le_max_right (-a) (-b)]]

/-- The primal gap value is always nonnegative. -/
theorem primalGapVal_nonneg (optVal : ℝ) (incVal : Option ℝ) :
    0 ≤ primalGapVal optVal incVal := by
  cases incVal with
  | none => simp
  | some v =>
    rw [primalGapVal_some]
    split_ifs
    · exact le_rfl
    · exact zero_le_one
    · exact div_nonneg (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))

/-- The primal gap value is always bounded above by `1`. -/
theorem primalGapVal_le_one (optVal : ℝ) (incVal : Option ℝ) :
    primalGapVal optVal incVal ≤ 1 := by
  cases incVal with
  | none => simp
  | some v =>
    rw [primalGapVal_some]
    split_ifs with h₁ h₂
    · exact zero_le_one
    · exact le_rfl
    · have hpos : 0 < max |optVal| |v| := max_abs_pos_of_not_both_zero h₁
      rw [div_le_one hpos]
      exact abs_sub_le_max_abs_of_mul_nonneg (not_lt.mp h₂)

/-- The primal gap value always lies in the unit interval `[0, 1]`. -/
theorem primalGapVal_mem_Icc (optVal : ℝ) (incVal : Option ℝ) :
    primalGapVal optVal incVal ∈ Set.Icc 0 1 :=
  ⟨primalGapVal_nonneg optVal incVal, primalGapVal_le_one optVal incVal⟩

/-- The primal gap of any optional MIP solution lies in `[0, 1]`. -/
theorem primalGapObj_mem_Icc {η ν : ℕ} (c : Fin η → ℝ) (d e : Fin ν → ℝ)
    (optSol : (Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ))
    (incSol : Option ((Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ))) :
    primalGapObj c d e optSol incSol ∈ Set.Icc 0 1 :=
  primalGapVal_mem_Icc _ _

/-- The primal gap of a present incumbent value `v` vanishes if and only if `v = optVal`. -/
@[simp, grind =]
theorem primalGapVal_eq_zero_iff {optVal v : ℝ} :
    primalGapVal optVal (some v) = 0 ↔ v = optVal := by
  constructor
  · intro h
    rw [primalGapVal_some] at h
    split_ifs at h with h₁ h₂
    · rw [abs_eq_zero.mp h₁.1, abs_eq_zero.mp h₁.2]
    · norm_num at h
    · have hpos : 0 < max |optVal| |v| := max_abs_pos_of_not_both_zero h₁
      rw [div_eq_zero_iff] at h
      rcases h with hsub | hmax
      · exact (sub_eq_zero.mp (abs_eq_zero.mp hsub)).symm
      · exact absurd hmax (ne_of_gt hpos)
  · rintro rfl
    exact primalGapVal_self v

/-- Any present incumbent has primal gap at most that of `none` (no incumbent found). -/
theorem primalGapVal_some_le_none (optVal v : ℝ) :
    primalGapVal optVal (some v) ≤ primalGapVal optVal none := by
  simpa using primalGapVal_le_one optVal (some v)

/-- Monotonicity of the primal gap under improving incumbents in minimization: if
`optVal ≤ v₂ ≤ v₁`, then `primalGapVal optVal (some v₂) ≤ primalGapVal optVal (some v₁)` across
all sign combinations of `optVal`, `v₂`, and `v₁`. -/
theorem primalGapVal_le_of_le_of_le {optVal v₂ v₁ : ℝ} (hopt : optVal ≤ v₂) (hv : v₂ ≤ v₁) :
    primalGapVal optVal (some v₂) ≤ primalGapVal optVal (some v₁) := by
  rcases eq_or_lt_of_le hopt with rfl | hopt_lt
  · rw [primalGapVal_self]
    exact primalGapVal_nonneg optVal (some v₁)
  rcases eq_or_lt_of_le hv with rfl | hv_lt
  · exact le_rfl
  by_cases hneg₁ : optVal * v₁ < 0
  · rw [primalGapVal_of_mul_neg hneg₁]
    exact primalGapVal_le_one optVal (some v₂)
  have hmul₁ : 0 ≤ optVal * v₁ := not_lt.mp hneg₁
  rcases lt_trichotomy optVal 0 with hopt_neg | rfl | hopt_pos
  · -- Case `optVal < 0`: since `0 ≤ optVal * v₁` and `optVal < 0`, we have `v₁ ≤ 0`,
    -- hence `optVal < v₂ < v₁ ≤ 0`.
    have hv₁_nonpos : v₁ ≤ 0 := nonpos_of_mul_nonneg_right hmul₁ hopt_neg
    have hv₂_neg : v₂ < 0 := lt_of_lt_of_le hv_lt hv₁_nonpos
    have hnot₂ : ¬ (|optVal| = 0 ∧ |v₂| = 0) :=
      fun h ↦ ne_of_lt hopt_neg (abs_eq_zero.mp h.1)
    have hnot₁ : ¬ (|optVal| = 0 ∧ |v₁| = 0) :=
      fun h ↦ ne_of_lt hopt_neg (abs_eq_zero.mp h.1)
    have hneg₂ : ¬ (optVal * v₂ < 0) :=
      not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hopt_neg.le hv₂_neg.le)
    rw [primalGapVal_some optVal v₂, primalGapVal_some optVal v₁,
      ite_eq_right hnot₂, ite_eq_right hneg₂, ite_eq_right hnot₁, ite_eq_right hneg₁]
    have hmax₂ : max |optVal| |v₂| = -optVal := by
      rw [abs_of_neg hopt_neg, abs_of_neg hv₂_neg, max_eq_left (by linarith)]
    have hmax₁ : max |optVal| |v₁| = -optVal := by
      rw [abs_of_neg hopt_neg, abs_of_nonpos hv₁_nonpos, max_eq_left (by linarith)]
    have hsub₂ : |optVal - v₂| = v₂ - optVal := by
      rw [abs_of_neg (by linarith)]
      ring
    have hsub₁ : |optVal - v₁| = v₁ - optVal := by
      rw [abs_of_neg (by linarith)]
      ring
    rw [hmax₂, hmax₁, hsub₂, hsub₁]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · -- Case `optVal = 0`: `0 < v₂ < v₁`, both gaps equal `1`.
    have hv₁_pos : 0 < v₁ := lt_trans hopt_lt hv_lt
    have hnot₂ : ¬ (|(0 : ℝ)| = 0 ∧ |v₂| = 0) :=
      fun h ↦ ne_of_gt hopt_lt (abs_eq_zero.mp h.2)
    have hnot₁ : ¬ (|(0 : ℝ)| = 0 ∧ |v₁| = 0) :=
      fun h ↦ ne_of_gt hv₁_pos (abs_eq_zero.mp h.2)
    have hz₂ : ¬ ((0 : ℝ) * v₂ < 0) := by simp
    have hz₁ : ¬ ((0 : ℝ) * v₁ < 0) := by simp
    rw [primalGapVal_some 0 v₂, primalGapVal_some 0 v₁,
      ite_eq_right hnot₂, ite_eq_right hz₂, ite_eq_right hnot₁, ite_eq_right hz₁]
    rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_zero, abs_of_pos hopt_lt, abs_of_pos hv₁_pos,
      max_eq_right hopt_lt.le, max_eq_right hv₁_pos.le,
      div_self (ne_of_gt hopt_lt), div_self (ne_of_gt hv₁_pos)]
  · -- Case `0 < optVal`: `0 < optVal < v₂ < v₁`, gaps are `1 - optVal / v_i`.
    have hv₂_pos : 0 < v₂ := lt_trans hopt_pos hopt_lt
    have hv₁_pos : 0 < v₁ := lt_trans hv₂_pos hv_lt
    have hnot₂ : ¬ (|optVal| = 0 ∧ |v₂| = 0) :=
      fun h ↦ ne_of_gt hopt_pos (abs_eq_zero.mp h.1)
    have hnot₁ : ¬ (|optVal| = 0 ∧ |v₁| = 0) :=
      fun h ↦ ne_of_gt hopt_pos (abs_eq_zero.mp h.1)
    have hneg₂ : ¬ (optVal * v₂ < 0) :=
      not_lt.mpr (mul_nonneg hopt_pos.le hv₂_pos.le)
    rw [primalGapVal_some optVal v₂, primalGapVal_some optVal v₁,
      ite_eq_right hnot₂, ite_eq_right hneg₂, ite_eq_right hnot₁, ite_eq_right hneg₁]
    have hmax₂ : max |optVal| |v₂| = v₂ := by
      rw [abs_of_pos hopt_pos, abs_of_pos hv₂_pos, max_eq_right hopt_lt.le]
    have hmax₁ : max |optVal| |v₁| = v₁ := by
      rw [abs_of_pos hopt_pos, abs_of_pos hv₁_pos, max_eq_right (hopt_lt.trans hv_lt).le]
    have hsub₂ : |optVal - v₂| = v₂ - optVal := by
      rw [abs_of_neg (by linarith)]
      ring
    have hsub₁ : |optVal - v₁| = v₁ - optVal := by
      rw [abs_of_neg (by linarith)]
      ring
    rw [hmax₂, hmax₁, hsub₂, hsub₁, sub_div, sub_div, div_self (ne_of_gt hv₂_pos),
      div_self (ne_of_gt hv₁_pos)]
    have hdiv : optVal / v₁ ≤ optVal / v₂ :=
      div_le_div_of_nonneg_left hopt_pos.le hv₂_pos hv_lt.le
    linarith

/-- Positive scale invariance of the primal gap value: scaling both the reference optimal value and
the optional incumbent value by `α > 0` leaves the primal gap unchanged. -/
theorem primalGapVal_scale {α : ℝ} (hα : 0 < α) (optVal : ℝ) (incVal : Option ℝ) :
    primalGapVal (α * optVal) (incVal.map (α * ·)) = primalGapVal optVal incVal := by
  cases incVal with
  | none => rfl
  | some v =>
    rw [Option.map_some, primalGapVal_some, primalGapVal_some]
    have habs_zero : (|α * optVal| = 0 ∧ |α * v| = 0) ↔ (|optVal| = 0 ∧ |v| = 0) := by
      simp [abs_mul, abs_of_pos hα, ne_of_gt hα]
    have hmul_neg : (α * optVal * (α * v) < 0) ↔ (optVal * v < 0) := by
      have hsq : 0 < α * α := mul_pos hα hα
      constructor
      · intro h
        by_contra hge
        have hnn : 0 ≤ (α * α) * (optVal * v) := mul_nonneg hsq.le (not_lt.mp hge)
        linarith
      · intro h
        have hneg : (α * α) * (optVal * v) < 0 := mul_neg_of_pos_of_neg hsq h
        linarith
    rw [if_congr habs_zero rfl (if_congr hmul_neg rfl ?_)]
    have hnum : |α * optVal - α * v| = α * |optVal - v| := by
      rw [← mul_sub, abs_mul, abs_of_pos hα]
    have hden : max |α * optVal| |α * v| = α * max |optVal| |v| := by
      rw [abs_mul, abs_mul, abs_of_pos hα, mul_max_of_nonneg _ _ hα.le]
    rw [hnum, hden, mul_div_mul_left _ _ (ne_of_gt hα)]

/-! ### 2. Primal Integral -/

/-- The primal integral `∑_{t=1}^{τ+1} pg(R_{t-1}) · (R_t - R_{t-1})` over `τ` incumbent updates at
running times `R : Fin (τ + 2) → ℝ` (where `R 0 = 0` and `R (Fin.last (τ + 1)) = R_max`) for a
primal gap trajectory `pg : ℝ → ℝ`. -/
def primalIntegral (τ : ℕ) (R : Fin (τ + 2) → ℝ) (pg : ℝ → ℝ) : ℝ :=
  ∑ t : Fin (τ + 1), pg (R t.castSucc) * (R t.succ - R t.castSucc)

lemma primalIntegral_def (τ : ℕ) (R : Fin (τ + 2) → ℝ) (pg : ℝ → ℝ) :
    primalIntegral τ R pg =
      ∑ t : Fin (τ + 1), pg (R t.castSucc) * (R t.succ - R t.castSucc) :=
  rfl

@[simp, grind =]
lemma primalIntegral_zero (R : Fin 2 → ℝ) (pg : ℝ → ℝ) :
    primalIntegral 0 R pg = pg (R 0) * (R 1 - R 0) := by
  simp [primalIntegral_def]

/-- Telescoping identity for step differences along `Fin (n + 1)`. -/
private lemma sum_fin_sub_eq_last_sub_zero :
    ∀ (n : ℕ) (R : Fin (n + 1) → ℝ),
      (∑ t : Fin n, (R t.succ - R t.castSucc)) = R (Fin.last n) - R 0
  | 0, R => by simp
  | n + 1, R => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_fin_sub_eq_last_sub_zero n (fun i ↦ R i.castSucc)
    have hsum :
        (∑ i : Fin n, (R i.succ.castSucc - R i.castSucc.castSucc)) =
          ∑ i : Fin n, (R i.castSucc.succ - R i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hsum] at ih
    rw [ih, Fin.castSucc_zero, Fin.succ_last]
    ring

/-- The primal integral is nonnegative when the time grid `R` is monotone and the primal gap values
are nonnegative at all grid points. -/
theorem primalIntegral_nonneg {τ : ℕ} {R : Fin (τ + 2) → ℝ} {pg : ℝ → ℝ}
    (hR : Monotone R) (hpg : ∀ t : Fin (τ + 1), 0 ≤ pg (R t.castSucc)) :
    0 ≤ primalIntegral τ R pg := by
  rw [primalIntegral_def]
  refine Finset.sum_nonneg fun t _ ↦ mul_nonneg (hpg t) ?_
  exact sub_nonneg.mpr (hR (Fin.castSucc_le_succ t))

/-- When the primal gap vanishes at every grid point `R_{t-1}`, the primal integral is zero. -/
theorem primalIntegral_eq_zero_of_forall_zero {τ : ℕ} {R : Fin (τ + 2) → ℝ} {pg : ℝ → ℝ}
    (hpg : ∀ t : Fin (τ + 1), pg (R t.castSucc) = 0) :
    primalIntegral τ R pg = 0 := by
  rw [primalIntegral_def]
  exact Finset.sum_eq_zero fun t _ ↦ by rw [hpg t, zero_mul]

/-- Monotonicity of the primal integral with respect to pointwise dominance of the primal gap
trajectory on a monotone time grid. -/
theorem primalIntegral_mono_pg {τ : ℕ} {R : Fin (τ + 2) → ℝ} {pg₁ pg₂ : ℝ → ℝ}
    (hR : Monotone R) (hpg : ∀ t : Fin (τ + 1), pg₁ (R t.castSucc) ≤ pg₂ (R t.castSucc)) :
    primalIntegral τ R pg₁ ≤ primalIntegral τ R pg₂ := by
  rw [primalIntegral_def, primalIntegral_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (hpg t) (sub_nonneg.mpr (hR (Fin.castSucc_le_succ t)))

/-- Upper bound on the primal integral: when `R` is monotone with `R 0 = 0` and the primal gap is
bounded above by `1` at every grid point, the primal integral is at most `R_max = R (Fin.last _)`.
-/
theorem primalIntegral_le_total_time {τ : ℕ} {R : Fin (τ + 2) → ℝ} {pg : ℝ → ℝ}
    (hR : Monotone R) (hR0 : R 0 = 0) (hpg : ∀ t : Fin (τ + 1), pg (R t.castSucc) ≤ 1) :
    primalIntegral τ R pg ≤ R (Fin.last (τ + 1)) := by
  calc
    primalIntegral τ R pg
        ≤ ∑ t : Fin (τ + 1), 1 * (R t.succ - R t.castSucc) := by
          rw [primalIntegral_def]
          refine Finset.sum_le_sum fun t _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (hpg t) (sub_nonneg.mpr (hR (Fin.castSucc_le_succ t)))
    _ = ∑ t : Fin (τ + 1), (R t.succ - R t.castSucc) := by simp
    _ = R (Fin.last (τ + 1)) - R 0 := sum_fin_sub_eq_last_sub_zero (τ + 1) R
    _ = R (Fin.last (τ + 1)) := by rw [hR0, sub_zero]

/-- Explicit evaluation of the primal integral for a single incumbent discovered at time `t > 0`
(so gap is `1` at `0` and `g` at `t`): `PI = t + g * (R_max - t)`. -/
theorem primalIntegral_single_incumbent_eq {t R_max g : ℝ} {pg : ℝ → ℝ}
    (h0 : pg 0 = 1) (ht : pg t = g) :
    primalIntegral 1 ![0, t, R_max] pg = t + g * (R_max - t) := by
  rw [primalIntegral_def, Fin.sum_univ_two]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, h0, ht]
  ring

/-- Early-incumbent reward theorem (weak monotonicity): if an incumbent of primal gap `g ≤ 1` is
found at time `t₁` versus `t₂` with `t₁ ≤ t₂`, the resulting single-incumbent primal integral at
discovery time `t₁` is at most that at `t₂`. -/
theorem primalIntegral_single_incumbent_le {t₁ t₂ R_max g : ℝ} {pg₁ pg₂ : ℝ → ℝ}
    (ht : t₁ ≤ t₂) (hg : g ≤ 1)
    (h0₁ : pg₁ 0 = 1) (ht₁ : pg₁ t₁ = g)
    (h0₂ : pg₂ 0 = 1) (ht₂ : pg₂ t₂ = g) :
    primalIntegral 1 ![0, t₁, R_max] pg₁ ≤ primalIntegral 1 ![0, t₂, R_max] pg₂ := by
  rw [primalIntegral_single_incumbent_eq h0₁ ht₁, primalIntegral_single_incumbent_eq h0₂ ht₂]
  nlinarith

/-- Early-incumbent strict reward theorem: if an incumbent of strictly nontrivial primal gap `g < 1`
is found strictly earlier (`t₁ < t₂`), the resulting single-incumbent primal integral is strictly
smaller. -/
theorem primalIntegral_single_incumbent_lt {t₁ t₂ R_max g : ℝ} {pg₁ pg₂ : ℝ → ℝ}
    (ht : t₁ < t₂) (hg : g < 1)
    (h0₁ : pg₁ 0 = 1) (ht₁ : pg₁ t₁ = g)
    (h0₂ : pg₂ 0 = 1) (ht₂ : pg₂ t₂ = g) :
    primalIntegral 1 ![0, t₁, R_max] pg₁ < primalIntegral 1 ![0, t₂, R_max] pg₂ := by
  rw [primalIntegral_single_incumbent_eq h0₁ ht₁, primalIntegral_single_incumbent_eq h0₂ ht₂]
  nlinarith

/-! ### 3. Shifted Geometric Mean (SGM) -/

/-- The shifted geometric mean `(∏ i, (w i + s)) ^ (1 / |ι|) - s` of a family `w : ι → ℝ` over a
finite index type `ι` with shift parameter `s : ℝ`. -/
noncomputable def shiftedGeomMean {ι : Type*} [Fintype ι] (w : ι → ℝ) (s : ℝ) : ℝ :=
  (∏ i : ι, (w i + s)) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) - s

lemma shiftedGeomMean_def {ι : Type*} [Fintype ι] (w : ι → ℝ) (s : ℝ) :
    shiftedGeomMean w s = (∏ i : ι, (w i + s)) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) - s :=
  rfl

/-- On a nonempty index set, the shifted geometric mean of a constant family `c` with `0 ≤ c + s`
equals `c`. -/
theorem shiftedGeomMean_const {ι : Type*} [Fintype ι] [Nonempty ι] {c s : ℝ} (hcs : 0 ≤ c + s) :
    shiftedGeomMean (fun _ : ι ↦ c) s = c := by
  rw [shiftedGeomMean_def, Finset.prod_const, Finset.card_univ]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [← Real.rpow_natCast, ← Real.rpow_mul hcs, mul_one_div_cancel (ne_of_gt hcard),
    Real.rpow_one, add_sub_cancel_right]

/-- With zero shift `s = 0`, the shifted geometric mean reduces to the ordinary geometric mean
`(∏ i, w i) ^ (1 / |ι|)`. -/
@[simp, grind =]
theorem shiftedGeomMean_zero_shift {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    shiftedGeomMean w 0 = (∏ i : ι, w i) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) := by
  simp [shiftedGeomMean_def]

/-- Pointwise monotonicity of the shifted geometric mean: if `0 ≤ w₁ i ≤ w₂ i` for all `i` and
`0 ≤ s`, then `shiftedGeomMean w₁ s ≤ shiftedGeomMean w₂ s`. -/
theorem shiftedGeomMean_mono {ι : Type*} [Fintype ι] {w₁ w₂ : ι → ℝ} {s : ℝ}
    (hw₁ : ∀ i, 0 ≤ w₁ i) (hw : ∀ i, w₁ i ≤ w₂ i) (hs : 0 ≤ s) :
    shiftedGeomMean w₁ s ≤ shiftedGeomMean w₂ s := by
  rw [shiftedGeomMean_def, shiftedGeomMean_def]
  have hprod_le : (∏ i : ι, (w₁ i + s)) ≤ ∏ i : ι, (w₂ i + s) :=
    Finset.prod_le_prod₀ (fun i _ ↦ add_nonneg (hw₁ i) hs) (fun i _ ↦ add_le_add_left (hw i) s)
  have hprod_nonneg : 0 ≤ ∏ i : ι, (w₁ i + s) :=
    Finset.prod_nonneg fun i _ ↦ add_nonneg (hw₁ i) hs
  have hexp_nonneg : (0 : ℝ) ≤ 1 / (Fintype.card ι : ℝ) :=
    div_nonneg zero_le_one (Nat.cast_nonneg _)
  exact sub_le_sub_right (Real.rpow_le_rpow hprod_nonneg hprod_le hexp_nonneg) s

/-- Lower bound by a uniform lower bound: if `0 ≤ m`, `0 ≤ s`, and `m ≤ w i` for every `i` in a
nonempty index type `ι`, then `m ≤ shiftedGeomMean w s`. -/
theorem le_shiftedGeomMean_of_forall_le {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    {m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) (hw : ∀ i, m ≤ w i) :
    m ≤ shiftedGeomMean w s := by
  calc
    m = shiftedGeomMean (fun _ : ι ↦ m) s := (shiftedGeomMean_const (add_nonneg hm hs)).symm
    _ ≤ shiftedGeomMean w s := shiftedGeomMean_mono (fun _ ↦ hm) hw hs

/-- Upper bound by a uniform upper bound: if `0 ≤ w i ≤ M` for all `i` in a nonempty index type `ι`
and `0 ≤ s`, then `shiftedGeomMean w s ≤ M`. -/
theorem shiftedGeomMean_le_of_forall_le {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    {M s : ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hs : 0 ≤ s) (hwM : ∀ i, w i ≤ M) :
    shiftedGeomMean w s ≤ M := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hM : 0 ≤ M := (hw₀ i₀).trans (hwM i₀)
  calc
    shiftedGeomMean w s ≤ shiftedGeomMean (fun _ : ι ↦ M) s := shiftedGeomMean_mono hw₀ hwM hs
    _ = M := shiftedGeomMean_const (add_nonneg hM hs)

/-- Nonnegativity of the shifted geometric mean for nonnegative observations `w i ≥ 0` and
nonnegative shift `s ≥ 0` over a nonempty index set. -/
theorem shiftedGeomMean_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ} {s : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : 0 ≤ s) :
    0 ≤ shiftedGeomMean w s :=
  le_shiftedGeomMean_of_forall_le le_rfl hs hw

/-- Joint positive homogeneity of the shifted geometric mean: scaling both the observations `w` and
the shift `s` by `α ≥ 0` scales `shiftedGeomMean` by `α`. -/
theorem shiftedGeomMean_scale {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ} {s α : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : 0 ≤ s) (hα : 0 ≤ α) :
    shiftedGeomMean (fun i ↦ α * w i) (α * s) = α * shiftedGeomMean w s := by
  rw [shiftedGeomMean_def, shiftedGeomMean_def]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hprod_eq : (∏ i : ι, (α * w i + α * s)) = α ^ Fintype.card ι * ∏ i : ι, (w i + s) := by
    simp_rw [← mul_add]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hprod_nonneg : 0 ≤ ∏ i : ι, (w i + s) :=
    Finset.prod_nonneg fun i _ ↦ add_nonneg (hw i) hs
  rw [hprod_eq, Real.mul_rpow (pow_nonneg hα _) hprod_nonneg, ← Real.rpow_natCast α,
    ← Real.rpow_mul hα, mul_one_div_cancel (ne_of_gt hcard), Real.rpow_one, mul_sub]

/-- Superadditivity of the unweighted geometric mean on a nonempty finite index set (Mahler's
inequality / concavity of the geometric mean): for `0 ≤ a i` and `0 ≤ b i`,
`(∏ i, a i) ^ (1 / |ι|) + (∏ i, b i) ^ (1 / |ι|) ≤ (∏ i, (a i + b i)) ^ (1 / |ι|)`. -/
private lemma geomMean_add_le {ι : Type*} [Fintype ι] [Nonempty ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∏ i : ι, a i) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) +
        (∏ i : ι, b i) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) ≤
      (∏ i : ι, (a i + b i)) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  set S : ℝ := ∏ i : ι, (a i + b i)
  have hS_nonneg : 0 ≤ S := Finset.prod_nonneg fun i _ ↦ add_nonneg (ha i) (hb i)
  rcases eq_or_lt_of_le hS_nonneg with hS_zero | hS_pos
  · -- If `∏ i, (a i + b i) = 0`, some factor `a i₀ + b i₀ = 0`, so `a i₀ = 0` and `b i₀ = 0`.
    obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hS_zero.symm
    have ha₀ : a i₀ = 0 := le_antisymm (by linarith [hb i₀]) (ha i₀)
    have hb₀ : b i₀ = 0 := le_antisymm (by linarith [ha i₀]) (hb i₀)
    have hpa : (∏ i : ι, a i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) ha₀
    have hpb : (∏ i : ι, b i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hb₀
    have hexp_ne : (1 : ℝ) / N ≠ 0 := one_div_ne_zero hN_ne
    rw [hpa, hpb, ← hS_zero, Real.zero_rpow hexp_ne, add_zero]
  · -- When `S > 0`, every `a i + b i > 0`. Apply weighted AM-GM to `a i / (a i + b i)` and
    -- `b i / (a i + b i)` with uniform weights `1 / N`.
    have hab_pos : ∀ i, 0 < a i + b i := by
      intro i
      by_contra hle
      push Not at hle
      have heq : a i + b i = 0 := le_antisymm hle (add_nonneg (ha i) (hb i))
      exact ne_of_gt hS_pos (Finset.prod_eq_zero (Finset.mem_univ i) heq)
    have hwt_nonneg : ∀ _ ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ 1 / N :=
      fun _ _ ↦ div_nonneg zero_le_one hN_pos.le
    have hwt_sum : ∑ _ ∈ (Finset.univ : Finset ι), (1 : ℝ) / N = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hN_ne]
    have h_amgm_a := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ 1 / N)
      (fun i ↦ a i / (a i + b i)) hwt_nonneg hwt_sum
      (fun i _ ↦ div_nonneg (ha i) (hab_pos i).le)
    have h_amgm_b := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ 1 / N)
      (fun i ↦ b i / (a i + b i)) hwt_nonneg hwt_sum
      (fun i _ ↦ div_nonneg (hb i) (hab_pos i).le)
    have hprod_a : (∏ i : ι, (a i / (a i + b i)) ^ (1 / N)) =
        ((∏ i : ι, a i) ^ (1 / N)) / (S ^ (1 / N)) := by
      rw [Real.finsetProd_rpow _ _ (fun i _ ↦ div_nonneg (ha i) (hab_pos i).le),
        Finset.prod_div_distrib,
        Real.div_rpow (Finset.prod_nonneg fun i _ ↦ ha i) hS_nonneg]
    have hprod_b : (∏ i : ι, (b i / (a i + b i)) ^ (1 / N)) =
        ((∏ i : ι, b i) ^ (1 / N)) / (S ^ (1 / N)) := by
      rw [Real.finsetProd_rpow _ _ (fun i _ ↦ div_nonneg (hb i) (hab_pos i).le),
        Finset.prod_div_distrib,
        Real.div_rpow (Finset.prod_nonneg fun i _ ↦ hb i) hS_nonneg]
    have hsum_one :
        (∑ i : ι, (1 / N) * (a i / (a i + b i))) +
          (∑ i : ι, (1 / N) * (b i / (a i + b i))) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ i : ι,
          (1 / N) * (a i / (a i + b i)) + (1 / N) * (b i / (a i + b i)) = 1 / N := by
        intro i
        rw [← mul_add, ← add_div, div_self (ne_of_gt (hab_pos i)), mul_one]
      simp_rw [hterm]
      exact hwt_sum
    have hdiv_le : ((∏ i : ι, a i) ^ (1 / N) + (∏ i : ι, b i) ^ (1 / N)) / S ^ (1 / N) ≤ 1 := by
      rw [add_div, ← hprod_a, ← hprod_b]
      exact (add_le_add h_amgm_a h_amgm_b).trans_eq hsum_one
    have hSrpow_pos : 0 < S ^ (1 / N) := Real.rpow_pos_of_pos hS_pos _
    exact (div_le_one hSrpow_pos).mp hdiv_le

/-- **AM–GM upper bound for the shifted geometric mean**: for nonnegative observations `w i ≥ 0`
and shift `s ≥ 0` over a nonempty finite index set `ι`, the shifted geometric mean never exceeds
the arithmetic mean `(∑ i, w i) / |ι|`. -/
theorem shiftedGeomMean_le_arithMean {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ} {s : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : 0 ≤ s) :
    shiftedGeomMean w s ≤ (∑ i : ι, w i) / (Fintype.card ι : ℝ) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hwt_nonneg : ∀ _ ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ 1 / N :=
    fun _ _ ↦ div_nonneg zero_le_one hN_pos.le
  have hwt_sum : ∑ _ ∈ (Finset.univ : Finset ι), (1 : ℝ) / N = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hN_ne]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ 1 / N)
    (fun i ↦ w i + s) hwt_nonneg hwt_sum (fun i _ ↦ add_nonneg (hw i) hs)
  rw [Real.finsetProd_rpow _ _ (fun i _ ↦ add_nonneg (hw i) hs)] at hamgm
  have hrhs : (∑ i : ι, (1 / N) * (w i + s)) = (∑ i : ι, w i) / N + s := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [one_div_mul_eq_div, ← mul_assoc, one_div_mul_cancel hN_ne, one_mul]
  rw [shiftedGeomMean_def]
  linarith

/-- **Monotonicity of the shifted geometric mean in the shift parameter**: for `0 ≤ w i` and
`0 ≤ s₁ ≤ s₂` over a nonempty finite index set `ι`, `shiftedGeomMean w s₁ ≤ shiftedGeomMean w s₂`.
Combined with `shiftedGeomMean_zero_shift` and `shiftedGeomMean_le_arithMean`, this shows that the
shifted geometric mean interpolates monotonically between the ordinary geometric mean (`s = 0`) and
the arithmetic mean. -/
theorem shiftedGeomMean_mono_shift {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ} {s₁ s₂ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    shiftedGeomMean w s₁ ≤ shiftedGeomMean w s₂ := by
  have hδ : 0 ≤ s₂ - s₁ := sub_nonneg.mpr hs
  have hsup := geomMean_add_le (ι := ι) (a := fun i ↦ w i + s₁) (b := fun _ ↦ s₂ - s₁)
    (fun i ↦ add_nonneg (hw i) hs₁) (fun _ ↦ hδ)
  have hconst : (∏ _ : ι, (s₂ - s₁)) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) = s₂ - s₁ := by
    have hc := shiftedGeomMean_const (ι := ι) (c := s₂ - s₁) (s := 0) (by simpa using hδ)
    simpa [shiftedGeomMean_def] using hc
  have hsum_eq : (fun i : ι ↦ (w i + s₁) + (s₂ - s₁)) = fun i ↦ w i + s₂ := by
    ext i
    ring
  rw [hconst, hsum_eq] at hsup
  rw [shiftedGeomMean_def, shiftedGeomMean_def]
  linarith

/-- Concrete outlier-attenuation benchmark: on the two-instance profile `w = ![0, 99]` with unit
shift `s = 1`, the shifted geometric mean equals `9` whereas the arithmetic mean is `99 / 2 = 49.5`,
so `shiftedGeomMean ![0, 99] 1 < (0 + 99) / 2`. -/
theorem shiftedGeomMean_lt_arithMean_example :
    shiftedGeomMean ![0, 99] 1 = 9 ∧
      shiftedGeomMean ![0, 99] 1 < (∑ i : Fin 2, (![0, 99] : Fin 2 → ℝ) i) / 2 := by
  have heval : shiftedGeomMean ![0, 99] 1 = 9 := by
    rw [shiftedGeomMean_def, Fin.prod_univ_two]
    simp only [Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h100 : ((0 : ℝ) + 1) * (99 + 1) = (10 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h100, ← Real.rpow_natCast (10 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  refine ⟨heval, ?_⟩
  rw [heval, Fin.sum_univ_two]
  norm_num

end Papers.arxiv_2403_19411
