module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Ditkowski, Anne Le Blanc, Chi-Wang Shu,
   "Error Inhibiting Methods for Finite Elements", arXiv:2407.03338 (v1),
   https://arxiv.org/abs/2407.03338v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semibounded Error Bounds and Block Finite Difference Grids (`arXiv:2407.03338v1`)

Shared semi-discrete Lax–Richtmyer / Grönwall stability infrastructure, one-dimensional block finite
difference (BFD) grids, $2 \times 2$ stencil blocks, and periodic BFD discretization matrix for
Adi Ditkowski, Anne Le Blanc, and Chi-Wang Shu, *Error Inhibiting Methods for Finite Elements*
(`arXiv:2407.03338v1`).

## Main declarations

* **Section 1 — Semibounded semi-discrete operators and global error bounds**:
  `Papers.arxiv_2407_03338.IsSemiboundedOp`, `Papers.arxiv_2407_03338.gronwallKernel`,
  `Papers.arxiv_2407_03338.norm_err_le_of_isSemiboundedOp`,
  `Papers.arxiv_2407_03338.norm_err_le_of_isSemiboundedOp_nonpos`,
  `Papers.arxiv_2407_03338.localTruncationError`,
  `Papers.arxiv_2407_03338.semiDiscreteGlobalError`,
  `Papers.arxiv_2407_03338.tendsto_semiDiscreteGlobalError_zero`,
  `Papers.arxiv_2407_03338.IsMatrixSemibounded`,
  `Papers.arxiv_2407_03338.isSemiboundedOp_toLin'_ofMatrix_iff`.
* **Section 2.1 — Two-point BFD grids, $2 \times 2$ blocks, and periodic operator**:
  `Papers.arxiv_2407_03338.bfdStep`, `Papers.arxiv_2407_03338.dirichletStep`,
  `Papers.arxiv_2407_03338.bfdCellCenter`, `Papers.arxiv_2407_03338.bfdBlockNode`,
  `Papers.arxiv_2407_03338.bfdBlockA`, `Papers.arxiv_2407_03338.bfdBlockB`,
  `Papers.arxiv_2407_03338.bfdBlockC`, `Papers.arxiv_2407_03338.bfdPeriodicMatrix`,
  `Papers.arxiv_2407_03338.bfdPeriodicMatrix_mulVec_one_const`,
  `Papers.arxiv_2407_03338.one_vecMul_bfdPeriodicMatrix`.

## Source correspondence

* `16_05_2024.tex` (`arXiv:2407.03338v1`):
  - Section 1 (`\label{intro}`, lines 225–268): `\label{Intro_20}` (`IsSemiboundedOp`,
    `IsMatrixSemibounded`, `isSemiboundedOp_toLin'_ofMatrix_iff`) and
    `\label{Intro_30}`–`\label{Intro_70}` (`localTruncationError`, `semiDiscreteGlobalError`,
    `hasDerivAt_semiDiscreteGlobalError`, `gronwallKernel`, `norm_err_le_of_isSemiboundedOp`,
    `tendsto_semiDiscreteGlobalError_zero`).
  - Section 2.1 (`\label{Scheme Description}`, lines 625–673): uniform block mesh and interiority
    (`bfdStep`, `dirichletStep`, `bfdCellCenter`, `bfdBlockNode`, `bfdBlockNode_mem_Ioo`,
    `bfdBlockNode_dirichlet_mem_Ioo`) and two-point BFD blocks and periodic matrix
    (`\label{BFD_scheme_10}`, line 672: `bfdBlockA`, `bfdBlockB`,
    `bfdBlockC`, `bfdPeriodicMatrix`, `bfdPeriodicMatrix_mulVec_one_const`,
    `one_vecMul_bfdPeriodicMatrix`).

## Formalization Notes

None.
-/

public section

open Filter Set Matrix
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2407_03338

/-! ### 1. Semibounded Semi-Discrete Operators & Lax–Richtmyer / Grönwall Error Bounds -/

section SemiboundedErrorBounds

section AbstractInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real linear operator `Q : E →ₗ[ℝ] E` on a real inner product space is semibounded with
constant `α` if `⟪Q v, v⟫_ℝ + ⟪v, Q v⟫_ℝ ≤ 2 * α * ‖v‖ ^ 2` for every `v : E`. -/
def IsSemiboundedOp (Q : E →ₗ[ℝ] E) (α : ℝ) : Prop :=
  ∀ v : E, ⟪Q v, v⟫_ℝ + ⟪v, Q v⟫_ℝ ≤ 2 * α * ‖v‖ ^ 2

theorem isSemiboundedOp_def (Q : E →ₗ[ℝ] E) (α : ℝ) :
    IsSemiboundedOp Q α = (∀ v : E, ⟪Q v, v⟫_ℝ + ⟪v, Q v⟫_ℝ ≤ 2 * α * ‖v‖ ^ 2) := by rfl

@[simp, grind =]
theorem isSemiboundedOp_iff (Q : E →ₗ[ℝ] E) (α : ℝ) :
    IsSemiboundedOp Q α ↔ ∀ v : E, ⟪Q v, v⟫_ℝ + ⟪v, Q v⟫_ℝ ≤ 2 * α * ‖v‖ ^ 2 := by rfl

/-- Over a real inner product space, `IsSemiboundedOp Q α` is equivalent to the one-sided quadratic
form bound `⟪Q v, v⟫_ℝ ≤ α * ‖v‖ ^ 2`. -/
theorem isSemiboundedOp_iff_inner_le (Q : E →ₗ[ℝ] E) (α : ℝ) :
    IsSemiboundedOp Q α ↔ ∀ v : E, ⟪Q v, v⟫_ℝ ≤ α * ‖v‖ ^ 2 := by
  rw [isSemiboundedOp_iff]
  refine forall_congr' fun v ↦ ?_
  rw [real_inner_comm v (Q v)]
  constructor <;> intro h <;> linarith

/-- Monotonicity of `IsSemiboundedOp` in the semiboundedness constant. -/
theorem IsSemiboundedOp.mono {Q : E →ₗ[ℝ] E} {α β : ℝ}
    (hQ : IsSemiboundedOp Q α) (hαβ : α ≤ β) :
    IsSemiboundedOp Q β := by
  rw [isSemiboundedOp_iff_inner_le] at hQ ⊢
  exact fun v ↦ (hQ v).trans (mul_le_mul_of_nonneg_right hαβ (sq_nonneg ‖v‖))

/-- Sum of two semibounded operators adds their semiboundedness constants. -/
theorem IsSemiboundedOp.add {Q₁ Q₂ : E →ₗ[ℝ] E} {α₁ α₂ : ℝ}
    (h₁ : IsSemiboundedOp Q₁ α₁) (h₂ : IsSemiboundedOp Q₂ α₂) :
    IsSemiboundedOp (Q₁ + Q₂) (α₁ + α₂) := by
  rw [isSemiboundedOp_iff_inner_le] at h₁ h₂ ⊢
  intro v
  rw [LinearMap.add_apply, inner_add_left, add_mul]
  exact add_le_add (h₁ v) (h₂ v)

/-- Shifting a semibounded operator `Q` by `-μ • id` shifts its constant to `α - μ`. -/
theorem IsSemiboundedOp.sub_smul_id {Q : E →ₗ[ℝ] E} {α μ : ℝ} (hQ : IsSemiboundedOp Q α) :
    IsSemiboundedOp (Q - μ • LinearMap.id) (α - μ) := by
  rw [isSemiboundedOp_iff_inner_le] at hQ ⊢
  intro v
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, sub_mul]
  linarith [hQ v]

/-- The Grönwall amplification kernel `(exp(α t) - 1) / α` for `α ≠ 0`, and `t` for `α = 0`. -/
noncomputable def gronwallKernel (α t : ℝ) : ℝ :=
  if α = 0 then t else (Real.exp (α * t) - 1) / α

theorem gronwallKernel_def (α t : ℝ) :
    gronwallKernel α t = if α = 0 then t else (Real.exp (α * t) - 1) / α := by rfl

@[simp, grind =]
theorem gronwallKernel_zero_left (t : ℝ) : gronwallKernel 0 t = t := by
  simp [gronwallKernel]

@[simp, grind =]
theorem gronwallKernel_zero_right (α : ℝ) : gronwallKernel α 0 = 0 := by
  simp [gronwallKernel]

theorem gronwallKernel_of_ne_zero {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    gronwallKernel α t = (Real.exp (α * t) - 1) / α := by
  simp [gronwallKernel, hα]

/-- Nonnegativity of `gronwallKernel α t` for `0 ≤ t`. -/
theorem gronwallKernel_nonneg (α : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gronwallKernel α t := by
  rw [gronwallKernel]
  split_ifs with hα
  · exact ht
  · rcases lt_or_gt_of_ne hα with hneg | hpos
    · exact div_nonneg_of_nonpos
        (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le ht)))
        hneg.le
    · exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hpos.le ht))) hpos.le

/-- For dissipative exponents `α ≤ 0`, `gronwallKernel α t ≤ t`. -/
theorem gronwallKernel_le_of_nonpos {α t : ℝ} (hα : α ≤ 0) :
    gronwallKernel α t ≤ t := by
  rw [gronwallKernel]
  split_ifs with h0
  · exact le_rfl
  · rw [div_le_iff_of_neg (lt_of_le_of_ne hα h0)]
    linarith [Real.add_one_le_exp (α * t)]

private lemma hasDerivAt_gronwallKernel_neg (α τ : ℝ) :
    HasDerivAt (gronwallKernel (-α)) (Real.exp (-α * τ)) τ := by
  by_cases hα : α = 0
  · subst hα
    have heq : gronwallKernel (-0) = id := by
      ext s; simp [gronwallKernel]
    rw [heq]
    simpa using hasDerivAt_id τ
  · have hneg : -α ≠ 0 := neg_ne_zero.mpr hα
    rw [show gronwallKernel (-α) = fun s ↦ (Real.exp (-α * s) - 1) / (-α) from
      funext (gronwallKernel_of_ne_zero hneg)]
    have hexp : HasDerivAt (fun s ↦ Real.exp (-α * s) - 1) (-α * Real.exp (-α * τ)) τ := by
      simpa [mul_comm] using (((hasDerivAt_id τ).const_mul (-α)).exp).sub_const 1
    convert hexp.div_const (-α) using 1
    field_simp [hneg]

private lemma exp_mul_gronwallKernel_neg (α t : ℝ) :
    Real.exp (α * t) * gronwallKernel (-α) t = gronwallKernel α t := by
  by_cases hα : α = 0
  · subst hα; simp [gronwallKernel]
  · rw [gronwallKernel_of_ne_zero (neg_ne_zero.mpr hα), gronwallKernel_of_ne_zero hα]
    have hexp : Real.exp (α * t) * Real.exp (-α * t) = 1 := by
      rw [← Real.exp_add]; simp
    have hnum : Real.exp (α * t) * (Real.exp (-α * t) - 1) = 1 - Real.exp (α * t) := by
      calc Real.exp (α * t) * (Real.exp (-α * t) - 1)
          = Real.exp (α * t) * Real.exp (-α * t) - Real.exp (α * t) := by ring
        _ = 1 - Real.exp (α * t) := by rw [hexp]
    rw [mul_div_assoc', hnum]
    field_simp [hα]
    ring

/-- Monotonicity of `gronwallKernel α`: if `s ≤ t`, then
`gronwallKernel α s ≤ gronwallKernel α t`. -/
theorem gronwallKernel_mono_right (α : ℝ) {s t : ℝ} (hst : s ≤ t) :
    gronwallKernel α s ≤ gronwallKernel α t := by
  rw [gronwallKernel, gronwallKernel]
  split_ifs with h0
  · exact hst
  · rcases lt_or_gt_of_ne h0 with hneg | hpos
    · rw [div_le_div_right_of_neg hneg]
      linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst hneg.le)]
    · rw [div_le_div_iff_of_pos_right hpos]
      linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hpos.le)]

/-- Sharp semi-discrete energy / Grönwall error estimate: if `Q` is semibounded with constant `α`,
`err' = Q err + Te` on `[0, t]`, and `‖Te τ‖ ≤ M` on `[0, t]`, then
`‖err t‖ ≤ exp(α t) ‖err 0‖ + gronwallKernel α t * M`. -/
theorem norm_err_le_of_isSemiboundedOp {Q : E →ₗ[ℝ] E} {err Te : ℝ → E} {α M t : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hQ : IsSemiboundedOp Q α)
    (hd : ∀ τ ∈ Icc 0 t, HasDerivAt err (Q (err τ) + Te τ) τ)
    (hTe : ∀ τ ∈ Icc 0 t, ‖Te τ‖ ≤ M) :
    ‖err t‖ ≤ Real.exp (α * t) * ‖err 0‖ + gronwallKernel α t * M := by
  rw [isSemiboundedOp_iff_inner_le] at hQ
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  set K : ℝ := Real.exp (α * t) + gronwallKernel α t * |α| + 1
  have hK_pos : 0 < K := by
    linarith [Real.exp_pos (α * t), mul_nonneg (gronwallKernel_nonneg α ht) (abs_nonneg α)]
  set ε : ℝ := δ / (2 * K)
  have hε_pos : 0 < ε := div_pos hδ (by positivity)
  let R : ℝ → ℝ := fun τ ↦ Real.sqrt (‖err τ‖ ^ 2 + ε ^ 2)
  let ψ : ℝ → ℝ := fun τ ↦ Real.exp (-α * τ) * R τ - (M + |α| * ε) * gronwallKernel (-α) τ
  let ψ' : ℝ → ℝ := fun τ ↦
    Real.exp (-α * τ) * (-α * R τ + ⟪err τ, Q (err τ) + Te τ⟫_ℝ / R τ) -
      (M + |α| * ε) * Real.exp (-α * τ)
  have hR_pos : ∀ τ : ℝ, 0 < R τ := fun τ ↦ Real.sqrt_pos.mpr (by positivity)
  have hψ_deriv : ∀ τ ∈ Icc 0 t, HasDerivAt ψ (ψ' τ) τ := fun τ hτ ↦ by
    have hR_d : HasDerivAt R (⟪err τ, Q (err τ) + Te τ⟫_ℝ / R τ) τ := by
      have hsq : HasDerivAt (fun s ↦ ‖err s‖ ^ 2 + ε ^ 2)
          (2 * ⟪err τ, Q (err τ) + Te τ⟫_ℝ) τ := by
        simpa using ((hd τ hτ).norm_sq).add_const (ε ^ 2)
      convert hsq.sqrt (by positivity) using 1
      dsimp [R]; field_simp [(hR_pos τ).ne']
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (-α * s)) (-α * Real.exp (-α * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-α)).exp
    convert (hexp_d.mul hR_d).sub ((hasDerivAt_gronwallKernel_neg α τ).const_mul (M + |α| * ε))
      using 1
    dsimp [ψ']; ring
  have hψ'_nonpos : ∀ τ ∈ interior (Icc 0 t), ψ' τ ≤ 0 := fun τ hτ_int ↦ by
    have hτ : τ ∈ Icc 0 t := interior_subset hτ_int
    have hR0 : 0 < R τ := hR_pos τ
    have hnorm_le_R : ‖err τ‖ ≤ R τ :=
      Real.sqrt_sq (norm_nonneg (err τ)) ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hε_le_R : ε ≤ R τ :=
      Real.sqrt_sq hε_pos.le ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖err τ‖])
    have hinner : ⟪err τ, Q (err τ) + Te τ⟫_ℝ ≤ α * ‖err τ‖ ^ 2 + M * R τ := by
      rw [inner_add_right, real_inner_comm (Q (err τ)) (err τ)]
      have hcs : ⟪err τ, Te τ⟫_ℝ ≤ ‖err τ‖ * M :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hTe τ hτ) (norm_nonneg _))
      linarith [hQ (err τ), mul_le_mul_of_nonneg_right hnorm_le_R hM]
    have haε : -α * ε ^ 2 ≤ |α| * ε * R τ := by
      have h1 : -α * ε ^ 2 ≤ (|α| * ε) * ε := by nlinarith [neg_le_abs α, hε_pos]
      exact h1.trans (mul_le_mul_of_nonneg_left hε_le_R (mul_nonneg (abs_nonneg α) hε_pos.le))
    have hR_sq : R τ * R τ = ‖err τ‖ ^ 2 + ε ^ 2 :=
      Real.mul_self_sqrt (by positivity : 0 ≤ ‖err τ‖ ^ 2 + ε ^ 2)
    have hdiv : -α * R τ + ⟪err τ, Q (err τ) + Te τ⟫_ℝ / R τ ≤ M + |α| * ε := by
      have hmul_R : (-α * R τ) * R τ = -α * ‖err τ‖ ^ 2 - α * ε ^ 2 := by
        calc (-α * R τ) * R τ = -α * (R τ * R τ) := by ring
          _ = -α * (‖err τ‖ ^ 2 + ε ^ 2) := by rw [hR_sq]
          _ = -α * ‖err τ‖ ^ 2 - α * ε ^ 2 := by ring
      have hmul_le : (-α * R τ) * R τ + ⟪err τ, Q (err τ) + Te τ⟫_ℝ ≤ (M + |α| * ε) * R τ := by
        linarith [hinner, haε, hmul_R]
      have hdiv_eq : (-α * R τ * R τ + ⟪err τ, Q (err τ) + Te τ⟫_ℝ) / R τ =
          -α * R τ + ⟪err τ, Q (err τ) + Te τ⟫_ℝ / R τ := by
        field_simp [hR0.ne']
      rw [← hdiv_eq, div_le_iff₀ hR0]
      exact hmul_le
    dsimp [ψ']
    nlinarith [mul_le_mul_of_nonneg_left hdiv (Real.exp_pos (-α * τ)).le]
  have hant : AntitoneOn ψ (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun τ hτ ↦ (hψ_deriv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ (hψ_deriv τ (interior_subset hτ)).hasDerivWithinAt) hψ'_nonpos
  have hle : ψ t ≤ ψ 0 := hant ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [ψ, mul_zero, Real.exp_zero, one_mul, gronwallKernel_zero_right, sub_zero] at hle
  have hexp_pos : 0 < Real.exp (α * t) := Real.exp_pos _
  have hRt_bound : R t ≤ Real.exp (α * t) * R 0 + gronwallKernel α t * (M + |α| * ε) := by
    have hm := mul_le_mul_of_nonneg_left hle hexp_pos.le
    have hc1 : Real.exp (α * t) * (Real.exp (-α * t) * R t) = R t := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    have hc2 : Real.exp (α * t) * ((M + |α| * ε) * gronwallKernel (-α) t) =
        gronwallKernel α t * (M + |α| * ε) := by
      rw [show Real.exp (α * t) * ((M + |α| * ε) * gronwallKernel (-α) t) =
        (Real.exp (α * t) * gronwallKernel (-α) t) * (M + |α| * ε) by ring,
        exp_mul_gronwallKernel_neg]
    linarith
  have hnorm_t : ‖err t‖ ≤ R t :=
    Real.sqrt_sq (norm_nonneg (err t)) ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have hR0_le : R 0 ≤ ‖err 0‖ + ε :=
    Real.sqrt_sq (by positivity : 0 ≤ ‖err 0‖ + ε) ▸
      Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (err 0), hε_pos])
  have hKε : K * ε = δ / 2 := by dsimp [ε]; field_simp [hK_pos.ne']
  have hεK : (Real.exp (α * t) + gronwallKernel α t * |α|) * ε < δ := by
    have hlt : (Real.exp (α * t) + gronwallKernel α t * |α|) * ε < K * ε := by
      dsimp [K]; nlinarith [hε_pos]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hR0_le hexp_pos.le, hRt_bound, hnorm_t, hεK]

/-- Semi-discrete error bound with zero initial error: `‖err t‖ ≤ gronwallKernel α t * M`. -/
theorem norm_err_le_gronwallKernel_mul_of_err_zero {Q : E →ₗ[ℝ] E} {err Te : ℝ → E} {α M t : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hQ : IsSemiboundedOp Q α) (h0 : err 0 = 0)
    (hd : ∀ τ ∈ Icc 0 t, HasDerivAt err (Q (err τ) + Te τ) τ)
    (hTe : ∀ τ ∈ Icc 0 t, ‖Te τ‖ ≤ M) :
    ‖err t‖ ≤ gronwallKernel α t * M := by
  have hmain := norm_err_le_of_isSemiboundedOp ht hM hQ hd hTe
  rw [h0, norm_zero, mul_zero, zero_add] at hmain
  exact hmain

/-- Dissipative semi-discrete error bound (`α ≤ 0`): `‖err t‖ ≤ ‖err 0‖ + t * M`. -/
theorem norm_err_le_of_isSemiboundedOp_nonpos {Q : E →ₗ[ℝ] E} {err Te : ℝ → E} {α M t : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hα : α ≤ 0) (hQ : IsSemiboundedOp Q α)
    (hd : ∀ τ ∈ Icc 0 t, HasDerivAt err (Q (err τ) + Te τ) τ)
    (hTe : ∀ τ ∈ Icc 0 t, ‖Te τ‖ ≤ M) :
    ‖err t‖ ≤ ‖err 0‖ + t * M := by
  have hmain := norm_err_le_of_isSemiboundedOp ht hM hQ hd hTe
  have hexp : Real.exp (α * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hα ht)
  nlinarith [mul_le_mul_of_nonneg_right hexp (norm_nonneg (err 0)),
    mul_le_mul_of_nonneg_right (gronwallKernel_le_of_nonpos (t := t) hα) hM]

/-- Dissipative semi-discrete error bound (`α ≤ 0`) with zero initial error: `‖err t‖ ≤ t * M`. -/
theorem norm_err_le_mul_of_isSemiboundedOp_nonpos {Q : E →ₗ[ℝ] E} {err Te : ℝ → E} {α M t : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hα : α ≤ 0) (hQ : IsSemiboundedOp Q α) (h0 : err 0 = 0)
    (hd : ∀ τ ∈ Icc 0 t, HasDerivAt err (Q (err τ) + Te τ) τ)
    (hTe : ∀ τ ∈ Icc 0 t, ‖Te τ‖ ≤ M) :
    ‖err t‖ ≤ t * M := by
  have hmain := norm_err_le_of_isSemiboundedOp_nonpos ht hM hα hQ hd hTe
  rw [h0, norm_zero, zero_add] at hmain
  exact hmain

/-- Uniform exponential error bound valid for arbitrary `α : ℝ` without branching on `α = 0`:
`‖err t‖ ≤ exp(max α 0 * t) * (‖err 0‖ + t * M)`. -/
theorem norm_err_le_exp_max_mul_of_isSemiboundedOp {Q : E →ₗ[ℝ] E} {err Te : ℝ → E} {α M t : ℝ}
    (ht : 0 ≤ t) (hM : 0 ≤ M) (hQ : IsSemiboundedOp Q α)
    (hd : ∀ τ ∈ Icc 0 t, HasDerivAt err (Q (err τ) + Te τ) τ)
    (hTe : ∀ τ ∈ Icc 0 t, ‖Te τ‖ ≤ M) :
    ‖err t‖ ≤ Real.exp (max α 0 * t) * (‖err 0‖ + t * M) := by
  have hmain := norm_err_le_of_isSemiboundedOp ht hM (hQ.mono (le_max_left α 0)) hd hTe
  have hkern : gronwallKernel (max α 0) t ≤ t * Real.exp (max α 0 * t) := by
    by_cases hm : max α 0 = 0
    · rw [hm]; simp
    · have hm_pos : 0 < max α 0 := lt_of_le_of_ne (le_max_right α 0) (Ne.symm hm)
      rw [gronwallKernel_of_ne_zero hm, div_le_iff₀ hm_pos]
      have hm2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(max α 0 * t)))
        (Real.exp_pos (max α 0 * t)).le
      have hcancel : Real.exp (-(max α 0 * t)) * Real.exp (max α 0 * t) = 1 := by
        rw [← Real.exp_add]; simp
      linarith
  nlinarith [mul_le_mul_of_nonneg_right hkern hM]

end AbstractInnerProduct

section TruncationAndGlobalError

/-- Local truncation error `P (L w) - Q (P w)` of a spatial discretization `Q : E →ₗ[ℝ] E` of a
differential operator `L : F → F` with respect to a projection `P : F → E`. -/
def localTruncationError {F E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : F → E) (L : F → F) (Q : E →ₗ[ℝ] E) (w : F) : E :=
  P (L w) - Q (P w)

theorem localTruncationError_def {F E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : F → E) (L : F → F) (Q : E →ₗ[ℝ] E) (w : F) :
    localTruncationError P L Q w = P (L w) - Q (P w) := by rfl

@[simp, grind =]
theorem localTruncationError_zero_op {F E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : F → E) (L : F → F) (w : F) :
    localTruncationError P L 0 w = P (L w) := by
  simp [localTruncationError]

/-- Global semi-discrete error `E(t) = P(u(t)) - v(t)` between the projected exact trajectory
`t ↦ P (u t)` and the semi-discrete approximation `v : ℝ → E`. -/
def semiDiscreteGlobalError {F E : Type*} [AddCommGroup E]
    (P : F → E) (u : ℝ → F) (v : ℝ → E) (t : ℝ) : E :=
  P (u t) - v t

theorem semiDiscreteGlobalError_def {F E : Type*} [AddCommGroup E]
    (P : F → E) (u : ℝ → F) (v : ℝ → E) :
    semiDiscreteGlobalError P u v = fun t ↦ P (u t) - v t := by rfl

@[simp, grind =]
theorem semiDiscreteGlobalError_apply {F E : Type*} [AddCommGroup E]
    (P : F → E) (u : ℝ → F) (v : ℝ → E) (t : ℝ) :
    semiDiscreteGlobalError P u v t = P (u t) - v t := by rfl

/-- Exact error evolution equation: if `(P ∘ u)'(τ) = P (L (u τ))` and `v'(τ) = Q (v τ)`, then
`E = semiDiscreteGlobalError P u v` satisfies
`E'(τ) = Q (E τ) + localTruncationError P L Q (u τ)`. -/
theorem hasDerivAt_semiDiscreteGlobalError {F E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : F → E) (L : F → F) (Q : E →ₗ[ℝ] E) {u : ℝ → F} {v : ℝ → E} {τ : ℝ}
    (hu : HasDerivAt (fun s ↦ P (u s)) (P (L (u τ))) τ)
    (hv : HasDerivAt v (Q (v τ)) τ) :
    HasDerivAt (semiDiscreteGlobalError P u v)
      (Q (semiDiscreteGlobalError P u v τ) + localTruncationError P L Q (u τ)) τ := by
  have heq : semiDiscreteGlobalError P u v = (fun s ↦ P (u s)) - v := by
    ext s; rfl
  rw [heq]
  convert hu.sub hv using 1
  rw [← heq, semiDiscreteGlobalError_apply, localTruncationError_def, map_sub]
  abel

/-- Semi-discrete Lax–Richtmyer convergence across a family of spatial discretizations indexed by
`ℕ`: if each `Q n` is uniformly semibounded with constant `α`, the initial error norms `‖err n 0‖`
tend to `0`, and the uniform truncation error bounds `M n ≥ 0` on `[0, t]` tend to `0`, then the
global semi-discrete error norms `‖err n t‖` tend to `0`. -/
theorem tendsto_semiDiscreteGlobalError_zero
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    {Q : ∀ n, E n →ₗ[ℝ] E n} {err Te : ∀ n, ℝ → E n} {M : ℕ → ℝ} {α t : ℝ}
    (ht : 0 ≤ t) (hM : ∀ n, 0 ≤ M n) (hQ : ∀ n, IsSemiboundedOp (Q n) α)
    (hd : ∀ n, ∀ τ ∈ Icc 0 t, HasDerivAt (err n) (Q n (err n τ) + Te n τ) τ)
    (hTe : ∀ n, ∀ τ ∈ Icc 0 t, ‖Te n τ‖ ≤ M n)
    (h0 : Tendsto (fun n ↦ ‖err n 0‖) atTop (𝓝 0))
    (hM0 : Tendsto M atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖err n t‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ norm_nonneg _)
    (fun n ↦ norm_err_le_of_isSemiboundedOp ht (hM n) (hQ n) (hd n) (hTe n)) ?_
  simpa using (h0.const_mul (Real.exp (α * t))).add (hM0.const_mul (gronwallKernel α t))

end TruncationAndGlobalError

section MatrixInnerProduct

/-- Matrix-level `H`-semiboundedness predicate `v ⬝ᵥ (H *ᵥ (Q *ᵥ v)) ≤ α * (v ⬝ᵥ (H *ᵥ v))` for all
grid vectors `v : ι → ℝ`. -/
def IsMatrixSemibounded {ι : Type*} [Fintype ι] (H Q : Matrix ι ι ℝ) (α : ℝ) : Prop :=
  ∀ v : ι → ℝ, v ⬝ᵥ (H *ᵥ (Q *ᵥ v)) ≤ α * (v ⬝ᵥ (H *ᵥ v))

theorem isMatrixSemibounded_def {ι : Type*} [Fintype ι] (H Q : Matrix ι ι ℝ) (α : ℝ) :
    IsMatrixSemibounded H Q α =
      (∀ v : ι → ℝ, v ⬝ᵥ (H *ᵥ (Q *ᵥ v)) ≤ α * (v ⬝ᵥ (H *ᵥ v))) := by rfl

@[simp, grind =]
theorem isMatrixSemibounded_iff {ι : Type*} [Fintype ι] (H Q : Matrix ι ι ℝ) (α : ℝ) :
    IsMatrixSemibounded H Q α ↔
      ∀ v : ι → ℝ, v ⬝ᵥ (H *ᵥ (Q *ᵥ v)) ≤ α * (v ⬝ᵥ (H *ᵥ v)) := by rfl

/-- Characterization of `IsSemiboundedOp` for `Q.toLin'` in the `H`-inner product space induced by
a positive definite real matrix `H` via `Matrix.toNormedAddCommGroup` and
`Matrix.toInnerProductSpace`. -/
theorem isSemiboundedOp_toLin'_ofMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) (Q : Matrix ι ι ℝ) (α : ℝ) :
    @IsSemiboundedOp (ι → ℝ) (H.toNormedAddCommGroup hH)
      (H.toInnerProductSpace hH.posSemidef) Q.toLin' α ↔
      IsMatrixSemibounded H Q α := by
  let N : NormedAddCommGroup (ι → ℝ) := H.toNormedAddCommGroup hH
  let I : @InnerProductSpace ℝ (ι → ℝ) _ N.toSeminormedAddCommGroup :=
    H.toInnerProductSpace hH.posSemidef
  rw [@isSemiboundedOp_iff_inner_le (ι → ℝ) N I, isMatrixSemibounded_iff]
  refine forall_congr' fun v ↦ ?_
  have hinner : ∀ x y : ι → ℝ, @inner ℝ (ι → ℝ) I.toInner x y = x ⬝ᵥ (H *ᵥ y) := fun x y ↦ by
    change (H *ᵥ y) ⬝ᵥ star x = x ⬝ᵥ (H *ᵥ y)
    rw [star_trivial, dotProduct_comm]
  have hnorm : (@Norm.norm (ι → ℝ) N.toNorm v) ^ 2 = v ⬝ᵥ (H *ᵥ v) := by
    rw [← @real_inner_self_eq_norm_sq (ι → ℝ) N.toSeminormedAddCommGroup I v, hinner]
  have hHT : H.transpose = H := by simpa using hH.isHermitian.eq
  have hsymm : (Q *ᵥ v) ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ (Q *ᵥ v)) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hHT, dotProduct_comm]
  rw [hinner, hnorm, Matrix.toLin'_apply, hsymm]

end MatrixInnerProduct

end SemiboundedErrorBounds

/-! ### 2. One-Dimensional Block Grids, `2 × 2` Stencil Blocks & Periodic BFD Matrix -/

section GridAndBlocks

/-- Uniform periodic cell width `h = 2π / N` on `[0, 2π]` divided into `N` cells. -/
noncomputable def bfdStep (N : ℕ) : ℝ := 2 * Real.pi / N

theorem bfdStep_def (N : ℕ) : bfdStep N = 2 * Real.pi / N := by rfl

@[simp, grind =]
theorem bfdStep_zero : bfdStep 0 = 0 := by simp [bfdStep]

/-- Positivity of `bfdStep N` for `0 < N`. -/
theorem bfdStep_pos {N : ℕ} (hN : 0 < N) : 0 < bfdStep N := by
  rw [bfdStep]; positivity

theorem bfdStep_ne_zero (N : ℕ) [NeZero N] : bfdStep N ≠ 0 :=
  (bfdStep_pos (Nat.pos_of_ne_zero (NeZero.ne N))).ne'

theorem bfdStep_mul_natCast (N : ℕ) [NeZero N] : bfdStep N * (N : ℝ) = 2 * Real.pi :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))

/-- Uniform Dirichlet cell width `h = π / N` on `[0, π]` divided into `N` cells. -/
noncomputable def dirichletStep (N : ℕ) : ℝ := Real.pi / N

theorem dirichletStep_def (N : ℕ) : dirichletStep N = Real.pi / N := by rfl

@[simp, grind =]
theorem dirichletStep_zero : dirichletStep 0 = 0 := by simp [dirichletStep]

/-- Positivity of `dirichletStep N` for `0 < N`. -/
theorem dirichletStep_pos {N : ℕ} (hN : 0 < N) : 0 < dirichletStep N := by
  rw [dirichletStep]; positivity

theorem dirichletStep_ne_zero (N : ℕ) [NeZero N] : dirichletStep N ≠ 0 :=
  (dirichletStep_pos (Nat.pos_of_ne_zero (NeZero.ne N))).ne'

theorem dirichletStep_mul_natCast (N : ℕ) [NeZero N] : dirichletStep N * (N : ℝ) = Real.pi :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))

/-- Center `x_j = h * j + h / 2` of the `j`-th cell (`0`-indexed `j : ℕ`). -/
noncomputable def bfdCellCenter (h : ℝ) (j : ℕ) : ℝ := h * j + h / 2

theorem bfdCellCenter_def (h : ℝ) (j : ℕ) : bfdCellCenter h j = h * j + h / 2 := by rfl

@[simp, grind =]
theorem bfdCellCenter_zero (h : ℝ) : bfdCellCenter h 0 = h / 2 := by simp [bfdCellCenter]

theorem bfdCellCenter_succ (h : ℝ) (j : ℕ) :
    bfdCellCenter h (j + 1) = bfdCellCenter h j + h := by
  simp only [bfdCellCenter, Nat.cast_add, Nat.cast_one]; ring

@[simp, grind =]
theorem bfdCellCenter_sub_half (h : ℝ) (j : ℕ) : bfdCellCenter h j - h / 2 = h * j := by
  simp only [bfdCellCenter]; ring

/-- Two-point block grid node `x_{j ∓ 1/4} = bfdCellCenter h j ± h / 4` (`s = 0` for `-h / 4`,
`s = 1` for `+h / 4`). -/
noncomputable def bfdBlockNode (h : ℝ) (j : ℕ) (s : Fin 2) : ℝ :=
  bfdCellCenter h j + (if s = 0 then -h / 4 else h / 4)

theorem bfdBlockNode_def (h : ℝ) (j : ℕ) (s : Fin 2) :
    bfdBlockNode h j s = bfdCellCenter h j + (if s = 0 then -h / 4 else h / 4) := by rfl

@[simp, grind =]
theorem bfdBlockNode_zero (h : ℝ) (j : ℕ) : bfdBlockNode h j 0 = bfdCellCenter h j - h / 4 := by
  simp only [bfdBlockNode, ↓reduceIte]; ring

@[simp, grind =]
theorem bfdBlockNode_one (h : ℝ) (j : ℕ) : bfdBlockNode h j 1 = bfdCellCenter h j + h / 4 := by
  simp [bfdBlockNode]

/-- Intra-cell node spacing `x_{j + 1/4} - x_{j - 1/4} = h / 2`. -/
theorem bfdBlockNode_intra_spacing (h : ℝ) (j : ℕ) :
    bfdBlockNode h j 1 - bfdBlockNode h j 0 = h / 2 := by
  rw [bfdBlockNode_one, bfdBlockNode_zero]; ring

/-- Inter-cell node spacing `x_{(j+1) - 1/4} - x_{j + 1/4} = h / 2`. -/
theorem bfdBlockNode_inter_spacing (h : ℝ) (j : ℕ) :
    bfdBlockNode h (j + 1) 0 - bfdBlockNode h j 1 = h / 2 := by
  rw [bfdBlockNode_zero, bfdBlockNode_one, bfdCellCenter_succ]; ring

/-- Every periodic block node lies strictly inside `(0, 2π)` (avoiding `0` and `2π`). -/
theorem bfdBlockNode_mem_Ioo {N j : ℕ} (hj : j < N) (s : Fin 2) :
    0 < bfdBlockNode (bfdStep N) j s ∧ bfdBlockNode (bfdStep N) j s < 2 * Real.pi := by
  have hN_pos : 0 < N := Nat.zero_lt_of_lt hj
  have h_pos : 0 < bfdStep N := bfdStep_pos hN_pos
  have hj_le : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
  have hmul : bfdStep N * (N : ℝ) = 2 * Real.pi := by
    have : NeZero N := ⟨hN_pos.ne'⟩
    exact bfdStep_mul_natCast N
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hbound : bfdStep N * ((j : ℝ) + 1) ≤ 2 * Real.pi := by
    linarith [mul_le_mul_of_nonneg_left hj_le h_pos.le]
  fin_cases s
  · rw [Fin.zero_eta, bfdBlockNode_zero, bfdCellCenter_def]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [Fin.mk_one, bfdBlockNode_one, bfdCellCenter_def]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Every Dirichlet block node lies strictly inside `(0, π)` (avoiding `0` and `π`). -/
theorem bfdBlockNode_dirichlet_mem_Ioo {N j : ℕ} (hj : j < N) (s : Fin 2) :
    0 < bfdBlockNode (dirichletStep N) j s ∧ bfdBlockNode (dirichletStep N) j s < Real.pi := by
  have hN_pos : 0 < N := Nat.zero_lt_of_lt hj
  have h_pos : 0 < dirichletStep N := dirichletStep_pos hN_pos
  have hj_le : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
  have hmul : dirichletStep N * (N : ℝ) = Real.pi := by
    have : NeZero N := ⟨hN_pos.ne'⟩
    exact dirichletStep_mul_natCast N
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hbound : dirichletStep N * ((j : ℝ) + 1) ≤ Real.pi := by
    linarith [mul_le_mul_of_nonneg_left hj_le h_pos.le]
  fin_cases s
  · rw [Fin.zero_eta, bfdBlockNode_zero, bfdCellCenter_def]
    exact ⟨by nlinarith, by nlinarith⟩
  · rw [Fin.mk_one, bfdBlockNode_one, bfdCellCenter_def]
    exact ⟨by nlinarith, by nlinarith⟩

/-- Left `2 × 2` stencil block `A` of the two-point BFD Laplacian. -/
noncomputable def bfdBlockA (h c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (3 * h ^ 2)) • Matrix.of ![![-1 + c, 16 - 5 * c], ![-c, -1 + 5 * c]]

theorem bfdBlockA_def (h c : ℝ) :
    bfdBlockA h c =
      (1 / (3 * h ^ 2)) • Matrix.of ![![-1 + c, 16 - 5 * c], ![-c, -1 + 5 * c]] := by rfl

@[simp, grind =]
theorem bfdBlockA_zero_zero (h c : ℝ) : bfdBlockA h c 0 0 = (1 / (3 * h ^ 2)) * (-1 + c) := by
  simp [bfdBlockA]

@[simp, grind =]
theorem bfdBlockA_zero_one (h c : ℝ) : bfdBlockA h c 0 1 = (1 / (3 * h ^ 2)) * (16 - 5 * c) := by
  simp [bfdBlockA]

@[simp, grind =]
theorem bfdBlockA_one_zero (h c : ℝ) : bfdBlockA h c 1 0 = (1 / (3 * h ^ 2)) * (-c) := by
  simp [bfdBlockA]

@[simp, grind =]
theorem bfdBlockA_one_one (h c : ℝ) : bfdBlockA h c 1 1 = (1 / (3 * h ^ 2)) * (-1 + 5 * c) := by
  simp [bfdBlockA]

/-- Diagonal `2 × 2` stencil block `B` of the two-point BFD Laplacian. -/
noncomputable def bfdBlockB (h c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (3 * h ^ 2)) • Matrix.of ![![-30 + 10 * c, 16 - 10 * c], ![16 - 10 * c, -30 + 10 * c]]

theorem bfdBlockB_def (h c : ℝ) :
    bfdBlockB h c = (1 / (3 * h ^ 2)) •
      Matrix.of ![![-30 + 10 * c, 16 - 10 * c], ![16 - 10 * c, -30 + 10 * c]] := by rfl

@[simp, grind =]
theorem bfdBlockB_zero_zero (h c : ℝ) :
    bfdBlockB h c 0 0 = (1 / (3 * h ^ 2)) * (-30 + 10 * c) := by simp [bfdBlockB]

@[simp, grind =]
theorem bfdBlockB_zero_one (h c : ℝ) :
    bfdBlockB h c 0 1 = (1 / (3 * h ^ 2)) * (16 - 10 * c) := by simp [bfdBlockB]

@[simp, grind =]
theorem bfdBlockB_one_zero (h c : ℝ) :
    bfdBlockB h c 1 0 = (1 / (3 * h ^ 2)) * (16 - 10 * c) := by simp [bfdBlockB]

@[simp, grind =]
theorem bfdBlockB_one_one (h c : ℝ) :
    bfdBlockB h c 1 1 = (1 / (3 * h ^ 2)) * (-30 + 10 * c) := by simp [bfdBlockB]

/-- Right `2 × 2` stencil block `C` of the two-point BFD Laplacian. -/
noncomputable def bfdBlockC (h c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (3 * h ^ 2)) • Matrix.of ![![-1 + 5 * c, -c], ![16 - 5 * c, -1 + c]]

theorem bfdBlockC_def (h c : ℝ) :
    bfdBlockC h c =
      (1 / (3 * h ^ 2)) • Matrix.of ![![-1 + 5 * c, -c], ![16 - 5 * c, -1 + c]] := by rfl

@[simp, grind =]
theorem bfdBlockC_zero_zero (h c : ℝ) : bfdBlockC h c 0 0 = (1 / (3 * h ^ 2)) * (-1 + 5 * c) := by
  simp [bfdBlockC]

@[simp, grind =]
theorem bfdBlockC_zero_one (h c : ℝ) : bfdBlockC h c 0 1 = (1 / (3 * h ^ 2)) * (-c) := by
  simp [bfdBlockC]

@[simp, grind =]
theorem bfdBlockC_one_zero (h c : ℝ) : bfdBlockC h c 1 0 = (1 / (3 * h ^ 2)) * (16 - 5 * c) := by
  simp [bfdBlockC]

@[simp, grind =]
theorem bfdBlockC_one_one (h c : ℝ) : bfdBlockC h c 1 1 = (1 / (3 * h ^ 2)) * (-1 + c) := by
  simp [bfdBlockC]

/-- Global `2N × 2N` periodic two-point BFD Laplacian matrix indexed by `ZMod N × Fin 2`. -/
noncomputable def bfdPeriodicMatrix (N : ℕ) (h c : ℝ) :
    Matrix (ZMod N × Fin 2) (ZMod N × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    (if q.1 = p.1 - 1 then bfdBlockA h c p.2 q.2 else 0) +
      (if q.1 = p.1 then bfdBlockB h c p.2 q.2 else 0) +
      (if q.1 = p.1 + 1 then bfdBlockC h c p.2 q.2 else 0)

theorem bfdPeriodicMatrix_def (N : ℕ) (h c : ℝ) :
    bfdPeriodicMatrix N h c = Matrix.of fun p q ↦
      (if q.1 = p.1 - 1 then bfdBlockA h c p.2 q.2 else 0) +
        (if q.1 = p.1 then bfdBlockB h c p.2 q.2 else 0) +
        (if q.1 = p.1 + 1 then bfdBlockC h c p.2 q.2 else 0) := by rfl

@[simp, grind =]
theorem bfdPeriodicMatrix_apply (N : ℕ) (h c : ℝ) (p q : ZMod N × Fin 2) :
    bfdPeriodicMatrix N h c p q =
      (if q.1 = p.1 - 1 then bfdBlockA h c p.2 q.2 else 0) +
        (if q.1 = p.1 then bfdBlockB h c p.2 q.2 else 0) +
        (if q.1 = p.1 + 1 then bfdBlockC h c p.2 q.2 else 0) := by rfl

/-- Block-tridiagonal evaluation of `bfdPeriodicMatrix N h c *ᵥ u` valid for every `[NeZero N]`. -/
theorem bfdPeriodicMatrix_mulVec {N : ℕ} [NeZero N] (h c : ℝ)
    (u : ZMod N × Fin 2 → ℝ) (j : ZMod N) (s : Fin 2) :
    (bfdPeriodicMatrix N h c *ᵥ u) (j, s) =
      (bfdBlockA h c *ᵥ (fun r ↦ u (j - 1, r)) +
        bfdBlockB h c *ᵥ (fun r ↦ u (j, r)) +
        bfdBlockC h c *ᵥ (fun r ↦ u (j + 1, r))) s := by
  have hite : ∀ (k₀ : ZMod N) (M : Matrix (Fin 2) (Fin 2) ℝ),
      (∑ k : ZMod N, ∑ r : Fin 2, (if k = k₀ then M s r else 0) * u (k, r)) =
        (M *ᵥ (fun r ↦ u (k₀, r))) s := fun k₀ M ↦ by
    rw [Finset.sum_eq_single k₀]
    · simp [mulVec, dotProduct]
    · intro k _ hk; simp [hk]
    · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
  simp only [mulVec, dotProduct, bfdPeriodicMatrix_apply, Fintype.sum_prod_type,
    add_mul, Finset.sum_add_distrib]
  simpa only [Pi.add_apply, mulVec, dotProduct] using
    congr_arg₂ (· + ·)
      (congr_arg₂ (· + ·) (hite (j - 1) (bfdBlockA h c)) (hite j (bfdBlockB h c)))
      (hite (j + 1) (bfdBlockC h c))

/-- Scalar stencil form of `bfdPeriodicMatrix` at the left block node `s = 0` (`x_{j - 1/4}`). -/
theorem bfdPeriodicMatrix_mulVec_zero {N : ℕ} [NeZero N] {h : ℝ} (hh : h ≠ 0) (c : ℝ)
    (u : ZMod N × Fin 2 → ℝ) (j : ZMod N) :
    (bfdPeriodicMatrix N h c *ᵥ u) (j, 0) =
      (1 / (12 * (h / 2) ^ 2)) *
        ((-u (j - 1, 0) + 16 * u (j - 1, 1) - 30 * u (j, 0) +
            16 * u (j, 1) - u (j + 1, 0)) +
          c * (u (j - 1, 0) - 5 * u (j - 1, 1) + 10 * u (j, 0) -
            10 * u (j, 1) + 5 * u (j + 1, 0) - u (j + 1, 1))) := by
  rw [bfdPeriodicMatrix_mulVec]
  simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    bfdBlockA_zero_zero, bfdBlockA_zero_one, bfdBlockB_zero_zero, bfdBlockB_zero_one,
    bfdBlockC_zero_zero, bfdBlockC_zero_one]
  field_simp [hh]; ring

/-- Scalar stencil form of `bfdPeriodicMatrix` at the right block node `s = 1` (`x_{j + 1/4}`). -/
theorem bfdPeriodicMatrix_mulVec_one {N : ℕ} [NeZero N] {h : ℝ} (hh : h ≠ 0) (c : ℝ)
    (u : ZMod N × Fin 2 → ℝ) (j : ZMod N) :
    (bfdPeriodicMatrix N h c *ᵥ u) (j, 1) =
      (1 / (12 * (h / 2) ^ 2)) *
        ((-u (j - 1, 1) + 16 * u (j, 0) - 30 * u (j, 1) +
            16 * u (j + 1, 0) - u (j + 1, 1)) +
          c * (-u (j - 1, 0) + 5 * u (j - 1, 1) - 10 * u (j, 0) +
            10 * u (j, 1) - 5 * u (j + 1, 0) + u (j + 1, 1))) := by
  rw [bfdPeriodicMatrix_mulVec]
  simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    bfdBlockA_one_zero, bfdBlockA_one_one, bfdBlockB_one_zero, bfdBlockB_one_one,
    bfdBlockC_one_zero, bfdBlockC_one_one]
  field_simp [hh]; ring

/-- Exactness of `bfdPeriodicMatrix` on constant grid vectors: `Q 1 = 0`. -/
@[simp, grind =]
theorem bfdPeriodicMatrix_mulVec_one_const (N : ℕ) [NeZero N] (h c : ℝ) :
    bfdPeriodicMatrix N h c *ᵥ 1 = 0 := by
  ext ⟨j, s⟩
  rw [bfdPeriodicMatrix_mulVec]
  fin_cases s <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.one_apply, Pi.zero_apply,
      mulVec, dotProduct, Fin.sum_univ_two, bfdBlockA_zero_zero, bfdBlockA_zero_one,
      bfdBlockA_one_zero, bfdBlockA_one_one, bfdBlockB_zero_zero, bfdBlockB_zero_one,
      bfdBlockB_one_zero, bfdBlockB_one_one, bfdBlockC_zero_zero, bfdBlockC_zero_one,
      bfdBlockC_one_zero, bfdBlockC_one_one] <;> ring

/-- Discrete conservation identity `1ᵀ Q = 0` (`1 ᵥ* bfdPeriodicMatrix N h c = 0`), corresponding
to `∫_0^{2π} u_{xx} dx = 0` for `2π`-periodic functions. -/
@[simp, grind =]
theorem one_vecMul_bfdPeriodicMatrix (N : ℕ) [NeZero N] (h c : ℝ) :
    (1 : ZMod N × Fin 2 → ℝ) ᵥ* bfdPeriodicMatrix N h c = 0 := by
  ext ⟨k, r⟩
  have hite : ∀ (P : ZMod N → Prop) [DecidablePred P] (k₀ : ZMod N) (M : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ j : ZMod N, P j ↔ j = k₀) →
      (∑ j : ZMod N, ∑ s : Fin 2, if P j then M s r else 0) = ∑ s : Fin 2, M s r :=
    fun P _ k₀ M hiff ↦ by
      rw [Finset.sum_eq_single k₀]
      · simp [(hiff k₀).mpr rfl]
      · intro j _ hj; simp [(hiff j).not.mpr hj]
      · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
  have hA := hite (fun j ↦ k = j - 1) (k + 1) (bfdBlockA h c) fun j ↦
    ⟨fun hkj ↦ by rw [hkj, sub_add_cancel], fun hjk ↦ by rw [hjk, add_sub_cancel_right]⟩
  have hB := hite (fun j ↦ k = j) k (bfdBlockB h c) fun j ↦ eq_comm
  have hC := hite (fun j ↦ k = j + 1) (k - 1) (bfdBlockC h c) fun j ↦
    ⟨fun hkj ↦ by rw [hkj, add_sub_cancel_right], fun hjk ↦ by rw [hjk, sub_add_cancel]⟩
  simp only [vecMul, dotProduct, Pi.one_apply, one_mul, Pi.zero_apply, bfdPeriodicMatrix_apply,
    Fintype.sum_prod_type, Finset.sum_add_distrib]
  rw [hA, hB, hC]
  fin_cases r <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.sum_univ_two,
      bfdBlockA_zero_zero, bfdBlockA_zero_one, bfdBlockA_one_zero, bfdBlockA_one_one,
      bfdBlockB_zero_zero, bfdBlockB_zero_one, bfdBlockB_one_zero, bfdBlockB_one_one,
      bfdBlockC_zero_zero, bfdBlockC_zero_one, bfdBlockC_one_zero, bfdBlockC_one_one] <;> ring

end GridAndBlocks

end Papers.arxiv_2407_03338
