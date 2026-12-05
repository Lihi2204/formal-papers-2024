module

/- Source paper attribution (adapted work):
   Adapted from: Heinz H. Bauschke and Yuan Gao,
   "On a result by Baillon, Bruck, and Reich", arXiv:2404.04402 (2024-04-05),
   https://arxiv.org/abs/2404.04402. Copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0). Modifications:
   AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_04402.Variants

/-!
# Numerical Experiment Operators and Joint Non-Vacuity Witnesses (`arxiv-2404.04402`)

This module instantiates the concrete non-degenerate 2D linear nonexpansive operators from the
numerical experiments in Subsection 3.3 (`short.tex:1267-1303`) of Heinz H. Bauschke and Yuan Gao,
*"On a result by Baillon, Bruck, and Reich"* (`arXiv:2404.04402`, 2024-04-05) on
`EuclideanSpace ℝ (Fin 2)`:

- `diag2Op a b`: the diagonal continuous linear operator `diag(a, b)` on
  `EuclideanSpace ℝ (Fin 2)`, with exact fixed-point set `{0}` whenever `a ≠ 1` and `b ≠ 1`, and
  nonexpansiveness (`‖diag2Op a b‖ ≤ 1`) whenever `|a| ≤ 1` and `|b| ≤ 1`.
- **Example (a) (`short.tex:1282-1283`)**: `exampleMatA := diag2Op (7 / 10) (1 / 5)`
  (`[[0.7, 0], [0, 0.2]]`), proving `‖exampleMatA‖ ≤ 1`, `Fix exampleMatA = {0}`, convergence of
  both `relaxedSeq` (`main_theorem`, `\label{t:main}`) and `abBRSeq` (`abBR_convergence`,
  `\label{t:aBBR}`) to `0 = P_{Fix R} x₀`, and `1 < criticalParam exampleMatA` (via
  `5 / 4 ≤ criticalParam exampleMatA`, explaining `λ_opt = 1 - ε` in `fig:1(a)`).
- **Example (b) (`short.tex:1284-1285`)**: `exampleMatB := diag2Op (-9 / 10) (1 / 2)`
  (`[[−0.9, 0], [0, 0.5]]`), proving `‖exampleMatB‖ ≤ 1`, `Fix exampleMatB = {0}`, convergence of
  both `relaxedSeq` and `abBRSeq` to `0`, and `criticalParam exampleMatB ≤ 10 / 19 < 1` (since at
  `e₀ = (1, 0)`, `λ_{e₀} = (1 - (-0.9)) / (1 - (-0.9))^2 = 10 / 19 ≈ 0.5263 < 1 - ε` for small
  `ε`, matching `fig:1(b)` where `λ_opt < 1 - ε` and `aBBR` adapts to `λ_{e₀}`).

## Main declarations

- `diag2Op`, `diag2Op_apply`, `norm_diag2Op_le_one`, `fixedPoints_diag2Op_eq_singleton_zero`,
  `fixProj_diag2Op_eq_zero`, `diag2Op_ne_id`
- `exampleMatA`, `exampleMatA_norm_le_one`, `exampleMatA_fixedPoints`,
  `exampleMatA_criticalParam_gt_one_half`, `exampleMatA_bbr_witness`, `exampleMatA_abbr_witness`
- `exampleMatB`, `exampleMatB_norm_le_one`, `exampleMatB_fixedPoints`,
  `exampleMatB_criticalParam_lt_one`, `exampleMatB_bbr_witness`, `exampleMatB_abbr_witness`

## Source correspondence

Anchored to `short.tex`:
- Subsection 3.3 numerical experiments (lines 1267–1303):
  `exampleMatA` (`R = diag(0.7, 0.2)`, Figure 1(a)),
  `exampleMatB` (`R = diag(-0.9, 0.5)`, Figure 1(b)).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2404_04402

section Diag2D

/-- Diagonal linear operator `diag(a, b)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def diag2Op (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ if i = 0 then a * x 0 else b * x 1)
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by
        ext i
        fin_cases i <;> simp [mul_left_comm] }

/-- Pointwise coordinate evaluation of `diag2Op a b`. -/
@[simp]
theorem diag2Op_apply (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    diag2Op a b x i = if i = 0 then a * x 0 else b * x 1 := rfl

/-- When `|a| ≤ 1` and `|b| ≤ 1`, `‖diag2Op a b‖ ≤ 1`. -/
theorem norm_diag2Op_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : ‖diag2Op a b‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖diag2Op a b x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    have ha2 : a ^ 2 ≤ 1 := by
      rw [← abs_one] at ha
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg a) ha 2
    have hb2 : b ^ 2 ≤ 1 := by
      rw [← abs_one] at hb
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg b) hb 2
    simp only [Real.norm_eq_abs, sq_abs, diag2Op_apply, ↓reduceIte, Fin.isValue,
      one_ne_zero, mul_pow]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- When `a ≠ 1` and `b ≠ 1`, `Function.fixedPoints (diag2Op a b) = {0}` (`Fix R = {0}`). -/
theorem fixedPoints_diag2Op_eq_singleton_zero {a b : ℝ} (ha : a ≠ 1) (hb : b ≠ 1) :
    Function.fixedPoints (diag2Op a b) = {0} := by
  ext x
  simp only [Function.mem_fixedPoints_iff, mem_singleton_iff]
  constructor
  · intro hx
    have hx0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hx
    have hx1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hx
    simp only [diag2Op_apply, ↓reduceIte, Fin.isValue] at hx0 hx1
    have h1not0 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h1not0, ↓reduceIte] at hx1
    have h0 : (a - 1) * x 0 = 0 := by linarith
    have h1 : (b - 1) * x 1 = 0 := by linarith
    have hx0' : x 0 = 0 := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha)
    have hx1' : x 1 = 0 := (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hb)
    ext i
    fin_cases i <;> simp [hx0', hx1']
  · intro hx
    subst hx
    ext i
    fin_cases i <;> simp

/-- When `a ≠ 1` and `b ≠ 1`, `fixProj (diag2Op a b) x₀ = 0`. -/
theorem fixProj_diag2Op_eq_zero {a b : ℝ} (ha : a ≠ 1) (hb : b ≠ 1)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    fixProj (diag2Op a b) x₀ = 0 := by
  rw [fixProj_def, fixedPoints_diag2Op_eq_singleton_zero ha hb]
  refine (convexProjection_eq_iff_inner_le_zero (singleton_nonempty 0) isClosed_singleton
    (convex_singleton 0) x₀ 0).mpr ⟨mem_singleton 0, fun w hw ↦ ?_⟩
  rw [mem_singleton_iff] at hw
  subst hw
  simp

/-- When `a ≠ 1`, `diag2Op a b` is distinct from `id`. -/
theorem diag2Op_ne_id {a b : ℝ} (ha : a ≠ 1) :
    (diag2Op a b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ≠ id := by
  intro hid
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (congrFun hid e0)
  have h' : a * 1 = 1 := by
    simpa only [Function.comp_apply, id_eq, e0, diag2Op_apply, ↓reduceIte, Fin.isValue,
      Matrix.cons_val_zero] using h
  rw [mul_one] at h'
  exact ha h'

end Diag2D

section NumericalExamples

/-- Concrete operator `R = diag(7 / 10, 1 / 5)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def exampleMatA :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  diag2Op (7 / 10) (1 / 5)

/-- `‖exampleMatA‖ ≤ 1`. -/
theorem exampleMatA_norm_le_one : ‖exampleMatA‖ ≤ 1 :=
  norm_diag2Op_le_one (by norm_num) (by norm_num)

/-- `Function.fixedPoints exampleMatA = {0}`. -/
theorem exampleMatA_fixedPoints : Function.fixedPoints exampleMatA = {0} :=
  fixedPoints_diag2Op_eq_singleton_zero (by norm_num) (by norm_num)

/-- For `exampleMatA`, `1 < criticalParam exampleMatA` (so in particular `1 / 2 < criticalParam
exampleMatA` and `exampleMatA` is averaged). -/
theorem exampleMatA_criticalParam_gt_one_half :
    (1 : ℝ) < criticalParam exampleMatA := by
  have hne := diag2Op_ne_id (a := 7 / 10) (b := 1 / 5) (by norm_num)
  obtain ⟨x₀, hx₀⟩ := exists_not_mem_fixedPoints_of_ne_id hne
  have hnonempty : (pointwiseOptimalStep exampleMatA ''
      (Set.univ \ Function.fixedPoints exampleMatA)).Nonempty :=
    ⟨pointwiseOptimalStep exampleMatA x₀, x₀, ⟨mem_univ x₀, hx₀⟩, rfl⟩
  have hbound : (5 / 4 : ℝ) ≤ criticalParam exampleMatA := by
    refine le_csInf hnonempty ?_
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    have hneq : x - exampleMatA x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hx h.symm)
    have hnorm_pos : 0 < ‖x - exampleMatA x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hneq)
    rw [pointwiseOptimalStep_def, le_div_iff₀ hnorm_pos]
    have hinner : ⟪x, x - exampleMatA x⟫_ℝ =
        (3 / 10 : ℝ) * x 0 ^ 2 + (4 / 5 : ℝ) * x 1 ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [exampleMatA, diag2Op_apply, PiLp.sub_apply, Fin.isValue, ↓reduceIte,
        one_ne_zero, RCLike.inner_apply, conj_trivial]
      ring
    have hdisp : ‖x - exampleMatA x‖ ^ 2 =
        (9 / 100 : ℝ) * x 0 ^ 2 + (16 / 25 : ℝ) * x 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [exampleMatA, diag2Op_apply, PiLp.sub_apply, Fin.isValue, ↓reduceIte,
        one_ne_zero, Real.norm_eq_abs, sq_abs]
      ring
    rw [hinner, hdisp]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  linarith

/-- Non-degenerate intended-domain witness for `main_theorem` (`\label{t:main}`) on `exampleMatA`
with nonzero initial vector `x₀ = (1, 1)` and time-varying parameters `lam n`. -/
theorem exampleMatA_bbr_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let lam : ℕ → ℝ := fun n ↦ if Even n then 1 / 3 else 2 / 3
    x₀ ≠ 0 ∧ Tendsto (relaxedSeq exampleMatA lam x₀) atTop (𝓝 0) := by
  intro x₀ lam
  refine ⟨?_, ?_⟩
  · intro h0
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [x₀] at h
  · have hband : ∀ n : ℕ, (1 / 3 : ℝ) ≤ lam n ∧ lam n ≤ 1 - 1 / 3 := fun n ↦ by
      dsimp only [lam]
      split_ifs <;> norm_num
    have hconv := main_theorem exampleMatA_norm_le_one (by norm_num : (0 : ℝ) < 1 / 3) hband x₀
    have hp : fixProj exampleMatA x₀ = 0 :=
      fixProj_diag2Op_eq_zero (a := 7 / 10) (b := 1 / 5) (by norm_num) (by norm_num) x₀
    rwa [hp] at hconv

/-- Non-degenerate intended-domain witness for `abBR_convergence` (`\label{t:aBBR}`) on
`exampleMatA`. -/
theorem exampleMatA_abbr_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    Tendsto (abBRSeq exampleMatA (1 / 1000 : ℝ) x₀) atTop (𝓝 0) := by
  intro x₀
  have hconv := abBR_convergence_clm exampleMatA_norm_le_one
    (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num) x₀
  have hp : fixProj exampleMatA x₀ = 0 :=
    fixProj_diag2Op_eq_zero (a := 7 / 10) (b := 1 / 5) (by norm_num) (by norm_num) x₀
  rwa [hp] at hconv

/-- Concrete operator `R = diag(-9 / 10, 1 / 2)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def exampleMatB :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  diag2Op (-9 / 10) (1 / 2)

/-- `‖exampleMatB‖ ≤ 1`. -/
theorem exampleMatB_norm_le_one : ‖exampleMatB‖ ≤ 1 :=
  norm_diag2Op_le_one (by norm_num) (by norm_num)

/-- `Function.fixedPoints exampleMatB = {0}`. -/
theorem exampleMatB_fixedPoints : Function.fixedPoints exampleMatB = {0} :=
  fixedPoints_diag2Op_eq_singleton_zero (by norm_num) (by norm_num)

/-- On `exampleMatB`, `criticalParam exampleMatB ≤ 10 / 19 ∧ criticalParam exampleMatB < 1`,
witnessed by `e₀ = (1, 0)` where `pointwiseOptimalStep exampleMatB e₀ = 10 / 19`. -/
theorem exampleMatB_criticalParam_lt_one :
    criticalParam exampleMatB ≤ 10 / 19 ∧ criticalParam exampleMatB < 1 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he0_not : e0 ∉ Function.fixedPoints (exampleMatB :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
    intro h
    have h0 : e0 ∈ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := exampleMatB_fixedPoints ▸ h
    rw [mem_singleton_iff] at h0
    have hc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [e0] at hc
  have hstep : pointwiseOptimalStep exampleMatB e0 = 10 / 19 := by
    have hinner : ⟪e0, e0 - exampleMatB e0⟫_ℝ = 19 / 10 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e0, exampleMatB, diag2Op_apply, RCLike.inner_apply]
      norm_num
    have hnorm : ‖e0 - exampleMatB e0‖ ^ 2 = (19 / 10 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [e0, exampleMatB, diag2Op_apply, Real.norm_eq_abs]
      norm_num
    rw [pointwiseOptimalStep_def, hinner, hnorm]
    norm_num
  have hle := criticalParam_le_of_notMem exampleMatB.toLinearMap.isLinear
    (exampleMatB.lipschitzWith.weaken exampleMatB_norm_le_one) he0_not
  have hle' : criticalParam exampleMatB ≤ pointwiseOptimalStep exampleMatB e0 := hle
  rw [hstep] at hle'
  exact ⟨hle', by linarith⟩

/-- Non-degenerate intended-domain witness for `main_theorem` (`\label{t:main}`) on `exampleMatB`
starting from `x₀ = (1, 1)` with alternating parameters. -/
theorem exampleMatB_bbr_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let lam : ℕ → ℝ := fun n ↦ if Even n then 1 / 3 else 2 / 3
    x₀ ≠ 0 ∧ Tendsto (relaxedSeq exampleMatB lam x₀) atTop (𝓝 0) := by
  intro x₀ lam
  refine ⟨?_, ?_⟩
  · intro h0
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h0
    simp [x₀] at h
  · have hband : ∀ n : ℕ, (1 / 3 : ℝ) ≤ lam n ∧ lam n ≤ 1 - 1 / 3 := fun n ↦ by
      dsimp only [lam]
      split_ifs <;> norm_num
    have hconv := main_theorem exampleMatB_norm_le_one (by norm_num : (0 : ℝ) < 1 / 3) hband x₀
    have hp : fixProj exampleMatB x₀ = 0 :=
      fixProj_diag2Op_eq_zero (a := -9 / 10) (b := 1 / 2) (by norm_num) (by norm_num) x₀
    rwa [hp] at hconv

/-- Non-degenerate intended-domain witness for `abBR_convergence` (`\label{t:aBBR}`) on
`exampleMatB` starting from `x₀ = (1, 1)`. -/
theorem exampleMatB_abbr_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    Tendsto (abBRSeq exampleMatB (1 / 1000 : ℝ) x₀) atTop (𝓝 0) := by
  intro x₀
  have hconv := abBR_convergence_clm exampleMatB_norm_le_one
    (by norm_num : (0 : ℝ) < 1 / 1000) (by norm_num) x₀
  have hp : fixProj exampleMatB x₀ = 0 :=
    fixProj_diag2Op_eq_zero (a := -9 / 10) (b := 1 / 2) (by norm_num) (by norm_num) x₀
  rwa [hp] at hconv

end NumericalExamples

end Papers.arxiv_2404_04402
