module

/- Source paper attribution (adapted work):
   Adapted from: Le Van Hien, "Some Results on the Strict Fréchet Differentiability of the Metric
   Projection Operator in Hilbert Spaces", arXiv:2403.14512 (v1),
   https://arxiv.org/abs/2403.14512. Copyright © 2024 Le Van Hien, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint; no
   endorsement by the original author is implied.
-/

public import Papers.arxiv_2403_14512.BallProjection
public import Papers.arxiv_2403_14512.SecondOrderConeProjection

/-!
# Source Discrepancies and Compiling Counterexamples (`arXiv:2403.14512v1`)

Compiling Lean counterexamples (on genuine Hilbert / Euclidean spaces satisfying every standing
assumption of `main.tex`, `arXiv:2403.14512v1`) witnessing the
statement and proof-step discrepancies documented in `README.md#formalization-notes`:

1. Section 3 (`main.tex:311`): the intermediate bound `‖h‖ + (|⟪x, h⟫| / ‖x‖ ^ 2) * ‖x‖ ≤
   ‖h‖ * (1 + 1 / ‖x‖)` fails whenever `1 < ‖x‖` and `h = x ≠ 0` (even though the outer bound
   `‖orthProjCompCLM x h‖ ≤ ‖h‖ * (1 + 1 / ‖x‖)` holds via `norm_orthProjCompCLM_le`).
2. Theorem `\label{Thm34}`(iii)(a) (`main.tex:486`): the second directional-derivative branch
   states `P'_C(x₀)(x₀) = 0` for `x₀ ∈ frontier (closedBall c r)` instead of `w = x₀ - c`. This
   fails whenever `⟪x₀ - c, x₀⟫ < 0` (and even when `c ≠ 0` and `0 ≤ ⟪x₀ - c, x₀⟫` if `x₀` is not
   collinear with `x₀ - c`).
3. Proposition `\label{Pro41}`(iv) (`main.tex:581, 584`): the domain omits `-bd K` and the second
   branch condition repeats `z ∈ bd K \ {0}` instead of `z ∈ -bd K \ {0}`, which disagrees with
   the true directional derivative on `bd K \ {0}` (for instance along `h = -z`).
4. Example 4.3(iii) (`main.tex:731`): the `(3, 3)` (zero-indexed `(2, 2)`) numerator entry prints
   `√((z₂² + z₃²)³) + z₁² z₂²` instead of `√((z₂² + z₃²)³) + z₁ z₂²`.

## Main declarations

* `Papers.arxiv_2403_14512.erratum1_intermediate_bound_false_of_one_lt_norm`,
  `Papers.arxiv_2403_14512.erratum1_intermediate_bound_counterexample_real`.
* `Papers.arxiv_2403_14512.erratum2_not_hasDirDerivAt_zero_of_inner_lt`,
  `Papers.arxiv_2403_14512.erratum2_not_hasDirDerivAt_zero_of_noncollinear`,
  `Papers.arxiv_2403_14512.erratum2_closedBall_real_counterexample`,
  `Papers.arxiv_2403_14512.erratum2_closedBall_euclidean2_counterexample`.
* `Papers.arxiv_2403_14512.erratum3_soc_second_branch_ne_true_dirDeriv`,
  `Papers.arxiv_2403_14512.erratum3_soc_second_branch_counterexample_r3`.
* `Papers.arxiv_2403_14512.printedExample43JacobianNumer`,
  `Papers.arxiv_2403_14512.erratum4_printed_jacobian_ne_fderiv`,
  `Papers.arxiv_2403_14512.erratum4_printed_jacobian_counterexample_r3`.

## Source correspondence

* `main.tex:311` (Section 3, fourth bullet / third line):
  `erratum1_intermediate_bound_false_of_one_lt_norm`,
  `erratum1_intermediate_bound_counterexample_real`.
* `main.tex:486` (Theorem `\label{Thm34}`(iii)(a), second branch):
  `erratum2_not_hasDirDerivAt_zero_of_inner_lt`,
  `erratum2_not_hasDirDerivAt_zero_of_noncollinear`,
  `erratum2_closedBall_real_counterexample`,
  `erratum2_closedBall_euclidean2_counterexample`.
* `main.tex:581, 584` (Proposition `\label{Pro41}`(iv), domain and second branch):
  `erratum3_soc_second_branch_ne_true_dirDeriv`,
  `erratum3_soc_second_branch_counterexample_r3`.
* `main.tex:731` (Example 4.3(iii), `(3, 3)` numerator entry):
  `printedExample43JacobianNumer`, `erratum4_printed_jacobian_ne_fderiv`,
  `erratum4_printed_jacobian_counterexample_r3`.
-/

@[expose] public section

open Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_14512

/-! ### Discrepancy 1: Intermediate norm inequality (`main.tex:311`) -/

section Erratum1

/-- The intermediate upper bound `‖h‖ + (|⟪x, h⟫| / ‖x‖ ^ 2) * ‖x‖ ≤ ‖h‖ * (1 + 1 / ‖x‖)` fails
for `h = x` whenever `1 < ‖x‖`. -/
theorem erratum1_intermediate_bound_false_of_one_lt_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : H} (hx : 1 < ‖x‖) :
    ¬ (‖x‖ + (|⟪x, x⟫| / ‖x‖ ^ 2) * ‖x‖ ≤ ‖x‖ * (1 + 1 / ‖x‖)) := by
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖x‖),
    div_self (pow_ne_zero 2 hx0.ne'), one_mul, mul_add, mul_one, mul_one_div,
    div_self hx0.ne']
  linarith

/-- Concrete counterexample on `H = ℝ` at `x = 2`, `h = 2`: `LHS = 4 > 3 = RHS`. -/
theorem erratum1_intermediate_bound_counterexample_real :
    ¬ (‖(2 : ℝ)‖ + (|⟪(2 : ℝ), (2 : ℝ)⟫| / ‖(2 : ℝ)‖ ^ 2) * ‖(2 : ℝ)‖ ≤
      ‖(2 : ℝ)‖ * (1 + 1 / ‖(2 : ℝ)‖)) :=
  erratum1_intermediate_bound_false_of_one_lt_norm (by norm_num : (1 : ℝ) < ‖(2 : ℝ)‖)

end Erratum1

/-! ### Discrepancy 2: Second directional-derivative branch for `B(c, r)` (`main.tex:486`) -/

section Erratum2

/-- On `x₀ ∈ frontier (closedBall c r)` (`r > 0`), whenever `⟪x₀ - c, x₀⟫ < 0`, the directional
derivative of `P_{B(c, r)}` at `x₀` along `w = x₀` equals `x₀` (hence `≠ 0` when `x₀ ≠ 0`). -/
theorem erratum2_not_hasDirDerivAt_zero_of_inner_lt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {c x₀ : H} {r : ℝ} (hr : 0 < r) (hx₀ : x₀ ∈ frontier (closedBall c r))
    (hinn : ⟪x₀ - c, x₀⟫ < 0) :
    HasDirDerivAt (Optimization.metricProj (closedBall c r)) x₀ x₀ x₀ ∧
      ¬ HasDirDerivAt (Optimization.metricProj (closedBall c r)) 0 x₀ x₀ := by
  have hx0_ne : x₀ ≠ 0 := by
    rintro rfl
    simp at hinn
  have hdn : x₀ ∈ downwardCone c r x₀ := (mem_downwardCone_iff_inner hr hx₀).mpr hinn
  have hdir := hasDirDerivAt_metricProj_closedBall_downward hr hx₀ hdn
  refine ⟨hdir, fun h0 ↦ hx0_ne (hdir.unique h0)⟩

/-- On `x₀ ∈ frontier (closedBall c r)` (`r > 0`), whenever `0 ≤ ⟪x₀ - c, x₀⟫` and `x₀` is not a
scalar multiple of `x₀ - c` (in particular, `x₀ - (⟪x₀ - c, x₀⟫ / r ^ 2) • (x₀ - c) ≠ 0`), the
directional derivative of `P_{B(c, r)}` at `x₀` along `w = x₀` is nonzero. -/
theorem erratum2_not_hasDirDerivAt_zero_of_noncollinear
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {c x₀ : H} {r : ℝ} (hr : 0 < r) (hx₀ : x₀ ∈ frontier (closedBall c r))
    (hinn : 0 ≤ ⟪x₀ - c, x₀⟫)
    (hnc : x₀ - (⟪x₀ - c, x₀⟫ / r ^ 2) • (x₀ - c) ≠ 0) :
    HasDirDerivAt (Optimization.metricProj (closedBall c r))
        (x₀ - (⟪x₀ - c, x₀⟫ / r ^ 2) • (x₀ - c)) x₀ x₀ ∧
      ¬ HasDirDerivAt (Optimization.metricProj (closedBall c r)) 0 x₀ x₀ := by
  have hx0_ne : x₀ ≠ 0 := by
    rintro rfl
    simp at hnc
  have hup : x₀ ∈ upwardCone c r x₀ := (mem_upwardCone_iff_inner hr hx₀).mpr ⟨hx0_ne, hinn⟩
  have hdir := hasDirDerivAt_metricProj_closedBall_upward hr hx₀ hup
  refine ⟨hdir, fun h0 ↦ hnc (hdir.unique h0)⟩

/-- Concrete 1D counterexample: for `c = 2`, `r = 1`, `x₀ = 1 ∈ frontier (closedBall 2 1)`, the
one-sided directional derivative of `P_{[1, 3]}` at `1` along `w = 1` is `1 ≠ 0`. -/
theorem erratum2_closedBall_real_counterexample :
    (1 : ℝ) ∈ frontier (closedBall (2 : ℝ) 1) ∧
      HasDirDerivAt (Optimization.metricProj (closedBall (2 : ℝ) 1)) 1 1 1 ∧
      ¬ HasDirDerivAt (Optimization.metricProj (closedBall (2 : ℝ) 1)) 0 1 1 := by
  have hx₀ : (1 : ℝ) ∈ frontier (closedBall (2 : ℝ) 1) := by
    rw [frontier_closedBall (2 : ℝ) one_ne_zero, mem_sphere_iff_norm]
    norm_num
  have hinn : ⟪(1 : ℝ) - 2, (1 : ℝ)⟫ < 0 := by norm_num
  have h := erratum2_not_hasDirDerivAt_zero_of_inner_lt zero_lt_one hx₀ hinn
  exact ⟨hx₀, h.1, h.2⟩

/-- Concrete 2D counterexample: for `c = (1, 0)`, `r = 1`,
`x₀ = (1, 1) ∈ frontier (closedBall c 1)`, `⟪x₀ - c, x₀⟫ = 1 > 0` yet
`P_{B(c, 1)}'(x₀)(x₀) = (1, 0) ≠ 0`. -/
theorem erratum2_closedBall_euclidean2_counterexample :
    let c : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    x₀ ∈ frontier (closedBall c 1) ∧
      HasDirDerivAt (Optimization.metricProj (closedBall c 1)) !₂[1, 0] x₀ x₀ ∧
      ¬ HasDirDerivAt (Optimization.metricProj (closedBall c 1)) 0 x₀ x₀ := by
  intro c x₀
  have hx₀ : x₀ ∈ frontier (closedBall c 1) := by
    rw [frontier_closedBall c one_ne_zero, mem_sphere_iff_norm,
      ← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [c, x₀]
  have hinn : ⟪x₀ - c, x₀⟫ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [c, x₀]
  have hsub : x₀ - (⟪x₀ - c, x₀⟫ / (1 : ℝ) ^ 2) • (x₀ - c) = !₂[1, 0] := by
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    ext i
    fin_cases i <;> simp [hinn, c, x₀]
  have hne : x₀ - (⟪x₀ - c, x₀⟫ / (1 : ℝ) ^ 2) • (x₀ - c) ≠ 0 := by
    rw [hsub]
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    norm_num at this
  have h := erratum2_not_hasDirDerivAt_zero_of_noncollinear zero_lt_one hx₀
    (hinn ▸ zero_le_one) hne
  refine ⟨hx₀, ?_, h.2⟩
  simpa only [hsub] using h.1

end Erratum2

/-! ### Discrepancy 3: Second-branch condition on `bd K \ {0}` (`main.tex:581, 584`) -/

section Erratum3

/-- On `z ∈ frontier (secondOrderConeEuc m _) \ {0}`, the true directional derivative
`h - 2 (c₁(z)ᵀ h)₋ c₁(z)` differs from the repeated second-branch formula `2 (c₂(z)ᵀ h)₊ c₂(z)`
along `h = -z`: the former equals `-z ≠ 0` whereas the latter equals `0`. -/
theorem erratum3_soc_second_branch_ne_true_dirDeriv {m : ℕ} (hm : 2 ≤ m)
    {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ frontier (secondOrderConeEuc m (by omega) : Set (EuclideanSpace ℝ (Fin m))) \ {0}) :
    ((-z) - (2 * min 0 ⟪socSpecVec₁ hm z, -z⟫) • socSpecVec₁ hm z ≠
      (2 * max 0 ⟪socSpecVec₂ hm z, -z⟫) • socSpecVec₂ hm z) := by
  have hz_norm : ‖socSndCLM (by omega) z‖ = socFstCLM (by omega) z :=
    mem_frontier_secondOrderConeEuc_iff.mp hz.1
  have hz₂_ne : socSndCLM (by omega) z ≠ 0 := fun h0 ↦ hz.2 <| by
    apply (socSplit (by omega)).injective
    have hfst : socFstCLM (by omega) z = 0 := by rw [← hz_norm, h0, norm_zero]
    rw [map_zero]
    exact (WithLp.equiv 2 _).injective (Prod.ext hfst h0)
  have hz₁_pos : 0 < socFstCLM (by omega) z := hz_norm ▸ norm_pos_iff.mpr hz₂_ne
  have hinn1 : ⟪socSpecVec₁ hm z, z⟫ = 0 := by
    rw [inner_socSpecVec₁, socUnitTail_of_ne_zero hm hz₂_ne, inner_smul_left,
      real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    have hnorm_pos : 0 < ‖socSndCLM (by omega) z‖ := norm_pos_iff.mpr hz₂_ne
    have h1 : ‖socSndCLM (by omega) z‖⁻¹ * ‖socSndCLM (by omega) z‖ ^ 2 =
        ‖socSndCLM (by omega) z‖ := by
      field_simp [hnorm_pos.ne']
    rw [h1, hz_norm, sub_self, zero_div]
  have hinn2 : ⟪socSpecVec₂ hm z, z⟫ = socFstCLM (by omega) z := by
    rw [inner_socSpecVec₂, socUnitTail_of_ne_zero hm hz₂_ne, inner_smul_left,
      real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    have hnorm_pos : 0 < ‖socSndCLM (by omega) z‖ := norm_pos_iff.mpr hz₂_ne
    have h1 : ‖socSndCLM (by omega) z‖⁻¹ * ‖socSndCLM (by omega) z‖ ^ 2 =
        ‖socSndCLM (by omega) z‖ := by
      field_simp [hnorm_pos.ne']
    rw [h1, hz_norm]
    ring
  intro heq
  have h1 : ⟪socSpecVec₁ hm z, -z⟫ = 0 := by rw [inner_neg_right, hinn1, neg_zero]
  have h2 : ⟪socSpecVec₂ hm z, -z⟫ ≤ 0 := by
    rw [inner_neg_right, hinn2]; linarith
  simp only [h1, min_self, mul_zero, zero_smul, sub_zero, max_eq_left h2] at heq
  exact hz.2 (neg_eq_zero.mp heq)

/-- Concrete `ℝ³` witness for the second-branch discrepancy on `bd K \ {0}` at `z = (1, 1, 0)` and
`h = -z`. -/
theorem erratum3_soc_second_branch_counterexample_r3 :
    let z : EuclideanSpace ℝ (Fin 3) := !₂[1, 1, 0]
    z ∈ frontier (secondOrderConeEuc 3 (by omega) : Set (EuclideanSpace ℝ (Fin 3))) \ {0} ∧
      HasDirDerivAt (Optimization.metricProj
        (secondOrderConeEuc 3 (by omega) : Set (EuclideanSpace ℝ (Fin 3)))) (-z) z (-z) ∧
      (2 * max 0 ⟪socSpecVec₂ (m := 3) (by omega) z, -z⟫) •
        socSpecVec₂ (m := 3) (by omega) z ≠ -z := by
  intro z
  have hz_norm : ‖socSndCLM (by omega : 1 ≤ 3) z‖ = socFstCLM (by omega : 1 ≤ 3) z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by simp [z, socFstCLM_apply])]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change z 1 ^ 2 + z 2 ^ 2 = z 0 ^ 2
    norm_num [z]
  have hz_mem : z ∈ frontier (secondOrderConeEuc 3 (by omega) : Set (EuclideanSpace ℝ (Fin 3))) \
      {0} := by
    refine ⟨mem_frontier_secondOrderConeEuc_iff.mpr hz_norm, ?_⟩
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
    norm_num [z] at this
  have hdir0 := hasDirDerivAt_metricProj_secondOrderConeEuc_frontier (m := 3) (by omega) hz_mem (-z)
  have hzero1 : ⟪socSpecVec₁ (m := 3) (by omega) z, -z⟫ = 0 := by
    have hz₂_ne : socSndCLM (by omega : 1 ≤ 3) z ≠ 0 := by
      intro h0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
      change z 1 = 0 at this
      norm_num [z] at this
    rw [inner_neg_right, inner_socSpecVec₁, socUnitTail_of_ne_zero _ hz₂_ne, inner_smul_left,
      real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    have hnorm1 : ‖socSndCLM (by omega : 1 ≤ 3) z‖ = 1 := by
      rw [hz_norm]; simp [z, socFstCLM_apply]
    simp [hnorm1, z, socFstCLM_apply]
  have hdir : HasDirDerivAt (Optimization.metricProj
      (secondOrderConeEuc 3 (by omega) : Set (EuclideanSpace ℝ (Fin 3)))) (-z) z (-z) := by
    simpa [hzero1] using hdir0
  have hne : (2 * max 0 ⟪socSpecVec₂ (m := 3) (by omega) z, -z⟫) •
      socSpecVec₂ (m := 3) (by omega) z ≠ -z := by
    have h1 := erratum3_soc_second_branch_ne_true_dirDeriv (m := 3) (by omega) hz_mem
    simpa [hzero1] using h1.symm
  exact ⟨hz_mem, hdir, hne⟩

end Erratum3

/-! ### Discrepancy 4: `(3, 3)` Jacobian numerator entry in `ℝ³` (`main.tex:731`) -/

section Erratum4

/-- Literal printed unscaled `(3 × 3)` Jacobian numerator matrix for `P_K` in `ℝ³` whose `(2, 2)`
entry has `z 0 ^ 2 * z 1 ^ 2` instead of `z 0 * z 1 ^ 2`. -/
noncomputable def printedExample43JacobianNumer (z : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => √((z 1 ^ 2 + z 2 ^ 2) ^ 3)
    | 0, 1 => z 1 * (z 1 ^ 2 + z 2 ^ 2)
    | 0, 2 => z 2 * (z 1 ^ 2 + z 2 ^ 2)
    | 1, 0 => z 1 * (z 1 ^ 2 + z 2 ^ 2)
    | 1, 1 => √((z 1 ^ 2 + z 2 ^ 2) ^ 3) + z 0 * z 2 ^ 2
    | 1, 2 => -(z 0 * z 1 * z 2)
    | 2, 0 => z 2 * (z 1 ^ 2 + z 2 ^ 2)
    | 2, 1 => -(z 0 * z 1 * z 2)
    | 2, 2 => √((z 1 ^ 2 + z 2 ^ 2) ^ 3) + z 0 ^ 2 * z 1 ^ 2

/-- Whenever `|z 0| < √(z 1 ^ 2 + z 2 ^ 2)`, `z 1 ≠ 0`, `z 0 ≠ 0`, and `z 0 ≠ 1`, the literal
printed Jacobian matrix disagrees with the true Fréchet derivative `fderiv ℝ P_K z` along `e₂`. -/
theorem erratum4_printed_jacobian_ne_fderiv {z : EuclideanSpace ℝ (Fin 3)}
    (hz : |z 0| < √(z 1 ^ 2 + z 2 ^ 2)) (hz0 : z 0 ≠ 0) (hz01 : z 0 ≠ 1) (hz1 : z 1 ≠ 0) :
    ((1 / (2 * √((z 1 ^ 2 + z 2 ^ 2) ^ 3))) •
        printedExample43JacobianNumer z).toEuclideanLin !₂[0, 0, 1] ≠
      fderiv ℝ (Optimization.metricProj
        (secondOrderConeEuc 3 (by omega) : Set (EuclideanSpace ℝ (Fin 3)))) z !₂[0, 0, 1] := by
  have htrue := (example43_secondOrderCone_three.2.2.1 z hz).2 !₂[0, 0, 1]
  rw [htrue]
  intro heq
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
  have hr2 : 0 < z 1 ^ 2 + z 2 ^ 2 := by positivity
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.smul_apply, smul_eq_mul, printedExample43JacobianNumer, example43JacobianNumer_apply,
    Matrix.of_apply] at h2
  norm_num [Fin.isValue] at h2
  rcases h2 with (h01 | h1) | hrt
  · have hdiff : z 0 * (z 0 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h0 | h1
    · exact hz0 h0
    · exact hz01 (sub_eq_zero.mp h1)
  · exact hz1 h1
  · exact absurd hrt (by positivity)

/-- Concrete `ℝ³` witness at `z = (-1, 2, 0)` and `h = (0, 0, 1)`: `|z₀| = 1 < 2 = √(z₁² + z₂²)`,
the true derivative `(fderiv ℝ P_K z) h` has third coordinate `1/4`, whereas the literal printed
matrix gives `3/4`. -/
theorem erratum4_printed_jacobian_counterexample_r3 :
    let z : EuclideanSpace ℝ (Fin 3) := !₂[-1, 2, 0]
    let h : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
    |z 0| < √(z 1 ^ 2 + z 2 ^ 2) ∧
      fderiv ℝ (Optimization.metricProj
        (secondOrderConeEuc 3 (by omega) : Set (EuclideanSpace ℝ (Fin 3)))) z h 2 = 1 / 4 ∧
      ((1 / (2 * √((z 1 ^ 2 + z 2 ^ 2) ^ 3))) •
        printedExample43JacobianNumer z).toEuclideanLin h 2 = 3 / 4 := by
  intro z h
  have hz : |z 0| < √(z 1 ^ 2 + z 2 ^ 2) := by
    simp [z]
  have hsqrt : √((z 1 ^ 2 + z 2 ^ 2) ^ 3) = 8 := by
    have : (z 1 ^ 2 + z 2 ^ 2) ^ 3 = (8 : ℝ) ^ 2 := by norm_num [z]
    rw [this, Real.sqrt_sq (by norm_num)]
  refine ⟨hz, ?_, ?_⟩
  · rw [(example43_secondOrderCone_three.2.2.1 z hz).2 h]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.smul_apply, smul_eq_mul, example43JacobianNumer_apply, hsqrt]
    norm_num [z, h]
  · simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.smul_apply, smul_eq_mul, printedExample43JacobianNumer, Matrix.of_apply, hsqrt]
    norm_num [z, h]

end Erratum4

end Papers.arxiv_2403_14512
