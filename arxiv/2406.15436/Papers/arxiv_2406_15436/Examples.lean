module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Choonkil
   Park, "Stability of additive-quadratic functional equation in modular space",
   arXiv:2406.15436 (v1), https://arxiv.org/abs/2406.15436. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15436.Defs
public import PaperLib.Analysis.ModularSpace.Instances
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Analysis.ModularSpace.Sharpness
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_2406_15436.FatouStability
import Papers.arxiv_2406_15436.Delta2Stability

/-!
# Counterexamples, Sharpness Witnesses, and Modular Instantiations

This module records:
1. The scaling non-continuity witness from Remark 1.4 (`main.tex:99`) showing that
   `ρ`-convergence `u_n → u` does not imply `α • u_n → α • u` when `|α| > 1`.
2. Compiling counterexamples on canonical modular spaces (`normModular`, `powerNormModular`)
   for the Section 1 statement discrepancies (`Proposition 1.3`, bullet 2, and
   `Remark 1.4`, parts 2, 3, and 5).
3. Joint intended-domain non-vacuity instantiations of the Fatou-property and
   $\Delta_2$-condition stability theorems (`Corollary 2.3`, `Corollary 2.4`, and
   `Corollary 3.2`) on the non-homogeneous quadratic power modular
   `FunctionModular.powerNormModular 2` over `ℝ`.

## Main declarations

- `Papers.arxiv_2406_15436.not_tendsto_smul_of_one_lt`: concrete witness on
  `FunctionModular.nakanoVarSeqModular` showing `u_n → 0` while `(2 : ℝ) • u_n` does not
  converge to `0`.
- `Papers.arxiv_2406_15436.erratum_prop1_3_weights_empty`: unsatisfiability of `1 ≤ α`,
  `1 ≤ β`, and `α + β ≤ 1` in `Proposition 1.3` (`main.tex:87`).
- `Papers.arxiv_2406_15436.erratum_remark1_4_smul_bound`: counterexample on
  `FunctionModular.normModular ℝ ℝ` to `ρ (α • u) ≤ α * ρ u` for negative `α` with `|α| ≤ 1`
  (`main.tex:94`).
- `Papers.arxiv_2406_15436.erratum_remark1_4_sum_bound`: counterexample on
  `FunctionModular.powerNormModular 2` to `ρ (∑ i, w i • u i) ≤ ∑ i, w i * ρ (u i)` when
  `0 ≤ w i ≤ 1` without `∑ i, w i ≤ 1` (`main.tex:96`).
- `Papers.arxiv_2406_15436.erratum_remark1_4_delta2_trivial`: counterexample on the trivial
  modular space `FunctionModular.normModular ℝ PUnit` showing `HasDelta2 1` with `1 < 2`
  without `[Nontrivial ρ.space]` (`main.tex:101-102`).
- `Papers.arxiv_2406_15436.quadPowerModular`,
  `Papers.arxiv_2406_15436.indicatorPerturbation`,
  `Papers.arxiv_2406_15436.intended_domain_instantiation`: non-vacuity instantiation of the
  Section 2 and Section 3 stability theorems on a non-homogeneous complete convex modular space.

## Source correspondence

- `Remark 1.4` (`main.tex:99`): `not_tendsto_smul_of_one_lt`.
- `Proposition 1.3` (`main.tex:87`): `erratum_prop1_3_weights_empty`.
- `Remark 1.4` (`main.tex:94, 96, 101-102`): `erratum_remark1_4_smul_bound`,
  `erratum_remark1_4_sum_bound`, `erratum_remark1_4_delta2_trivial`.
- `Corollary 2.3`, `Corollary 2.4`, `Corollary 3.2`: `intended_domain_instantiation`.

## Formalization notes

- `Proposition 1.3` (`main.tex:87`): writes `α + β ≤ 1` with `α, β ≥ 1` (unsatisfiable; proved
  in `erratum_prop1_3_weights_empty`).
- `Remark 1.4` (`main.tex:94`): writes `ρ(α u) ≤ α ρ(u)` instead of `|α| ρ(u)` for `|α| ≤ 1`
  (falsified at `α = -1`, `u = 1` in `erratum_remark1_4_smul_bound`).
- `Remark 1.4` (`main.tex:96`): omits `∑_{i=1}^n λ_i ≤ 1` in the finite convex combination bound
  (falsified at `w = (1, 1)`, `u = (1, 1)` on `powerNormModular 2` in
  `erratum_remark1_4_sum_bound`).
- `Remark 1.4` (`main.tex:101-102`): requires nontriviality of `ρ.space` for `2 ≤ τ`
  (falsified on `PUnit` in `erratum_remark1_4_delta2_trivial`).
-/

public section

namespace Papers.arxiv_2406_15436

/-- Witness for Remark 1.4 (`main.tex:99`): modular convergence `u_n → 0` does not imply
`α • u_n → 0` when `1 < |α|`, realized on `FunctionModular.nakanoVarSeqModular` with `α = 2`. -/
theorem not_tendsto_smul_of_one_lt :
    ∃ (ρ : FunctionModular ℝ (ℕ → ℝ)) (u : ℕ → ℕ → ℝ) (α : ℝ),
      1 < |α| ∧ (∀ n : ℕ, u n ∈ ρ.space) ∧ ρ.Tendsto u Filter.atTop 0 ∧
        ¬ ρ.Tendsto (fun n : ℕ ↦ α • u n) Filter.atTop 0 :=
  ⟨FunctionModular.nakanoVarSeqModular, fun k : ℕ ↦ Pi.single k (3 / 4 : ℝ), 2,
    by norm_num, FunctionModular.single_three_fourths_mem_space_nakanoVarSeqModular,
    FunctionModular.tendsto_single_three_fourths_nakanoVarSeqModular,
    FunctionModular.not_tendsto_two_smul_single_three_fourths_nakanoVarSeqModular⟩

/-- Counterexample / unsatisfiability witness for `Proposition 1.3`, bullet 2 (`main.tex:87`):
no real scalars `α, β` satisfy `1 ≤ α`, `1 ≤ β`, and `α + β ≤ 1`. -/
theorem erratum_prop1_3_weights_empty (α β : ℝ) :
    ¬ (1 ≤ α ∧ 1 ≤ β ∧ α + β ≤ 1) := by
  rintro ⟨hα, hβ, hsum⟩
  linarith

/-- Counterexample for `Remark 1.4`, part 2 (`main.tex:94`): on the convex modular
`ρ = FunctionModular.normModular ℝ ℝ`, the scalar `α = -1` satisfies `|α| ≤ 1`, yet
`α * (ρ 1).toReal = -1 < 1 = (ρ (α • 1)).toReal`. -/
theorem erratum_remark1_4_smul_bound :
    let ρ := FunctionModular.normModular ℝ ℝ
    |(-1 : ℝ)| ≤ 1 ∧ (-1 : ℝ) * (ρ (1 : ℝ)).toReal < (ρ ((-1 : ℝ) • (1 : ℝ))).toReal := by
  dsimp only
  rw [FunctionModular.normModular_apply, FunctionModular.normModular_apply]
  norm_num

/-- Counterexample for `Remark 1.4`, part 3 (`main.tex:96`): on the convex modular
`ρ = FunctionModular.powerNormModular 2` over `ℝ`, the weights `w = (1, 1)` satisfy
`0 ≤ w i ∧ w i ≤ 1` for every `i : Fin 2`, yet
`∑ i : Fin 2, ENNReal.ofReal (w i) * ρ (u i) < ρ (∑ i : Fin 2, w i • u i)` at `u = (1, 1)`. -/
theorem erratum_remark1_4_sum_bound :
    let ρ := FunctionModular.powerNormModular (𝕜 := ℝ) (E := ℝ) 2 (by norm_num)
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let u : Fin 2 → ℝ := fun _ ↦ 1
    (∀ i : Fin 2, 0 ≤ w i ∧ w i ≤ 1) ∧
      ∑ i : Fin 2, ENNReal.ofReal (w i) * ρ (u i) < ρ (∑ i : Fin 2, w i • u i) := by
  dsimp only
  refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [FunctionModular.powerNormModular_apply, smul_eq_mul, Real.norm_eq_abs,
    abs_one, Real.one_rpow, ENNReal.ofReal_one, mul_one]
  have h4 : ENNReal.ofReal (|(1 : ℝ) + 1| ^ (2 : ℝ)) = 4 := by
    have hnum : |(1 : ℝ) + 1| ^ (2 : ℝ) = (4 : ℕ) := by norm_num
    rw [hnum, ENNReal.ofReal_natCast]
    norm_num
  rw [h4]
  norm_num

/-- Counterexample for `Remark 1.4`, part 5 (`main.tex:101-102`): without nontriviality of
`ρ.space`, the trivial convex modular `ρ = FunctionModular.normModular ℝ PUnit` satisfies
`HasDelta2 1` with `1 < 2`. -/
theorem erratum_remark1_4_delta2_trivial :
    let ρ := FunctionModular.normModular ℝ PUnit
    ρ.IsConvex ∧ ρ.HasDelta2 1 ∧ (1 : ℝ) < 2 := by
  refine ⟨FunctionModular.instIsConvexNormModular ℝ PUnit, ⟨by norm_num, fun u _ ↦ ?_⟩,
    by norm_num⟩
  simp

/-- Quadratic power modular `u ↦ ENNReal.ofReal (‖u‖ ^ 2)` on `ℝ`. -/
noncomputable def quadPowerModular : FunctionModular ℝ ℝ :=
  FunctionModular.powerNormModular (𝕜 := ℝ) (E := ℝ) 2 (by norm_num)

/-- Definitional unfolding of `quadPowerModular`. -/
theorem quadPowerModular_def :
    quadPowerModular = FunctionModular.powerNormModular (𝕜 := ℝ) (E := ℝ) 2 (by norm_num) := by
  unfold quadPowerModular; rfl

/-- Evaluation rule for `quadPowerModular`. -/
@[simp, grind =]
theorem quadPowerModular_apply (u : ℝ) :
    quadPowerModular u = ENNReal.ofReal (‖u‖ ^ (2 : ℝ)) := by
  unfold quadPowerModular; rfl

/-- `quadPowerModular` is a convex modular. -/
local instance instIsConvexQuadPowerModular : quadPowerModular.IsConvex :=
  FunctionModular.instIsConvexPowerNormModular (by norm_num)

/-- Nontrivial off-axes indicator perturbation `φ (x, z) = 1` for `x ≠ 0 ∧ z ≠ 0`, and `0` on the
axes, valued in `quadPowerModular.space`. -/
noncomputable def indicatorPerturbation (p : ℝ × ℝ) : quadPowerModular.space :=
  ⟨if p.1 = 0 ∨ p.2 = 0 then 0 else 1, by
    rw [quadPowerModular_def, FunctionModular.space_powerNormModular]
    trivial⟩

/-- Definitional unfolding of `indicatorPerturbation`. -/
theorem indicatorPerturbation_def (p : ℝ × ℝ) :
    (indicatorPerturbation p : ℝ) = if p.1 = 0 ∨ p.2 = 0 then 0 else 1 := by
  unfold indicatorPerturbation; rfl

/-- Evaluation rule for `indicatorPerturbation`. -/
@[simp, grind =]
theorem indicatorPerturbation_apply (p : ℝ × ℝ) :
    (indicatorPerturbation p : ℝ) = if p.1 = 0 ∨ p.2 = 0 then 0 else 1 := by
  unfold indicatorPerturbation; rfl

private lemma indicatorPerturbation_diff_bound (x y z w : ℝ) :
    quadPowerModular (addQuadDiff (Y := quadPowerModular.space) indicatorPerturbation x y z w : ℝ) ≤
      ENNReal.ofReal ((6 : ℝ) ^ 2) := by
  have habs :
      |(addQuadDiff (Y := quadPowerModular.space) indicatorPerturbation x y z w : ℝ)| ≤ 6 := by
    simp only [addQuadDiff_def, AddSubgroupClass.coe_sub, AddMemClass.coe_add,
      SetLike.val_smul, smul_eq_mul, indicatorPerturbation_apply]
    split_ifs <;> norm_num
  rw [quadPowerModular_apply, Real.norm_eq_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq :
      |(addQuadDiff (Y := quadPowerModular.space) indicatorPerturbation x y z w : ℝ)| ^ (2 : ℝ) =
        |(addQuadDiff (Y := quadPowerModular.space) indicatorPerturbation x y z w : ℝ)| ^
          (2 : ℕ) :=
    Real.rpow_natCast _ 2
  rw [hsq]
  nlinarith
    [abs_nonneg (addQuadDiff (Y := quadPowerModular.space) indicatorPerturbation x y z w : ℝ)]

/-- Non-vacuity instantiation on the genuine non-homogeneous complete convex modular space
`quadPowerModular` over `ℝ` (which is not positively `1`-homogeneous, has the Fatou property, and
satisfies `HasDelta2 4`): the nontrivial bounded perturbation `indicatorPerturbation`
(`indicatorPerturbation (1, 1) = 1 ≠ 0`) jointly satisfies the hypotheses of
`stability_fatou_const` (with `ε = 6`), while the zero mapping satisfies `stability_fatou_rpow`
and `stability_delta2_rpow` with non-degenerate parameters. -/
theorem intended_domain_instantiation :
    (indicatorPerturbation (1, 1) : ℝ) ≠ 0 ∧
      (∃! H : ℝ × ℝ → quadPowerModular.space, IsAdditiveQuadratic H ∧
        ∀ x z : ℝ, quadPowerModular ((indicatorPerturbation (x, z) : ℝ) - (H (x, z) : ℝ)) ≤
          ENNReal.ofReal ((6 : ℝ) ^ 2 / 3)) ∧
      (∃! H : ℝ × ℝ → quadPowerModular.space, IsAdditiveQuadratic H ∧
        ∀ x z : ℝ, quadPowerModular (((0 : ℝ × ℝ → quadPowerModular.space) (x, z) : ℝ) -
          (H (x, z) : ℝ)) ≤
          ENNReal.ofReal (2 * (1 : ℝ) * ‖z‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ (1 / 2 : ℝ) /
            (4 - (2 : ℝ) ^ (1 / 2 : ℝ)))) ∧
      (∃! H : ℝ × ℝ → quadPowerModular.space, IsAdditiveQuadratic H ∧
        ∀ x z : ℝ, quadPowerModular (((0 : ℝ × ℝ → quadPowerModular.space) (x, z) : ℝ) -
          (H (x, z) : ℝ)) ≤
          ENNReal.ofReal ((1 : ℝ) * (4 : ℝ) ^ 2 * ‖x‖ ^ (4 : ℝ) * ‖z‖ ^ (4 : ℝ) /
            ((2 : ℝ) ^ ((4 : ℝ) + 1) - (4 : ℝ) ^ 2))) := by
  have hComp : quadPowerModular.IsCompleteSpace :=
    FunctionModular.isCompleteSpace_powerNormModular (by norm_num)
  have hFatou : quadPowerModular.HasFatouProperty :=
    (FunctionModular.hasGlobalFatou_powerNormModular (by norm_num)).hasFatouProperty
  have hΔ : quadPowerModular.HasDelta2 4 := by
    simpa [quadPowerModular_def, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using
      FunctionModular.hasDelta2_powerNormModular (𝕜 := ℝ) (E := ℝ) (by norm_num : (1 : ℝ) ≤ 2)
  have hφ0z : ∀ z : ℝ, indicatorPerturbation (0, z) = 0 := fun z ↦ by
    ext; simp
  have hφx0 : ∀ x : ℝ, indicatorPerturbation (x, 0) = 0 := fun x ↦ by
    ext; simp
  have hlog : Real.logb 2 ((4 : ℝ) ^ 2 / 2) < (4 : ℝ) := by
    have h8 : (4 : ℝ) ^ 2 / 2 = (2 : ℝ) ^ (3 : ℝ) := by norm_num
    rw [h8, Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · exact stability_fatou_const (Y := ℝ) (ρ := quadPowerModular) hComp hFatou (by norm_num)
      hφ0z hφx0 indicatorPerturbation_diff_bound
  · exact stability_fatou_rpow (Y := ℝ) (ρ := quadPowerModular) hComp hFatou
      (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ rfl) (fun _ ↦ rfl) fun x y z w ↦ by
        simp
  · exact stability_delta2_rpow (Y := ℝ) (ρ := quadPowerModular) hComp hΔ hlog (by norm_num)
      (fun _ ↦ rfl) (fun _ ↦ rfl) fun x y z w ↦ by
        simp

end Papers.arxiv_2406_15436
