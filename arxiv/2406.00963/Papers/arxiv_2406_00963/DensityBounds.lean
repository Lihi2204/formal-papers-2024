module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Skandera, Daniel Soskin, "Permanental
   Inequalities for Totally Positive Matrices", arXiv:2406.00963,
   https://arxiv.org/abs/2406.00963v2, DOI: https://doi.org/10.37236/13098. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2406_00963.Defs

import PaperLib.Analysis.TotalPositivity.Density
import PaperLib.LinearAlgebra.Permanent.TotallyNonneg
import Mathlib.Tactic.FinCases

/-!
# Density Equivalences, Classical Inequalities, Tightness Witnesses, and Proposition 3.6

Section 1 density equivalences (`TP_n ↔ TNN_n`) for polynomial nonnegativity and rational ratios,
classical Fischer–Fan, Lieb, and Koteljanskii inequalities plus permanental counterexamples on
`TNN_3 ∩ HPS_3` and `TP_3`, Section 3 ratio images and tightness families (including `A(ε)` and
its source erratum), and Proposition 3.6 (`1/2 ≤ per(x_{12,12}) per(x_{23,23}) / (per(x) x_{2,2})
≤ 2`) for `arXiv:2406.00963` (`arXiv:2406.00963v2`).

## Main declarations

* Section 1: `continuous_evalMatrix`, `isTotallyNonnegPoly_iff_forall_isTotallyPositive`,
  `ratio_le_iff_forall_isTotallyNonneg`, `le_ratio_iff_forall_isTotallyNonneg`,
  `ratio_bounds_iff_forall_isTotallyNonneg`, `fischer_fan_and_lieb_tnn`, `koteljanskii_det_tnn`,
  `not_koteljanskii_permanent_tnn_and_posSemidef`, `not_koteljanskii_permanent_isTotallyPositive`
* Section 3 (`A(ε)` & tightness): `image_offDiagRatio_finTwo`, `tightnessMatrix`,
  `det_tightnessMatrix_minors`, `isTotallyPositive_tightnessMatrix`, `fourByFourExampleRatio`,
  `fourByFourExampleRatio_tightnessMatrix`, `erratum_fourByFourExampleRatio_ne_displayed`,
  `tendsto_fourByFourExampleRatio_tightnessMatrix`,
  `exists_isTotallyPositive_fourByFourExampleRatio_lt_one_add`,
  `tendsto_fourByFourExampleRatio_expKernel`,
  `exists_isTotallyPositive_four_sub_lt_fourByFourExampleRatio`
* Proposition 3.6: `threeByThreeKotelRatio`, `threeByThreeKotelLowerPoly_eq`,
  `threeByThreeKotelUpperPoly_eq`, `isTotallyNonnegPoly_threeByThreeKotelLower`,
  `isTotallyNonnegPoly_threeByThreeKotelUpper`,
  `threeByThreeKotelRatio_bounds_of_isTotallyNonneg`, `threeByThreeKotelRatio_bounds`

## Source correspondence

* `main.tex` (`arXiv:2406.00963v2`):
  - `\label{eq:fischer}`, `\label{eq:kotelperm}` ->
    `fischer_fan_and_lieb_tnn`, `koteljanskii_det_tnn`,
    `not_koteljanskii_permanent_tnn_and_posSemidef`, `not_koteljanskii_permanent_isTotallyPositive`
  - `\label{eq:tnnpoly}` (l. 667), `\label{eq:bounds}` (ll. 714–719) -> `continuous_evalMatrix`,
    `isTotallyNonnegPoly_iff_forall_isTotallyPositive`, `ratio_le_iff_forall_isTotallyNonneg`,
    `le_ratio_iff_forall_isTotallyNonneg`, `ratio_bounds_iff_forall_isTotallyNonneg`
  - Section 3 (ll. 1824–1901) -> `image_offDiagRatio_finTwo`, `tightnessMatrix`,
    `det_tightnessMatrix_minors`, `isTotallyPositive_tightnessMatrix`, `fourByFourExampleRatio`,
    `fourByFourExampleRatio_tightnessMatrix`, `erratum_fourByFourExampleRatio_ne_displayed`,
    `tendsto_fourByFourExampleRatio_tightnessMatrix`,
    `exists_isTotallyPositive_fourByFourExampleRatio_lt_one_add`,
    `tendsto_fourByFourExampleRatio_expKernel`,
    `exists_isTotallyPositive_four_sub_lt_fourByFourExampleRatio`
  - Proposition 3.6 (`\label{eq:half2}`, ll. 1966–1992) -> `threeByThreeKotelRatio`,
    `threeByThreeKotelLowerPoly_eq`, `threeByThreeKotelUpperPoly_eq`,
    `isTotallyNonnegPoly_threeByThreeKotelLower`, `isTotallyNonnegPoly_threeByThreeKotelUpper`,
    `threeByThreeKotelRatio_bounds_of_isTotallyNonneg`, `threeByThreeKotelRatio_bounds`

## Formalization Notes

* Section 3, p. 12 (`main.tex` ll. 1898–1900, `arXiv:2406.00963v2`): `main.tex` writes
  `R(A(ε)) = (ε^2 - ε^3)^2 / ε^4 = 1 - 2ε + ε^2`, substituting `det(A(ε)_{12,34})` for
  `per(A(ε)_{12,34}) = ε^2 + ε^3`. For `ε ≠ 0`, `R(A(ε)) = (1 + ε)^2`
  (`fourByFourExampleRatio_tightnessMatrix`, `erratum_fourByFourExampleRatio_ne_displayed`),
  still converging to `1` as `ε → 0⁺` (`tendsto_fourByFourExampleRatio_tightnessMatrix`).
-/

public section

namespace Papers.arxiv_2406_00963

open scoped Matrix BigOperators

/-! ### 1. Section 1 density equivalences for polynomials and rational ratios -/

section DensityEquivalences
variable {R : Type*} [CommSemiring R] [Algebra R ℝ] {n : ℕ}

/-- Evaluating a fixed coordinate polynomial `f` on `n × n` real matrices is continuous. -/
theorem continuous_evalMatrix (f : MvPolynomial (Fin n × Fin n) R) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ evalMatrix A f) := by
  induction f using MvPolynomial.induction_on with
  | C c => exact continuous_const.congr fun A ↦ (evalMatrix_C A c).symm
  | add p q hp hq => exact (hp.add hq).congr fun A ↦ (map_add (evalMatrix A) p q).symm
  | mul_X p idx hp =>
    exact (hp.mul ((continuous_apply idx.2).comp (continuous_apply idx.1))).congr
      fun A ↦ by rw [map_mul, evalMatrix_X]; rfl

/-- By density of `TP_n` in `TNN_n`, `f` is totally nonnegative on `TNN_n` if and only if
`0 ≤ evalMatrix A f` for all `A ∈ TP_n`. -/
theorem isTotallyNonnegPoly_iff_forall_isTotallyPositive
    (f : MvPolynomial (Fin n × Fin n) R) :
    IsTotallyNonnegPoly f ↔
      ∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsTotallyPositive → 0 ≤ evalMatrix A f := by
  rw [isTotallyNonnegPoly_iff]
  refine ⟨fun hf A hA ↦ hf A hA.isTotallyNonneg, fun hTP A hA ↦ ?_⟩
  obtain ⟨B, hB_tp, hB_lim⟩ := hA.exists_seq_isTotallyPositive_tendsto
  exact ge_of_tendsto' (((continuous_evalMatrix f).tendsto A).comp hB_lim)
    fun m ↦ hTP (B m) (hB_tp m)

private lemma exists_seq_tendsto_evalMatrix_div (P Q : MvPolynomial (Fin n × Fin n) R)
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : x.IsTotallyNonneg) (hxQ : evalMatrix x Q ≠ 0) :
    ∃ B : ℕ → Matrix (Fin n) (Fin n) ℝ, (∀ m, (B m).IsTotallyPositive) ∧
      Filter.Tendsto (fun m ↦ evalMatrix (B m) P / evalMatrix (B m) Q) Filter.atTop
        (nhds (evalMatrix x P / evalMatrix x Q)) := by
  obtain ⟨B, hB_tp, hB_lim⟩ := hx.exists_seq_isTotallyPositive_tendsto
  exact ⟨B, hB_tp, (((continuous_evalMatrix P).tendsto x).comp hB_lim).div
    (((continuous_evalMatrix Q).tendsto x).comp hB_lim) hxQ⟩

/-- Upper bound `P(x) / Q(x) ≤ k₂` holds on `TP_n` iff it holds on all `x ∈ TNN_n` with
`Q(x) ≠ 0`, provided `Q` never vanishes on `TP_n`. -/
theorem ratio_le_iff_forall_isTotallyNonneg (P Q : MvPolynomial (Fin n × Fin n) R)
    (hQ : ∀ x : Matrix (Fin n) (Fin n) ℝ, x.IsTotallyPositive → evalMatrix x Q ≠ 0) (k₂ : ℝ) :
    (∀ x : Matrix (Fin n) (Fin n) ℝ,
        x.IsTotallyPositive → evalMatrix x P / evalMatrix x Q ≤ k₂) ↔
      (∀ x : Matrix (Fin n) (Fin n) ℝ,
        x.IsTotallyNonneg → evalMatrix x Q ≠ 0 → evalMatrix x P / evalMatrix x Q ≤ k₂) :=
  ⟨fun hTP _ hx hxQ ↦ let ⟨B, hB, hlim⟩ := exists_seq_tendsto_evalMatrix_div P Q hx hxQ
    le_of_tendsto' hlim fun m ↦ hTP (B m) (hB m),
   fun hTNN x hx ↦ hTNN x hx.isTotallyNonneg (hQ x hx)⟩

/-- Lower bound `k₁ ≤ P(x) / Q(x)` holds on `TP_n` iff it holds on all `x ∈ TNN_n` with
`Q(x) ≠ 0`, provided `Q` never vanishes on `TP_n`. -/
theorem le_ratio_iff_forall_isTotallyNonneg (P Q : MvPolynomial (Fin n × Fin n) R)
    (hQ : ∀ x : Matrix (Fin n) (Fin n) ℝ, x.IsTotallyPositive → evalMatrix x Q ≠ 0) (k₁ : ℝ) :
    (∀ x : Matrix (Fin n) (Fin n) ℝ,
        x.IsTotallyPositive → k₁ ≤ evalMatrix x P / evalMatrix x Q) ↔
      (∀ x : Matrix (Fin n) (Fin n) ℝ,
        x.IsTotallyNonneg → evalMatrix x Q ≠ 0 → k₁ ≤ evalMatrix x P / evalMatrix x Q) :=
  ⟨fun hTP _ hx hxQ ↦ let ⟨B, hB, hlim⟩ := exists_seq_tendsto_evalMatrix_div P Q hx hxQ
    ge_of_tendsto' hlim fun m ↦ hTP (B m) (hB m),
   fun hTNN x hx ↦ hTNN x hx.isTotallyNonneg (hQ x hx)⟩

/-- Two-sided bounds `k₁ ≤ P(x) / Q(x) ≤ k₂` hold on `TP_n` iff they hold on all `x ∈ TNN_n`
where `Q(x) ≠ 0`, provided `Q` never vanishes on `TP_n`. -/
theorem ratio_bounds_iff_forall_isTotallyNonneg (P Q : MvPolynomial (Fin n × Fin n) R)
    (hQ : ∀ x : Matrix (Fin n) (Fin n) ℝ, x.IsTotallyPositive → evalMatrix x Q ≠ 0) (k₁ k₂ : ℝ) :
    (∀ x : Matrix (Fin n) (Fin n) ℝ, x.IsTotallyPositive →
        k₁ ≤ evalMatrix x P / evalMatrix x Q ∧ evalMatrix x P / evalMatrix x Q ≤ k₂) ↔
      (∀ x : Matrix (Fin n) (Fin n) ℝ, x.IsTotallyNonneg → evalMatrix x Q ≠ 0 →
        k₁ ≤ evalMatrix x P / evalMatrix x Q ∧ evalMatrix x P / evalMatrix x Q ≤ k₂) :=
  ⟨fun h x hx hxQ ↦ ⟨(le_ratio_iff_forall_isTotallyNonneg P Q hQ k₁).mp
      (fun y hy ↦ (h y hy).1) x hx hxQ,
    (ratio_le_iff_forall_isTotallyNonneg P Q hQ k₂).mp (fun y hy ↦ (h y hy).2) x hx hxQ⟩,
   fun h x hx ↦ h x hx.isTotallyNonneg (hQ x hx)⟩
end DensityEquivalences

/-! ### 2. Classical determinantal and permanental inequalities and counterexamples -/

/-- Fischer–Fan determinantal upper bound and Lieb permanental lower bound on `TNN_n`. -/
theorem fischer_fan_and_lieb_tnn {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) (I : Finset (Fin n)) :
    A.det ≤ (A.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).det *
        (A.submatrix (Iᶜ.orderEmbOfFin rfl) (Iᶜ.orderEmbOfFin rfl)).det ∧
      (A.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).permanent *
        (A.submatrix (Iᶜ.orderEmbOfFin rfl) (Iᶜ.orderEmbOfFin rfl)).permanent ≤
        A.permanent :=
  ⟨hA.det_le_det_mul_det_compl I, hA.permanent_principal_mul_compl_le I⟩

/-- Koteljanskii's principal-minor inequality on `TNN_n`. -/
theorem koteljanskii_det_tnn {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsTotallyNonneg) (I J : Finset (Fin n)) :
    (A.submatrix ((I ∪ J).orderEmbOfFin rfl) ((I ∪ J).orderEmbOfFin rfl)).det *
        (A.submatrix ((I ∩ J).orderEmbOfFin rfl) ((I ∩ J).orderEmbOfFin rfl)).det ≤
      (A.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).det *
        (A.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).det :=
  hA.det_union_mul_det_inter_le I J

/-- Disproof of the naive permanental Koteljanskii inequality simultaneously on `TNN_3` and
`HPS_3` (`PosSemidef`). -/
theorem not_koteljanskii_permanent_tnn_and_posSemidef :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (I J : Finset (Fin 3)),
      A.IsTotallyNonneg ∧ A.PosSemidef ∧
        (A.submatrix ((I ∪ J).orderEmbOfFin rfl) ((I ∪ J).orderEmbOfFin rfl)).permanent *
          (A.submatrix ((I ∩ J).orderEmbOfFin rfl) ((I ∩ J).orderEmbOfFin rfl)).permanent <
        (A.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).permanent *
          (A.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).permanent :=
  Matrix.exists_isTotallyNonneg_posSemidef_not_koteljanskii_permanent_finThree

private lemma continuous_principalPermanent {n : ℕ} (S : Finset (Fin n)) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦
      (A.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).permanent) := by
  simpa only [evalMatrix_permanent_submatrix (R := ℤ)] using
    continuous_evalMatrix
      (((indeterminateMatrix ℤ n).submatrix (S.orderEmbOfFin rfl)
        (S.orderEmbOfFin rfl)).permanent)

/-- By density of `TP_3` in `TNN_3`, the naive permanental Koteljanskii inequality also fails on
strictly totally positive `3 × 3` matrices. -/
theorem not_koteljanskii_permanent_isTotallyPositive :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (I J : Finset (Fin 3)),
      A.IsTotallyPositive ∧
        (A.submatrix ((I ∪ J).orderEmbOfFin rfl) ((I ∪ J).orderEmbOfFin rfl)).permanent *
          (A.submatrix ((I ∩ J).orderEmbOfFin rfl) ((I ∩ J).orderEmbOfFin rfl)).permanent <
        (A.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).permanent *
          (A.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).permanent := by
  obtain ⟨A, I, J, hA_tnn, _, hlt⟩ := not_koteljanskii_permanent_tnn_and_posSemidef
  obtain ⟨B, hB_tp, hB_lim⟩ := hA_tnn.exists_seq_isTotallyPositive_tendsto
  have hcont : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦
      (M.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).permanent *
        (M.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).permanent -
      (M.submatrix ((I ∪ J).orderEmbOfFin rfl) ((I ∪ J).orderEmbOfFin rfl)).permanent *
        (M.submatrix ((I ∩ J).orderEmbOfFin rfl) ((I ∩ J).orderEmbOfFin rfl)).permanent) :=
    ((continuous_principalPermanent I).mul (continuous_principalPermanent J)).sub
      ((continuous_principalPermanent (I ∪ J)).mul (continuous_principalPermanent (I ∩ J)))
  obtain ⟨k, hk⟩ :=
    (((hcont.tendsto A).comp hB_lim).eventually (Ioi_mem_nhds (sub_pos.mpr hlt))).exists
  exact ⟨B k, I, J, hB_tp k, sub_pos.mp hk⟩

/-! ### 3. Ratio image on `TP_2` and the `4 × 4` tightness family `A(ε)` -/

/-- As `x` varies over `TP_2`, the off-diagonal-to-diagonal ratio
`(x 0 1 * x 1 0) / (x 0 0 * x 1 1)` attains precisely `(0, 1)`. -/
theorem image_offDiagRatio_finTwo :
    (fun x : Matrix (Fin 2) (Fin 2) ℝ ↦ (x 0 1 * x 1 0) / (x 0 0 * x 1 1)) ''
      {x | x.IsTotallyPositive} = Set.Ioo (0 : ℝ) 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hden : 0 < x 0 0 * x 1 1 := mul_pos (hx.entry_pos 0 0) (hx.entry_pos 1 1)
    exact ⟨div_pos (mul_pos (hx.entry_pos 0 1) (hx.entry_pos 1 0)) hden,
      (div_lt_one hden).mpr (hx.pairMinor_pos (by decide) (by decide))⟩
  · intro y ⟨hy0, hy1⟩
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then y else 1
    refine ⟨M, (Matrix.isTotallyPositive_iff_hasPosContiguousMinors M).mpr ?_, by simp [M]⟩
    rw [Matrix.hasPosContiguousMinors_def]; intro k i₀ j₀ hi hj
    have hk : k ≤ 2 := by omega
    interval_cases k
    · simp [Matrix.contiguousSubmatrix_def, Matrix.det_isEmpty]
    · rw [Matrix.contiguousSubmatrix_def, Matrix.det_fin_one]
      simp only [Matrix.submatrix_apply, M, Matrix.of_apply]; split_ifs <;> linarith
    · obtain ⟨rfl, rfl⟩ : i₀ = 0 ∧ j₀ = 0 := by omega
      rw [Matrix.contiguousSubmatrix_def, Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, M, Matrix.of_apply]; norm_num; linarith

/-- The `4 × 4` symmetric matrix family `A(ε)` witnessing tightness of the lower bound `1` for
`fourByFourExampleRatio` as `ε → 0⁺`. -/
noncomputable def tightnessMatrix (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => ε | 0, 3 => ε ^ 3 | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 1
    | 1, 3 => ε | 2, 0 => ε | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 1 | 3, 0 => ε ^ 3 | 3, 1 => ε
    | 3, 2 => 1 | _, _ => 1
theorem tightnessMatrix_def (ε : ℝ) :
    tightnessMatrix ε = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => ε | 0, 3 => ε ^ 3 | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 1
      | 1, 3 => ε | 2, 0 => ε | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 1 | 3, 0 => ε ^ 3 | 3, 1 => ε
      | 3, 2 => 1 | _, _ => 1 := by rfl
@[simp, grind =] theorem tightnessMatrix_apply (ε : ℝ) (i j : Fin 4) :
    tightnessMatrix ε i j = match i.1, j.1 with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => ε | 0, 3 => ε ^ 3 | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 1
      | 1, 3 => ε | 2, 0 => ε | 2, 1 => 1 | 2, 2 => 2 | 2, 3 => 1 | 3, 0 => ε ^ 3 | 3, 1 => ε
      | 3, 2 => 1 | _, _ => 1 := by rfl

/-- `tightnessMatrix ε` is symmetric. -/
@[simp] theorem tightnessMatrix_transpose (ε : ℝ) :
    (tightnessMatrix ε)ᵀ = tightnessMatrix ε := by ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma fin4_val_three : (3 : Fin 4).1 = 3 := rfl
private lemma vec3_val_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

/-- Explicit contiguous minor determinant formulas for `tightnessMatrix ε` in `0`-based indexing on
`Fin 4`. -/
theorem det_tightnessMatrix_minors (ε : ℝ) :
    ((tightnessMatrix ε).submatrix ![0, 1] ![0, 1]).det = 1 ∧
      (((tightnessMatrix ε).submatrix ![0, 1] ![1, 2]).det = 1 - 2 * ε ∧
        ((tightnessMatrix ε).submatrix ![1, 2] ![0, 1]).det = 1 - 2 * ε) ∧
      (((tightnessMatrix ε).submatrix ![0, 1] ![2, 3]).det = ε ^ 2 - ε ^ 3 ∧
        ((tightnessMatrix ε).submatrix ![2, 3] ![0, 1]).det = ε ^ 2 - ε ^ 3) ∧
      ((tightnessMatrix ε).submatrix ![0, 1, 2] ![0, 1, 2]).det = 1 + 2 * ε - 2 * ε ^ 2 ∧
      (((tightnessMatrix ε).submatrix ![0, 1, 2] ![1, 2, 3]).det =
          1 - 4 * ε + ε ^ 2 + 3 * ε ^ 3 ∧
        ((tightnessMatrix ε).submatrix ![1, 2, 3] ![0, 1, 2]).det =
          1 - 4 * ε + ε ^ 2 + 3 * ε ^ 3) ∧
      (tightnessMatrix ε).det =
        4 * ε - 6 * ε ^ 2 - 2 * ε ^ 3 + 9 * ε ^ 4 - 2 * ε ^ 5 - 3 * ε ^ 6 := by
  have hs : (Fin.succ : Fin 3 → Fin 4) = ![1, 2, 3] := by decide
  have h0 : (0 : Fin 4).succAbove = ![1, 2, 3] := by decide
  have h1 : (1 : Fin 4).succAbove = ![0, 2, 3] := by decide
  have h2 : (2 : Fin 4).succAbove = ![0, 1, 3] := by decide
  have h3 : (3 : Fin 4).succAbove = ![0, 1, 2] := by decide
  rw [Matrix.det_succ_row_zero (tightnessMatrix ε), Fin.sum_univ_four]
  simp only [hs, h0, h1, h2, h3, Matrix.det_fin_two, Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two, Fin.val_zero, Fin.val_one,
    Fin.val_two, fin4_val_three, tightnessMatrix_apply]
  refine ⟨by ring, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, by ring, ⟨by ring, by ring⟩, by ring⟩

/-- For `0 < ε < 1 / 5`, `tightnessMatrix ε` is totally positive. -/
theorem isTotallyPositive_tightnessMatrix {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 5) :
    (tightnessMatrix ε).IsTotallyPositive := by
  rw [Matrix.isTotallyPositive_iff_hasPosContiguousMinors, Matrix.hasPosContiguousMinors_def]
  have hminors := det_tightnessMatrix_minors ε
  intro k i₀ j₀ hi hj; have hk : k ≤ 4 := by omega
  interval_cases k
  · simp [Matrix.contiguousSubmatrix_def, Matrix.det_isEmpty]
  · rw [Matrix.contiguousSubmatrix_def, Matrix.det_fin_one]
    obtain ⟨_, _⟩ : i₀ < 4 ∧ j₀ < 4 := by omega
    interval_cases i₀ <;> interval_cases j₀ <;>
      simp only [Matrix.submatrix_apply, Fin.val_zero, add_zero, tightnessMatrix_apply] <;>
      positivity
  · rw [Matrix.contiguousSubmatrix_def, Matrix.det_fin_two]
    obtain ⟨_, _⟩ : i₀ < 3 ∧ j₀ < 3 := by omega
    have hpow2 : 0 < ε ^ 2 - ε ^ 3 := by
      rw [show ε ^ 2 - ε ^ 3 = ε ^ 2 * (1 - ε) by ring]
      exact mul_pos (sq_pos_of_pos h0) (by linarith)
    interval_cases i₀ <;> interval_cases j₀ <;>
      simp only [Matrix.submatrix_apply, tightnessMatrix_apply, Fin.val_zero, Fin.val_one] <;>
      nlinarith
  · rw [Matrix.contiguousSubmatrix_def, Matrix.det_fin_three]
    obtain ⟨_, _⟩ : i₀ < 2 ∧ j₀ < 2 := by omega
    have hp3a : 0 < 1 + 2 * ε - 2 * ε ^ 2 := by nlinarith
    have hp3b : 0 < 1 - 4 * ε + ε ^ 2 + 3 * ε ^ 3 := by have := pow_pos h0 3; nlinarith
    interval_cases i₀ <;> interval_cases j₀ <;>
      simp only [Matrix.submatrix_apply, tightnessMatrix_apply,
        Fin.val_zero, Fin.val_one, Fin.val_two] <;> linarith
  · obtain ⟨rfl, rfl⟩ : i₀ = 0 ∧ j₀ = 0 := by omega
    have hsub : (tightnessMatrix ε).contiguousSubmatrix 4 hi hj = tightnessMatrix ε := by
      ext a b; simp [Matrix.contiguousSubmatrix_apply]
    rw [hsub, hminors.2.2.2.2.2,
      show 4 * ε - 6 * ε ^ 2 - 2 * ε ^ 3 + 9 * ε ^ 4 - 2 * ε ^ 5 - 3 * ε ^ 6 =
        ε * ((4 - 6 * ε - 2 * ε ^ 2) + ε ^ 3 * (9 - 2 * ε - 3 * ε ^ 2)) by ring]
    exact mul_pos h0 (add_pos (by nlinarith) (mul_pos (pow_pos h0 3) (by nlinarith)))

private lemma permanent_fin_two {S : Type*} [CommSemiring S] (M : Matrix (Fin 2) (Fin 2) S) :
    M.permanent = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [Matrix.permanent, huniv, Finset.sum_pair (by decide)]; simp [Fin.prod_univ_two]; ring

/-- The `4 × 4` example permanent ratio
`per(x_{12,34}) * per(x_{34,12}) / (x_{1,3} * x_{2,4} * x_{3,1} * x_{4,2})` in `0`-indexed `Fin 4`
coordinates. -/
noncomputable def fourByFourExampleRatio (x : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ((x.submatrix ![0, 1] ![2, 3]).permanent * (x.submatrix ![2, 3] ![0, 1]).permanent) /
    (x 0 2 * x 1 3 * x 2 0 * x 3 1)
theorem fourByFourExampleRatio_def (x : Matrix (Fin 4) (Fin 4) ℝ) :
    fourByFourExampleRatio x =
      ((x.submatrix ![0, 1] ![2, 3]).permanent * (x.submatrix ![2, 3] ![0, 1]).permanent) /
        (x 0 2 * x 1 3 * x 2 0 * x 3 1) := by rfl

/-- At the all-ones `4 × 4` matrix, `fourByFourExampleRatio` evaluates to `4`. -/
@[simp, grind =] theorem fourByFourExampleRatio_ones :
    fourByFourExampleRatio (Matrix.of fun _ _ ↦ 1) = 4 := by
  rw [fourByFourExampleRatio_def, permanent_fin_two, permanent_fin_two]; norm_num

/-- Exact evaluation of `fourByFourExampleRatio` on `tightnessMatrix ε` (`ε ≠ 0`): since
`per(A(ε)_{12,34}) = ε^2 + ε^3`, the ratio equals `(1 + ε)^2`. -/
theorem fourByFourExampleRatio_tightnessMatrix {ε : ℝ} (hε : ε ≠ 0) :
    fourByFourExampleRatio (tightnessMatrix ε) = (1 + ε) ^ 2 := by
  rw [fourByFourExampleRatio_def, permanent_fin_two, permanent_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three, tightnessMatrix_apply]
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hε hε) hε) hε)]; ring

/-- For `0 < ε < 1 / 5`, `tightnessMatrix ε ∈ TP_4` and
`fourByFourExampleRatio (tightnessMatrix ε) ≠ 1 - 2 * ε + ε ^ 2`. -/
theorem erratum_fourByFourExampleRatio_ne_displayed {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 5) :
    (tightnessMatrix ε).IsTotallyPositive ∧
      fourByFourExampleRatio (tightnessMatrix ε) ≠ 1 - 2 * ε + ε ^ 2 := by
  refine ⟨isTotallyPositive_tightnessMatrix h0 h1, ?_⟩
  rw [fourByFourExampleRatio_tightnessMatrix h0.ne']; intro heq; linarith

/-- Lower-bound tightness limit: `fourByFourExampleRatio (tightnessMatrix ε) → 1` as `ε → 0⁺`. -/
theorem tendsto_fourByFourExampleRatio_tightnessMatrix :
    Filter.Tendsto (fun ε : ℝ ↦ fourByFourExampleRatio (tightnessMatrix ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hcont : Continuous (fun ε : ℝ ↦ (1 + ε) ^ 2) := (continuous_const.add continuous_id).pow 2
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ (1 + ε) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact hlim.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
    (fourByFourExampleRatio_tightnessMatrix hε.ne').symm)

/-- Lower-bound tightness on `TP_4`: `fourByFourExampleRatio` attains values arbitrarily close
to `1` on totally positive `4 × 4` matrices. -/
theorem exists_isTotallyPositive_fourByFourExampleRatio_lt_one_add :
    ∀ δ > 0, ∃ x : Matrix (Fin 4) (Fin 4) ℝ,
      x.IsTotallyPositive ∧ fourByFourExampleRatio x < 1 + δ := by
  intro δ hδ
  have hev1 := tendsto_fourByFourExampleRatio_tightnessMatrix.eventually
    (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + δ))
  have hev2 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < 1 / 5 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨ε, ⟨hlt, h1⟩, h0⟩ := (hev1.and hev2 |>.and self_mem_nhdsWithin).exists
  exact ⟨tightnessMatrix ε, isTotallyPositive_tightnessMatrix h0 h1, hlt⟩

/-- Upper-bound tightness limit: approaching the all-ones matrix along
`(exp (δ * (i + 1) * (j + 1)))` sends `fourByFourExampleRatio` to `4` as `δ → 0⁺`. -/
theorem tendsto_fourByFourExampleRatio_expKernel :
    Filter.Tendsto (fun δ : ℝ ↦ fourByFourExampleRatio
        (Matrix.of fun i j : Fin 4 ↦ Real.exp (δ * (i.val + 1 : ℝ) * (j.val + 1 : ℝ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 4) := by
  let E : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun δ ↦
    Matrix.of fun i j ↦ Real.exp (δ * (i.val + 1 : ℝ) * (j.val + 1 : ℝ))
  have hE : Continuous E := continuous_matrixOf.mpr <| continuous_pi fun _ ↦ continuous_pi fun _ ↦
    Real.continuous_exp.comp ((continuous_id.mul continuous_const).mul continuous_const)
  let P : MvPolynomial (Fin 4 × Fin 4) ℤ :=
    ((indeterminateMatrix ℤ 4).submatrix ![0, 1] ![2, 3]).permanent *
      ((indeterminateMatrix ℤ 4).submatrix ![2, 3] ![0, 1]).permanent
  let Q : MvPolynomial (Fin 4 × Fin 4) ℤ :=
    MvPolynomial.X (0, 2) * MvPolynomial.X (1, 3) * MvPolynomial.X (2, 0) * MvPolynomial.X (3, 1)
  have hEq : fourByFourExampleRatio = fun x ↦ evalMatrix x P / evalMatrix x Q := by
    ext x; simp only [fourByFourExampleRatio_def, P, Q, map_mul, evalMatrix_permanent_submatrix,
      evalMatrix_X]
  have hQ0 : evalMatrix (E 0) Q ≠ 0 := by
    simp only [Q, map_mul, evalMatrix_X, E, Matrix.of_apply, zero_mul, Real.exp_zero, mul_one]
    exact one_ne_zero
  have hrc : ContinuousAt fourByFourExampleRatio (E 0) :=
    hEq ▸ ((continuous_evalMatrix P).continuousAt).div ((continuous_evalMatrix Q).continuousAt) hQ0
  have hE0 : fourByFourExampleRatio (E 0) = 4 := by
    rw [show E 0 = Matrix.of fun _ _ ↦ 1 by ext i j; simp [E], fourByFourExampleRatio_ones]
  simpa only [Function.comp_def, hE0] using (hrc.tendsto.comp (hE.tendsto 0)).mono_left
    nhdsWithin_le_nhds

/-- Upper-bound tightness on `TP_4`: `fourByFourExampleRatio` attains values arbitrarily close to
`4` on totally positive `4 × 4` matrices. -/
theorem exists_isTotallyPositive_four_sub_lt_fourByFourExampleRatio :
    ∀ δ > 0, ∃ x : Matrix (Fin 4) (Fin 4) ℝ,
      x.IsTotallyPositive ∧ 4 - δ < fourByFourExampleRatio x := by
  intro δ hδ
  have hev := tendsto_fourByFourExampleRatio_expKernel.eventually
    (Ioi_mem_nhds (by linarith : 4 - δ < 4))
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨t, hlt, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨Matrix.of fun i j : Fin 4 ↦ Real.exp (t * (i.val + 1 : ℝ) * (j.val + 1 : ℝ)), ?_, hlt⟩
  have hy : StrictMono (fun j : Fin 4 ↦ (j.val : ℝ) + 1) := fun i j hij ↦ by
    have : (i.val : ℝ) < j.val := Nat.cast_lt.mpr hij; linarith
  exact Matrix.isTotallyPositive_exp_mul (fun _ _ hij ↦ mul_lt_mul_of_pos_left (hy hij) ht) hy

/-! ### 4. Improved bounds `[1/2, 2]` on the `3 × 3` Koteljanskii permanent ratio -/

private lemma permanent_fin_three {S : Type*} [CommSemiring S] (M : Matrix (Fin 3) (Fin 3) S) :
    M.permanent = M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2 +
        M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 + M 0 2 * M 1 1 * M 2 0 := by
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2; let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, σ₁, σ₂, σ₂ * σ₁, σ₁ * σ₂, Equiv.swap 0 2} := by decide
  rw [Matrix.permanent, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [Fin.prod_univ_three, σ₁, σ₂, Equiv.Perm.one_apply, Equiv.Perm.mul_apply,
    show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide, show Equiv.swap (0 : Fin 3) 1 1 = 0 by decide,
    show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide,
    show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide, show Equiv.swap (1 : Fin 3) 2 2 = 1 by decide,
    show Equiv.swap (0 : Fin 3) 2 0 = 2 by decide, show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide,
    show Equiv.swap (0 : Fin 3) 2 2 = 0 by decide]; ring

/-- The `3 × 3` Koteljanskii permanent ratio
`per(x_{12,12}) * per(x_{23,23}) / (per(x) * x_{2,2})` in `0`-indexed `Fin 3` coordinates. -/
noncomputable def threeByThreeKotelRatio (x : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ((x.submatrix ![0, 1] ![0, 1]).permanent * (x.submatrix ![1, 2] ![1, 2]).permanent) /
    (x.permanent * x 1 1)
theorem threeByThreeKotelRatio_def (x : Matrix (Fin 3) (Fin 3) ℝ) :
    threeByThreeKotelRatio x =
      ((x.submatrix ![0, 1] ![0, 1]).permanent * (x.submatrix ![1, 2] ![1, 2]).permanent) /
        (x.permanent * x 1 1) := by rfl

/-- At the all-ones `3 × 3` matrix, `threeByThreeKotelRatio` evaluates to `2 / 3`. -/
@[simp, grind =] theorem threeByThreeKotelRatio_ones :
    threeByThreeKotelRatio (Matrix.of fun _ _ ↦ 1) = 2 / 3 := by
  rw [threeByThreeKotelRatio_def, permanent_fin_two, permanent_fin_two, permanent_fin_three]
  norm_num

/-- Subtraction-free minor decomposition of
`2 * per(x_{12,12}) * per(x_{23,23}) - per(x) * x_{2,2}` in `ℤ[x]`. -/
theorem threeByThreeKotelLowerPoly_eq :
    let X := indeterminateMatrix ℤ 3
    2 * ((X.submatrix ![0, 1] ![0, 1]).permanent * (X.submatrix ![1, 2] ![1, 2]).permanent) -
        X.permanent * X 1 1 =
      ((X.submatrix ![0, 2] ![0, 2]).det) * X 1 1 ^ 2 +
        ((X.submatrix ![1, 2] ![0, 2]).det) * X 0 1 * X 1 1 +
        ((X.submatrix ![0, 1] ![1, 2]).det) * X 1 0 * X 2 1 +
        X 0 0 * X 1 1 * X 1 2 * X 2 1 + X 0 1 * X 1 0 * X 1 2 * X 2 1 := by
  intro X; rw [permanent_fin_two, permanent_fin_two, permanent_fin_three,
    Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, X,
    indeterminateMatrix_apply]; ring

/-- Subtraction-free minor decomposition of
`2 * per(x) * x_{2,2} - per(x_{12,12}) * per(x_{23,23})` in `ℤ[x]`. -/
theorem threeByThreeKotelUpperPoly_eq :
    let X := indeterminateMatrix ℤ 3
    2 * (X.permanent * X 1 1) -
        (X.submatrix ![0, 1] ![0, 1]).permanent * (X.submatrix ![1, 2] ![1, 2]).permanent =
      X 0 0 * X 1 1 ^ 2 * X 2 2 + ((X.submatrix ![1, 2] ![1, 2]).det) * X 0 1 * X 1 0 +
        2 * X 0 1 * X 1 1 * X 1 2 * X 2 0 + X 0 0 * X 1 1 * X 1 2 * X 2 1 +
        2 * X 0 2 * X 1 0 * X 1 1 * X 2 1 + 2 * X 0 2 * X 1 1 ^ 2 * X 2 0 := by
  intro X; rw [permanent_fin_two, permanent_fin_two, permanent_fin_three, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, X,
    indeterminateMatrix_apply]; ring

private lemma strictMono_pair_finThree {a b : Fin 3} (hab : a < b) : StrictMono ![a, b] :=
  fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> first
      | exact (lt_irrefl _ huv).elim | exact absurd huv (by decide) | simpa using hab

private lemma isTotallyNonnegPoly_det_pair {a b c d : Fin 3} (hab : a < b) (hcd : c < d) :
    IsTotallyNonnegPoly (((indeterminateMatrix ℤ 3).submatrix ![a, b] ![c, d]).det) :=
  isTotallyNonnegPoly_det_submatrix (strictMono_pair_finThree hab) (strictMono_pair_finThree hcd)

private lemma isTotallyNonnegPoly_indeterminate_entry (i j : Fin 3) :
    IsTotallyNonnegPoly (indeterminateMatrix ℤ 3 i j) :=
  indeterminateMatrix_apply ℤ 3 i j ▸ isTotallyNonnegPoly_X (i, j)

/-- The polynomial `2 * per(x_{12,12}) * per(x_{23,23}) - per(x) * x_{2,2}` is TNN. -/
theorem isTotallyNonnegPoly_threeByThreeKotelLower :
    let X := indeterminateMatrix ℤ 3
    IsTotallyNonnegPoly
      (2 * ((X.submatrix ![0, 1] ![0, 1]).permanent * (X.submatrix ![1, 2] ![1, 2]).permanent) -
        X.permanent * X 1 1) := by
  dsimp only; rw [threeByThreeKotelLowerPoly_eq]
  have hd02 := isTotallyNonnegPoly_det_pair (a := 0) (b := 2) (c := 0) (d := 2)
    (by decide) (by decide)
  have hd12_02 := isTotallyNonnegPoly_det_pair (a := 1) (b := 2) (c := 0) (d := 2)
    (by decide) (by decide)
  have hd01_12 := isTotallyNonnegPoly_det_pair (a := 0) (b := 1) (c := 1) (d := 2)
    (by decide) (by decide)
  let hX := isTotallyNonnegPoly_indeterminate_entry
  exact ((((hd02.mul ((hX 1 1).pow 2)).add ((hd12_02.mul (hX 0 1)).mul (hX 1 1))).add
    ((hd01_12.mul (hX 1 0)).mul (hX 2 1))).add
    ((((hX 0 0).mul (hX 1 1)).mul (hX 1 2)).mul (hX 2 1))).add
    ((((hX 0 1).mul (hX 1 0)).mul (hX 1 2)).mul (hX 2 1))

/-- The polynomial `2 * per(x) * x_{2,2} - per(x_{12,12}) * per(x_{23,23})` is TNN. -/
theorem isTotallyNonnegPoly_threeByThreeKotelUpper :
    let X := indeterminateMatrix ℤ 3
    IsTotallyNonnegPoly (2 * (X.permanent * X 1 1) -
      (X.submatrix ![0, 1] ![0, 1]).permanent * (X.submatrix ![1, 2] ![1, 2]).permanent) := by
  dsimp only; rw [threeByThreeKotelUpperPoly_eq]
  have h2 : IsTotallyNonnegPoly (2 : MvPolynomial (Fin 3 × Fin 3) ℤ) := by
    rw [show (2 : MvPolynomial (Fin 3 × Fin 3) ℤ) = 1 + 1 by norm_num]
    exact isTotallyNonnegPoly_one.add isTotallyNonnegPoly_one
  have hd12 := isTotallyNonnegPoly_det_pair (a := 1) (b := 2) (c := 1) (d := 2)
    (by decide) (by decide)
  let hX := isTotallyNonnegPoly_indeterminate_entry
  exact (((((((hX 0 0).mul ((hX 1 1).pow 2)).mul (hX 2 2)).add
    ((hd12.mul (hX 0 1)).mul (hX 1 0))).add
    ((((h2.mul (hX 0 1)).mul (hX 1 1)).mul (hX 1 2)).mul (hX 2 0))).add
    ((((hX 0 0).mul (hX 1 1)).mul (hX 1 2)).mul (hX 2 1))).add
    ((((h2.mul (hX 0 2)).mul (hX 1 0)).mul (hX 1 1)).mul (hX 2 1))).add
    (((h2.mul (hX 0 2)).mul ((hX 1 1).pow 2)).mul (hX 2 0))

private lemma evalMatrix_indeterminateMatrix_permanent (x : Matrix (Fin 3) (Fin 3) ℝ) :
    evalMatrix x (indeterminateMatrix ℤ 3).permanent = x.permanent := by
  simpa only [Matrix.submatrix_id_id] using evalMatrix_permanent_submatrix (R := ℤ) x id id

/-- For any `x ∈ TNN_3` with `per(x) * x_{2,2} ≠ 0`,
`1 / 2 ≤ threeByThreeKotelRatio x ≤ 2`. -/
theorem threeByThreeKotelRatio_bounds_of_isTotallyNonneg {x : Matrix (Fin 3) (Fin 3) ℝ}
    (hx : x.IsTotallyNonneg) (hden : x.permanent * x 1 1 ≠ 0) :
    (1 / 2 : ℝ) ≤ threeByThreeKotelRatio x ∧ threeByThreeKotelRatio x ≤ 2 := by
  have hperm_nn : 0 ≤ x.permanent :=
    Finset.sum_nonneg fun σ _ ↦ Finset.prod_nonneg fun i _ ↦ hx.nonneg (σ i) i
  have hden_pos : 0 < x.permanent * x 1 1 :=
    lt_of_le_of_ne (mul_nonneg hperm_nn (hx.nonneg 1 1)) hden.symm
  have hlow := (isTotallyNonnegPoly_iff _).mp isTotallyNonnegPoly_threeByThreeKotelLower x hx
  have hupp := (isTotallyNonnegPoly_iff _).mp isTotallyNonnegPoly_threeByThreeKotelUpper x hx
  simp only [map_sub, map_mul, map_ofNat, evalMatrix_permanent_submatrix,
    evalMatrix_indeterminateMatrix_permanent, indeterminateMatrix_apply, evalMatrix_X,
    sub_nonneg] at hlow hupp
  rw [threeByThreeKotelRatio_def]
  exact ⟨(div_le_div_iff₀ (by norm_num) hden_pos).mpr (by linarith),
    (div_le_iff₀ hden_pos).mpr (by linarith)⟩

/-- On every real totally positive `3 × 3` matrix `x`, `1 / 2 ≤ threeByThreeKotelRatio x ≤ 2`. -/
theorem threeByThreeKotelRatio_bounds {x : Matrix (Fin 3) (Fin 3) ℝ} (hx : x.IsTotallyPositive) :
    (1 / 2 : ℝ) ≤ threeByThreeKotelRatio x ∧ threeByThreeKotelRatio x ≤ 2 :=
  threeByThreeKotelRatio_bounds_of_isTotallyNonneg hx.isTotallyNonneg
    (mul_pos ((Finset.prod_pos fun i _ ↦ hx.entry_pos i i).trans_le
      hx.isTotallyNonneg.prod_diag_le_permanent) (hx.entry_pos 1 1)).ne'

end Papers.arxiv_2406_00963
