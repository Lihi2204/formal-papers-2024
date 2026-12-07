module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v2),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_00422.Defs
public import TauCeti.Combinatorics.DenseGraphLimits.Kernel.CutNorm

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Cut Norms, Operator Equivalence, and Cut Convergence

This module formalizes the cut-norm theory and cut convergence (`W_n →_□ W`) on `(0, 1)^2` for
*Ginzburg--Landau Functionals in the Large-Graph Limit* (`arXiv:2408.00422v2`), including the
equivalence `cutNormRect ≤ cutNormBilin ≤ 4 * cutNormRect`, the normalized $L^\infty$ formulation
`cutNormNormalized = cutNormBilin`, the bridge to `TauCeti.DenseGraphLimits.cutNorm` and
`TauCeti.DenseGraphLimits.cutNormSigned`, step-graphon cut-norm identities, and the counterexample
separating the verbatim paper cut-norm formula `cutNormPaper` from `cutNormBilin`.

## Main declarations

- `Papers.arxiv_2408_00422.cutNormBilin`, `Papers.arxiv_2408_00422.cutNormRect`,
  `Papers.arxiv_2408_00422.cutNormPaper`, `Papers.arxiv_2408_00422.cutNormNormalized`,
  `Papers.arxiv_2408_00422.TendstoCutNorm`
- `Papers.arxiv_2408_00422.cutNormBilin_nonneg`,
  `Papers.arxiv_2408_00422.cutNormRect_nonneg`,
  `Papers.arxiv_2408_00422.abs_integral_mul_le_cutNormBilin`,
  `Papers.arxiv_2408_00422.abs_setIntegral_le_cutNormRect`,
  `Papers.arxiv_2408_00422.cutNormBilin_le_integral_abs`,
  `Papers.arxiv_2408_00422.cutNormRect_le_cutNormBilin`,
  `Papers.arxiv_2408_00422.cutNormBilin_le_four_mul_cutNormRect`,
  `Papers.arxiv_2408_00422.cutNormNormalized_eq_cutNormBilin`
- `Papers.arxiv_2408_00422.cutNormRect_eq_cutNorm`,
  `Papers.arxiv_2408_00422.cutNormBilin_eq_cutNormSigned`,
  `Papers.arxiv_2408_00422.tendstoCutNorm_iff_cutNorm_zero`
- `Papers.arxiv_2408_00422.cutNormPaper_const_neg_one_eq_zero`,
  `Papers.arxiv_2408_00422.cutNormBilin_const_neg_one_eq_one`,
  `Papers.arxiv_2408_00422.cutNormPaper_const_one_eq_fourth`,
  `Papers.arxiv_2408_00422.cutNormBilin_const_one_eq_one`

## Source correspondence

Corresponds to `GL-reformatted-v8-clean-arXiv.tex`
(`arXiv:2408.00422v2`), Section 3.1:
- `\label{eq: cut norm}`, `\label{eq: cut norm 2}`:
  `cutNormPaper`, `cutNormBilin`, `cutNormRect`, `cutNormNormalized`, `TendstoCutNorm`,
  `cutNormBilin_le_integral_abs`, `cutNormRect_le_cutNormBilin`,
  `cutNormBilin_le_four_mul_cutNormRect`, `cutNormNormalized_eq_cutNormBilin`.

## Formalization Notes

- In `\label{eq: cut norm}`, the supremum `sup_{S ⊆ (0, 1)} ∫_{S × Sᶜ} W` omits absolute values
  and restricts to complementary sets `S × Sᶜ`: on `W ≡ -1` it evaluates to `0`
  (`cutNormPaper_const_neg_one_eq_zero`), and on `W ≡ 1` it evaluates to `1/4`
  (`cutNormPaper_const_one_eq_fourth`), whereas `cutNormBilin` evaluates to `1` on both kernels.
  We define `TendstoCutNorm` using `cutNormBilin`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2408_00422

/-- The bilinear `L¹` cut norm on kernels `W : ℝ → ℝ → ℝ` over `unitProdMeasure`:
`sup_{|φ|, |ψ| ≤ 1} |∫∫ W(x, y) φ(x) ψ(y) dx dy|`. -/
noncomputable def cutNormBilin (W : ℝ → ℝ → ℝ) : ℝ :=
  ⨆ (φ : ℝ → ℝ) (_ : Measurable φ) (_ : ∀ x, |φ x| ≤ 1)
    (ψ : ℝ → ℝ) (_ : Measurable ψ) (_ : ∀ y, |ψ y| ≤ 1),
    |∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure|

/-- Definitional unfolding of `cutNormBilin`. -/
theorem cutNormBilin_def (W : ℝ → ℝ → ℝ) :
    cutNormBilin W =
      ⨆ (φ : ℝ → ℝ) (_ : Measurable φ) (_ : ∀ x, |φ x| ≤ 1)
        (ψ : ℝ → ℝ) (_ : Measurable ψ) (_ : ∀ y, |ψ y| ≤ 1),
        |∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure| := rfl

/-- The rectangle cut norm on kernels `W : ℝ → ℝ → ℝ` over `unitProdMeasure`:
`sup_{S, T measurable} |∫_{S × T} W(x, y) dx dy|`. -/
noncomputable def cutNormRect (W : ℝ → ℝ → ℝ) : ℝ :=
  ⨆ (S : Set ℝ) (_ : MeasurableSet S) (T : Set ℝ) (_ : MeasurableSet T),
    |∫ p in S ×ˢ T, W p.1 p.2 ∂unitProdMeasure|

/-- Definitional unfolding of `cutNormRect`. -/
theorem cutNormRect_def (W : ℝ → ℝ → ℝ) :
    cutNormRect W =
      ⨆ (S : Set ℝ) (_ : MeasurableSet S) (T : Set ℝ) (_ : MeasurableSet T),
        |∫ p in S ×ˢ T, W p.1 p.2 ∂unitProdMeasure| := rfl

/-- The verbatim supremum `sup_{S measurable} ∫_{S × Sᶜ} W(x, y) dx dy` from the source paper's
first cut-norm formula (without absolute value and restricted to complementary rectangles). -/
noncomputable def cutNormPaper (W : ℝ → ℝ → ℝ) : ℝ :=
  ⨆ (S : Set ℝ) (_ : MeasurableSet S), ∫ p in S ×ˢ Sᶜ, W p.1 p.2 ∂unitProdMeasure

/-- Definitional unfolding of `cutNormPaper`. -/
theorem cutNormPaper_def (W : ℝ → ℝ → ℝ) :
    cutNormPaper W =
      ⨆ (S : Set ℝ) (_ : MeasurableSet S), ∫ p in S ×ˢ Sᶜ, W p.1 p.2 ∂unitProdMeasure := rfl

private lemma integrable_mul_bilin {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ1 : ∀ x, |φ x| ≤ 1) (hψ : Measurable ψ) (hψ1 : ∀ y, |ψ y| ≤ 1) :
    Integrable (fun p : ℝ × ℝ ↦ W p.1 p.2 * φ p.1 * ψ p.2) unitProdMeasure := by
  refine Integrable.mono' hW.abs
    ((hW.aestronglyMeasurable.mul (hφ.comp measurable_fst).aestronglyMeasurable).mul
      (hψ.comp measurable_snd).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |W p.1 p.2| * |φ p.1| * |ψ p.2|
      ≤ |W p.1 p.2| * 1 * 1 := by
        gcongr
        · exact hφ1 p.1
        · exact hψ1 p.2
    _ = |W p.1 p.2| := by ring

private lemma abs_integral_mul_le_integral_abs {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ1 : ∀ x, |φ x| ≤ 1) (hψ : Measurable ψ) (hψ1 : ∀ y, |ψ y| ≤ 1) :
    |∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure| ≤
      ∫ p, |W p.1 p.2| ∂unitProdMeasure := by
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono (integrable_mul_bilin hW hφ hφ1 hψ hψ1).abs hW.abs fun p ↦ ?_
  rw [abs_mul, abs_mul]
  calc |W p.1 p.2| * |φ p.1| * |ψ p.2|
      ≤ |W p.1 p.2| * 1 * 1 := by
        gcongr
        · exact hφ1 p.1
        · exact hψ1 p.2
    _ = |W p.1 p.2| := by ring

private lemma bddAbove_range_of_le {I : Sort*} {f : I → ℝ} {C : ℝ} (h : ∀ i, f i ≤ C) :
    BddAbove (Set.range f) :=
  ⟨C, Set.forall_mem_range.mpr h⟩

/-- The bilinear cut norm is nonnegative. -/
theorem cutNormBilin_nonneg (W : ℝ → ℝ → ℝ) : 0 ≤ cutNormBilin W := by
  rw [cutNormBilin_def]
  exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- The rectangle cut norm is nonnegative. -/
theorem cutNormRect_nonneg (W : ℝ → ℝ → ℝ) : 0 ≤ cutNormRect W := by
  rw [cutNormRect_def]
  exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- Upper bound introduction rule for `cutNormBilin`. -/
theorem cutNormBilin_le {W : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ φ, Measurable φ → (∀ x, |φ x| ≤ 1) → ∀ ψ, Measurable ψ → (∀ y, |ψ y| ≤ 1) →
      |∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure| ≤ C) :
    cutNormBilin W ≤ C := by
  rw [cutNormBilin_def]
  exact Real.iSup_le (fun φ ↦ Real.iSup_le (fun hφ ↦ Real.iSup_le (fun hφ1 ↦
    Real.iSup_le (fun ψ ↦ Real.iSup_le (fun hψ ↦ Real.iSup_le (fun hψ1 ↦
      h φ hφ hφ1 ψ hψ hψ1) hC) hC) hC) hC) hC) hC

/-- Upper bound introduction rule for `cutNormRect`. -/
theorem cutNormRect_le {W : ℝ → ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ S, MeasurableSet S → ∀ T, MeasurableSet T →
      |∫ p in S ×ˢ T, W p.1 p.2 ∂unitProdMeasure| ≤ C) :
    cutNormRect W ≤ C := by
  rw [cutNormRect_def]
  exact Real.iSup_le (fun S ↦ Real.iSup_le (fun hS ↦
    Real.iSup_le (fun T ↦ Real.iSup_le (fun hT ↦ h S hS T hT) hC) hC) hC) hC

/-- For any integrable kernel `W`, every bilinear test integral with measurable `|φ|, |ψ| ≤ 1` is
bounded in absolute value by `cutNormBilin W`. -/
theorem abs_integral_mul_le_cutNormBilin {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ1 : ∀ x, |φ x| ≤ 1) (hψ : Measurable ψ) (hψ1 : ∀ y, |ψ y| ≤ 1) :
    |∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure| ≤ cutNormBilin W := by
  set M : ℝ := ∫ p, |W p.1 p.2| ∂unitProdMeasure
  have hb5 : ∀ φ' (hφ' : Measurable φ') (hφ'1 : ∀ x, |φ' x| ≤ 1) ψ' (hψ' : Measurable ψ'),
      (⨆ (_ : ∀ y, |ψ' y| ≤ 1), |∫ p, W p.1 p.2 * φ' p.1 * ψ' p.2 ∂unitProdMeasure|) ≤ M :=
    fun _ hφ' hφ'1 _ hψ' ↦ Real.iSup_le (fun hψ'1 ↦
      abs_integral_mul_le_integral_abs hW hφ' hφ'1 hψ' hψ'1)
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hb4 : ∀ φ' (hφ' : Measurable φ') (hφ'1 : ∀ x, |φ' x| ≤ 1) ψ',
      (⨆ (_ : Measurable ψ') (_ : ∀ y, |ψ' y| ≤ 1),
        |∫ p, W p.1 p.2 * φ' p.1 * ψ' p.2 ∂unitProdMeasure|) ≤ M :=
    fun φ' hφ' hφ'1 ψ' ↦ Real.iSup_le (fun hψ' ↦ hb5 φ' hφ' hφ'1 ψ' hψ')
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hb3 : ∀ φ' (hφ' : Measurable φ') (hφ'1 : ∀ x, |φ' x| ≤ 1),
      (⨆ (ψ' : ℝ → ℝ) (_ : Measurable ψ') (_ : ∀ y, |ψ' y| ≤ 1),
        |∫ p, W p.1 p.2 * φ' p.1 * ψ' p.2 ∂unitProdMeasure|) ≤ M :=
    fun φ' hφ' hφ'1 ↦ Real.iSup_le (fun ψ' ↦ hb4 φ' hφ' hφ'1 ψ')
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hb2 : ∀ φ' (hφ' : Measurable φ'),
      (⨆ (_ : ∀ x, |φ' x| ≤ 1) (ψ' : ℝ → ℝ) (_ : Measurable ψ') (_ : ∀ y, |ψ' y| ≤ 1),
        |∫ p, W p.1 p.2 * φ' p.1 * ψ' p.2 ∂unitProdMeasure|) ≤ M :=
    fun φ' hφ' ↦ Real.iSup_le (fun hφ'1 ↦ hb3 φ' hφ' hφ'1)
      (integral_nonneg fun _ ↦ abs_nonneg _)
  have hb1 : ∀ φ',
      (⨆ (_ : Measurable φ') (_ : ∀ x, |φ' x| ≤ 1) (ψ' : ℝ → ℝ) (_ : Measurable ψ')
        (_ : ∀ y, |ψ' y| ≤ 1), |∫ p, W p.1 p.2 * φ' p.1 * ψ' p.2 ∂unitProdMeasure|) ≤ M :=
    fun φ' ↦ Real.iSup_le (fun hφ' ↦ hb2 φ' hφ') (integral_nonneg fun _ ↦ abs_nonneg _)
  rw [cutNormBilin_def]
  refine le_ciSup_of_le (bddAbove_range_of_le hb1) φ ?_
  refine le_ciSup_of_le (bddAbove_range_of_le fun _ ↦ hb2 φ hφ) hφ ?_
  refine le_ciSup_of_le (bddAbove_range_of_le fun _ ↦ hb3 φ hφ hφ1) hφ1 ?_
  refine le_ciSup_of_le (bddAbove_range_of_le fun ψ' ↦ hb4 φ hφ hφ1 ψ') ψ ?_
  refine le_ciSup_of_le (bddAbove_range_of_le fun _ ↦ hb5 φ hφ hφ1 ψ hψ) hψ ?_
  exact le_ciSup (bddAbove_range_of_le fun hψ1' ↦
    abs_integral_mul_le_integral_abs hW hφ hφ1 hψ hψ1') hψ1

/-- For any integrable kernel `W`, every measurable rectangle integral is bounded in absolute value
by `cutNormRect W`. -/
theorem abs_setIntegral_le_cutNormRect {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    |∫ p in S ×ˢ T, W p.1 p.2 ∂unitProdMeasure| ≤ cutNormRect W := by
  set M : ℝ := ∫ p, |W p.1 p.2| ∂unitProdMeasure
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hrect : ∀ A B : Set ℝ, |∫ p in A ×ˢ B, W p.1 p.2 ∂unitProdMeasure| ≤ M := fun A B ↦
    abs_integral_le_integral_abs.trans
      (setIntegral_le_integral hW.abs (.of_forall fun _ ↦ abs_nonneg _))
  have hb3 : ∀ A B, (⨆ (_ : MeasurableSet B), |∫ p in A ×ˢ B, W p.1 p.2 ∂unitProdMeasure|) ≤ M :=
    fun A B ↦ Real.iSup_le (fun _ ↦ hrect A B) hM
  have hb2 : ∀ A,
      (⨆ (B : Set ℝ) (_ : MeasurableSet B), |∫ p in A ×ˢ B, W p.1 p.2 ∂unitProdMeasure|) ≤ M :=
    fun A ↦ Real.iSup_le (fun B ↦ hb3 A B) hM
  have hb1 : ∀ A,
      (⨆ (_ : MeasurableSet A) (B : Set ℝ) (_ : MeasurableSet B),
        |∫ p in A ×ˢ B, W p.1 p.2 ∂unitProdMeasure|) ≤ M :=
    fun A ↦ Real.iSup_le (fun _ ↦ hb2 A) hM
  rw [cutNormRect_def]
  refine le_ciSup_of_le (bddAbove_range_of_le hb1) S ?_
  refine le_ciSup_of_le (bddAbove_range_of_le fun _ ↦ hb2 S) hS ?_
  refine le_ciSup_of_le (bddAbove_range_of_le fun B ↦ hb3 S B) T ?_
  exact le_ciSup (bddAbove_range_of_le fun _ ↦ hrect S T) hT

/-- The bilinear cut norm is bounded above by the `L¹` norm `∫ |W|`. -/
theorem cutNormBilin_le_integral_abs {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) :
    cutNormBilin W ≤ ∫ p, |W p.1 p.2| ∂unitProdMeasure :=
  cutNormBilin_le (integral_nonneg fun _ ↦ abs_nonneg _) fun _ hφ hφ1 _ hψ hψ1 ↦
    abs_integral_mul_le_integral_abs hW hφ hφ1 hψ hψ1

private lemma integral_mul_indicator_one (W : ℝ → ℝ → ℝ) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) :
    ∫ p, W p.1 p.2 * (S.indicator (fun _ : ℝ ↦ (1 : ℝ)) p.1) *
        (T.indicator (fun _ : ℝ ↦ (1 : ℝ)) p.2) ∂unitProdMeasure =
      ∫ p in S ×ˢ T, W p.1 p.2 ∂unitProdMeasure := by
  rw [← integral_indicator (hS.prod hT)]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  by_cases h1 : p.1 ∈ S <;> by_cases h2 : p.2 ∈ T <;> simp [h1, h2, Set.mem_prod]

/-- The rectangle cut norm is bounded above by the bilinear cut norm. -/
theorem cutNormRect_le_cutNormBilin {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) :
    cutNormRect W ≤ cutNormBilin W := by
  refine cutNormRect_le (cutNormBilin_nonneg W) fun S hS T hT ↦ ?_
  rw [← integral_mul_indicator_one W hS hT]
  refine abs_integral_mul_le_cutNormBilin hW (measurable_one.indicator hS)
    (fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])
    (measurable_one.indicator hT)
    (fun y ↦ by by_cases hy : y ∈ T <;> simp [hy])

private lemma exists_indicator_left_bilin {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ01 : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hψ : Measurable ψ) (hψ1 : ∀ y, |ψ y| ≤ 1) :
    ∃ S : Set ℝ, MeasurableSet S ∧
      |∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure| ≤
        |∫ p, W p.1 p.2 * S.indicator (fun _ : ℝ ↦ (1 : ℝ)) p.1 * ψ p.2 ∂unitProdMeasure| := by
  have hφ1 : ∀ x, |φ x| ≤ 1 := fun x ↦ abs_le.mpr ⟨by linarith [(hφ01 x).1], (hφ01 x).2⟩
  have hWψ : Integrable (fun p : ℝ × ℝ ↦ W p.1 p.2 * ψ p.2) unitProdMeasure := by
    have h := integrable_mul_bilin hW (φ := fun _ ↦ (1 : ℝ)) measurable_const
      (fun _ ↦ by norm_num) hψ hψ1
    simpa only [mul_one] using h
  set g0 : ℝ → ℝ := fun x ↦ ∫ y, W x y * ψ y ∂unitMeasure
  have hg0_int : Integrable g0 unitMeasure := hWψ.integral_prod_left
  set g : ℝ → ℝ := hg0_int.aestronglyMeasurable.mk g0
  have hg_meas : Measurable g := hg0_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : g0 =ᵐ[unitMeasure] g := hg0_int.aestronglyMeasurable.ae_eq_mk
  have hg_int : Integrable g unitMeasure := hg0_int.congr hg_ae
  set S : Set ℝ := {x | 0 ≤ g x}
  have hS : MeasurableSet S := measurableSet_le measurable_const hg_meas
  have hrepr : ∀ (w : ℝ → ℝ) (hw : Measurable w) (hw1 : ∀ x, |w x| ≤ 1),
      ∫ p, W p.1 p.2 * w p.1 * ψ p.2 ∂unitProdMeasure = ∫ x, w x * g x ∂unitMeasure := by
    intro w hw hw1
    rw [unitProdMeasure_def, integral_prod _ (integrable_mul_bilin hW hw hw1 hψ hψ1)]
    have hinner : ∀ x, (∫ y, W x y * w x * ψ y ∂unitMeasure) = w x * g0 x := fun x ↦ by
      have : (fun y ↦ W x y * w x * ψ y) = fun y ↦ w x * (W x y * ψ y) := funext fun y ↦ by ring
      rw [this, integral_const_mul]
    simp_rw [hinner]
    exact integral_congr_ae (hg_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hind_int : ∀ (w : ℝ → ℝ), Measurable w → (∀ x, |w x| ≤ 1) →
      Integrable (fun x ↦ w x * g x) unitMeasure := fun w hw hw1 ↦
    hg_int.bdd_mul hw.aestronglyMeasurable (.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using hw1 x)
  have hS_ind : Measurable (S.indicator (fun _ : ℝ ↦ (1 : ℝ))) := measurable_one.indicator hS
  have hSc_ind : Measurable (Sᶜ.indicator (fun _ : ℝ ↦ (1 : ℝ))) :=
    measurable_one.indicator hS.compl
  have hS_abs : ∀ x, |S.indicator (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ S <;> simp [hx]
  have hSc_abs : ∀ x, |Sᶜ.indicator (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ S <;> simp [hx]
  have hlow : ∀ x, Sᶜ.indicator (fun _ : ℝ ↦ (1 : ℝ)) x * g x ≤ φ x * g x := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_notMem (by simpa using hx), zero_mul]
      exact mul_nonneg (hφ01 x).1 hx
    · have hgx : g x ≤ 0 := le_of_not_ge hx
      rw [Set.indicator_of_mem (by simpa using hx), one_mul]
      simpa using mul_le_mul_of_nonpos_right (hφ01 x).2 hgx
  have hhigh : ∀ x, φ x * g x ≤ S.indicator (fun _ : ℝ ↦ (1 : ℝ)) x * g x := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, one_mul]
      simpa using mul_le_mul_of_nonneg_right (hφ01 x).2 hx
    · have hgx : g x ≤ 0 := le_of_not_ge hx
      rw [Set.indicator_of_notMem hx, zero_mul]
      nlinarith [(hφ01 x).1, hgx]
  set IA := ∫ x, S.indicator (fun _ : ℝ ↦ (1 : ℝ)) x * g x ∂unitMeasure
  set IB := ∫ x, Sᶜ.indicator (fun _ : ℝ ↦ (1 : ℝ)) x * g x ∂unitMeasure
  set IC := ∫ x, φ x * g x ∂unitMeasure
  have hBC : IB ≤ IC := integral_mono (hind_int _ hSc_ind hSc_abs) (hind_int φ hφ hφ1) hlow
  have hCA : IC ≤ IA := integral_mono (hind_int φ hφ hφ1) (hind_int _ hS_ind hS_abs) hhigh
  have hA0 : 0 ≤ IA := integral_nonneg fun x ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, one_mul]; exact hx
    · simp [hx]
  have hB0 : IB ≤ 0 := integral_nonpos fun x ↦ by
    by_cases hx : x ∈ S
    · simp [hx]
    · have hgx : g x ≤ 0 := le_of_not_ge hx
      rw [Set.indicator_of_mem (by simpa using hx), one_mul]
      exact hgx
  rcases le_total (-IB) IA with h | h
  · refine ⟨S, hS, ?_⟩
    rw [hrepr φ hφ hφ1, hrepr _ hS_ind hS_abs, abs_of_nonneg hA0]
    exact abs_le.mpr ⟨by linarith, hCA⟩
  · refine ⟨Sᶜ, hS.compl, ?_⟩
    rw [hrepr φ hφ hφ1, hrepr _ hSc_ind hSc_abs, abs_of_nonpos hB0]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_integral_mul_le_cutNormRect_of_mem_Icc {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ01 : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (hψ : Measurable ψ) (hψ01 : ∀ y, ψ y ∈ Set.Icc (0 : ℝ) 1) :
    |∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure| ≤ cutNormRect W := by
  have hψ1 : ∀ y, |ψ y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [(hψ01 y).1], (hψ01 y).2⟩
  obtain ⟨S, hS, hSle⟩ := exists_indicator_left_bilin hW hφ hφ01 hψ hψ1
  have hW_swap : Integrable (Function.uncurry fun x y ↦ W y x) unitProdMeasure := by
    have hcomp : (Function.uncurry fun x y ↦ W y x) = Function.uncurry W ∘ Prod.swap := rfl
    rw [hcomp, unitProdMeasure_def]
    exact (Measure.measurePreserving_swap.integrable_comp hW.aestronglyMeasurable).mpr hW
  have hswap : ∀ (u v : ℝ → ℝ),
      ∫ p, W p.1 p.2 * u p.1 * v p.2 ∂unitProdMeasure =
        ∫ p, W p.2 p.1 * v p.1 * u p.2 ∂unitProdMeasure := fun u v ↦ by
    rw [unitProdMeasure_def, ← integral_prod_swap (fun p : ℝ × ℝ ↦ W p.1 p.2 * u p.1 * v p.2)]
    exact integral_congr_ae (.of_forall fun p ↦ by simp only [Prod.fst_swap, Prod.snd_swap]; ring)
  have hS_ind : Measurable (S.indicator (fun _ : ℝ ↦ (1 : ℝ))) := measurable_one.indicator hS
  have hS_abs : ∀ x, |S.indicator (fun _ : ℝ ↦ (1 : ℝ)) x| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ S <;> simp [hx]
  obtain ⟨T, hT, hTle⟩ :=
    exists_indicator_left_bilin hW_swap hψ hψ01 hS_ind hS_abs
  calc |∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure|
      ≤ |∫ p, W p.1 p.2 * S.indicator (fun _ : ℝ ↦ (1 : ℝ)) p.1 * ψ p.2 ∂unitProdMeasure| := hSle
    _ = |∫ p, W p.2 p.1 * ψ p.1 * S.indicator (fun _ : ℝ ↦ (1 : ℝ)) p.2 ∂unitProdMeasure| := by
        rw [hswap]
    _ ≤ |∫ p, W p.2 p.1 * T.indicator (fun _ : ℝ ↦ (1 : ℝ)) p.1 *
          S.indicator (fun _ : ℝ ↦ (1 : ℝ)) p.2 ∂unitProdMeasure| := hTle
    _ = |∫ p, W p.1 p.2 * S.indicator (fun _ : ℝ ↦ (1 : ℝ)) p.1 *
          T.indicator (fun _ : ℝ ↦ (1 : ℝ)) p.2 ∂unitProdMeasure| := by rw [← hswap]
    _ = |∫ p in S ×ˢ T, W p.1 p.2 ∂unitProdMeasure| := by
        rw [integral_mul_indicator_one W hS hT]
    _ ≤ cutNormRect W := abs_setIntegral_le_cutNormRect hW hS hT

private lemma pos_neg_decomp_Icc {f : ℝ → ℝ} (hf : Measurable f) (hf1 : ∀ x, |f x| ≤ 1) :
    ∃ fp fn : ℝ → ℝ, Measurable fp ∧ Measurable fn ∧
      (∀ x, fp x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, fn x ∈ Set.Icc (0 : ℝ) 1) ∧ f = fp - fn := by
  refine ⟨fun x ↦ max 0 (f x), fun x ↦ max 0 (-f x),
    measurable_const.max hf, measurable_const.max hf.neg,
    fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (abs_le.mp (hf1 x)).2⟩,
    fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (by linarith [(abs_le.mp (hf1 x)).1])⟩, ?_⟩
  ext x
  rcases le_total 0 (f x) with h | h <;>
    simp [h, neg_nonpos.mpr, neg_nonneg.mpr]

/-- The bilinear cut norm is at most `4` times the rectangle cut norm for any `L¹` kernel. -/
theorem cutNormBilin_le_four_mul_cutNormRect {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) :
    cutNormBilin W ≤ 4 * cutNormRect W := by
  have h01_abs : ∀ f : ℝ → ℝ, (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) → ∀ x, |f x| ≤ 1 :=
    fun f hf x ↦ abs_le.mpr ⟨by linarith [(hf x).1], (hf x).2⟩
  refine cutNormBilin_le (by linarith [cutNormRect_nonneg W]) fun φ hφ hφ1 ψ hψ hψ1 ↦ ?_
  obtain ⟨φp, φn, hφp, hφn, hφp01, hφn01, rfl⟩ := pos_neg_decomp_Icc hφ hφ1
  obtain ⟨ψp, ψn, hψp, hψn, hψp01, hψn01, rfl⟩ := pos_neg_decomp_Icc hψ hψ1
  have h1 := abs_integral_mul_le_cutNormRect_of_mem_Icc hW hφp hφp01 hψp hψp01
  have h2 := abs_integral_mul_le_cutNormRect_of_mem_Icc hW hφp hφp01 hψn hψn01
  have h3 := abs_integral_mul_le_cutNormRect_of_mem_Icc hW hφn hφn01 hψp hψp01
  have h4 := abs_integral_mul_le_cutNormRect_of_mem_Icc hW hφn hφn01 hψn hψn01
  have hi1 := integrable_mul_bilin hW hφp (h01_abs φp hφp01) hψp (h01_abs ψp hψp01)
  have hi2 := integrable_mul_bilin hW hφp (h01_abs φp hφp01) hψn (h01_abs ψn hψn01)
  have hi3 := integrable_mul_bilin hW hφn (h01_abs φn hφn01) hψp (h01_abs ψp hψp01)
  have hi4 := integrable_mul_bilin hW hφn (h01_abs φn hφn01) hψn (h01_abs ψn hψn01)
  have heq : ∫ p, W p.1 p.2 * (φp - φn) p.1 * (ψp - ψn) p.2 ∂unitProdMeasure =
      ((∫ p, W p.1 p.2 * φp p.1 * ψp p.2 ∂unitProdMeasure) -
        (∫ p, W p.1 p.2 * φp p.1 * ψn p.2 ∂unitProdMeasure)) -
      ((∫ p, W p.1 p.2 * φn p.1 * ψp p.2 ∂unitProdMeasure) -
        (∫ p, W p.1 p.2 * φn p.1 * ψn p.2 ∂unitProdMeasure)) := by
    rw [← integral_sub hi1 hi2, ← integral_sub hi3 hi4]
    have hdiff : ∫ p, ((W p.1 p.2 * φp p.1 * ψp p.2 - W p.1 p.2 * φp p.1 * ψn p.2) -
          (W p.1 p.2 * φn p.1 * ψp p.2 - W p.1 p.2 * φn p.1 * ψn p.2)) ∂unitProdMeasure =
        (∫ p, (W p.1 p.2 * φp p.1 * ψp p.2 - W p.1 p.2 * φp p.1 * ψn p.2) ∂unitProdMeasure) -
        (∫ p, (W p.1 p.2 * φn p.1 * ψp p.2 - W p.1 p.2 * φn p.1 * ψn p.2) ∂unitProdMeasure) :=
      integral_sub (hi1.sub hi2) (hi3.sub hi4)
    rw [← hdiff]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [Pi.sub_apply]
    ring
  rw [heq]
  linarith [abs_sub ((∫ p, W p.1 p.2 * φp p.1 * ψp p.2 ∂unitProdMeasure) -
      (∫ p, W p.1 p.2 * φp p.1 * ψn p.2 ∂unitProdMeasure))
      ((∫ p, W p.1 p.2 * φn p.1 * ψp p.2 ∂unitProdMeasure) -
      (∫ p, W p.1 p.2 * φn p.1 * ψn p.2 ∂unitProdMeasure)),
    abs_sub (∫ p, W p.1 p.2 * φp p.1 * ψp p.2 ∂unitProdMeasure)
      (∫ p, W p.1 p.2 * φp p.1 * ψn p.2 ∂unitProdMeasure),
    abs_sub (∫ p, W p.1 p.2 * φn p.1 * ψp p.2 ∂unitProdMeasure)
      (∫ p, W p.1 p.2 * φn p.1 * ψn p.2 ∂unitProdMeasure)]

/-- Bridge to `TauCeti.DenseGraphLimits.cutNorm`: for any bounded symmetric kernel
`K : SymmKernel ℝ unitMeasure`, `cutNormRect K = cutNorm unitMeasure K`. -/
theorem cutNormRect_eq_cutNorm (K : TauCeti.DenseGraphLimits.SymmKernel ℝ unitMeasure) :
    cutNormRect (fun x y ↦ K x y) = TauCeti.DenseGraphLimits.cutNorm unitMeasure K := by
  rw [cutNormRect_def, TauCeti.DenseGraphLimits.cutNorm_eq_cutNormSet,
    TauCeti.DenseGraphLimits.cutNormSet_def]
  simp_rw [TauCeti.DenseGraphLimits.SymmKernel.rectIntegral_def, unitProdMeasure_def]

/-- Bridge to `TauCeti.DenseGraphLimits.cutNormSigned`: for any bounded symmetric kernel
`K : SymmKernel ℝ unitMeasure`, `cutNormBilin K = cutNormSigned unitMeasure K`. -/
theorem cutNormBilin_eq_cutNormSigned (K : TauCeti.DenseGraphLimits.SymmKernel ℝ unitMeasure) :
    cutNormBilin (fun x y ↦ K x y) = TauCeti.DenseGraphLimits.cutNormSigned unitMeasure K := by
  have hK : Integrable (Function.uncurry fun x y ↦ K x y) unitProdMeasure := K.integrable_uncurry
  refine le_antisymm ?_ ?_
  · refine cutNormBilin_le (TauCeti.DenseGraphLimits.cutNormSigned_nonneg unitMeasure K)
      fun φ hφ hφ1 ψ hψ hψ1 ↦ ?_
    have heq : ∫ p, K p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure =
        K.testIntegral unitMeasure φ ψ := by
      rw [TauCeti.DenseGraphLimits.SymmKernel.testIntegral_def, unitProdMeasure_def]
      exact integral_congr_ae (.of_forall fun p ↦ by ring)
    rw [heq]
    exact TauCeti.DenseGraphLimits.abs_testIntegral_le_cutNormSigned unitMeasure K hφ hψ
      (fun x ↦ abs_le.mp (hφ1 x)) (fun y ↦ abs_le.mp (hψ1 y))
  · refine TauCeti.DenseGraphLimits.cutNormSigned_le unitMeasure fun φ ψ hφ hψ hφ1 hψ1 ↦ ?_
    have heq : K.testIntegral unitMeasure φ ψ =
        ∫ p, K p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure := by
      rw [TauCeti.DenseGraphLimits.SymmKernel.testIntegral_def, unitProdMeasure_def]
      exact integral_congr_ae (.of_forall fun p ↦ by ring)
    rw [heq]
    exact abs_integral_mul_le_cutNormBilin hK hφ (fun x ↦ abs_le.mpr (hφ1 x))
      hψ (fun y ↦ abs_le.mpr (hψ1 y))

/-- Counterexample showing that the paper's first cut-norm formula `cutNormPaper` vanishes on the
constant signed kernel `W ≡ -1` (attaining `0` at `S = ∅`). -/
theorem cutNormPaper_const_neg_one_eq_zero :
    cutNormPaper (fun _ _ ↦ (-1 : ℝ)) = 0 := by
  rw [cutNormPaper_def]
  refine le_antisymm ?_ ?_
  · refine Real.iSup_le (fun S ↦ Real.iSup_le (fun _ ↦ ?_) le_rfl) le_rfl
    exact integral_nonpos fun _ ↦ by norm_num
  · have hbdd : ∀ S : Set ℝ, (⨆ (_ : MeasurableSet S),
        ∫ _p in S ×ˢ Sᶜ, (-1 : ℝ) ∂unitProdMeasure) ≤ 0 := fun S ↦
      Real.iSup_le (fun _ ↦ integral_nonpos fun _ ↦ by norm_num) le_rfl
    have hle : (⨆ (_ : MeasurableSet (∅ : Set ℝ)),
        ∫ _p in (∅ : Set ℝ) ×ˢ (∅ : Set ℝ)ᶜ, (-1 : ℝ) ∂unitProdMeasure) ≤
        ⨆ (S : Set ℝ) (_ : MeasurableSet S), ∫ _p in S ×ˢ Sᶜ, (-1 : ℝ) ∂unitProdMeasure :=
      le_ciSup (bddAbove_range_of_le hbdd) (∅ : Set ℝ)
    have h0 : ∫ _p in (∅ : Set ℝ) ×ˢ (∅ : Set ℝ)ᶜ, (-1 : ℝ) ∂unitProdMeasure = 0 := by simp
    have hinner : (0 : ℝ) ≤ ⨆ (_ : MeasurableSet (∅ : Set ℝ)),
        ∫ _p in (∅ : Set ℝ) ×ˢ (∅ : Set ℝ)ᶜ, (-1 : ℝ) ∂unitProdMeasure := by
      rw [← h0]
      exact le_ciSup (f := fun _ : MeasurableSet (∅ : Set ℝ) ↦
          ∫ _p in (∅ : Set ℝ) ×ˢ (∅ : Set ℝ)ᶜ, (-1 : ℝ) ∂unitProdMeasure)
        ⟨0, by simp⟩ MeasurableSet.empty
    exact hinner.trans hle

/-- By contrast, the bilinear cut norm of the constant signed kernel `W ≡ -1` is `1`. -/
theorem cutNormBilin_const_neg_one_eq_one :
    cutNormBilin (fun _ _ ↦ (-1 : ℝ)) = 1 := by
  have hW : Integrable (Function.uncurry fun (_ _ : ℝ) ↦ (-1 : ℝ)) unitProdMeasure :=
    integrable_const (-1 : ℝ)
  refine le_antisymm ?_ ?_
  · refine (cutNormBilin_le_integral_abs hW).trans ?_
    simp
  · have h1 := abs_integral_mul_le_cutNormBilin hW
      (φ := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ by norm_num)
      (ψ := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ by norm_num)
    simpa using h1

/-- On the constant positive kernel `W ≡ 1`, `cutNormPaper` equals `1 / 4`, whereas `cutNormBilin`
equals `1`. -/
theorem cutNormPaper_const_one_eq_fourth :
    cutNormPaper (fun _ _ ↦ (1 : ℝ)) = 1 / 4 := by
  have heval : ∀ S : Set ℝ, MeasurableSet S →
      ∫ _p in S ×ˢ Sᶜ, (1 : ℝ) ∂unitProdMeasure =
        unitMeasure.real S * (1 - unitMeasure.real S) := fun S hS ↦ by
    rw [setIntegral_const, smul_eq_mul, mul_one, unitProdMeasure_def,
      MeasureTheory.measureReal_prod_prod, measureReal_compl hS, probReal_univ]
  have hle_fourth : ∀ S : Set ℝ, MeasurableSet S →
      ∫ _p in S ×ˢ Sᶜ, (1 : ℝ) ∂unitProdMeasure ≤ 1 / 4 := fun S hS ↦ by
    rw [heval S hS]
    nlinarith [sq_nonneg (unitMeasure.real S - 1 / 2)]
  rw [cutNormPaper_def]
  refine le_antisymm ?_ ?_
  · refine Real.iSup_le (fun S ↦ Real.iSup_le (fun hS ↦ hle_fourth S hS) (by norm_num))
      (by norm_num)
  · have hbdd : ∀ S : Set ℝ,
        (⨆ (_ : MeasurableSet S), ∫ _p in S ×ˢ Sᶜ, (1 : ℝ) ∂unitProdMeasure) ≤ 1 / 4 := fun S ↦
      Real.iSup_le (fun hS ↦ hle_fourth S hS) (by norm_num)
    let S0 : Set ℝ := Set.Ioo 0 (1 / 2)
    have hS0 : MeasurableSet S0 := measurableSet_Ioo
    have hS0_val : ∫ _p in S0 ×ˢ S0ᶜ, (1 : ℝ) ∂unitProdMeasure = 1 / 4 := by
      rw [heval S0 hS0]
      have hvol : unitMeasure.real S0 = 1 / 2 := by
        rw [measureReal_def, unitMeasure_def, Measure.restrict_apply hS0,
          Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right (by norm_num)),
          Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by norm_num)]
      rw [hvol]
      norm_num
    have hle : (⨆ (_ : MeasurableSet S0),
        ∫ _p in S0 ×ˢ S0ᶜ, (1 : ℝ) ∂unitProdMeasure) ≤
        ⨆ (S : Set ℝ) (_ : MeasurableSet S), ∫ _p in S ×ˢ Sᶜ, (1 : ℝ) ∂unitProdMeasure :=
      le_ciSup (bddAbove_range_of_le hbdd) S0
    have hinner : (1 / 4 : ℝ) ≤ ⨆ (_ : MeasurableSet S0),
        ∫ _p in S0 ×ˢ S0ᶜ, (1 : ℝ) ∂unitProdMeasure := by
      rw [← hS0_val]
      exact le_ciSup (f := fun _ : MeasurableSet S0 ↦
          ∫ _p in S0 ×ˢ S0ᶜ, (1 : ℝ) ∂unitProdMeasure)
        ⟨1 / 4, fun _ ⟨h, hx⟩ ↦ hx ▸ hle_fourth S0 h⟩ hS0
    exact hinner.trans hle

/-- On the constant positive kernel `W ≡ 1`, `cutNormBilin` equals `1`. -/
theorem cutNormBilin_const_one_eq_one :
    cutNormBilin (fun _ _ ↦ (1 : ℝ)) = 1 := by
  have hW : Integrable (Function.uncurry fun (_ _ : ℝ) ↦ (1 : ℝ)) unitProdMeasure :=
    integrable_const (1 : ℝ)
  refine le_antisymm ?_ ?_
  · refine (cutNormBilin_le_integral_abs hW).trans ?_
    simp
  · have h1 := abs_integral_mul_le_cutNormBilin hW
      (φ := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ by norm_num)
      (ψ := fun _ ↦ (1 : ℝ)) measurable_const (fun _ ↦ by norm_num)
    simpa using h1

/-- Convergence in cut norm `W_n →_□ W` in the bilinear `L¹` cut norm. -/
def TendstoCutNorm (W_n : ℕ → ℝ → ℝ → ℝ) (W : ℝ → ℝ → ℝ) : Prop :=
  Tendsto (fun n ↦ cutNormBilin (fun x y ↦ W_n n x y - W x y)) atTop (𝓝 0)

/-- Definitional unfolding of `TendstoCutNorm`. -/
theorem tendstoCutNorm_iff {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ} :
    TendstoCutNorm W_n W ↔
      Tendsto (fun n ↦ cutNormBilin (fun x y ↦ W_n n x y - W x y)) atTop (𝓝 0) := Iff.rfl

/-- The normalized $L^\infty$ formulation of the cut norm from `\label{eq: cut norm 2}`, taking the
supremum of `(‖φ‖_∞ ‖ψ‖_∞)⁻¹ |∫∫ W(x,y) φ(x) ψ(y) dx dy|` over nonzero bounded measurable
functions `φ, ψ ∈ L^∞(unitMeasure)`. -/
noncomputable def cutNormNormalized (W : ℝ → ℝ → ℝ) : ℝ :=
  ⨆ (φ : ℝ → ℝ) (_ : Measurable φ) (_ : 0 < (eLpNorm φ ⊤ unitMeasure).toReal)
    (ψ : ℝ → ℝ) (_ : Measurable ψ) (_ : 0 < (eLpNorm ψ ⊤ unitMeasure).toReal),
    (eLpNorm φ ⊤ unitMeasure).toReal⁻¹ * (eLpNorm ψ ⊤ unitMeasure).toReal⁻¹ *
      |∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure|

/-- Definitional unfolding of `cutNormNormalized`. -/
theorem cutNormNormalized_def (W : ℝ → ℝ → ℝ) :
    cutNormNormalized W =
      ⨆ (φ : ℝ → ℝ) (_ : Measurable φ) (_ : 0 < (eLpNorm φ ⊤ unitMeasure).toReal)
        (ψ : ℝ → ℝ) (_ : Measurable ψ) (_ : 0 < (eLpNorm ψ ⊤ unitMeasure).toReal),
        (eLpNorm φ ⊤ unitMeasure).toReal⁻¹ * (eLpNorm ψ ⊤ unitMeasure).toReal⁻¹ *
          |∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure| := rfl

private lemma clampUnit_ae_eq_inv_mul {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_pos : 0 < (eLpNorm φ ⊤ unitMeasure).toReal) :
    (fun x ↦ max (-1 : ℝ) (min 1 ((eLpNorm φ ⊤ unitMeasure).toReal⁻¹ * φ x))) =ᵐ[unitMeasure]
      fun x ↦ (eLpNorm φ ⊤ unitMeasure).toReal⁻¹ * φ x := by
  have hne_top : eLpNorm φ ⊤ unitMeasure ≠ ⊤ := fun htop ↦ by
    rw [htop, ENNReal.toReal_top] at hφ_pos
    exact lt_irrefl _ hφ_pos
  have hae : ∀ᵐ x ∂unitMeasure, ‖φ x‖ ≤ (eLpNorm φ ⊤ unitMeasure).toReal := by
    have hle : ∀ᵐ x ∂unitMeasure, ‖φ x‖ₑ ≤ eLpNorm φ ⊤ unitMeasure := by
      rw [eLpNorm_exponent_top hφ.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    refine hle.mono fun x hx ↦ ?_
    rwa [← ofReal_norm, ← ENNReal.ofReal_toReal hne_top,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hx
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs] at hx
  have habs : |(eLpNorm φ ⊤ unitMeasure).toReal⁻¹ * φ x| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hφ_pos)]
    exact (mul_le_mul_of_nonneg_left hx (inv_pos.mpr hφ_pos).le).trans_eq
      (inv_mul_cancel₀ hφ_pos.ne')
  have hmem := abs_le.mp habs
  rw [min_eq_right hmem.2, max_eq_right hmem.1]

/-- Equivalence of the normalized $L^\infty$ cut norm and the `[-1, 1]`
bilinear cut norm. -/
theorem cutNormNormalized_eq_cutNormBilin {W : ℝ → ℝ → ℝ}
    (hW : Integrable (Function.uncurry W) unitProdMeasure) :
    cutNormNormalized W = cutNormBilin W := by
  have hclamp_meas : ∀ (φ : ℝ → ℝ) (c : ℝ), Measurable φ →
      Measurable (fun x ↦ max (-1 : ℝ) (min 1 (c * φ x))) := fun φ c hφ ↦
    measurable_const.max (measurable_const.min (measurable_const.mul hφ))
  have hclamp_abs : ∀ (φ : ℝ → ℝ) (c : ℝ) (x : ℝ),
      |max (-1 : ℝ) (min 1 (c * φ x))| ≤ 1 := fun φ c x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have heval_le : ∀ φ (hφ : Measurable φ) (hφ_pos : 0 < (eLpNorm φ ⊤ unitMeasure).toReal)
      ψ (hψ : Measurable ψ) (hψ_pos : 0 < (eLpNorm ψ ⊤ unitMeasure).toReal),
      (eLpNorm φ ⊤ unitMeasure).toReal⁻¹ * (eLpNorm ψ ⊤ unitMeasure).toReal⁻¹ *
        |∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure| ≤ cutNormBilin W := by
    intro φ hφ hφ_pos ψ hψ hψ_pos
    set cφ := (eLpNorm φ ⊤ unitMeasure).toReal
    set cψ := (eLpNorm ψ ⊤ unitMeasure).toReal
    let φ₀ : ℝ → ℝ := fun x ↦ max (-1 : ℝ) (min 1 (cφ⁻¹ * φ x))
    let ψ₀ : ℝ → ℝ := fun y ↦ max (-1 : ℝ) (min 1 (cψ⁻¹ * ψ y))
    have hae1 : (fun p : ℝ × ℝ ↦ φ₀ p.1) =ᵐ[unitProdMeasure] fun p ↦ cφ⁻¹ * φ p.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := unitMeasure) (ν := unitMeasure)).ae
        (clampUnit_ae_eq_inv_mul hφ hφ_pos)
    have hae2 : (fun p : ℝ × ℝ ↦ ψ₀ p.2) =ᵐ[unitProdMeasure] fun p ↦ cψ⁻¹ * ψ p.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := unitMeasure) (ν := unitMeasure)).ae
        (clampUnit_ae_eq_inv_mul hψ hψ_pos)
    have hint_eq : ∫ p, W p.1 p.2 * φ₀ p.1 * ψ₀ p.2 ∂unitProdMeasure =
        cφ⁻¹ * cψ⁻¹ * ∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure := by
      have hae_prod : (fun p : ℝ × ℝ ↦ W p.1 p.2 * φ₀ p.1 * ψ₀ p.2) =ᵐ[unitProdMeasure]
          fun p ↦ (cφ⁻¹ * cψ⁻¹) * (W p.1 p.2 * φ p.1 * ψ p.2) := by
        filter_upwards [hae1, hae2] with p hp1 hp2
        change φ₀ p.1 = cφ⁻¹ * φ p.1 at hp1
        change ψ₀ p.2 = cψ⁻¹ * ψ p.2 at hp2
        rw [hp1, hp2]
        ring
      rw [integral_congr_ae hae_prod, integral_const_mul]
    have hnorm : |cφ⁻¹ * cψ⁻¹ * ∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure| =
        cφ⁻¹ * cψ⁻¹ * |∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure| := by
      rw [abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hφ_pos) (inv_pos.mpr hψ_pos))]
    rw [← hnorm, ← hint_eq]
    exact abs_integral_mul_le_cutNormBilin hW (hclamp_meas φ cφ⁻¹ hφ) (hclamp_abs φ cφ⁻¹)
      (hclamp_meas ψ cψ⁻¹ hψ) (hclamp_abs ψ cψ⁻¹)
  refine le_antisymm ?_ ?_
  · rw [cutNormNormalized_def]
    have h0 := cutNormBilin_nonneg W
    exact Real.iSup_le (fun φ ↦ Real.iSup_le (fun hφ ↦ Real.iSup_le (fun hφ_pos ↦
      Real.iSup_le (fun ψ ↦ Real.iSup_le (fun hψ ↦ Real.iSup_le (fun hψ_pos ↦
        heval_le φ hφ hφ_pos ψ hψ hψ_pos) h0) h0) h0) h0) h0) h0
  · refine cutNormBilin_le ?_ fun φ hφ hφ1 ψ hψ hψ1 ↦ ?_
    · rw [cutNormNormalized_def]
      exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
        Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
          mul_nonneg (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
            (inv_nonneg.mpr ENNReal.toReal_nonneg)) (abs_nonneg _)
    by_cases hint0 : ∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure = 0
    · rw [hint0, abs_zero, cutNormNormalized_def]
      exact Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
        Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
          mul_nonneg (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
            (inv_nonneg.mpr ENNReal.toReal_nonneg)) (abs_nonneg _)
    have hnorm_le_one : ∀ (w : ℝ → ℝ), Measurable w → (∀ x, |w x| ≤ 1) →
        eLpNorm w ⊤ unitMeasure ≤ 1 := fun w hw hw1 ↦ by
      rw [eLpNorm_exponent_top hw.aestronglyMeasurable]
      exact (eLpNormEssSup_le_of_ae_bound (.of_forall fun x ↦ by
        simpa only [Real.norm_eq_abs] using hw1 x)).trans_eq ENNReal.ofReal_one
    have hφ_ne0 : eLpNorm φ ⊤ unitMeasure ≠ 0 := by
      intro h0
      have hae0 : φ =ᵐ[unitMeasure] 0 := (eLpNorm_eq_zero_iff (by norm_num)).mp h0
      have hprod0 : (fun p : ℝ × ℝ ↦ W p.1 p.2 * φ p.1 * ψ p.2) =ᵐ[unitProdMeasure] 0 := by
        filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := unitMeasure)
          (ν := unitMeasure)).ae hae0] with p hp
        change φ p.1 = 0 at hp
        simp [hp]
      exact hint0 (by rw [integral_congr_ae hprod0]; simp)
    have hψ_ne0 : eLpNorm ψ ⊤ unitMeasure ≠ 0 := by
      intro h0
      have hae0 : ψ =ᵐ[unitMeasure] 0 := (eLpNorm_eq_zero_iff (by norm_num)).mp h0
      have hprod0 : (fun p : ℝ × ℝ ↦ W p.1 p.2 * φ p.1 * ψ p.2) =ᵐ[unitProdMeasure] 0 := by
        filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := unitMeasure)
          (ν := unitMeasure)).ae hae0] with p hp
        change ψ p.2 = 0 at hp
        simp [hp]
      exact hint0 (by rw [integral_congr_ae hprod0]; simp)
    have hφ_top := (hnorm_le_one φ hφ hφ1).trans_lt ENNReal.one_lt_top
    have hψ_top := (hnorm_le_one ψ hψ hψ1).trans_lt ENNReal.one_lt_top
    have hφ_pos : 0 < (eLpNorm φ ⊤ unitMeasure).toReal :=
      ENNReal.toReal_pos hφ_ne0 hφ_top.ne
    have hψ_pos : 0 < (eLpNorm ψ ⊤ unitMeasure).toReal :=
      ENNReal.toReal_pos hψ_ne0 hψ_top.ne
    have hφ_le1 : (eLpNorm φ ⊤ unitMeasure).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top (hnorm_le_one φ hφ hφ1)
    have hψ_le1 : (eLpNorm ψ ⊤ unitMeasure).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top (hnorm_le_one ψ hψ hψ1)
    have hscale : 1 ≤ (eLpNorm φ ⊤ unitMeasure).toReal⁻¹ * (eLpNorm ψ ⊤ unitMeasure).toReal⁻¹ := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ (eLpNorm φ ⊤ unitMeasure).toReal⁻¹ * (eLpNorm ψ ⊤ unitMeasure).toReal⁻¹ :=
            mul_le_mul ((one_le_inv₀ hφ_pos).mpr hφ_le1) ((one_le_inv₀ hψ_pos).mpr hψ_le1)
              zero_le_one (inv_pos.mpr hφ_pos).le
    have hterm_le : |∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure| ≤
        (eLpNorm φ ⊤ unitMeasure).toReal⁻¹ * (eLpNorm ψ ⊤ unitMeasure).toReal⁻¹ *
          |∫ p, W p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure| :=
      le_mul_of_one_le_left (abs_nonneg _) hscale
    refine hterm_le.trans ?_
    set M := cutNormBilin W
    have hb5 : ∀ φ' (hφ' : Measurable φ') (hφ'pos : 0 < (eLpNorm φ' ⊤ unitMeasure).toReal)
        ψ' (hψ' : Measurable ψ'),
        (⨆ (_ : 0 < (eLpNorm ψ' ⊤ unitMeasure).toReal),
          (eLpNorm φ' ⊤ unitMeasure).toReal⁻¹ * (eLpNorm ψ' ⊤ unitMeasure).toReal⁻¹ *
            |∫ p, W p.1 p.2 * φ' p.1 * ψ' p.2 ∂unitProdMeasure|) ≤ M :=
      fun _ hφ' hφ'pos _ hψ' ↦ Real.iSup_le (fun hψ'pos ↦
        heval_le _ hφ' hφ'pos _ hψ' hψ'pos) (cutNormBilin_nonneg W)
    have hb4 : ∀ φ' (hφ' : Measurable φ') (hφ'pos : 0 < (eLpNorm φ' ⊤ unitMeasure).toReal) ψ',
        (⨆ (_ : Measurable ψ') (_ : 0 < (eLpNorm ψ' ⊤ unitMeasure).toReal),
          (eLpNorm φ' ⊤ unitMeasure).toReal⁻¹ * (eLpNorm ψ' ⊤ unitMeasure).toReal⁻¹ *
            |∫ p, W p.1 p.2 * φ' p.1 * ψ' p.2 ∂unitProdMeasure|) ≤ M :=
      fun _ hφ' hφ'pos _ ↦ Real.iSup_le (fun hψ' ↦ hb5 _ hφ' hφ'pos _ hψ')
        (cutNormBilin_nonneg W)
    have hb3 : ∀ φ' (hφ' : Measurable φ') (hφ'pos : 0 < (eLpNorm φ' ⊤ unitMeasure).toReal),
        (⨆ (ψ' : ℝ → ℝ) (_ : Measurable ψ') (_ : 0 < (eLpNorm ψ' ⊤ unitMeasure).toReal),
          (eLpNorm φ' ⊤ unitMeasure).toReal⁻¹ * (eLpNorm ψ' ⊤ unitMeasure).toReal⁻¹ *
            |∫ p, W p.1 p.2 * φ' p.1 * ψ' p.2 ∂unitProdMeasure|) ≤ M :=
      fun _ hφ' hφ'pos ↦ Real.iSup_le (fun ψ' ↦ hb4 _ hφ' hφ'pos ψ') (cutNormBilin_nonneg W)
    have hb2 : ∀ φ' (hφ' : Measurable φ'),
        (⨆ (_ : 0 < (eLpNorm φ' ⊤ unitMeasure).toReal) (ψ' : ℝ → ℝ) (_ : Measurable ψ')
          (_ : 0 < (eLpNorm ψ' ⊤ unitMeasure).toReal),
          (eLpNorm φ' ⊤ unitMeasure).toReal⁻¹ * (eLpNorm ψ' ⊤ unitMeasure).toReal⁻¹ *
            |∫ p, W p.1 p.2 * φ' p.1 * ψ' p.2 ∂unitProdMeasure|) ≤ M :=
      fun _ hφ' ↦ Real.iSup_le (fun hφ'pos ↦ hb3 _ hφ' hφ'pos) (cutNormBilin_nonneg W)
    have hb1 : ∀ φ',
        (⨆ (_ : Measurable φ') (_ : 0 < (eLpNorm φ' ⊤ unitMeasure).toReal) (ψ' : ℝ → ℝ)
          (_ : Measurable ψ') (_ : 0 < (eLpNorm ψ' ⊤ unitMeasure).toReal),
          (eLpNorm φ' ⊤ unitMeasure).toReal⁻¹ * (eLpNorm ψ' ⊤ unitMeasure).toReal⁻¹ *
            |∫ p, W p.1 p.2 * φ' p.1 * ψ' p.2 ∂unitProdMeasure|) ≤ M :=
      fun _ ↦ Real.iSup_le (fun hφ' ↦ hb2 _ hφ') (cutNormBilin_nonneg W)
    rw [cutNormNormalized_def]
    refine le_ciSup_of_le (bddAbove_range_of_le hb1) φ ?_
    refine le_ciSup_of_le (bddAbove_range_of_le fun _ ↦ hb2 φ hφ) hφ ?_
    refine le_ciSup_of_le (bddAbove_range_of_le fun _ ↦ hb3 φ hφ hφ_pos) hφ_pos ?_
    refine le_ciSup_of_le (bddAbove_range_of_le fun ψ' ↦ hb4 φ hφ hφ_pos ψ') ψ ?_
    refine le_ciSup_of_le (bddAbove_range_of_le fun _ ↦ hb5 φ hφ hφ_pos ψ hψ) hψ ?_
    exact le_ciSup (bddAbove_range_of_le fun hψ'pos ↦ heval_le φ hφ hφ_pos ψ hψ hψ'pos) hψ_pos

/-- Cut-norm convergence of `SymmKernel ℝ unitMeasure` in `TendstoCutNorm` coincides with
convergence to `0` of `TauCeti.DenseGraphLimits.cutNorm unitMeasure (K_n - K)`. -/
theorem tendstoCutNorm_iff_cutNorm_zero
    {K_n : ℕ → TauCeti.DenseGraphLimits.SymmKernel ℝ unitMeasure}
    {K : TauCeti.DenseGraphLimits.SymmKernel ℝ unitMeasure} :
    TendstoCutNorm (fun n x y ↦ K_n n x y) (fun x y ↦ K x y) ↔
      Tendsto (fun n ↦ TauCeti.DenseGraphLimits.cutNorm unitMeasure (K_n n - K)) atTop (𝓝 0) := by
  have hsub : ∀ n, (fun x y ↦ K_n n x y - K x y) = fun x y ↦ (K_n n - K) x y := fun n ↦ rfl
  rw [tendstoCutNorm_iff]
  simp_rw [hsub, cutNormBilin_eq_cutNormSigned]
  constructor
  · intro h
    exact squeeze_zero (fun n ↦ TauCeti.DenseGraphLimits.cutNorm_nonneg unitMeasure (K_n n - K))
      (fun n ↦ TauCeti.DenseGraphLimits.cutNorm_le_cutNormSigned unitMeasure (K_n n - K)) h
  · intro h
    exact squeeze_zero
      (fun n ↦ TauCeti.DenseGraphLimits.cutNormSigned_nonneg unitMeasure (K_n n - K))
      (fun n ↦ TauCeti.DenseGraphLimits.cutNormSigned_le_four_mul_cutNorm unitMeasure (K_n n - K))
      (by simpa only [mul_zero] using h.const_mul 4)

/-- For any finite `n`-step graphon `stepGraphonFn n A`, the `L¹` norm and bilinear cut norm are
equivalent at fixed `n`: `∫ |stepGraphonFn n A| ≤ n * cutNormBilin (stepGraphonFn n A)`. -/
theorem integral_abs_stepGraphonFn_le {n : ℕ} (hn : 0 < n) (A : Fin n → Fin n → ℝ) :
    ∫ p, |stepGraphonFn n A p.1 p.2| ∂unitProdMeasure ≤
      (n : ℝ) * cutNormBilin (stepGraphonFn n A) := by
  classical
  have hint_abs : ∫ p, |stepGraphonFn n A p.1 p.2| ∂unitProdMeasure =
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, |A i j| := by
    have heq := integral_stepGraphonFn_mul_comp hn (fun i j ↦ |A i j|) (fun _ ↦ (1 : ℝ))
      (fun _ ↦ (1 : ℝ))
    have hkern : (fun p : ℝ × ℝ ↦ stepGraphonFn n (fun i j ↦ |A i j|) p.1 p.2 * 1) =ᵐ[
        unitProdMeasure] fun p ↦ |stepGraphonFn n A p.1 p.2| := by
      have hae : ∀ᵐ p : ℝ × ℝ ∂unitProdMeasure,
          p.1 ∈ unitOpenInterval ∧ p.2 ∈ unitOpenInterval :=
        ((Measure.quasiMeasurePreserving_fst (μ := unitMeasure) (ν := unitMeasure)).ae
          ae_mem_unitOpenInterval).and
          ((Measure.quasiMeasurePreserving_snd (μ := unitMeasure) (ν := unitMeasure)).ae
            ae_mem_unitOpenInterval)
      refine hae.mono fun p ⟨hp1, hp2⟩ ↦ ?_
      rw [← iUnion_stepInterval_eq_unitOpenInterval hn, Set.mem_iUnion] at hp1 hp2
      obtain ⟨i, hi⟩ := hp1
      obtain ⟨j, hj⟩ := hp2
      dsimp only
      rw [stepGraphonFn_apply_of_mem (fun i j ↦ |A i j|) hi hj, stepGraphonFn_apply_of_mem A hi hj,
        mul_one]
    rw [← integral_congr_ae hkern]
    simpa only [mul_one] using heq
  have hrow : ∀ i : Fin n,
      (1 / (n : ℝ) ^ 2) * ∑ j : Fin n, |A i j| ≤ cutNormBilin (stepGraphonFn n A) := by
    intro i
    let φ : ℝ → ℝ := (stepInterval n i).indicator fun _ ↦ (1 : ℝ)
    let ψ : ℝ → ℝ := fun y ↦ ∑ j : Fin n, (stepInterval n j).indicator
      (fun _ ↦ if 0 ≤ A i j then (1 : ℝ) else (-1 : ℝ)) y
    have hφ : Measurable φ := measurable_one.indicator (measurableSet_stepInterval n i)
    have hφ1 : ∀ x, |φ x| ≤ 1 := fun x ↦ by by_cases hx : x ∈ stepInterval n i <;> simp [φ, hx]
    have hψ : Measurable ψ := Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.indicator (measurableSet_stepInterval n j)
    have hψ1 : ∀ y, |ψ y| ≤ 1 := fun y ↦ by
      by_cases hy : ∃ j : Fin n, y ∈ stepInterval n j
      · obtain ⟨j, hj⟩ := hy
        have hψy : ψ y = if 0 ≤ A i j then (1 : ℝ) else (-1 : ℝ) := by
          dsimp only [ψ]
          rw [Finset.sum_eq_single j]
          · exact Set.indicator_of_mem hj _
          · intro k _ hkj
            exact Set.indicator_of_notMem
              (Set.disjoint_left.mp (pairwise_disjoint_stepInterval n hkj.symm) hj) _
          · intro hj'; exact absurd (Finset.mem_univ j) hj'
        rw [hψy]
        split_ifs <;> norm_num
      · push Not at hy
        have hψy : ψ y = 0 := Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hy j) _
        simp [hψy]
    have hint_row : ∫ p, stepGraphonFn n A p.1 p.2 * φ p.1 * ψ p.2 ∂unitProdMeasure =
        (1 / (n : ℝ) ^ 2) * ∑ j : Fin n, |A i j| := by
      have hae_part : ∀ᵐ p : ℝ × ℝ ∂unitProdMeasure,
          p.1 ∈ unitOpenInterval ∧ p.2 ∈ unitOpenInterval :=
        ((Measure.quasiMeasurePreserving_fst (μ := unitMeasure) (ν := unitMeasure)).ae
          ae_mem_unitOpenInterval).and
          ((Measure.quasiMeasurePreserving_snd (μ := unitMeasure) (ν := unitMeasure)).ae
            ae_mem_unitOpenInterval)
      let B : Fin n → Fin n → ℝ := fun r s ↦ if r = i then |A i s| else 0
      have hkern : (fun p : ℝ × ℝ ↦ stepGraphonFn n A p.1 p.2 * φ p.1 * ψ p.2) =ᵐ[unitProdMeasure]
          fun p ↦ stepGraphonFn n B p.1 p.2 * 1 := by
        refine hae_part.mono fun p ⟨hp1, hp2⟩ ↦ ?_
        rw [← iUnion_stepInterval_eq_unitOpenInterval hn, Set.mem_iUnion] at hp1 hp2
        obtain ⟨r, hr⟩ := hp1
        obtain ⟨s, hs⟩ := hp2
        dsimp only
        rw [stepGraphonFn_apply_of_mem A hr hs, stepGraphonFn_apply_of_mem B hr hs, mul_one]
        by_cases hri : r = i
        · subst hri
          have hφp : φ p.1 = 1 := Set.indicator_of_mem hr _
          have hψp : ψ p.2 = if 0 ≤ A r s then (1 : ℝ) else (-1 : ℝ) := by
            dsimp only [ψ]
            rw [Finset.sum_eq_single s]
            · exact Set.indicator_of_mem hs _
            · intro k _ hks
              exact Set.indicator_of_notMem
                (Set.disjoint_left.mp (pairwise_disjoint_stepInterval n hks.symm) hs) _
            · intro hs'; exact absurd (Finset.mem_univ s) hs'
          rw [hφp, hψp, mul_one]
          simp only [B, ↓reduceIte]
          split_ifs with ha
          · rw [mul_one, abs_of_nonneg ha]
          · rw [mul_neg_one, abs_of_neg (lt_of_not_ge ha)]
        · have hφp : φ p.1 = 0 := Set.indicator_of_notMem
            (Set.disjoint_left.mp (pairwise_disjoint_stepInterval n hri) hr) _
          simp [B, hri, hφp]
      rw [integral_congr_ae hkern]
      have hid := integral_stepGraphonFn_mul_comp hn B (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
      simp only [mul_one] at hid ⊢
      have hBsum : ∑ r : Fin n, ∑ s : Fin n, B r s = ∑ j : Fin n, |A i j| := by
        rw [Finset.sum_eq_single i]
        · simp [B]
        · intro r _ hri
          exact Finset.sum_eq_zero fun s _ ↦ by simp [B, hri]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rwa [hBsum] at hid
    have hle := abs_integral_mul_le_cutNormBilin (integrable_uncurry_stepGraphonFn n A)
      hφ hφ1 hψ hψ1
    rw [hint_row, abs_of_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))] at hle
    exact hle
  rw [hint_abs, Finset.mul_sum]
  calc ∑ i : Fin n, (1 / (n : ℝ) ^ 2) * ∑ j : Fin n, |A i j|
      ≤ ∑ _i : Fin n, cutNormBilin (stepGraphonFn n A) := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (n : ℝ) * cutNormBilin (stepGraphonFn n A) := by simp [nsmul_eq_mul]

end Papers.arxiv_2408_00422
