module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2404_03761.BestSTerm
public import Papers.arxiv_2404_03761.TanhEmulation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Tanh DNN Existence Theorems, Non-Monotone Obstruction, and Sharpness of the Algebraic Rate

Formalizes Theorem `thm:existence-holo` (Section 7.5) and the algebraic-rate sharpness remark
(Section 4.4) of Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
*Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks*
(`arXiv:2404.03761v1`).

## Main declarations

* **Tanh DNN existence theorem (`\label{thm:existence-holo}`, re-indexed `\cT_Θ` form)**:
  `exists_tanh_dnn_class_inHoloClass` for `b ∈ ℓ^p(ℕ)`.
* **Tanh DNN existence theorem (`\label{thm:existence-holo}`, literal `\cT_s` prefix form)**:
  `exists_tanh_dnn_class_prefix_inHoloClassMonotone` under `InMonotoneLp p b`.
* **Counterexample to literal `\cT_s` without monotonicity (`thm:existence-holo`)**:
  `exists_inLpSeq_prefix_continuous_counterexample`, `exists_inLpSeq_prefix_tanh_counterexample`.
* **Sharpness of the `s^{1/2 - 1/p}` algebraic rate (Section 4.4)**:
  `exists_inHoloClass_sharp_algebraic_rate`.

## Source correspondence

* `adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`):
  - Section 7.5 (`\label{thm:existence-holo}`): `exists_tanh_dnn_class_inHoloClass`,
    `exists_tanh_dnn_class_prefix_inHoloClassMonotone`,
    `exists_inLpSeq_prefix_continuous_counterexample`,
    `exists_inLpSeq_prefix_tanh_counterexample`.
  - Section 4.4 (Remark, Sharpness of the algebraic rate):
    `exists_inHoloClass_sharp_algebraic_rate`.

## Formalization notes

* Under general unstructured `b ∈ ℓ^p(ℕ)` (`b ≥ 0`), `thm:existence-holo` holds for a subset
  restriction `\cT_Θ` (`|Θ| ≤ s`) depending on `b, p, s`, while literal prefix restriction
  `\cT_s` fails (`exists_inLpSeq_prefix_tanh_counterexample`) unless `b ∈ ℓ^p_M(ℕ)`
  (`exists_tanh_dnn_class_prefix_inHoloClassMonotone`).
-/

public section

open Filter MeasureTheory NeuralNetwork Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2404_03761

/-! ### 1. Tanh DNN Existence Theorem (`\label{thm:existence-holo}`) -/

section DNNExistence

private lemma continuous_variableRestriction (Θ : Finset ℕ) :
    Continuous fun y : UnitCubeInf ↦ variableRestriction Θ (unitCubeToReal y) :=
  continuous_pi fun i ↦
    continuous_subtype_val.comp (continuous_apply (Θ.orderEmbOfFin rfl i))

private lemma continuous_variableRestrictionPrefix (s : ℕ) :
    Continuous fun y : UnitCubeInf ↦ variableRestrictionPrefix s (unitCubeToReal y) :=
  continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i.1)

private lemma two_div_log_two_le_three : 2 / Real.log 2 ≤ 3 := by
  have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  exact (div_le_iff₀ hlog2).mpr (by linarith [Real.log_two_gt_d9])

private lemma exists_tanh_dnn_class_of_lowerSet {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {b : ℕ → ℝ} {d : (ℕ →₀ ℕ) → ℝ} (hd_nn : ∀ ν, 0 ≤ d ν)
    (hd_sum : Summable fun ν ↦ (d ν) ^ p)
    (hd_maj : ∀ {f : UnitCubeInf → ℝ}, InHoloClass b f →
      ∀ ν : ℕ →₀ ℕ, legendreWeight ν * |legendreCoeff f ν| ≤ d ν)
    {s : ℕ} (hs : 1 ≤ s) {S : Finset (ℕ →₀ ℕ)} (hS_low : IsLowerSet (S : Set (ℕ →₀ ℕ)))
    (hS_card : S.card ≤ s)
    (hS_tail : ∀ {f : UnitCubeInf → ℝ}, InHoloClass b f →
      (∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) * (∑' ν : ℕ →₀ ℕ, (d ν) ^ p) ^ (1 / p))
    (Θ : Finset ℕ) (hsupp : ∀ ν ∈ S, ν.support ⊆ Θ) :
    let Dp := (∑' ν : ℕ →₀ ℕ, (d ν) ^ p) ^ (1 / p)
    let D1 := ∑' ν : ℕ →₀ ℕ, d ν
    ∃ 𝒩 : Set ANN, 𝒩.Nonempty ∧
      (∀ Φ₁ ∈ 𝒩, ∀ Φ₂ ∈ 𝒩, Φ₁.dims = Φ₂.dims) ∧
      (∀ Φ ∈ 𝒩, Φ.inDim = Θ.card ∧ Φ.outDim = 1 ∧
        (dnnWidth Φ : ℝ) ≤ 4 * (s : ℝ) ^ 2 ∧
        (dnnDepth Φ : ℝ) ≤ 3 * Real.log (s : ℝ)) ∧
      ∀ f : UnitCubeInf → ℝ, InHoloClass b f →
        ∃ Φ ∈ 𝒩, ∃ (hin : Φ.inDim = Θ.card) (hout : Φ.outDim = 1),
          l2BochnerNorm (fun y ↦
            f y - Φ.realizeAt Real.tanh hin hout
              (variableRestriction Θ (unitCubeToReal y)) 0) ≤
            (Dp + D1 + 1) * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) := by
  classical
  have hd_lp : InLpSeq p d := (inLpSeq_def p d).mpr (hd_sum.congr fun ν ↦ by
    rw [Real.norm_of_nonneg (hd_nn ν)])
  have hd_l1 : Summable d := (hd_lp.mono_exponent hp0 hp1.le).congr fun ν ↦ by
    rw [Real.norm_of_nonneg (hd_nn ν), Real.rpow_one]
  dsimp only
  set Dp : ℝ := (∑' ν : ℕ →₀ ℕ, (d ν) ^ p) ^ (1 / p)
  set D1 : ℝ := ∑' ν : ℕ →₀ ℕ, d ν
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set δ : ℝ := (1 / 2 : ℝ) * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p)
  have hδ : 0 < δ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hs_pos _)
  let e : Fin S.card ≃ S := S.equivFin.symm
  obtain ⟨Φ₀, hin₀, hout₀, herr₀, hw₀, hd₀⟩ :=
    exists_tanh_dnn_emulate_legendre S Θ hsupp e hδ
  let 𝒩 : Set ANN :=
    Set.range fun Z : Matrix (Fin S.card) (Fin 1) ℝ ↦ tanhLinearReadout Φ₀ hout₀ Z
  have h𝒩_ne : 𝒩.Nonempty := ⟨tanhLinearReadout Φ₀ hout₀ 0, 0, rfl⟩
  have h𝒩_dims : ∀ Φ₁ ∈ 𝒩, ∀ Φ₂ ∈ 𝒩, Φ₁.dims = Φ₂.dims := by
    rintro _ ⟨Z₁, rfl⟩ _ ⟨Z₂, rfl⟩
    simp only [tanhLinearReadout_def, ANN.dims_matrixANN_comp]
  have hmS_le : S.sup (fun ν ↦ ν.sum fun _ k ↦ k) ≤ s := by
    refine Finset.sup_le fun ν hν ↦ ?_
    exact multiIndexL1Norm_le_card_of_isLowerSet hS_low hν |>.trans hS_card
  have h𝒩_arch : ∀ Φ ∈ 𝒩, Φ.inDim = Θ.card ∧ Φ.outDim = 1 ∧
      (dnnWidth Φ : ℝ) ≤ 4 * (s : ℝ) ^ 2 ∧ (dnnDepth Φ : ℝ) ≤ 3 * Real.log (s : ℝ) := by
    rintro _ ⟨Z, rfl⟩
    refine ⟨(inDim_tanhLinearReadout Φ₀ hout₀ Z).trans hin₀,
      outDim_tanhLinearReadout Φ₀ hout₀ Z, ?_, ?_⟩
    · rw [dnnWidth_tanhLinearReadout]
      have hScard_R : (S.card : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hS_card
      have hmS_R : ((S.sup (fun ν ↦ ν.sum fun _ k ↦ k) : ℕ) : ℝ) ≤ (s : ℝ) :=
        Nat.cast_le.mpr hmS_le
      calc (dnnWidth Φ₀ : ℝ)
          ≤ 4 * (S.card : ℝ) * ((S.sup (fun ν ↦ ν.sum fun _ k ↦ k) : ℕ) : ℝ) := hw₀
        _ ≤ 4 * (s : ℝ) * (s : ℝ) := by gcongr
        _ = 4 * (s : ℝ) ^ 2 := by ring
    · rw [dnnDepth_tanhLinearReadout]
      set mS : ℕ := S.sup (fun ν ↦ ν.sum fun _ k ↦ k)
      have hlog_nn : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by exact_mod_cast hs)
      rcases Nat.eq_zero_or_pos mS with hm0 | hm_pos
      · have hd_le0 : (dnnDepth Φ₀ : ℝ) ≤ 0 := by simpa [hm0] using hd₀
        exact hd_le0.trans (mul_nonneg (by norm_num) hlog_nn)
      · have hm_R_pos : (0 : ℝ) < (mS : ℝ) := Nat.cast_pos.mpr hm_pos
        have hm_R_le : (mS : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hmS_le
        have hlogb_le : Real.logb 2 (mS : ℝ) ≤ Real.logb 2 (s : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) hm_R_pos hm_R_le
        have hlogb_eq : 2 * Real.logb 2 (s : ℝ) = (2 / Real.log 2) * Real.log (s : ℝ) := by
          rw [Real.logb]; ring
        calc (dnnDepth Φ₀ : ℝ) ≤ 2 * Real.logb 2 (mS : ℝ) := hd₀
          _ ≤ 2 * Real.logb 2 (s : ℝ) := by linarith
          _ = (2 / Real.log 2) * Real.log (s : ℝ) := hlogb_eq
          _ ≤ 3 * Real.log (s : ℝ) :=
            mul_le_mul_of_nonneg_right two_div_log_two_le_three hlog_nn
  refine ⟨𝒩, h𝒩_ne, h𝒩_dims, h𝒩_arch, fun f hf ↦ ?_⟩
  let Z : Matrix (Fin S.card) (Fin 1) ℝ := Matrix.of fun j _ ↦ legendreCoeff f (e j).1
  let Φ : ANN := tanhLinearReadout Φ₀ hout₀ Z
  have hin : Φ.inDim = Θ.card := (inDim_tanhLinearReadout Φ₀ hout₀ Z).trans hin₀
  have hout : Φ.outDim = 1 := outDim_tanhLinearReadout Φ₀ hout₀ Z
  refine ⟨Φ, ⟨Z, rfl⟩, hin, hout, ?_⟩
  have hf_cont : Continuous f := continuous_of_inHoloClass hf
  have hS_cont : Continuous (legendrePartialSum S (legendreCoeff f)) :=
    continuous_legendrePartialSum S (legendreCoeff f)
  have hΦ_cont : Continuous fun y : UnitCubeInf ↦
      Φ.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal y)) 0 :=
    (continuous_apply (0 : Fin 1)).comp
      ((Φ.continuous_realizeAt Real.continuous_tanh hin hout).comp
        (continuous_variableRestriction Θ))
  have hsplit : (fun y : UnitCubeInf ↦
        f y - Φ.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal y)) 0) =
      (fun y ↦ f y - legendrePartialSum S (legendreCoeff f) y) +
        (fun y ↦ legendrePartialSum S (legendreCoeff f) y -
          Φ.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal y)) 0) := by
    ext y; simp only [Pi.add_apply]; ring
  have htri := hsplit ▸ l2BochnerNorm_add_le_of_continuous
    (hf_cont.sub hS_cont) (hS_cont.sub hΦ_cont)
  have hpart1 :
      l2BochnerNorm (fun y ↦ f y - legendrePartialSum S (legendreCoeff f) y) ≤
        Dp * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) := by
    rw [l2BochnerNorm_def, l2BochnerNorm_sub_legendrePartialSum_sq_of_continuous hf_cont S,
      Real.sqrt_eq_rpow]
    have heq : (∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2) =
        ∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ (2 : ℝ) :=
      tsum_congr fun ν ↦ by split_ifs <;> [rfl; rw [Real.rpow_two]]
    rw [heq, mul_comm Dp]
    exact hS_tail hf
  have hpt : ∀ y : UnitCubeInf,
      |legendrePartialSum S (legendreCoeff f) y -
        Φ.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal y)) 0| ≤
        D1 * δ := fun y ↦ by
    have hread : Φ.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal y)) 0 =
        ∑ j : Fin S.card, legendreCoeff f (e j).1 *
          Φ₀.realizeAt Real.tanh hin₀ hout₀ (variableRestriction Θ (unitCubeToReal y)) j := by
      simpa [Φ, Z] using realizeAt_tanhLinearReadout Φ₀ hin₀ hout₀ Z Real.tanh
        (variableRestriction Θ (unitCubeToReal y)) 0
    have hsum : legendrePartialSum S (legendreCoeff f) y =
        ∑ j : Fin S.card, legendreCoeff f (e j).1 *
          legendreMulti (e j).1 (unitCubeToReal y) := by
      rw [legendrePartialSum_def, ← Finset.sum_coe_sort S]
      refine (Fintype.sum_equiv e _
        (fun x : S ↦ legendreMultiCube x.1 y • legendreCoeff f x.1) fun j ↦ by
          simp only [smul_eq_mul, legendreMultiCube_def, mul_comm]).symm
    have hcoeff_bd : ∑ j : Fin S.card, |legendreCoeff f (e j).1| ≤ D1 := by
      have hterm : ∀ j : Fin S.card, |legendreCoeff f (e j).1| ≤ d (e j).1 := fun j ↦
        (le_mul_of_one_le_left (abs_nonneg _) (one_le_legendreWeight _)).trans
          (hd_maj hf (e j).1)
      calc ∑ j : Fin S.card, |legendreCoeff f (e j).1|
          ≤ ∑ j : Fin S.card, d (e j).1 := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ∑ ν ∈ S, d ν := by
          rw [← Finset.sum_coe_sort S]
          exact Fintype.sum_equiv e (fun j ↦ d (e j).1) (fun x : S ↦ d x.1) fun _ ↦ rfl
        _ ≤ D1 := hd_l1.sum_le_tsum S fun ν _ ↦ hd_nn ν
    have hy_box : ∀ i, unitCubeToReal y i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ (y i).2
    rw [hread, hsum, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin S.card, (legendreCoeff f (e j).1 * legendreMulti (e j).1 (unitCubeToReal y) -
            legendreCoeff f (e j).1 *
              Φ₀.realizeAt Real.tanh hin₀ hout₀
                (variableRestriction Θ (unitCubeToReal y)) j)|
        ≤ ∑ j : Fin S.card, |legendreCoeff f (e j).1| *
            |legendreMulti (e j).1 (unitCubeToReal y) -
              Φ₀.realizeAt Real.tanh hin₀ hout₀
                (variableRestriction Θ (unitCubeToReal y)) j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← mul_sub, abs_mul]
      _ ≤ ∑ j : Fin S.card, |legendreCoeff f (e j).1| * δ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (herr₀ j (unitCubeToReal y) (hy_box)) (abs_nonneg _)
      _ = (∑ j : Fin S.card, |legendreCoeff f (e j).1|) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ D1 * δ := mul_le_mul_of_nonneg_right hcoeff_bd hδ.le
  have hD1_nn : 0 ≤ D1 := tsum_nonneg hd_nn
  have hpart2 :
      l2BochnerNorm (fun y ↦ legendrePartialSum S (legendreCoeff f) y -
        Φ.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal y)) 0) ≤
        D1 * δ :=
    l2BochnerNorm_le_of_norm_le (mul_nonneg hD1_nn hδ.le) fun y ↦ by
      rw [Real.norm_eq_abs]; exact hpt y
  have hδ_le : D1 * δ ≤ D1 * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) := by
    dsimp [δ]
    have hpow_nn : 0 ≤ (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) := Real.rpow_nonneg hs_pos.le _
    nlinarith
  have h1_nn : 0 ≤ (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) := Real.rpow_nonneg hs_pos.le _
  calc l2BochnerNorm (fun y ↦
        f y - Φ.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal y)) 0)
      ≤ l2BochnerNorm (f - legendrePartialSum S (legendreCoeff f)) +
          l2BochnerNorm (legendrePartialSum S (legendreCoeff f) - fun y ↦
            Φ.realizeAt Real.tanh hin hout (variableRestriction Θ (unitCubeToReal y)) 0) :=
        htri
    _ ≤ Dp * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) + D1 * δ := add_le_add hpart1 hpart2
    _ ≤ Dp * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) + D1 * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) :=
        add_le_add le_rfl hδ_le
    _ ≤ (Dp + D1 + 1) * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) := by linarith

/-- **Existence theorem for tanh DNNs on `(b, 1)`-holomorphic functions
(`\label{thm:existence-holo}`, re-indexed `\cT_Θ` form)**: there exist universal constants
`c₁, c₂ > 0` such that for every `0 < p < 1` and `b ∈ ℓ^p(ℕ)` (`b ≥ 0`), there exists `C > 0`
depending only on `b` and `p` such that for every `s ≥ 1`, there exist a coordinate subset
`Θ : Finset ℕ` (`Θ.card ≤ s`) and a nonempty fixed-architecture tanh DNN class `𝒩 : Set ANN`
of networks `ℝ^{|Θ|} → ℝ` satisfying `dnnWidth Φ ≤ c₁ s^2` and `dnnDepth Φ ≤ c₂ log s`, such
that every `f ∈ InHoloClass b` is approximated in `L^2_ϱ(U)` to within `C s^{1/2 - 1/p}` by some
`Φ ∘ T_Θ` (`Φ ∈ 𝒩`). -/
theorem exists_tanh_dnn_class_inHoloClass :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {p : ℝ}, 0 < p → p < 1 → ∀ {b : ℕ → ℝ}, (∀ j, 0 ≤ b j) → InLpSeq p b →
        ∃ C : ℝ, 0 < C ∧ ∀ {s : ℕ}, 1 ≤ s →
          ∃ (Θ : Finset ℕ) (𝒩 : Set ANN), Θ.card ≤ s ∧ 𝒩.Nonempty ∧
            (∀ Φ₁ ∈ 𝒩, ∀ Φ₂ ∈ 𝒩, Φ₁.dims = Φ₂.dims) ∧
            (∀ Φ ∈ 𝒩, Φ.inDim = Θ.card ∧ Φ.outDim = 1 ∧
              (dnnWidth Φ : ℝ) ≤ c₁ * (s : ℝ) ^ 2 ∧
              (dnnDepth Φ : ℝ) ≤ c₂ * Real.log (s : ℝ)) ∧
            ∀ f : UnitCubeInf → ℝ, InHoloClass b f →
              ∃ Φ ∈ 𝒩, ∃ (hin : Φ.inDim = Θ.card) (hout : Φ.outDim = 1),
                l2BochnerNorm (fun y ↦
                  f y - Φ.realizeAt Real.tanh hin hout
                    (variableRestriction Θ (unitCubeToReal y)) 0) ≤
                  C * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) := by
  classical
  refine ⟨4, 3, by norm_num, by norm_num, fun {p} hp0 hp1 {b} hb hb_lp ↦ ?_⟩
  obtain ⟨d, hd_nn, hd_anti, hd_sum, hd_maj⟩ :=
    exists_antitone_majorant_legendreCoeff hp0 hp1 hb hb_lp
  have hd_lp : InLpSeq p d := (inLpSeq_def p d).mpr (hd_sum.congr fun ν ↦ by
    rw [Real.norm_of_nonneg (hd_nn ν)])
  have hd_l1 : Summable d := (hd_lp.mono_exponent hp0 hp1.le).congr fun ν ↦ by
    rw [Real.norm_of_nonneg (hd_nn ν), Real.rpow_one]
  let Dp : ℝ := (∑' ν : ℕ →₀ ℕ, (d ν) ^ p) ^ (1 / p)
  let D1 : ℝ := ∑' ν : ℕ →₀ ℕ, d ν
  have hDp_nn : 0 ≤ Dp := Real.rpow_nonneg (tsum_nonneg fun ν ↦ Real.rpow_nonneg (hd_nn ν) _) _
  have hD1_nn : 0 ≤ D1 := tsum_nonneg hd_nn
  refine ⟨Dp + D1 + 1, by linarith, fun {s} hs ↦ ?_⟩
  obtain ⟨S, hS_low, hS_card, htail⟩ :=
    exists_lowerSet_stechkin_of_majorant (V := ℝ) (q := 2) hd_nn hd_anti hp0 (by linarith)
      hd_sum hs
  let Θ : Finset ℕ := S.biUnion Finsupp.support
  have hsupp : ∀ ν ∈ S, ν.support ⊆ Θ := fun ν hν ↦ Finset.subset_biUnion_of_mem _ hν
  have hΘ_card : Θ.card ≤ s := by
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp [Θ]
    · obtain ⟨ν₀, hν₀⟩ := hSne
      have h0 : (0 : ℕ →₀ ℕ) ∈ S := zero_mem_of_isLowerSet hS_low hν₀
      have hsub : insert (0 : ℕ →₀ ℕ) (Θ.image (fun j ↦ Finsupp.single j 1)) ⊆ S := by
        intro μ hμ
        rcases Finset.mem_insert.mp hμ with rfl | himg
        · exact h0
        · rcases Finset.mem_image.mp himg with ⟨j, hj, rfl⟩
          rcases Finset.mem_biUnion.mp hj with ⟨ν, hν, hjν⟩
          have hj_pos : 1 ≤ ν j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero
            (Finsupp.mem_support_iff.mp hjν))
          exact hS_low (fun i ↦ by
            by_cases hi : i = j
            · subst hi; simpa using hj_pos
            · simp [Ne.symm hi]) hν
      have h0_notin : (0 : ℕ →₀ ℕ) ∉ Θ.image (fun j ↦ Finsupp.single j 1) := by
        simp only [Finset.mem_image, Finsupp.single_eq_zero]
        rintro ⟨j, _, h1⟩; exact Nat.one_ne_zero h1
      have hcard_eq : (insert (0 : ℕ →₀ ℕ) (Θ.image (fun j ↦ Finsupp.single j 1))).card =
          Θ.card + 1 := by
        rw [Finset.card_insert_of_notMem h0_notin,
          Finset.card_image_of_injective _ (Finsupp.single_left_injective Nat.one_ne_zero)]
      have hle := Finset.card_le_card hsub
      omega
  have hS_tail : ∀ {f : UnitCubeInf → ℝ}, InHoloClass b f →
      (∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) * Dp := fun {f} hf ↦
    htail (legendreCoeff f) fun ν ↦
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_legendreWeight ν)).trans (hd_maj hf ν).2
  obtain ⟨𝒩, h𝒩_ne, h𝒩_dims, h𝒩_arch, h𝒩_approx⟩ :=
    exists_tanh_dnn_class_of_lowerSet hp0 hp1 hd_nn hd_sum
      (fun {f} hf ν ↦ by simpa only [Real.norm_eq_abs] using (hd_maj hf ν).2)
      hs hS_low hS_card hS_tail Θ hsupp
  exact ⟨Θ, 𝒩, hΘ_card, h𝒩_ne, h𝒩_dims, h𝒩_arch, h𝒩_approx⟩

/-- **Existence theorem for tanh DNNs on monotone `(b, 1)`-holomorphic functions
(`\label{thm:existence-holo}`, literal `\cT_s` prefix form)**: when `b ∈ ℓ^p_M(ℕ)` (`0 < p < 1`,
`b ≥ 0`), the variable restriction in Theorem `thm:existence-holo` reduces to the literal prefix
operator `T_s = variableRestrictionPrefix s`. -/
theorem exists_tanh_dnn_class_prefix_inHoloClassMonotone :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ {p : ℝ}, 0 < p → p < 1 → ∀ {b : ℕ → ℝ}, (∀ j, 0 ≤ b j) → InMonotoneLp p b →
        ∃ C : ℝ, 0 < C ∧ ∀ {s : ℕ}, 1 ≤ s →
          ∃ 𝒩 : Set ANN, 𝒩.Nonempty ∧
            (∀ Φ₁ ∈ 𝒩, ∀ Φ₂ ∈ 𝒩, Φ₁.dims = Φ₂.dims) ∧
            (∀ Φ ∈ 𝒩, Φ.inDim = s ∧ Φ.outDim = 1 ∧
              (dnnWidth Φ : ℝ) ≤ c₁ * (s : ℝ) ^ 2 ∧
              (dnnDepth Φ : ℝ) ≤ c₂ * Real.log (s : ℝ)) ∧
            ∀ f : UnitCubeInf → ℝ, InHoloClass b f →
              ∃ Φ ∈ 𝒩, ∃ (hin : Φ.inDim = s) (hout : Φ.outDim = 1),
                l2BochnerNorm (fun y ↦
                  f y - Φ.realizeAt Real.tanh hin hout
                    (variableRestrictionPrefix s (unitCubeToReal y)) 0) ≤
                  C * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) := by
  classical
  refine ⟨4, 3, by norm_num, by norm_num, fun {p} hp0 hp1 {b} hb hb_mon ↦ ?_⟩
  obtain ⟨d, hd_nn, hd_anti, hd_coord, hd_sum, hd_maj⟩ :=
    exists_anchored_majorant_legendreCoeff hp0 hp1 hb hb_mon
  have hd_lp : InLpSeq p d := (inLpSeq_def p d).mpr (hd_sum.congr fun ν ↦ by
    rw [Real.norm_of_nonneg (hd_nn ν)])
  have hd_l1 : Summable d := (hd_lp.mono_exponent hp0 hp1.le).congr fun ν ↦ by
    rw [Real.norm_of_nonneg (hd_nn ν), Real.rpow_one]
  let Dp : ℝ := (∑' ν : ℕ →₀ ℕ, (d ν) ^ p) ^ (1 / p)
  let D1 : ℝ := ∑' ν : ℕ →₀ ℕ, d ν
  have hDp_nn : 0 ≤ Dp := Real.rpow_nonneg (tsum_nonneg fun ν ↦ Real.rpow_nonneg (hd_nn ν) _) _
  have hD1_nn : 0 ≤ D1 := tsum_nonneg hd_nn
  refine ⟨Dp + D1 + 1, by linarith, fun {s} hs ↦ ?_⟩
  obtain ⟨S, hS_anch, hS_card, htail⟩ :=
    exists_anchoredSet_stechkin_of_majorant (V := ℝ) (q := 2) hd_nn hd_anti hd_coord hp0
      (by linarith) hd_sum hs
  let Θ : Finset ℕ := Finset.range s
  have hsupp : ∀ ν ∈ S, ν.support ⊆ Θ := fun ν hν ↦
    (support_subset_range_pred_of_isAnchoredSet hS_anch hS_card hν).trans
      (Finset.range_mono (Nat.sub_le s 1))
  have hS_tail : ∀ {f : UnitCubeInf → ℝ}, InHoloClass b f →
      (∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        (s : ℝ) ^ (1 / (2 : ℝ) - 1 / p) * Dp := fun {f} hf ↦
    htail (legendreCoeff f) fun ν ↦
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_legendreWeight ν)).trans (hd_maj hf ν).2
  obtain ⟨𝒩, h𝒩_ne, h𝒩_dims, h𝒩_arch, h𝒩_approx⟩ :=
    exists_tanh_dnn_class_of_lowerSet hp0 hp1 hd_nn hd_sum
      (fun {f} hf ν ↦ by simpa only [Real.norm_eq_abs] using (hd_maj hf ν).2)
      hs hS_anch.1 hS_card hS_tail Θ hsupp
  refine ⟨𝒩, h𝒩_ne, h𝒩_dims, fun Φ hΦ ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h𝒩_arch Φ hΦ
    exact ⟨h1.trans (Finset.card_range s), h2, h3, h4⟩
  · obtain ⟨Φ, hΦ, hin, hout, hbd⟩ := h𝒩_approx f hf
    have hin' : Φ.inDim = s := hin.trans (Finset.card_range s)
    refine ⟨Φ, hΦ, hin', hout, ?_⟩
    have heq : (fun y : UnitCubeInf ↦
        f y - Φ.realizeAt Real.tanh hin' hout
          (variableRestrictionPrefix s (unitCubeToReal y)) 0) =
        fun y : UnitCubeInf ↦
          f y - Φ.realizeAt Real.tanh hin hout
            (variableRestriction Θ (unitCubeToReal y)) 0 := by
      ext y; congr 1; dsimp only [Θ]
      simp only [ANN.realizeAt_apply, variableRestriction_range, castVec_castVec]
    exact heq ▸ hbd

end DNNExistence

/-! ### 2. Counterexample to Literal `\cT_s` Under Unstructured `b ∈ ℓ^p(ℕ)` -/

section PrefixCounterexample

private lemma inHoloClass_coord_mul {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) {j₀ : ℕ} (hj₀ : 0 < b j₀) :
    InHoloClass b (fun y : UnitCubeInf ↦ (b j₀ / (b j₀ + 1)) * (y j₀ : ℝ)) := by
  rw [inHoloClass_real_iff]
  let c : ℝ := b j₀ / (b j₀ + 1)
  have hc_pos : 0 < c := div_pos hj₀ (by linarith)
  let F : (ℕ → ℂ) → ℂ := fun z ↦ (c : ℂ) * z j₀
  refine ⟨Set.univ, F, isLInfOpen_univ, Set.subset_univ _, fun z _ j ↦ ?_,
    fun _ _ _ ↦ (continuous_const.mul (continuous_apply j₀)).continuousOn,
    fun y ↦ by simp [F, c], fun z hz ↦ ?_⟩
  · by_cases hj : j = j₀
    · subst hj; simpa [F] using (differentiableAt_id.const_mul (c : ℂ))
    · rw [show (fun w : ℂ ↦ F (Function.update z j w)) = fun _ ↦ F z from
        funext fun w ↦ by dsimp [F]; rw [Function.update_of_ne (Ne.symm hj)]]
      exact differentiableAt_const _
  · rcases mem_bernsteinRegion_iff.mp hz with ⟨ρ, hρ, hsum, hle, hzρ⟩
    have hterm := (hsum.le_tsum j₀ fun j _ ↦ mul_nonneg (bernsteinExcess_nonneg (hρ j))
      (hb j)).trans hle
    have ha_le : Complex.bernsteinSemiMajor (ρ j₀) ≤ 1 + 1 / b j₀ := by
      have := (le_div_iff₀ hj₀).mpr hterm; rw [bernsteinExcess_def] at this; linarith
    have hz_norm := (norm_le_bernsteinSemiMajor_of_mem_closedBernsteinEllipse (hρ j₀)
      (mem_closedBernsteinPolyellipse_iff.mp hzρ j₀)).trans ha_le
    calc ‖F z‖ = c * ‖z j₀‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      _ ≤ c * (1 + 1 / b j₀) := mul_le_mul_of_nonneg_left hz_norm hc_pos.le
      _ = 1 := by dsimp [c]; field_simp [hj₀.ne']

private def negIcc (x : Set.Icc (-1 : ℝ) 1) : Set.Icc (-1 : ℝ) 1 :=
  ⟨-(x : ℝ), by linarith [x.2.2], by linarith [x.2.1]⟩

private lemma measurable_negIcc : Measurable negIcc :=
  (continuous_neg.comp continuous_subtype_val).subtype_mk _ |>.measurable

private lemma uniformIntervalMeasure_map_negIcc :
    uniformIntervalMeasure.map negIcc = uniformIntervalMeasure := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_negIcc hs, uniformIntervalMeasure_def, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul,
    (MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet).comap_apply,
    (MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet).comap_apply]
  congr 1
  have himg : Subtype.val '' (negIcc ⁻¹' s) = Neg.neg ⁻¹' (Subtype.val '' s) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨negIcc y, hy, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      refine ⟨negIcc y, ?_, ?_⟩
      · have hinv : negIcc (negIcc y) = y := by ext; simp [negIcc]
        rwa [hinv]
      · simp [negIcc, hyx]
  rw [himg]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
    ((MeasurableEmbedding.subtype_coe isClosed_Icc.measurableSet).measurableSet_image.mpr
      hs).nullMeasurableSet

private lemma uniformCubeMeasure_map_flip (j₀ : ℕ) :
    uniformCubeMeasure.map
      (fun (y : UnitCubeInf) i ↦ if i = j₀ then negIcc (y i) else y i) =
      uniformCubeMeasure := by
  let f : ℕ → Set.Icc (-1 : ℝ) 1 → Set.Icc (-1 : ℝ) 1 := fun i x ↦
    if i = j₀ then negIcc x else x
  have hf : ∀ i, Measurable (f i) := fun i ↦ by
    dsimp [f]; split_ifs
    · exact measurable_negIcc
    · exact measurable_id
  rw [uniformCubeMeasure_def]
  refine (Measure.infinitePi_map_pi (μ := fun _ ↦ uniformIntervalMeasure) hf).trans ?_
  refine congrArg Measure.infinitePi (funext fun i ↦ ?_)
  dsimp [f]; split_ifs
  · exact uniformIntervalMeasure_map_negIcc
  · exact Measure.map_id

private lemma summable_inv_add_one_sq_local :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-2 : ℝ)) := by
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (2 : ℝ)))).congr fun j ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity), ← one_div]

/-- **Counterexample to literal prefix `\cT_s` for arbitrary continuous maps when `b ∈ ℓ^p(ℕ)`
is not monotone (`\label{thm:existence-holo}`)**: for `p = 1/2`, there exists `b ≥ 0` in
`ℓ^{1/2}(ℕ)` such that no constant `C > 0` yields the `C s^{1/2 - 1/p}` rate when restricting to
the first `s` coordinates, even over ALL continuous functions `g : (Fin s → ℝ) → ℝ`. -/
theorem exists_inLpSeq_prefix_continuous_counterexample :
    ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ InLpSeq (1 / 2) b ∧
      ∀ C : ℝ, 0 < C → ∃ s : ℕ, 1 ≤ s ∧ ∃ f : UnitCubeInf → ℝ, InHoloClass b f ∧
        ∀ g : (Fin s → ℝ) → ℝ, Continuous g →
          C * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / (1 / 2 : ℝ)) <
            l2BochnerNorm (fun y ↦
              f y - g (variableRestrictionPrefix s (unitCubeToReal y))) := by
  classical
  let b : ℕ → ℝ := fun j ↦
    if ∃ k : ℕ, j = 2 ^ k + 1 then ((Nat.log 2 (j - 1) : ℝ) + 1) ^ (-4 : ℝ) else 0
  have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ by
    dsimp [b]; split_ifs <;> positivity
  have hb_at : ∀ k : ℕ, b (2 ^ k + 1) = ((k : ℝ) + 1) ^ (-4 : ℝ) := fun k ↦ by
    dsimp [b]; rw [ite_eq_left ⟨k, rfl⟩, Nat.log_pow (by norm_num) k]
  have hb_lp : InLpSeq (1 / 2) b := by
    rw [inLpSeq_def]
    refine summable_of_sum_le (fun j ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (c := ∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 : ℝ)) fun S ↦ ?_
    let S' := S.filter (fun j ↦ ∃ k : ℕ, j = 2 ^ k + 1)
    have hS_eq : ∑ j ∈ S, ‖b j‖ ^ (1 / 2 : ℝ) = ∑ j ∈ S', ‖b j‖ ^ (1 / 2 : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [b]; split_ifs <;> simp
    have hinj : Set.InjOn (fun j : ℕ ↦ Nat.log 2 (j - 1)) (S' : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq
      obtain ⟨k₁, rfl⟩ := (Finset.mem_filter.mp hj₁).2
      obtain ⟨k₂, rfl⟩ := (Finset.mem_filter.mp hj₂).2
      simp only [Nat.add_sub_cancel, Nat.log_pow (by norm_num : 1 < 2)] at heq
      rw [heq]
    have hterm : ∀ j ∈ S', ‖b j‖ ^ (1 / 2 : ℝ) = ((Nat.log 2 (j - 1) : ℝ) + 1) ^ (-2 : ℝ) := by
      intro j hj
      obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hj).2
      rw [hb_at k, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), Nat.add_sub_cancel, Nat.log_pow (by norm_num : 1 < 2)]
      norm_num
    rw [hS_eq, Finset.sum_congr rfl hterm,
      ← Finset.sum_image (f := fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-2 : ℝ)) hinj]
    exact summable_inv_add_one_sq_local.sum_le_tsum _ fun k _ ↦ Real.rpow_nonneg (by positivity) _
  refine ⟨b, hb_nn, hb_lp, fun C hC ↦ ?_⟩
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 4 / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    have h4 := tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1 : ℝ) < 2)
    have h4_shift := (tendsto_add_atTop_iff_nat 1).mpr h4
    have hrew : (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 4 / (2 : ℝ) ^ k) =
        fun k : ℕ ↦ 2 * (((k + 1 : ℕ) : ℝ) ^ 4 / (2 : ℝ) ^ (k + 1)) := by
      ext k; push_cast; rw [pow_succ]; ring
    simpa [hrew] using h4_shift.const_mul 2
  set ε : ℝ := 1 / (2 * C * Real.sqrt 3 + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  let s : ℕ := 2 ^ k
  have hs : 1 ≤ s := Nat.one_le_pow k 2 (by norm_num)
  let j₀ : ℕ := 2 ^ k + 1
  have hj₀_pos : 0 < b j₀ := by rw [hb_at k]; positivity
  let c : ℝ := b j₀ / (b j₀ + 1)
  have hc_pos : 0 < c := div_pos hj₀_pos (by linarith)
  let f : UnitCubeInf → ℝ := fun y ↦ c * (y j₀ : ℝ)
  have hf_hol : InHoloClass b f := inHoloClass_coord_mul hb_nn hj₀_pos
  have hf_cont : Continuous f :=
    continuous_const.mul (continuous_subtype_val.comp (continuous_apply j₀))
  refine ⟨s, hs, f, hf_hol, fun g hg ↦ ?_⟩
  let h : UnitCubeInf → ℝ := fun y ↦ f y - g (variableRestrictionPrefix s (unitCubeToReal y))
  have hh_cont : Continuous h :=
    hf_cont.sub (hg.comp (continuous_variableRestrictionPrefix s))
  let flip : UnitCubeInf → UnitCubeInf :=
    fun y i ↦ if i = j₀ then negIcc (y i) else y i
  have hflip_cont : Continuous flip := continuous_pi fun i ↦ by
    by_cases hi : i = j₀
    · subst hi; simp only [flip, ↓reduceIte]
      exact (continuous_neg.comp (continuous_subtype_val.comp (continuous_apply _))).subtype_mk _
    · simp only [flip, hi, ↓reduceIte]; exact continuous_apply i
  have hflip_map : uniformCubeMeasure.map flip = uniformCubeMeasure :=
    uniformCubeMeasure_map_flip j₀
  have hh_sq_cont : Continuous fun y : UnitCubeInf ↦ (h y) ^ 2 := hh_cont.pow 2
  have hint_flip : ∫ y, (h (flip y)) ^ 2 ∂uniformCubeMeasure =
      ∫ y, (h y) ^ 2 ∂uniformCubeMeasure := by
    have hm := integral_map hflip_cont.measurable.aemeasurable
      (by rw [hflip_map]; exact hh_sq_cont.aestronglyMeasurable)
    rw [hflip_map] at hm
    exact hm.symm
  have hpref_flip : ∀ y : UnitCubeInf,
      variableRestrictionPrefix s (unitCubeToReal (flip y)) =
        variableRestrictionPrefix s (unitCubeToReal y) := fun y ↦ by
    ext i
    have hi_ne : (i : ℕ) ≠ j₀ := by have := i.isLt; dsimp [s, j₀] at this ⊢; omega
    simp [variableRestrictionPrefix_apply, unitCubeToReal_apply, flip, hi_ne]
  have hf_flip : ∀ y : UnitCubeInf, f (flip y) = -f y := fun y ↦ by
    simp [f, flip, negIcc]
  have hpt_sum : ∀ y : UnitCubeInf, 2 * (f y) ^ 2 ≤ (h y) ^ 2 + (h (flip y)) ^ 2 := fun y ↦ by
    dsimp [h]; rw [hpref_flip y, hf_flip y]
    nlinarith [sq_nonneg (g (variableRestrictionPrefix s (unitCubeToReal y)))]
  have hint_f2 : Integrable (fun y : UnitCubeInf ↦ 2 * (f y) ^ 2) uniformCubeMeasure :=
    MemLp.integrable le_rfl (MemLp.of_bound
      ((continuous_const.mul (hf_cont.pow 2)).aestronglyMeasurable)
      (2 * c ^ 2) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have hy_bd : (y j₀ : ℝ) ^ 2 ≤ 1 := by
          nlinarith [(y j₀).2.1, (y j₀).2.2]
        calc 2 * (c * (y j₀ : ℝ)) ^ 2 = 2 * c ^ 2 * (y j₀ : ℝ) ^ 2 := by ring
          _ ≤ 2 * c ^ 2 * 1 := by gcongr
          _ = 2 * c ^ 2 := mul_one _))
  have hint_h2 : Integrable (fun y : UnitCubeInf ↦ (h y) ^ 2) uniformCubeMeasure := by
    obtain ⟨M, hM⟩ := (isCompact_range hh_sq_cont.norm).bddAbove
    exact (MemLp.of_bound hh_sq_cont.aestronglyMeasurable M
      (Eventually.of_forall fun y ↦ hM ⟨y, rfl⟩)).integrable le_rfl
  have hint_hflip2 : Integrable (fun y : UnitCubeInf ↦ (h (flip y)) ^ 2) uniformCubeMeasure := by
    obtain ⟨M, hM⟩ := (isCompact_range (hh_sq_cont.comp hflip_cont).norm).bddAbove
    exact (MemLp.of_bound (hh_sq_cont.comp hflip_cont).aestronglyMeasurable M
      (Eventually.of_forall fun y ↦ hM ⟨y, rfl⟩)).integrable le_rfl
  have h2int_le : 2 * ∫ y, (f y) ^ 2 ∂uniformCubeMeasure ≤
      2 * ∫ y, (h y) ^ 2 ∂uniformCubeMeasure := by
    calc 2 * ∫ y, (f y) ^ 2 ∂uniformCubeMeasure
        = ∫ y, 2 * (f y) ^ 2 ∂uniformCubeMeasure := (integral_const_mul 2 _).symm
      _ ≤ ∫ y, ((h y) ^ 2 + (h (flip y)) ^ 2) ∂uniformCubeMeasure :=
          integral_mono hint_f2 (hint_h2.add hint_hflip2) hpt_sum
      _ = (∫ y, (h y) ^ 2 ∂uniformCubeMeasure) +
            ∫ y, (h (flip y)) ^ 2 ∂uniformCubeMeasure := integral_add hint_h2 hint_hflip2
      _ = 2 * ∫ y, (h y) ^ 2 ∂uniformCubeMeasure := by rw [hint_flip]; ring
  have hf_int : ∫ y, (f y) ^ 2 ∂uniformCubeMeasure = (c / Real.sqrt 3) ^ 2 := by
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hrew : (fun y : UnitCubeInf ↦ (f y) ^ 2) =
        fun y ↦ (c / Real.sqrt 3) ^ 2 *
          (legendreMultiCube (Finsupp.single j₀ 1) y *
            legendreMultiCube (Finsupp.single j₀ 1) y) := by
      ext y; simp only [f, legendreMultiCube_single, legendre1D_one]
      field_simp [hsq3]
    rw [hrew, integral_const_mul, integral_legendreMultiCube_mul, ite_eq_left rfl, mul_one]
  have hnorm_ge : c / Real.sqrt 3 ≤ l2BochnerNorm h := by
    rw [l2BochnerNorm_def]
    have h1 : (c / Real.sqrt 3) ^ 2 ≤ ∫ y, (h y) ^ 2 ∂uniformCubeMeasure := by
      linarith [hf_int, h2int_le]
    simpa [Real.sqrt_sq (by positivity : 0 ≤ c / Real.sqrt 3)] using Real.sqrt_le_sqrt h1
  have hb_le1 : b j₀ ≤ 1 := by
    rw [hb_at k]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hc_ge : b j₀ / 2 ≤ c := by
    dsimp [c]; exact div_le_div_of_nonneg_left hj₀_pos.le (by linarith) (by linarith)
  have hpow_le : (s : ℝ) ^ (1 / (2 : ℝ) - 1 / (1 / 2 : ℝ)) ≤ 1 / (s : ℝ) := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    rw [show (1 / (2 : ℝ) - 1 / (1 / 2 : ℝ) : ℝ) = -3 / 2 by norm_num,
      show (1 / (s : ℝ)) = (s : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div]]
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
  have hk_bd : ((k : ℝ) + 1) ^ 4 / (2 : ℝ) ^ k < 1 / (2 * C * Real.sqrt 3) :=
    hk.trans (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have hk_mul : C * 2 * Real.sqrt 3 * ((k : ℝ) + 1) ^ 4 < (2 : ℝ) ^ k := by
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hden_pos : (0 : ℝ) < 2 * C * Real.sqrt 3 := by positivity
    rw [div_lt_div_iff₀ h2k_pos hden_pos] at hk_bd
    linarith
  have hstrict : C * (1 / (s : ℝ)) < b j₀ / (2 * Real.sqrt 3) := by
    rw [hb_at k]
    have h4 : (((k : ℝ) + 1) ^ (-4 : ℝ)) = 1 / ((k : ℝ) + 1) ^ 4 := by
      rw [Real.rpow_neg (by positivity), ← one_div]; norm_cast
    rw [h4]
    have hs_eq : (s : ℝ) = (2 : ℝ) ^ k := by dsimp [s]; push_cast; rfl
    rw [hs_eq]
    have hden1 : 0 < ((k : ℝ) + 1) ^ 4 := by positivity
    have hden2 : 0 < 2 * Real.sqrt 3 := by positivity
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [mul_one_div, div_div, div_lt_div_iff₀ h2k_pos (mul_pos hden1 hden2)]
    linarith
  have hC_lt : C * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / (1 / 2 : ℝ)) < c / Real.sqrt 3 := by
    calc C * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / (1 / 2 : ℝ))
        ≤ C * (1 / (s : ℝ)) := mul_le_mul_of_nonneg_left hpow_le hC.le
      _ < b j₀ / (2 * Real.sqrt 3) := hstrict
      _ ≤ c / Real.sqrt 3 := by
          rw [show b j₀ / (2 * Real.sqrt 3) = (b j₀ / 2) / Real.sqrt 3 by ring]
          exact div_le_div_of_nonneg_right hc_ge (Real.sqrt_nonneg 3)
  exact hC_lt.trans_le hnorm_ge

/-- **Counterexample to literal prefix `\cT_s` for tanh DNNs when `b ∈ ℓ^p(ℕ)` is not monotone
(`\label{thm:existence-holo}`)**: for `p = 1/2`, there exists `b ≥ 0` in `ℓ^{1/2}(ℕ)` such that
no constant `C > 0` yields `‖f - Φ ∘ T_s‖_{L^2_ϱ(U)} ≤ C s^{1/2 - 1/p}` over tanh DNNs
`Φ : ℝ^s → ℝ`, refuting the literal `\cT_s` wording of Theorem `thm:existence-holo` without
monotonicity. -/
theorem exists_inLpSeq_prefix_tanh_counterexample :
    ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧ InLpSeq (1 / 2) b ∧
      ∀ C : ℝ, 0 < C → ∃ s : ℕ, 1 ≤ s ∧ ∃ f : UnitCubeInf → ℝ, InHoloClass b f ∧
        ∀ (Φ : ANN) (hin : Φ.inDim = s) (hout : Φ.outDim = 1),
          C * (s : ℝ) ^ (1 / (2 : ℝ) - 1 / (1 / 2 : ℝ)) <
            l2BochnerNorm (fun y ↦
              f y - Φ.realizeAt Real.tanh hin hout
                (variableRestrictionPrefix s (unitCubeToReal y)) 0) := by
  obtain ⟨b, hb_nn, hb_lp, hcont⟩ := exists_inLpSeq_prefix_continuous_counterexample
  refine ⟨b, hb_nn, hb_lp, fun C hC ↦ ?_⟩
  obtain ⟨s, hs, f, hf_hol, hfail⟩ := hcont C hC
  refine ⟨s, hs, f, hf_hol, fun Φ hin hout ↦ ?_⟩
  exact hfail (fun x ↦ Φ.realizeAt Real.tanh hin hout x 0)
    ((continuous_apply (0 : Fin 1)).comp (Φ.continuous_realizeAt Real.continuous_tanh hin hout))

end PrefixCounterexample

/-! ### 3. Sharpness of the Algebraic Rate (`s^{1/2 - 1/p}`, Section 4.4) -/

section AlgebraicRateSharpness

private lemma summable_dyadic_rpow_le {p : ℝ} (hp0 : 0 < p) :
    let b₀ : ℕ → ℝ := fun j ↦
      (2 : ℝ) ^ (-(Nat.log 2 (j + 1) : ℝ) / p) *
        ((Nat.log 2 (j + 1) : ℝ) + 1) ^ (-(2 : ℝ) / p)
    Summable (fun j ↦ (b₀ j) ^ p) ∧ ∑' j, (b₀ j) ^ p ≤ 2 := by
  classical
  intro b₀
  have hpow_eq : ∀ j : ℕ, (b₀ j) ^ p =
      (2 : ℝ) ^ (-(Nat.log 2 (j + 1) : ℝ)) *
        ((Nat.log 2 (j + 1) : ℝ) + 1) ^ (-2 : ℝ) := fun j ↦ by
    dsimp [b₀]
    rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul (by positivity),
      div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hp0.ne']
  have htsum_k : ∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 : ℝ) ≤ 2 := by
    have htail : ∀ N : ℕ, 1 ≤ N →
        ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-2 : ℝ) ≤ 2 - 1 / (N : ℝ) := by
      intro N hN; induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ N hN ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ]
        have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hstep : ((N : ℝ) + 1) ^ (-2 : ℝ) ≤ 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) := by
          rw [Real.rpow_neg hN1.le, ← one_div,
            show ((N : ℝ) + 1) ^ (2 : ℝ) = ((N : ℝ) + 1) ^ 2 by norm_cast,
            show 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) = 1 / ((N : ℝ) * ((N : ℝ) + 1)) from by
              field_simp; ring]
          exact div_le_div_of_nonneg_left zero_le_one (mul_pos hN0 hN1) (by nlinarith)
        linarith
    refine summable_inv_add_one_sq_local.tsum_le_of_sum_le fun s ↦ ?_
    have hs_le : ∑ k ∈ s, ((k : ℝ) + 1) ^ (-2 : ℝ) ≤
        ∑ k ∈ Finset.range (s.sup id + 1), ((k : ℝ) + 1) ^ (-2 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
        fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _
    have hdiv0 : (0 : ℝ) ≤ 1 / ((s.sup id + 1 : ℕ) : ℝ) := by positivity
    exact hs_le.trans ((htail (s.sup id + 1) (Nat.succ_pos _)).trans (by linarith))
  have hfin_le : ∀ S : Finset ℕ, ∑ j ∈ S, (b₀ j) ^ p ≤ 2 := fun S ↦ by
    let K : ℕ := S.sup (fun j ↦ Nat.log 2 (j + 1)) + 1
    let B : ℕ → Finset ℕ := fun k ↦
      (Finset.range (2 ^ (k + 1))).filter (fun j ↦ Nat.log 2 (j + 1) = k)
    have hS_sub : S ⊆ (Finset.range K).biUnion B := fun j hj ↦ by
      refine Finset.mem_biUnion.mpr ⟨Nat.log 2 (j + 1),
        Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Finset.le_sup (f := fun i ↦ Nat.log 2 (i + 1)) hj)),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, rfl⟩⟩
      exact Nat.lt_of_succ_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (j + 1))
    have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) B := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂
      exact hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
    have hB_card : ∀ k : ℕ, (B k).card ≤ 2 ^ k := fun k ↦ by
      have hcard_ico : (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k := by
        rw [Nat.card_Ico, pow_succ, mul_two, Nat.add_sub_cancel]
      rw [← hcard_ico]
      refine Finset.card_le_card_of_injOn (fun j ↦ j + 1) (fun j hj ↦ ?_)
        fun _ _ _ _ h ↦ Nat.succ.inj h
      have hlog : Nat.log 2 (j + 1) = k := (Finset.mem_filter.mp hj).2
      refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
      · simpa [hlog] using Nat.pow_log_le_self 2 (Nat.succ_ne_zero j)
      · simpa [hlog] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (j + 1)
    have hb_nn : ∀ j, 0 ≤ (b₀ j) ^ p := fun j ↦ Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (by positivity) _)) _
    have hblock : ∀ k : ℕ, ∑ j ∈ B k, (b₀ j) ^ p ≤ ((k : ℝ) + 1) ^ (-2 : ℝ) := fun k ↦ by
      have hterm_eq : ∀ j ∈ B k, (b₀ j) ^ p =
          (2 : ℝ) ^ (-(k : ℝ)) * ((k : ℝ) + 1) ^ (-2 : ℝ) := fun j hj ↦ by
        rw [hpow_eq j, (Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
      have hcard_R : ((B k).card : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hB_card k
      have h2k_eq : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ)) = 1 := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add zero_lt_two, add_neg_cancel,
          Real.rpow_zero]
      calc ((B k).card : ℝ) * ((2 : ℝ) ^ (-(k : ℝ)) * ((k : ℝ) + 1) ^ (-2 : ℝ))
          ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (-(k : ℝ)) * ((k : ℝ) + 1) ^ (-2 : ℝ)) := by gcongr
        _ = ((k : ℝ) + 1) ^ (-2 : ℝ) := by rw [← mul_assoc, h2k_eq, one_mul]
    calc ∑ j ∈ S, (b₀ j) ^ p
        ≤ ∑ j ∈ (Finset.range K).biUnion B, (b₀ j) ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun j _ _ ↦ hb_nn j
      _ = ∑ k ∈ Finset.range K, ∑ j ∈ B k, (b₀ j) ^ p := Finset.sum_biUnion hdisj
      _ ≤ ∑ k ∈ Finset.range K, ((k : ℝ) + 1) ^ (-2 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ hblock k
      _ ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ (-2 : ℝ) :=
          summable_inv_add_one_sq_local.sum_le_tsum _ fun k _ ↦ Real.rpow_nonneg (by positivity) _
      _ ≤ 2 := htsum_k
  have hsum : Summable fun j ↦ (b₀ j) ^ p :=
    summable_of_sum_le (fun j ↦ Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (by positivity) _)) _)
      hfin_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_le⟩

private lemma inHoloClass_series_linear {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hb_sum : Summable b) :
    let B1 : ℝ := ∑' j : ℕ, b j
    let κ : ℝ := 1 / (2 * (B1 + 2))
    InHoloClass b (fun y : UnitCubeInf ↦ ∑' j : ℕ, (κ * b j) * (y j : ℝ)) := by
  intro B1 κ
  have hB1_nn : 0 ≤ B1 := tsum_nonneg hb
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  rw [inHoloClass_real_iff]
  let O : Set (ℕ → ℂ) := {z | Summable (fun j ↦ b j * ‖z j‖) ∧ κ * ∑' j, b j * ‖z j‖ < 1}
  let F : (ℕ → ℂ) → ℂ := fun z ↦ ∑' j : ℕ, ((κ * b j : ℝ) : ℂ) * z j
  have hO_open : IsLInfOpen O := by
    intro z₀ ⟨hz₀_sum, hz₀_lt⟩
    let S₀ : ℝ := ∑' j, b j * ‖z₀ j‖
    let ε : ℝ := 1 - κ * S₀
    have hε_pos : 0 < ε := sub_pos.mpr hz₀_lt
    let δ : ℝ := ε / (2 * κ * (B1 + 1))
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun w hw ↦ ?_⟩
    have hw_le : ∀ j, b j * ‖w j‖ ≤ b j * ‖z₀ j‖ + δ * b j := fun j ↦ by
      have htri : ‖w j‖ ≤ ‖z₀ j‖ + δ := by
        calc ‖w j‖ = ‖z₀ j + (w j - z₀ j)‖ := by ring_nf
          _ ≤ ‖z₀ j‖ + ‖w j - z₀ j‖ := norm_add_le _ _
          _ ≤ ‖z₀ j‖ + δ := add_le_add le_rfl (hw j).le
      calc b j * ‖w j‖ ≤ b j * (‖z₀ j‖ + δ) := mul_le_mul_of_nonneg_left htri (hb j)
        _ = b j * ‖z₀ j‖ + δ * b j := by ring
    have hw_sum : Summable (fun j ↦ b j * ‖w j‖) :=
      (hz₀_sum.add (hb_sum.mul_left δ)).of_nonneg_of_le
        (fun j ↦ mul_nonneg (hb j) (norm_nonneg _)) hw_le
    have htsum_w : ∑' j, b j * ‖w j‖ ≤ S₀ + δ * B1 :=
      (hw_sum.tsum_le_tsum hw_le (hz₀_sum.add (hb_sum.mul_left δ))).trans_eq
        (by rw [hz₀_sum.tsum_add (hb_sum.mul_left δ), tsum_mul_left])
    refine ⟨hw_sum, ?_⟩
    have hκ_mul : κ * (δ * B1) ≤ ε / 2 := by
      dsimp [δ]
      have hdiv : B1 / (B1 + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc κ * (ε / (2 * κ * (B1 + 1)) * B1)
          = (ε / 2) * (B1 / (B1 + 1)) := by field_simp [hκ_pos.ne']
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = ε / 2 := mul_one _
    calc κ * ∑' j, b j * ‖w j‖ ≤ κ * (S₀ + δ * B1) := mul_le_mul_of_nonneg_left htsum_w hκ_pos.le
      _ = κ * S₀ + κ * (δ * B1) := by ring
      _ ≤ κ * S₀ + ε / 2 := by linarith
      _ < 1 := by dsimp [ε]; linarith
  have hmem_R : ∀ z ∈ bernsteinRegion b 1,
      Summable (fun j ↦ b j * ‖z j‖) ∧ ∑' j, b j * ‖z j‖ ≤ B1 + 1 := fun z hz ↦ by
    rcases mem_bernsteinRegion_iff.mp hz with ⟨ρ, hρ, hsum_ex, hle_ex, hzρ⟩
    have hle : ∀ j, b j * ‖z j‖ ≤ b j + bernsteinExcess (ρ j) * b j := fun j ↦ by
      have hz_bd : ‖z j‖ ≤ 1 + bernsteinExcess (ρ j) := by
        have h1 := norm_le_bernsteinSemiMajor_of_mem_closedBernsteinEllipse (hρ j)
          (mem_closedBernsteinPolyellipse_iff.mp hzρ j)
        rw [bernsteinExcess_def]
        linarith
      calc b j * ‖z j‖ ≤ b j * (1 + bernsteinExcess (ρ j)) :=
            mul_le_mul_of_nonneg_left hz_bd (hb j)
        _ = b j + bernsteinExcess (ρ j) * b j := by ring
    have hz_sum : Summable (fun j ↦ b j * ‖z j‖) :=
      (hb_sum.add hsum_ex).of_nonneg_of_le (fun j ↦ mul_nonneg (hb j) (norm_nonneg _)) hle
    have hz_tsum : ∑' j, b j * ‖z j‖ ≤ B1 + 1 :=
      (hz_sum.tsum_le_tsum hle (hb_sum.add hsum_ex)).trans
        (by rw [hb_sum.tsum_add hsum_ex]; exact add_le_add le_rfl hle_ex)
    exact ⟨hz_sum, hz_tsum⟩
  have hRO : bernsteinRegion b 1 ⊆ O := fun z hz ↦ by
    obtain ⟨hz_sum, hz_le⟩ := hmem_R z hz
    refine ⟨hz_sum, ?_⟩
    calc κ * ∑' j, b j * ‖z j‖ ≤ κ * (B1 + 1) := mul_le_mul_of_nonneg_left hz_le hκ_pos.le
      _ = (B1 + 1) / (2 * (B1 + 2)) := by dsimp [κ]; ring
      _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hhol : IsCoordHolomorphicOn O F := fun z hz j ↦ by
    have hz_sum_c : Summable (fun k ↦ ((κ * b k : ℝ) : ℂ) * z k) := by
      refine Summable.of_norm_bounded (hz.1.mul_left κ) fun k ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hκ_pos.le (hb k))]
      ring_nf; exact le_rfl
    let tail : ℕ → ℂ := fun k ↦ if k = j then 0 else ((κ * b k : ℝ) : ℂ) * z k
    have htail_sum : Summable tail :=
      hz_sum_c.norm.of_norm_bounded fun k ↦ by
        by_cases hk : k = j
        · simp only [tail, hk, ↓reduceIte, norm_zero]; exact norm_nonneg _
        · simp [tail, hk]
    have hF_eq : (fun w : ℂ ↦ F (Function.update z j w)) =
        fun w : ℂ ↦ ((κ * b j : ℝ) : ℂ) * w + ∑' k, tail k := by
      ext w
      dsimp [F]
      have hhead : Summable (fun k : ℕ ↦ if k = j then ((κ * b j : ℝ) : ℂ) * w else 0) :=
        summable_of_ne_finset_zero (s := {j}) fun k hk ↦ by
          rw [Finset.mem_singleton] at hk; simp [hk]
      have hterm : (fun k ↦ ((κ * b k : ℝ) : ℂ) * Function.update z j w k) =
          (fun k ↦ (if k = j then ((κ * b j : ℝ) : ℂ) * w else 0) + tail k) := by
        ext k; by_cases hkj : k = j <;> simp [tail, hkj]
      rw [hterm, hhead.tsum_add htail_sum, tsum_ite_eq]
    rw [hF_eq]
    exact (differentiableAt_id.const_mul _).add_const _
  have hcont : ∀ S : ℕ → Set ℂ, (∀ j, IsCompact (S j)) →
      Set.univ.pi S ⊆ bernsteinRegion b 1 → ContinuousOn F (Set.univ.pi S) := by
    intro S hS hSR
    by_cases hne : (Set.univ.pi S).Nonempty
    · have hS_ne : ∀ j, (S j).Nonempty := fun j ↦
        ⟨hne.some j, hne.some_mem j (Set.mem_univ j)⟩
      choose z_max hz_mem hz_max using fun j ↦
        (hS j).exists_isMaxOn (hS_ne j) continuous_norm.continuousOn
      have hz_mem_pi : z_max ∈ Set.univ.pi S := fun j _ ↦ hz_mem j
      obtain ⟨hz_sum, _⟩ := hmem_R z_max (hSR hz_mem_pi)
      refine continuousOn_tsum (fun j ↦ (continuous_const.mul (continuous_apply j)).continuousOn)
        (hz_sum.mul_left κ) fun j z hz ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hκ_pos.le (hb j)),
        mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hz_max j (hz j (Set.mem_univ j))) (hb j)) hκ_pos.le
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact continuousOn_empty F
  have hext : ∀ y : UnitCubeInf,
      F (unitCubeToComplex y) = ((∑' j : ℕ, (κ * b j) * (y j : ℝ) : ℝ) : ℂ) := fun y ↦ by
    dsimp [F]
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun j ↦ ?_
    simp [mul_assoc]
  have hbdd : ∀ z ∈ bernsteinRegion b 1, ‖F z‖ ≤ 1 := fun z hz ↦ by
    obtain ⟨hz_sum, hz_le⟩ := hmem_R z hz
    have hnorm_sum : Summable (fun j ↦ ‖((κ * b j : ℝ) : ℂ) * z j‖) :=
      (hz_sum.mul_left κ).congr fun j ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hκ_pos.le (hb j))]
        ring
    calc ‖F z‖ ≤ ∑' j, ‖((κ * b j : ℝ) : ℂ) * z j‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ = κ * ∑' j, b j * ‖z j‖ := by
          rw [← tsum_mul_left]
          refine tsum_congr fun j ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hκ_pos.le (hb j))]
          ring
      _ ≤ κ * (B1 + 1) := mul_le_mul_of_nonneg_left hz_le hκ_pos.le
      _ = (B1 + 1) / (2 * (B1 + 2)) := by dsimp [κ]; ring
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  exact ⟨O, F, hO_open, hRO, hhol, hcont, hext, hbdd⟩

/-- **Sharpness of the algebraic rate `s^{1/2 - 1/p}` (Section 4.4 Remark)**: for every
`0 < p < 1`, there exist `b ∈ ℓ^p_M(ℕ)` (`b ≥ 0`, `‖b‖_{p,M} ≤ 1`) and `f ∈ InHoloClass b` such
that for every `0 < r < p`, `M : ℝ`, and `N : ℕ`, there exists `s ≥ N` with
`M < s^{1/r - 1/2} * bestSTermError s 2 (legendreCoeff f)`. -/
theorem exists_inHoloClass_sharp_algebraic_rate {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (b : ℕ → ℝ) (f : UnitCubeInf → ℝ),
      (∀ j, 0 ≤ b j) ∧ InMonotoneLp p b ∧ monotoneLpNorm p b ≤ 1 ∧
      InLpSeq p b ∧ InHoloClass b f ∧
      ∀ {r : ℝ}, 0 < r → r < p → ∀ (M : ℝ) (N : ℕ),
        ∃ s : ℕ, N ≤ s ∧
          M < (s : ℝ) ^ (1 / r - 1 / 2) * bestSTermError s 2 (legendreCoeff f) := by
  let b₀ : ℕ → ℝ := fun j ↦
    (2 : ℝ) ^ (-(Nat.log 2 (j + 1) : ℝ) / p) *
      ((Nat.log 2 (j + 1) : ℝ) + 1) ^ (-(2 : ℝ) / p)
  let c₀ : ℝ := (2 : ℝ) ^ (-1 / p)
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos zero_lt_two _
  let b : ℕ → ℝ := fun j ↦ c₀ * b₀ j
  have hb₀_nn : ∀ j, 0 ≤ b₀ j := fun j ↦
    mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (by positivity) _)
  have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ mul_nonneg hc₀_pos.le (hb₀_nn j)
  have hb₀_anti : Antitone b₀ := fun i j hij ↦ by
    have hlog : Nat.log 2 (i + 1) ≤ Nat.log 2 (j + 1) := Nat.log_mono_right (Nat.succ_le_succ hij)
    have hlogR : (Nat.log 2 (i + 1) : ℝ) ≤ (Nat.log 2 (j + 1) : ℝ) := Nat.cast_le.mpr hlog
    have h1 : (2 : ℝ) ^ (-(Nat.log 2 (j + 1) : ℝ) / p) ≤
        (2 : ℝ) ^ (-(Nat.log 2 (i + 1) : ℝ) / p) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right hlogR hp0.le)
    have h2 : ((Nat.log 2 (j + 1) : ℝ) + 1) ^ (-(2 : ℝ) / p) ≤
        ((Nat.log 2 (i + 1) : ℝ) + 1) ^ (-(2 : ℝ) / p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp0.le)
    exact mul_le_mul h1 h2 (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg zero_le_two _)
  have hb_anti : Antitone b := fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hb₀_anti hij) hc₀_pos.le
  obtain ⟨hb₀_sum, hb₀_le2⟩ := summable_dyadic_rpow_le hp0
  have hb_pow_eq : ∀ j : ℕ, (b j) ^ p = (1 / 2 : ℝ) * (b₀ j) ^ p := fun j ↦ by
    dsimp [b]
    rw [Real.mul_rpow hc₀_pos.le (hb₀_nn j),
      show c₀ ^ p = 1 / 2 by dsimp [c₀]; rw [← Real.rpow_mul zero_le_two, neg_div, neg_mul,
        one_div_mul_cancel hp0.ne', Real.rpow_neg_one, one_div]]
  have hb_lp : InLpSeq p b := by
    rw [inLpSeq_def]
    exact (hb₀_sum.mul_left (1 / 2 : ℝ)).congr fun j ↦ by
      rw [Real.norm_of_nonneg (hb_nn j), hb_pow_eq j]
  have hb_mon : InMonotoneLp p b := inMonotoneLp_of_antitone hb_nn hb_anti hb_lp
  have hb_norm : monotoneLpNorm p b ≤ 1 := by
    rw [monotoneLpNorm_eq_lpNorm_of_antitone hb_nn hb_anti, lpNorm_def]
    refine Real.rpow_le_one (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ?_
      (one_div_nonneg.mpr hp0.le)
    have hrew : (fun j ↦ ‖b j‖ ^ p) = fun j ↦ (1 / 2 : ℝ) * (b₀ j) ^ p := funext fun j ↦ by
      rw [Real.norm_of_nonneg (hb_nn j), hb_pow_eq j]
    rw [hrew, tsum_mul_left]
    linarith
  have hb_l1 : Summable b := (hb_lp.mono_exponent hp0 hp1.le).congr fun j ↦ by
    rw [Real.norm_of_nonneg (hb_nn j), Real.rpow_one]
  let B1 : ℝ := ∑' j : ℕ, b j
  have hB1_nn : 0 ≤ B1 := tsum_nonneg hb_nn
  let κ : ℝ := 1 / (2 * (B1 + 2))
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  let f : UnitCubeInf → ℝ := fun y ↦ ∑' j : ℕ, (κ * b j) * (y j : ℝ)
  have hf_hol : InHoloClass b f := inHoloClass_series_linear hb_nn hb_l1
  have hf_cont : Continuous f := continuous_of_inHoloClass hf_hol
  have hf_coeff : ∀ j₀ : ℕ, legendreCoeff f (Finsupp.single j₀ 1) = (κ * b j₀) / Real.sqrt 3 :=
    fun j₀ ↦ by
      rw [legendreCoeff_def]
      let F : ℕ → UnitCubeInf → ℝ := fun j y ↦
        legendreMultiCube (Finsupp.single j₀ 1) y * ((κ * b j) * (y j : ℝ))
      have hF_int : ∀ j, Integrable (F j) uniformCubeMeasure := fun j ↦
        MemLp.integrable le_rfl (MemLp.of_bound
          (((continuous_legendreMultiCube (Finsupp.single j₀ 1)).mul
            (continuous_const.mul (continuous_subtype_val.comp
              (continuous_apply j)))).aestronglyMeasurable)
          (legendreWeight (Finsupp.single j₀ 1) * (κ * b j))
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (mul_nonneg hκ_pos.le (hb_nn j))]
            have hy1 : |(y j : ℝ)| ≤ 1 := abs_le.mpr (y j).2
            calc |legendreMultiCube (Finsupp.single j₀ 1) y| * (κ * b j * |(y j : ℝ)|)
                ≤ legendreWeight (Finsupp.single j₀ 1) * (κ * b j * 1) :=
                  mul_le_mul (abs_legendreMultiCube_le _ y)
                    (mul_le_mul_of_nonneg_left hy1 (mul_nonneg hκ_pos.le (hb_nn j)))
                    (mul_nonneg (mul_nonneg hκ_pos.le (hb_nn j)) (abs_nonneg _))
                    (legendreWeight_pos _).le
              _ = legendreWeight (Finsupp.single j₀ 1) * (κ * b j) := by ring))
      have hF_sum : Summable fun j ↦ ∫ y, ‖F j y‖ ∂uniformCubeMeasure := by
        refine (hb_l1.mul_left (Real.sqrt 3 * κ)).of_nonneg_of_le
          (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun j ↦ ?_
        have hbd : ∀ y : UnitCubeInf, ‖F j y‖ ≤ Real.sqrt 3 * κ * b j := fun y ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (mul_nonneg hκ_pos.le (hb_nn j))]
          have h1 : |legendreMultiCube (Finsupp.single j₀ 1) y| ≤ Real.sqrt 3 := by
            simpa [show (2 : ℝ) + 1 = 3 by norm_num] using
              abs_legendreMultiCube_le (Finsupp.single j₀ 1) y
          have h2 : |(y j : ℝ)| ≤ 1 := abs_le.mpr (y j).2
          calc |legendreMultiCube (Finsupp.single j₀ 1) y| * (κ * b j * |(y j : ℝ)|)
              ≤ Real.sqrt 3 * (κ * b j * 1) := mul_le_mul h1
                (mul_le_mul_of_nonneg_left h2 (mul_nonneg hκ_pos.le (hb_nn j)))
                (by positivity) (Real.sqrt_nonneg 3)
            _ = Real.sqrt 3 * κ * b j := by ring
        calc ∫ y, ‖F j y‖ ∂uniformCubeMeasure
            ≤ ∫ _ : UnitCubeInf, Real.sqrt 3 * κ * b j ∂uniformCubeMeasure :=
              integral_mono (hF_int j).norm (integrable_const _) hbd
          _ = Real.sqrt 3 * κ * b j := by simp [mul_assoc]
      have htsum_eq : (fun y : UnitCubeInf ↦ legendreMultiCube (Finsupp.single j₀ 1) y • f y) =
          fun y ↦ ∑' j, F j y := by
        ext y
        have hysum : Summable fun j : ℕ ↦ (κ * b j) * (y j : ℝ) :=
          (hb_l1.mul_left κ).of_norm_bounded fun j ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hκ_pos.le (hb_nn j))]
            exact mul_le_of_le_one_right (mul_nonneg hκ_pos.le (hb_nn j)) (abs_le.mpr (y j).2)
        simpa [smul_eq_mul, f, F] using (hysum.tsum_mul_left _).symm
      rw [htsum_eq, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
      have hterm_int : ∀ j : ℕ, ∫ y, F j y ∂uniformCubeMeasure =
          if j = j₀ then (κ * b j₀) / Real.sqrt 3 else 0 := fun j ↦ by
        have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hrew : F j = fun y ↦ ((κ * b j) / Real.sqrt 3) *
            (legendreMultiCube (Finsupp.single j₀ 1) y *
              legendreMultiCube (Finsupp.single j 1) y) := by
          ext y; simp only [F, legendreMultiCube_single, legendre1D_one]
          field_simp [hsq3]
        rw [hrew, integral_const_mul, integral_legendreMultiCube_mul]
        by_cases hj : j = j₀
        · subst hj; simp
        · have hne : Finsupp.single j₀ 1 ≠ Finsupp.single j 1 := fun h ↦
            hj (Finsupp.single_left_injective Nat.one_ne_zero h).symm
          simp [hj, hne]
      simp_rw [hterm_int, tsum_ite_eq]
  have hbest_ge : ∀ s : ℕ,
      Real.sqrt (s : ℝ) * (κ * b (2 * s) / Real.sqrt 3) ≤
        bestSTermError s 2 (legendreCoeff f) := fun s ↦ by
    rw [bestSTermError_two_eq_inf_l2_of_continuous hf_cont s]
    have hB_ne : {r : ℝ | ∃ S : Finset (ℕ →₀ ℕ), S.card ≤ s ∧
        r = l2BochnerNorm (fun y ↦ f y - legendrePartialSum S (legendreCoeff f) y)}.Nonempty :=
      ⟨_, ∅, Nat.zero_le s, rfl⟩
    refine le_csInf hB_ne ?_
    rintro r ⟨S, hS_card, rfl⟩
    rw [l2BochnerNorm_def, l2BochnerNorm_sub_legendrePartialSum_sq_of_continuous hf_cont S]
    let T : Finset (ℕ →₀ ℕ) := (Finset.range (2 * s)).image (fun j ↦ Finsupp.single j 1)
    have hT_card : T.card = 2 * s := by
      rw [Finset.card_image_of_injective _ (Finsupp.single_left_injective Nat.one_ne_zero),
        Finset.card_range]
    have hdiff_card : s ≤ (T \ S).card := by
      have h1 := Finset.card_sdiff_add_card_inter T S
      have h2 : (T ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have hsum_all : Summable fun ν : ℕ →₀ ℕ ↦
        if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2 :=
      (summable_norm_sq_legendreCoeff_of_continuous hf_cont).of_nonneg_of_le
        (fun ν ↦ by split_ifs <;> positivity)
        (fun ν ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
    have htail_ge : (s : ℝ) * (κ * b (2 * s) / Real.sqrt 3) ^ 2 ≤
        ∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2 := by
      have hterm_ge : ∀ ν ∈ T \ S,
          (κ * b (2 * s) / Real.sqrt 3) ^ 2 ≤
            if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2 := fun ν hν ↦ by
        rw [Finset.mem_sdiff] at hν
        rcases Finset.mem_image.mp hν.1 with ⟨j, hj, rfl⟩
        rw [ite_eq_right hν.2, Real.norm_eq_abs, sq_abs, hf_coeff j]
        have hle_j : κ * b (2 * s) / Real.sqrt 3 ≤ κ * b j / Real.sqrt 3 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hb_anti (Finset.mem_range.mp hj).le) hκ_pos.le)
            (Real.sqrt_nonneg 3)
        exact pow_le_pow_left₀ (by positivity) hle_j 2
      calc (s : ℝ) * (κ * b (2 * s) / Real.sqrt 3) ^ 2
          ≤ ((T \ S).card : ℝ) * (κ * b (2 * s) / Real.sqrt 3) ^ 2 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdiff_card) (sq_nonneg _)
        _ = ∑ _ν ∈ T \ S, (κ * b (2 * s) / Real.sqrt 3) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ ν ∈ T \ S, (if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2) :=
            Finset.sum_le_sum hterm_ge
        _ ≤ ∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2 :=
            hsum_all.sum_le_tsum (T \ S) fun ν _ ↦ by split_ifs <;> positivity
    calc Real.sqrt (s : ℝ) * (κ * b (2 * s) / Real.sqrt 3)
        = Real.sqrt ((s : ℝ) * (κ * b (2 * s) / Real.sqrt 3) ^ 2) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg s),
            Real.sqrt_sq (by positivity : 0 ≤ κ * b (2 * s) / Real.sqrt 3)]
      _ ≤ Real.sqrt (∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2) :=
          Real.sqrt_le_sqrt htail_ge
  refine ⟨b, f, hb_nn, hb_mon, hb_norm, hb_lp, hf_hol, fun {r} hr0 hrp M N ↦ ?_⟩
  let α : ℝ := 1 / r - 1 / p
  have hα_pos : 0 < α := sub_pos.mpr (one_div_lt_one_div_of_lt hr0 hrp)
  let a : ℝ := (2 : ℝ) ^ α
  have ha_gt1 : 1 < a := Real.one_lt_rpow (by norm_num) hα_pos
  let m : ℕ := Nat.ceil (2 / p)
  have hm_ge : 2 / p ≤ (m : ℝ) := Nat.le_ceil (2 / p)
  let c₂ : ℝ := c₀ * (2 : ℝ) ^ (-1 / p) * κ / Real.sqrt 3
  have hc₂_pos : 0 < c₂ := by positivity
  have hlim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) ^ m / a ^ k) atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt m ha_gt1
    have h0_shift := (tendsto_add_atTop_iff_nat 2).mpr h0
    have hrew : (fun k : ℕ ↦ ((k : ℝ) + 2) ^ m / a ^ k) =
        fun k : ℕ ↦ a ^ 2 * (((k + 2 : ℕ) : ℝ) ^ m / a ^ (k + 2)) := by
      ext k; push_cast; rw [pow_add]; field_simp [(by positivity : a ≠ 0)]
    simpa [hrew] using h0_shift.const_mul (a ^ 2)
  let B : ℝ := max 1 (M + 1)
  have hB_pos : 0 < B := by positivity
  obtain ⟨k, hk_lim, hk_N⟩ :=
    ((hlim.eventually (gt_mem_nhds (by positivity : 0 < c₂ / B))).and
      (eventually_ge_atTop N)).exists
  let s : ℕ := 2 ^ k
  have hs_ge_N : N ≤ s := hk_N.trans (Nat.lt_two_pow_self.le)
  have hlog_val : Nat.log 2 (2 * s + 1) = k + 1 := by
    have hs_eq : 2 * s + 1 = 2 ^ (k + 1) + 1 := by dsimp [s]; ring
    rw [hs_eq]
    refine le_antisymm ?_ ?_
    · rw [← Nat.lt_succ_iff, Nat.log_lt_iff_lt_pow (by norm_num) (by positivity)]
      have h1 : 1 < 2 ^ (k + 1) := Nat.one_lt_pow (Nat.succ_ne_zero k) (by norm_num)
      rw [pow_succ, mul_two]; omega
    · exact Nat.le_log_of_pow_le (by norm_num) (Nat.le_succ _)
  have hb_at_2s : b (2 * s) = (c₀ * (2 : ℝ) ^ (-1 / p)) *
      (2 : ℝ) ^ (-(k : ℝ) / p) * ((k : ℝ) + 2) ^ (-(2 : ℝ) / p) := by
    dsimp [b, b₀]
    rw [hlog_val]
    push_cast
    have hsub : -((k : ℝ) + 1) / p = (-1 / p) + (-(k : ℝ) / p) := by ring
    rw [hsub, Real.rpow_add zero_lt_two]
    ring_nf
  have hprod_eq :
      (s : ℝ) ^ (1 / r - 1 / 2) * (Real.sqrt (s : ℝ) * (κ * b (2 * s) / Real.sqrt 3)) =
        c₂ * (a ^ k * ((k : ℝ) + 2) ^ (-(2 : ℝ) / p)) := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    rw [Real.sqrt_eq_rpow, hb_at_2s]
    have hs_combine : (s : ℝ) ^ (1 / r - 1 / 2) * (s : ℝ) ^ (1 / 2 : ℝ) = (s : ℝ) ^ (1 / r) := by
      rw [← Real.rpow_add hs_pos]; congr 1; ring
    have hs_pow : (s : ℝ) ^ (1 / r) = (2 : ℝ) ^ ((k : ℝ) / r) := by
      have hs2 : (s : ℝ) = (2 : ℝ) ^ k := by dsimp [s]; push_cast; rfl
      rw [hs2, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have ha_k : (2 : ℝ) ^ ((k : ℝ) / r) * (2 : ℝ) ^ (-(k : ℝ) / p) = a ^ k := by
      rw [← Real.rpow_add zero_lt_two]
      dsimp [a]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ α) k, ← Real.rpow_mul zero_le_two]
      congr 1; dsimp [α]; ring
    calc (s : ℝ) ^ (1 / r - 1 / 2) *
          ((s : ℝ) ^ (1 / 2 : ℝ) *
            (κ * (c₀ * (2 : ℝ) ^ (-1 / p) * (2 : ℝ) ^ (-(k : ℝ) / p) *
              ((k : ℝ) + 2) ^ (-(2 : ℝ) / p)) / Real.sqrt 3))
        = (c₀ * (2 : ℝ) ^ (-1 / p) * κ / Real.sqrt 3) *
            (((s : ℝ) ^ (1 / r - 1 / 2) * (s : ℝ) ^ (1 / 2 : ℝ)) *
              (2 : ℝ) ^ (-(k : ℝ) / p)) * ((k : ℝ) + 2) ^ (-(2 : ℝ) / p) := by ring
      _ = c₂ * (a ^ k * ((k : ℝ) + 2) ^ (-(2 : ℝ) / p)) := by
          rw [hs_combine, hs_pow, ha_k]; dsimp [c₂]; ring
  have hrpow_ge : (((k : ℝ) + 2) ^ m)⁻¹ ≤ ((k : ℝ) + 2) ^ (-(2 : ℝ) / p) := by
    rw [← Real.rpow_natCast ((k : ℝ) + 2) m, ← Real.rpow_neg (by positivity), neg_div]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hB_lt : B < c₂ * (a ^ k * ((k : ℝ) + 2) ^ (-(2 : ℝ) / p)) := by
    have hpow_pos : 0 < ((k : ℝ) + 2) ^ m := by positivity
    have ha_pos : 0 < a ^ k := by positivity
    have hdiv_lt : ((k : ℝ) + 2) ^ m / a ^ k < c₂ / B := hk_lim
    have hB_lt1 : B < c₂ * (a ^ k / ((k : ℝ) + 2) ^ m) := by
      rw [div_lt_div_iff₀ ha_pos hB_pos] at hdiv_lt
      rw [mul_div_assoc', lt_div_iff₀ hpow_pos]
      linarith
    have hle1 : a ^ k / ((k : ℝ) + 2) ^ m ≤ a ^ k * ((k : ℝ) + 2) ^ (-(2 : ℝ) / p) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hrpow_ge ha_pos.le
    exact hB_lt1.trans_le (mul_le_mul_of_nonneg_left hle1 hc₂_pos.le)
  have hM_lt : M < (s : ℝ) ^ (1 / r - 1 / 2) * bestSTermError s 2 (legendreCoeff f) := by
    have h1 : M < B := by dsimp [B]; exact lt_of_lt_of_le (lt_add_one M) (le_max_right _ _)
    have h2 : c₂ * (a ^ k * ((k : ℝ) + 2) ^ (-(2 : ℝ) / p)) ≤
        (s : ℝ) ^ (1 / r - 1 / 2) * bestSTermError s 2 (legendreCoeff f) := by
      rw [← hprod_eq]
      exact mul_le_mul_of_nonneg_left (hbest_ge s) (Real.rpow_nonneg (Nat.cast_nonneg s) _)
    exact h1.trans (hB_lt.trans_le h2)
  exact ⟨s, hs_ge_N, hM_lt⟩

end AlgebraicRateSharpness

end Papers.arxiv_2404_03761
