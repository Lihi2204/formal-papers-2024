module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, Oleg Verbitsky, Maksim
   Zhukovskii, "New Bounds for the Optimal Density of Covering Single-Insertion Codes via the
   Turán Density", arXiv:2409.06425 (v3), https://arxiv.org/abs/2409.06425, DOI:
   https://doi.org/10.1109/tit.2025.3557393. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.HunterWorsley
public import Papers.arxiv_2409_06425.Defs

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Papers.arxiv_2409_06425.AnalyticLimit

/-!
# Lower Bound `s(r + 1, r) ≥ 1 / r` for Single-Insertion Covering Codes

This module formalizes Section 4 and the Appendix note (lines 1043–1044) of
Oleg Pikhurko, Oleg Verbitsky, and Maksim Zhukovskii, *New bounds for the optimal density of
covering single-insertion codes via the Turán density*
(`arXiv:2409.06425v3`, `cover-arxiv-3.tex`):

1. **Inverse Bonferroni inequality on trees**: `inverse_bonferroni_of_isTree`, specializing the
   Hunter–Worsley tree bound from `PaperLib.MeasureTheory.Measure.HunterWorsley` to finite
   trees on `Fin k`.
2. **Consecutive deletion-lift intersection lower bound**: `measure_delLift_consecutive_inter_ge_sq`
   and `delLift_consecutive_inter_measureReal_ge_sq`, proving via product-measure decomposition
   (Tonelli's theorem) and Cauchy–Schwarz (`L²`–`L¹` Hölder inequality) that
   `((μ^r).real C)^2 ≤ (μ^{r+1}).real (delLift i.castSucc C ∩ delLift i.succ C)` for every
   null-measurable set `C ⊆ X^r` and every `i : Fin r`.
3. **Analytic and discrete `1 / r` lower bounds**:
   `measureReal_iUnion_delLift_le`, `one_sub_mul_measureReal_nonneg_of_isCoveringCode`,
   `inv_le_measureReal_of_isCoveringCode`, `inv_le_analyticCoveringDensity`,
   `inv_le_coveringDensity`, and `inv_le_minCoveringCard_div_pow`.
4. **Packing–covering density separation**:
   `inv_mul_add_one_le_coveringDensity_sub`, `maxPackingCard_one`, `maxPackingCard_le`,
   `packing_covering_density_gap_sub_le`, and
   `inv_mul_add_one_le_liminf_packing_covering_density_gap`, establishing the additive density gap
   `1 / (r * (r + 1))` separating `S(n, r + 1, r) / n^r` from `P(n, r + 1, r) / n^r` for every
   fixed `r ≥ 2` as `n → ∞` (with sharpness at `r = 1` where `P(n, 2, 1) = S(n, 2, 1) = n`).

## Main declarations

- `Papers.arxiv_2409_06425.inverse_bonferroni_of_isTree`
- `Papers.arxiv_2409_06425.measure_delLift_consecutive_inter_ge_sq`
- `Papers.arxiv_2409_06425.delLift_consecutive_inter_measureReal_ge_sq`
- `Papers.arxiv_2409_06425.measureReal_iUnion_delLift_le`
- `Papers.arxiv_2409_06425.one_sub_mul_measureReal_nonneg_of_isCoveringCode`
- `Papers.arxiv_2409_06425.inv_le_measureReal_of_isCoveringCode`
- `Papers.arxiv_2409_06425.inv_le_analyticCoveringDensity`
- `Papers.arxiv_2409_06425.inv_le_coveringDensity`
- `Papers.arxiv_2409_06425.inv_le_minCoveringCard_div_pow`
- `Papers.arxiv_2409_06425.inv_mul_add_one_le_coveringDensity_sub`
- `Papers.arxiv_2409_06425.maxPackingCard_one`
- `Papers.arxiv_2409_06425.maxPackingCard_le`
- `Papers.arxiv_2409_06425.packing_covering_density_gap_sub_le`
- `Papers.arxiv_2409_06425.inv_mul_add_one_le_liminf_packing_covering_density_gap`

## Source correspondence

- `\label{lem:anti-bonf}` & `\label{eq:anti-bonf}` (Section 4, lines 374–394):
  `inverse_bonferroni_of_isTree`.
- Consecutive deletion-lift Fubini–Cauchy–Schwarz bound (Section 4, lines 414–454; Appendix,
  lines 1043–1044): `measure_delLift_consecutive_inter_ge_sq`,
  `delLift_consecutive_inter_measureReal_ge_sq`, `measureReal_iUnion_delLift_le`.
- `\label{eq:later}` (Section 4, lines 459–463):
  `one_sub_mul_measureReal_nonneg_of_isCoveringCode`.
- `\label{lem:1/r}` (Section 4, lines 404–465):
  `inv_le_measureReal_of_isCoveringCode`, `inv_le_analyticCoveringDensity`.
- `\label{thm:1/r}` & `\label{eq:1/r}` (Section 1, lines 172–175 & 215–218; Section 4,
  lines 358–364): `inv_le_coveringDensity`, `inv_le_minCoveringCard_div_pow`.
- Packing–covering additive density gap (Section 4, lines 468–482):
  `inv_mul_add_one_le_coveringDensity_sub`, `maxPackingCard_one`, `maxPackingCard_le`,
  `packing_covering_density_gap_sub_le`,
  `inv_mul_add_one_le_liminf_packing_covering_density_gap`.

## Formalization Notes

None (the authors' own Appendix note on lines 1043–1044 already specifies choosing the path tree
on `{1, …, r + 1}` in the proof of `\label{lem:1/r}`).
-/

@[expose] public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2409_06425

/-! ### 1. Inverse Bonferroni inequality on trees -/

/-- For any finite measure `μ` on `Ω`, any spanning tree `T` on `Fin k`, and any family
`C : Fin k → Set Ω` of `μ`-null-measurable sets, the real measure of the union `⋃ i, C i` is at
most `∑ i, μ.real (C i) - ∑ e ∈ T.edgeFinset, μ.real (edgeInter C e)`. -/
theorem inverse_bonferroni_of_isTree {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {k : ℕ}
    {T : SimpleGraph (Fin k)} [Fintype T.edgeSet] (hT : T.IsTree)
    {C : Fin k → Set Ω} (hC : ∀ i, NullMeasurableSet (C i) μ) :
    μ.real (⋃ i : Fin k, C i) ≤
      ∑ i : Fin k, μ.real (C i) - ∑ e ∈ T.edgeFinset, μ.real (edgeInter C e) :=
  measureReal_iUnion_le_sum_sub_edgeInter_of_isTree hT μ hC

/-! ### 2. Consecutive deletion-lift intersection lower bound -/

private lemma sq_lintegral_le_lintegral_sq {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂ν) ^ 2 ≤ ∫⁻ z, f z ^ 2 ∂ν := by
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
    (f := f) (g := 1) hf.aemeasurable measurable_const.aemeasurable
  have h1 : (∫⁻ a : Y, (1 : Y → ℝ≥0∞) a ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ)) = 1 := by
    simp
  have hmul : ∫⁻ z, (f * (1 : Y → ℝ≥0∞)) z ∂ν = ∫⁻ z, f z ∂ν := by
    simp
  rw [hmul, h1, mul_one] at hholder
  have hpow : ((∫⁻ z, f z ∂ν) : ℝ≥0∞) ^ 2 ≤
      (((∫⁻ z, f z ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))) ^ 2) :=
    pow_le_pow_left' hholder 2
  have hrhs : (((∫⁻ z, f z ^ (2 : ℝ) ∂ν) ^ (1 / (2 : ℝ))) ^ 2) = ∫⁻ z, f z ^ 2 ∂ν := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  exact hpow.trans_eq hrhs

private lemma prod_measure_fiber_pair_ge_sq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    {S : Set (Y × X)} (hS : MeasurableSet S) :
    ((ν.prod μ) S) ^ 2 ≤
      (ν.prod (μ.prod μ)) {p : Y × (X × X) | (p.1, p.2.1) ∈ S ∧ (p.1, p.2.2) ∈ S} := by
  let T : Set (Y × (X × X)) := {p | (p.1, p.2.1) ∈ S ∧ (p.1, p.2.2) ∈ S}
  have hT : MeasurableSet T :=
    (hS.preimage (measurable_fst.prodMk measurable_snd.fst)).inter
      (hS.preimage (measurable_fst.prodMk measurable_snd.snd))
  have hS_eq : (ν.prod μ) S = ∫⁻ z, μ (Prod.mk z ⁻¹' S) ∂ν := Measure.prod_apply hS
  have hT_eq : (ν.prod (μ.prod μ)) T = ∫⁻ z, (μ (Prod.mk z ⁻¹' S)) ^ 2 ∂ν := by
    rw [Measure.prod_apply hT]
    refine lintegral_congr fun z ↦ ?_
    have hfib : Prod.mk z ⁻¹' T = (Prod.mk z ⁻¹' S) ×ˢ (Prod.mk z ⁻¹' S) := by
      ext q
      rfl
    rw [hfib, Measure.prod_prod, sq]
  rw [hS_eq, hT_eq]
  exact sq_lintegral_le_lintegral_sq ν (measurable_measure_prodMk_left hS)

private lemma castSucc_succAbove_eq_succ_succAbove {m : ℕ} (i t : Fin (m + 1)) (hti : t ≠ i) :
    i.castSucc.succAbove t = i.succ.succAbove t := by
  rcases lt_or_gt_of_ne hti with hlt | hgt
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt),
      Fin.succAbove_of_castSucc_lt _ _
        (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hgt.le),
      Fin.succAbove_of_le_castSucc _ _
        (by rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)]

private lemma insertNth_succ_insertNth_comp_castSucc {X : Type*} {m : ℕ}
    (i : Fin (m + 1)) (a b : X) (z : Fin m → X) :
    Fin.insertNth (α := fun _ ↦ X) i.succ a (Fin.insertNth (α := fun _ ↦ X) i b z) ∘
        i.castSucc.succAbove =
      Fin.insertNth (α := fun _ ↦ X) i a z := by
  funext k
  refine Fin.succAboveCases i ?_ ?_ k
  · simp only [Function.comp_apply, Fin.succAbove_castSucc_self, Fin.insertNth_apply_same]
  · intro j
    simp only [Function.comp_apply,
      castSucc_succAbove_eq_succ_succAbove i (i.succAbove j) (Fin.succAbove_ne i j),
      Fin.insertNth_apply_succAbove]

private lemma measure_delLift_consecutive_inter_ge_sq_of_measurableSet
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {r : ℕ}
    {M : Set (Fin r → X)} (hM : MeasurableSet M) (i : Fin r) :
    ((Measure.pi fun _ : Fin r ↦ μ) M) ^ 2 ≤
      (Measure.pi fun _ : Fin (r + 1) ↦ μ) (delLift i.castSucc M ∩ delLift i.succ M) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  let ν : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ μ
  let μ1 : Measure (Fin (m + 1) → X) := Measure.pi fun _ : Fin (m + 1) ↦ μ
  let μ2 : Measure (Fin (m + 2) → X) := Measure.pi fun _ : Fin (m + 2) ↦ μ
  let e₂ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) i).symm
  let e₁ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ X) i.succ).symm
  have mp_e2 : MeasurePreserving e₂ (μ.prod ν) μ1 :=
    (measurePreserving_piFinSuccAbove (α := fun _ : Fin (m + 1) ↦ X)
      (fun _ : Fin (m + 1) ↦ μ) i).symm
  have mp_e1 : MeasurePreserving e₁ (μ.prod μ1) μ2 :=
    (measurePreserving_piFinSuccAbove (α := fun _ : Fin (m + 2) ↦ X)
      (fun _ : Fin (m + 2) ↦ μ) i.succ).symm
  let Φ : (Fin m → X) × X → (Fin (m + 1) → X) := e₂ ∘ Prod.swap
  have mp_Φ : MeasurePreserving Φ (ν.prod μ) μ1 := mp_e2.comp Measure.measurePreserving_swap
  let Ψ : (Fin m → X) × (X × X) → (Fin (m + 2) → X) :=
    e₁ ∘ Prod.map id e₂ ∘ MeasurableEquiv.prodAssoc ∘ Prod.swap
  have mp_Ψ : MeasurePreserving Ψ (ν.prod (μ.prod μ)) μ2 :=
    mp_e1.comp (((MeasurePreserving.id μ).prod mp_e2).comp
      ((MeasureTheory.measurePreserving_prodAssoc μ μ ν).comp Measure.measurePreserving_swap))
  let S : Set ((Fin m → X) × X) := Φ ⁻¹' M
  have hS_meas : MeasurableSet S := hM.preimage mp_Φ.measurable
  have hM_eq : μ1 M = (ν.prod μ) S := (mp_Φ.measure_preimage hM.nullMeasurableSet).symm
  have hInter_meas : MeasurableSet (delLift i.castSucc M ∩ delLift i.succ M) :=
    (measurableSet_delLift i.castSucc hM).inter (measurableSet_delLift i.succ hM)
  have hInter_eq : μ2 (delLift i.castSucc M ∩ delLift i.succ M) =
      (ν.prod (μ.prod μ)) (Ψ ⁻¹' (delLift i.castSucc M ∩ delLift i.succ M)) :=
    (mp_Ψ.measure_preimage hInter_meas.nullMeasurableSet).symm
  have hpre : Ψ ⁻¹' (delLift i.castSucc M ∩ delLift i.succ M) =
      {p : (Fin m → X) × (X × X) | (p.1, p.2.1) ∈ S ∧ (p.1, p.2.2) ∈ S} := by
    ext ⟨z, a, b⟩
    have hΨ_def : Ψ (z, (a, b)) =
        Fin.insertNth (α := fun _ ↦ X) i.succ a (Fin.insertNth (α := fun _ ↦ X) i b z) := rfl
    have h1 : Ψ (z, (a, b)) ∘ i.castSucc.succAbove = Φ (z, a) := by
      rw [hΨ_def]
      exact insertNth_succ_insertNth_comp_castSucc i a b z
    have h2 : Ψ (z, (a, b)) ∘ i.succ.succAbove = Φ (z, b) := by
      rw [hΨ_def]
      exact funext fun k ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ X) i.succ a _ k
    simp only [Set.mem_preimage, Set.mem_inter_iff, mem_delLift_iff, h1, h2, S]
    rfl
  rw [hM_eq, hInter_eq, hpre]
  exact prod_measure_fiber_pair_ge_sq μ ν hS_meas

/-- On any product probability space `(X^r, μ^r)`, for every `μ^r`-null-measurable set `C ⊆ X^r`
and every coordinate index `i : Fin r`, the product probability measure of the intersection of the
consecutive deletion lifts `delLift i.castSucc C ∩ delLift i.succ C` in `X^{r+1}` is at least
`(μ^r(C))^2` in `ℝ≥0∞`. -/
theorem measure_delLift_consecutive_inter_ge_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {r : ℕ}
    {C : Set (Fin r → X)} (hC : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ))
    (i : Fin r) :
    ((Measure.pi fun _ : Fin r ↦ μ) C) ^ 2 ≤
      (Measure.pi fun _ : Fin (r + 1) ↦ μ) (delLift i.castSucc C ∩ delLift i.succ C) := by
  let μr : Measure (Fin r → X) := Measure.pi fun _ : Fin r ↦ μ
  let μr1 : Measure (Fin (r + 1) → X) := Measure.pi fun _ : Fin (r + 1) ↦ μ
  let M : Set (Fin r → X) := toMeasurable μr C
  have hM : MeasurableSet M := measurableSet_toMeasurable μr C
  have hCM : C ⊆ M := subset_toMeasurable μr C
  have hM_eq : μr M = μr C := measure_toMeasurable C
  have hdiff_null : NullMeasurableSet (M \ C) μr := hM.nullMeasurableSet.diff hC
  have hdiff_zero : μr (M \ C) = 0 := by
    rw [measure_sdiff hCM hC (measure_ne_top μr C), hM_eq, tsub_self]
  have hdel_zero : ∀ j : Fin (r + 1), μr1 (delLift j M \ delLift j C) = 0 := by
    intro j
    have heq : delLift j M \ delLift j C = delLift j (M \ C) := by
      ext x
      simp only [Set.mem_sdiff, mem_delLift_iff]
    rw [heq, measure_delLift μ j hdiff_null, hdiff_zero]
  have hInter_eq :
      μr1 (delLift i.castSucc M ∩ delLift i.succ M) =
        μr1 (delLift i.castSucc C ∩ delLift i.succ C) := by
    apply le_antisymm
    · have hsub : delLift i.castSucc M ∩ delLift i.succ M ⊆
          (delLift i.castSucc C ∩ delLift i.succ C) ∪
            ((delLift i.castSucc M \ delLift i.castSucc C) ∪
              (delLift i.succ M \ delLift i.succ C)) := by
        intro x hx
        by_cases hx1 : x ∈ delLift i.castSucc C
        · by_cases hx2 : x ∈ delLift i.succ C
          · exact Or.inl ⟨hx1, hx2⟩
          · exact Or.inr (Or.inr ⟨hx.2, hx2⟩)
        · exact Or.inr (Or.inl ⟨hx.1, hx1⟩)
      calc μr1 (delLift i.castSucc M ∩ delLift i.succ M)
          ≤ μr1 ((delLift i.castSucc C ∩ delLift i.succ C) ∪
              ((delLift i.castSucc M \ delLift i.castSucc C) ∪
                (delLift i.succ M \ delLift i.succ C))) := measure_mono hsub
        _ ≤ μr1 (delLift i.castSucc C ∩ delLift i.succ C) +
              μr1 ((delLift i.castSucc M \ delLift i.castSucc C) ∪
                (delLift i.succ M \ delLift i.succ C)) := measure_union_le _ _
        _ ≤ μr1 (delLift i.castSucc C ∩ delLift i.succ C) +
              (μr1 (delLift i.castSucc M \ delLift i.castSucc C) +
                μr1 (delLift i.succ M \ delLift i.succ C)) := by
            gcongr
            exact measure_union_le _ _
        _ = μr1 (delLift i.castSucc C ∩ delLift i.succ C) := by
            rw [hdel_zero, hdel_zero, add_zero, add_zero]
    · exact measure_mono fun x hx ↦
        ⟨(mem_delLift_iff.mpr (hCM (mem_delLift_iff.mp hx.1))),
          (mem_delLift_iff.mpr (hCM (mem_delLift_iff.mp hx.2)))⟩
  rw [← hM_eq, ← hInter_eq]
  exact measure_delLift_consecutive_inter_ge_sq_of_measurableSet μ hM i

/-- Real-valued consecutive deletion-lift intersection lower bound: on any product probability
space `(X^r, μ^r)`, for every `μ^r`-null-measurable set `C ⊆ X^r` and every `i : Fin r`,
`((μ^r).real C)^2 ≤ (μ^{r+1}).real (delLift i.castSucc C ∩ delLift i.succ C)`. -/
theorem delLift_consecutive_inter_measureReal_ge_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {r : ℕ}
    {C : Set (Fin r → X)} (hC : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ))
    (i : Fin r) :
    ((Measure.pi fun _ : Fin r ↦ μ).real C) ^ 2 ≤
      (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (delLift i.castSucc C ∩ delLift i.succ C) := by
  have h := ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_delLift_consecutive_inter_ge_sq μ hC i)
  rwa [ENNReal.toReal_pow, ← measureReal_def, ← measureReal_def] at h

/-! ### 3. Analytic and discrete `1 / r` lower bounds -/

/-- For any probability measure `μ` on `X` and any `μ^r`-null-measurable set `C ⊆ X^r`, the
product measure of the union `⋃ i : Fin (r + 1), delLift i C` is at most
`(r + 1) * (μ^r).real C - r * ((μ^r).real C)^2`. -/
theorem measureReal_iUnion_delLift_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {r : ℕ}
    {C : Set (Fin r → X)} (hC : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ)) :
    (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (⋃ i : Fin (r + 1), delLift i C) ≤
      ((r : ℝ) + 1) * (Measure.pi fun _ : Fin r ↦ μ).real C -
        (r : ℝ) * ((Measure.pi fun _ : Fin r ↦ μ).real C) ^ 2 := by
  let μr1 : Measure (Fin (r + 1) → X) := Measure.pi fun _ : Fin (r + 1) ↦ μ
  have hbonf := measureReal_iUnion_le_sum_sub_consecutive_inter μr1
    (C := fun i : Fin (r + 1) ↦ delLift i C) (fun i ↦ nullMeasurableSet_delLift i hC)
  have hsum1 : ∑ i : Fin (r + 1), μr1.real (delLift i C) =
      ((r : ℝ) + 1) * (Measure.pi fun _ : Fin r ↦ μ).real C := by
    simp only [μr1, measureReal_delLift μ _ hC, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hsum2 : (r : ℝ) * ((Measure.pi fun _ : Fin r ↦ μ).real C) ^ 2 ≤
      ∑ i : Fin r, μr1.real (delLift i.castSucc C ∩ delLift i.succ C) := by
    calc (r : ℝ) * ((Measure.pi fun _ : Fin r ↦ μ).real C) ^ 2
        = ∑ _i : Fin r, ((Measure.pi fun _ : Fin r ↦ μ).real C) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin r, μr1.real (delLift i.castSucc C ∩ delLift i.succ C) :=
            Finset.sum_le_sum fun i _ ↦ delLift_consecutive_inter_measureReal_ge_sq μ hC i
  linarith

/-- For any probability measure `μ` on `X` and any `μ^r`-null-measurable single-insertion covering
code `C ⊆ X^r` (`IsCoveringCode (r + 1) r C`),
`0 ≤ (1 - (μ^r).real C) * (r * (μ^r).real C - 1)`. -/
theorem one_sub_mul_measureReal_nonneg_of_isCoveringCode {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {r : ℕ}
    {C : Set (Fin r → X)} (hC_meas : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ))
    (hC_cov : IsCoveringCode (r + 1) r C) :
    0 ≤ (1 - (Measure.pi fun _ : Fin r ↦ μ).real C) *
      ((r : ℝ) * (Measure.pi fun _ : Fin r ↦ μ).real C - 1) := by
  have hunion : (⋃ i : Fin (r + 1), delLift i C) = Set.univ :=
    (isCoveringCode_succ_iff_iUnion_delLift C).mp hC_cov
  have hle := measureReal_iUnion_delLift_le μ hC_meas
  rw [hunion] at hle
  have huniv : (Measure.pi fun _ : Fin (r + 1) ↦ μ).real Set.univ = 1 := by
    simp [measureReal_def]
  rw [huniv] at hle
  linarith

/-- Every `μ^r`-null-measurable single-insertion covering code `C ⊆ X^r` (`1 ≤ r`) over a
probability space `(X, μ)` has product probability measure at least `1 / r`. -/
theorem inv_le_measureReal_of_isCoveringCode {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {r : ℕ} (hr : 1 ≤ r)
    {C : Set (Fin r → X)} (hC_meas : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ))
    (hC_cov : IsCoveringCode (r + 1) r C) :
    1 / (r : ℝ) ≤ (Measure.pi fun _ : Fin r ↦ μ).real C := by
  let c : ℝ := (Measure.pi fun _ : Fin r ↦ μ).real C
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hc_le_one : c ≤ 1 := by
    calc c ≤ (Measure.pi fun _ : Fin r ↦ μ).real Set.univ :=
          measureReal_mono (Set.subset_univ C)
      _ = 1 := by simp [measureReal_def]
  rcases lt_or_eq_of_le hc_le_one with hlt | heq
  · have hpos : 0 < 1 - c := sub_pos.mpr hlt
    have hprod := one_sub_mul_measureReal_nonneg_of_isCoveringCode μ hC_meas hC_cov
    change 0 ≤ (1 - c) * ((r : ℝ) * c - 1) at hprod
    have hrc : 0 ≤ (r : ℝ) * c - 1 := by
      by_contra hneg
      push Not at hneg
      have hlt0 : (1 - c) * ((r : ℝ) * c - 1) < 0 := mul_neg_of_pos_of_neg hpos hneg
      linarith
    exact (div_le_iff₀ hr_pos).mpr (by linarith)
  · change 1 / (r : ℝ) ≤ c
    rw [heq, div_le_one hr_pos]
    exact_mod_cast hr

/-- Over any probability space `(X, μ)` and any `1 ≤ r`, the analytic optimal single-insertion
covering density `s(X, r + 1, r)` is at least `1 / r`. -/
theorem inv_le_analyticCoveringDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {r : ℕ} (hr : 1 ≤ r) :
    1 / (r : ℝ) ≤ analyticCoveringDensity μ (r + 1) r := by
  rw [analyticCoveringDensity_def]
  refine le_csInf ⟨(Measure.pi fun _ : Fin r ↦ μ).real Set.univ, Set.univ,
    nullMeasurableSet_univ, isCoveringCode_univ (Nat.le_succ r), rfl⟩ ?_
  rintro _ ⟨C, hC_meas, hC_cov, rfl⟩
  exact inv_le_measureReal_of_isCoveringCode μ hr hC_meas hC_cov

/-- For every integer `1 ≤ r`, the asymptotic optimal single-insertion covering code density
`s(r + 1, r)` is at least `1 / r`. -/
theorem inv_le_coveringDensity {r : ℕ} (hr : 1 ≤ r) :
    1 / (r : ℝ) ≤ coveringDensity (r + 1) r := by
  rw [coveringDensity_eq_analyticCoveringDensity hr (Nat.lt_succ_self r)]
  exact inv_le_analyticCoveringDensity unitIntervalMeasure hr

/-- For all integers `1 ≤ n` and `1 ≤ r`, the finite-alphabet optimal single-insertion covering
code density `S(n, r + 1, r) / n^r` is at least `1 / r`. -/
theorem inv_le_minCoveringCard_div_pow {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    1 / (r : ℝ) ≤ (minCoveringCard n (r + 1) r : ℝ) / (n : ℝ) ^ r :=
  (inv_le_coveringDensity hr).trans (coveringDensity_le_div_pow hn)

/-! ### 4. Packing–covering additive density gap -/

/-- For every `1 ≤ r`, the asymptotic covering density `s(r + 1, r)` exceeds the single-insertion
volume lower bound `1 / (r + 1)` by at least `1 / (r * (r + 1))`. -/
theorem inv_mul_add_one_le_coveringDensity_sub {r : ℕ} (hr : 1 ≤ r) :
    1 / ((r : ℝ) * ((r : ℝ) + 1)) ≤ coveringDensity (r + 1) r - 1 / ((r : ℝ) + 1) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hcov := inv_le_coveringDensity hr
  have hdiff : 1 / (r : ℝ) - 1 / ((r : ℝ) + 1) = 1 / ((r : ℝ) * ((r : ℝ) + 1)) := by
    field_simp [hr_pos.ne', hr1_pos.ne']
    ring
  linarith

/-- For `r = 1`, the maximum cardinality `P(n, 2, 1)` of a 1-packing in `(Fin n)^2` equals `n`. -/
theorem maxPackingCard_one (n : ℕ) : maxPackingCard n 1 = n := by
  classical
  apply le_antisymm
  · exact (maxPackingCard_le_minCoveringCard n 1).trans_eq (minCoveringCard_one (by decide))
  · let A : Finset (Fin 2 → Fin n) := Finset.univ.image fun u : Fin n ↦ ![u, u]
    have hA_card : A.card = n := by
      rw [Finset.card_image_of_injective _ (fun u v h ↦ congr_fun h 0),
        Finset.card_univ, Fintype.card_fin]
    have hA_pack : IsOnePacking (A : Set (Fin 2 → Fin n)) := by
      rw [isOnePacking_def]
      intro a ha b hb ⟨x, ⟨ι₁, hι₁⟩, ⟨ι₂, hι₂⟩⟩
      rcases Finset.mem_image.mp ha with ⟨u, -, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨v, -, rfl⟩
      have hu : x 0 = u := by
        have h1 : x 0 = (![u, u] : Fin 2 → Fin n) (ι₁ 0) := (congr_fun hι₁ 0).symm
        generalize ι₁ 0 = i₁ at h1
        fin_cases i₁ <;> simpa using h1
      have hv : x 0 = v := by
        have h2 : x 0 = (![v, v] : Fin 2 → Fin n) (ι₂ 0) := (congr_fun hι₂ 0).symm
        generalize ι₂ 0 = i₂ at h2
        fin_cases i₂ <;> simpa using h2
      rw [← hu, hv]
    rw [maxPackingCard_def]
    refine le_csSup ⟨n ^ 2, ?_⟩ ⟨A, hA_pack, hA_card⟩
    rintro _ ⟨B, -, rfl⟩
    simpa [Fintype.card_pi, Fintype.card_fin] using B.card_le_univ

private lemma comp_succAbove_injective_of_adj_ne {X : Type*} {r : ℕ} {a : Fin (r + 1) → X}
    (ha : ∀ k : Fin r, a k.castSucc ≠ a k.succ) :
    Function.Injective (fun i : Fin (r + 1) ↦ a ∘ i.succAbove) := by
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  let k : Fin r := ⟨i.val, by omega⟩
  have hk_cast : k.castSucc = i := Fin.ext rfl
  have h1 : (a ∘ i.succAbove) k = a k.succ := by
    rw [Function.comp_apply, ← hk_cast, Fin.succAbove_castSucc_self]
  have h2 : (a ∘ j.succAbove) k = a k.castSucc := by
    rw [Function.comp_apply, Fin.succAbove_of_castSucc_lt j k (hk_cast.symm ▸ hlt)]
  exact ha k (h2.symm.trans ((congr_fun hij k).symm.trans h1))

private lemma exists_adj_eq_subword_of_adj_eq {X : Type*} {d : ℕ}
    {a : Fin (d + 3) → X} {k : Fin (d + 2)} (hk : a k.castSucc = a k.succ) :
    ∃ x : Fin (d + 2) → X, Covers x a ∧ ∃ m : Fin (d + 1), x m.castSucc = x m.succ := by
  by_cases hk0 : k.val = 0
  · refine ⟨a ∘ (Fin.last (d + 2)).succAbove,
      (covers_succ_iff _ _).mpr ⟨Fin.last (d + 2), rfl⟩, 0, ?_⟩
    have hc0 : k.castSucc = 0 := Fin.ext (by simp [hk0])
    have hs0 : k.succ = ⟨1, by omega⟩ := Fin.ext (by simp [hk0])
    have hl0 : (Fin.last (d + 2)).succAbove (0 : Fin (d + 1)).castSucc = 0 := by
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc, Fin.val_last]
        simp
    have hl1 : (Fin.last (d + 2)).succAbove (0 : Fin (d + 1)).succ = ⟨1, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
        simp
    simp only [Function.comp_apply, hl0, hl1, ← hc0, ← hs0, hk]
  · refine ⟨a ∘ (0 : Fin (d + 3)).succAbove, (covers_succ_iff _ _).mpr ⟨0, rfl⟩,
      ⟨k.val - 1, by omega⟩, ?_⟩
    have hm1 : ((⟨k.val - 1, by omega⟩ : Fin (d + 1)).castSucc).succ = k.castSucc :=
      Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
    have hm2 : ((⟨k.val - 1, by omega⟩ : Fin (d + 1)).succ).succ = k.succ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    simp only [Function.comp_apply, Fin.succAbove_zero, hm1, hm2, hk]

private lemma card_adj_eq_succ_le (n d : ℕ) :
    (Finset.univ.filter fun x : Fin (d + 2) → Fin n ↦
        ∃ m : Fin (d + 1), x m.castSucc = x m.succ).card ≤
      (d + 1) * n ^ (d + 1) := by
  classical
  let Bad : Finset (Fin (d + 2) → Fin n) :=
    Finset.univ.filter fun x : Fin (d + 2) → Fin n ↦
      ∃ m : Fin (d + 1), x m.castSucc = x m.succ
  have hsub : Bad ⊆ Finset.univ.biUnion fun m : Fin (d + 1) ↦
      Finset.univ.filter fun x : Fin (d + 2) → Fin n ↦ x m.castSucc = x m.succ := by
    intro x hx
    obtain ⟨m, hm⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_biUnion.mpr
      ⟨m, Finset.mem_univ m, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hm⟩⟩
  have hcard_m : ∀ m : Fin (d + 1),
      (Finset.univ.filter fun x : Fin (d + 2) → Fin n ↦ x m.castSucc = x m.succ).card ≤
        n ^ (d + 1) := by
    intro m
    have hinj : Set.InjOn (fun x : Fin (d + 2) → Fin n ↦ x ∘ m.succ.succAbove)
        ↑(Finset.univ.filter fun x : Fin (d + 2) → Fin n ↦ x m.castSucc = x m.succ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      funext t
      refine Fin.succAboveCases m.succ ?_ (fun s ↦ congr_fun hxy s) t
      have hmc : m.succ.succAbove m = m.castSucc :=
        Fin.succAbove_of_castSucc_lt m.succ m (Fin.castSucc_lt_succ (i := m))
      have hcast_eq : x m.castSucc = y m.castSucc := by
        rw [← hmc]
        exact congr_fun hxy m
      rw [← hx, ← hy, hcast_eq]
    calc (Finset.univ.filter fun x : Fin (d + 2) → Fin n ↦ x m.castSucc = x m.succ).card
        ≤ (Finset.univ : Finset (Fin (d + 1) → Fin n)).card :=
            Finset.card_le_card_of_injOn (fun x : Fin (d + 2) → Fin n ↦ x ∘ m.succ.succAbove)
              (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = n ^ (d + 1) := by simp [Fintype.card_pi, Fintype.card_fin]
  calc Bad.card
      ≤ (Finset.univ.biUnion fun m : Fin (d + 1) ↦
          Finset.univ.filter fun x : Fin (d + 2) → Fin n ↦ x m.castSucc = x m.succ).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ m : Fin (d + 1),
          (Finset.univ.filter fun x : Fin (d + 2) → Fin n ↦ x m.castSucc = x m.succ).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _m : Fin (d + 1), n ^ (d + 1) := Finset.sum_le_sum fun m _ ↦ hcard_m m
    _ = (d + 1) * n ^ (d + 1) := by
          simp [Finset.sum_const, smul_eq_mul]

/-- For every `2 ≤ r` and `n : ℕ`, the maximum cardinality `P(n, r + 1, r)` of a 1-packing in
`(Fin n)^{r+1}` satisfies `P(n, r + 1, r) ≤ n^r / (r + 1) + (r - 1) * n^{r-1}`. -/
theorem maxPackingCard_le {n r : ℕ} (hr : 2 ≤ r) :
    maxPackingCard n r ≤ n ^ r / (r + 1) + (r - 1) * n ^ (r - 1) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 2 := ⟨r - 2, by omega⟩
  clear hr
  rw [maxPackingCard_def]
  refine csSup_le ⟨0, ∅, by simp [isOnePacking_def], rfl⟩ ?_
  rintro _ ⟨A, hA, rfl⟩
  let P : (Fin (d + 3) → Fin n) → Prop := fun a ↦ ∀ k : Fin (d + 2), a k.castSucc ≠ a k.succ
  let A_good : Finset (Fin (d + 3) → Fin n) := A.filter P
  let A_bad : Finset (Fin (d + 3) → Fin n) := A.filter fun a ↦ ¬ P a
  have hpart : A.card = A_good.card + A_bad.card :=
    (Finset.card_filter_add_card_filter_not P).symm
  have hgood_le : A_good.card ≤ n ^ (d + 2) / (d + 3) := by
    let D : (Fin (d + 3) → Fin n) → Finset (Fin (d + 2) → Fin n) :=
      fun a ↦ Finset.univ.image fun i : Fin (d + 3) ↦ a ∘ i.succAbove
    have hD_card : ∀ a ∈ A_good, (D a).card = d + 3 := fun a ha ↦ by
      rw [Finset.card_image_of_injective _
        (comp_succAbove_injective_of_adj_ne (Finset.mem_filter.mp ha).2),
        Finset.card_univ, Fintype.card_fin]
    have hD_disj : (A_good : Set (Fin (d + 3) → Fin n)).PairwiseDisjoint D := by
      intro a ha b hb hab
      refine Finset.disjoint_left.mpr fun x hxa hxb ↦ hab ?_
      rcases Finset.mem_image.mp hxa with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp hxb with ⟨j, -, hj⟩
      exact hA a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        ⟨a ∘ i.succAbove, (covers_succ_iff _ _).mpr ⟨i, rfl⟩,
          (covers_succ_iff _ _).mpr ⟨j, hj⟩⟩
    have hmul : A_good.card * (d + 3) ≤ n ^ (d + 2) := by
      calc A_good.card * (d + 3)
          = ∑ a ∈ A_good, (D a).card := by
              rw [Finset.sum_congr rfl hD_card, Finset.sum_const, smul_eq_mul]
        _ = (A_good.biUnion D).card := (Finset.card_biUnion hD_disj).symm
        _ ≤ (Finset.univ : Finset (Fin (d + 2) → Fin n)).card := (A_good.biUnion D).card_le_univ
        _ = n ^ (d + 2) := by simp [Fintype.card_pi, Fintype.card_fin]
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr hmul
  have hbad_le : A_bad.card ≤ (d + 1) * n ^ (d + 1) := by
    let Bad : Finset (Fin (d + 2) → Fin n) :=
      Finset.univ.filter fun x : Fin (d + 2) → Fin n ↦
        ∃ m : Fin (d + 1), x m.castSucc = x m.succ
    have hex : ∀ a : A_bad, ∃ x ∈ Bad, Covers x a.1 := by
      rintro ⟨a, ha⟩
      have hnotP : ¬ P a := (Finset.mem_filter.mp ha).2
      simp only [P] at hnotP
      push Not at hnotP
      obtain ⟨k, hk⟩ := hnotP
      obtain ⟨x, hcov, hm⟩ := exists_adj_eq_subword_of_adj_eq hk
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hm⟩, hcov⟩
    choose g hg_mem hg_cov using hex
    have hg_inj : Function.Injective g := by
      intro u v huv
      apply Subtype.ext
      exact hA u.1 (Finset.mem_filter.mp u.2).1 v.1 (Finset.mem_filter.mp v.2).1
        ⟨g u, hg_cov u, huv ▸ hg_cov v⟩
    have hcard_bad_le : A_bad.card ≤ Bad.card := by
      have hinj_bad := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset A_bad)) (t := Bad)
        (fun a : A_bad ↦ g a) (fun a _ ↦ hg_mem a) (fun a _ b _ h ↦ hg_inj h)
      simpa only [Finset.card_univ, Fintype.card_coe] using hinj_bad
    exact hcard_bad_le.trans (card_adj_eq_succ_le n d)
  change A.card ≤ n ^ (d + 2) / (d + 3) + (d + 1) * n ^ (d + 1)
  omega

/-- For every `1 ≤ n` and `2 ≤ r`, the finite-alphabet covering and 1-packing densities satisfy
`(S(n, r + 1, r) - P(n, r + 1, r)) / n^r ≥ 1 / (r * (r + 1)) - (r - 1) / n`. -/
theorem packing_covering_density_gap_sub_le {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) :
    1 / ((r : ℝ) * ((r : ℝ) + 1)) - ((r : ℝ) - 1) / (n : ℝ) ≤
      ((minCoveringCard n (r + 1) r : ℝ) - (maxPackingCard n r : ℝ)) / (n : ℝ) ^ r := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ r := pow_pos hn_pos r
  have hcov : 1 / (r : ℝ) ≤ (minCoveringCard n (r + 1) r : ℝ) / (n : ℝ) ^ r :=
    inv_le_minCoveringCard_div_pow hn (by omega)
  have hpack_nat := maxPackingCard_le (n := n) hr
  have hpack_real : (maxPackingCard n r : ℝ) ≤
      (n : ℝ) ^ r / ((r : ℝ) + 1) + ((r : ℝ) - 1) * (n : ℝ) ^ (r - 1) := by
    have hcast : (maxPackingCard n r : ℝ) ≤
        ((n ^ r / (r + 1) : ℕ) : ℝ) + (((r - 1 : ℕ) : ℝ) * ((n ^ (r - 1) : ℕ) : ℝ)) := by
      exact_mod_cast hpack_nat
    have hdiv : ((n ^ r / (r + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ r / ((r : ℝ) + 1) := by
      simpa using Nat.cast_div_le (m := n ^ r) (n := r + 1) (α := ℝ)
    have hsub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ r by omega)
    rw [hsub, Nat.cast_pow] at hcast
    linarith
  have hpack_div : (maxPackingCard n r : ℝ) / (n : ℝ) ^ r ≤
      1 / ((r : ℝ) + 1) + ((r : ℝ) - 1) / (n : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hpack_real hpow_pos.le
    have hr_succ : r = (r - 1) + 1 := by omega
    have h2 : ((n : ℝ) ^ r / ((r : ℝ) + 1) + ((r : ℝ) - 1) * (n : ℝ) ^ (r - 1)) / (n : ℝ) ^ r =
        1 / ((r : ℝ) + 1) + ((r : ℝ) - 1) / (n : ℝ) := by
      have hp : (n : ℝ) ^ r = (n : ℝ) ^ (r - 1) * (n : ℝ) := by
        conv_lhs => rw [hr_succ, pow_succ]
      have hp_ne : (n : ℝ) ^ (r - 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
      rw [add_div, div_right_comm, div_self hpow_pos.ne']
      congr 1
      rw [hp]
      field_simp [hp_ne, hn_pos.ne']
    exact h1.trans_eq h2
  have hgap : 1 / (r : ℝ) - 1 / ((r : ℝ) + 1) = 1 / ((r : ℝ) * ((r : ℝ) + 1)) := by
    field_simp [hr_pos.ne', hr1_pos.ne']
    ring
  have hgoal_eq :
      ((minCoveringCard n (r + 1) r : ℝ) - (maxPackingCard n r : ℝ)) / (n : ℝ) ^ r =
        (minCoveringCard n (r + 1) r : ℝ) / (n : ℝ) ^ r -
          (maxPackingCard n r : ℝ) / (n : ℝ) ^ r := sub_div _ _ _
  rw [hgoal_eq]
  linarith

/-- For every fixed `2 ≤ r`, the asymptotic density gap `(S(n, r + 1, r) - P(n, r + 1, r)) / n^r`
has limit inferior at least `1 / (r * (r + 1))` as `n → ∞`. -/
theorem inv_mul_add_one_le_liminf_packing_covering_density_gap {r : ℕ} (hr : 2 ≤ r) :
    1 / ((r : ℝ) * ((r : ℝ) + 1)) ≤
      Filter.liminf
        (fun n : ℕ ↦
          ((minCoveringCard n (r + 1) r : ℝ) - (maxPackingCard n r : ℝ)) / (n : ℝ) ^ r)
        atTop := by
  let u : ℕ → ℝ := fun n ↦
    ((minCoveringCard n (r + 1) r : ℝ) - (maxPackingCard n r : ℝ)) / (n : ℝ) ^ r
  let lb : ℕ → ℝ := fun n ↦ 1 / ((r : ℝ) * ((r : ℝ) + 1)) - ((r : ℝ) - 1) / (n : ℝ)
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop u := by
    refine ⟨1, (Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ r := pow_pos hn_pos r
    have hcov_le : (minCoveringCard n (r + 1) r : ℝ) ≤ (n : ℝ) ^ r := by
      exact_mod_cast minCoveringCard_le_pow (n := n) (Nat.le_succ r)
    have hpack_nn : (0 : ℝ) ≤ (maxPackingCard n r : ℝ) := Nat.cast_nonneg _
    change u n ≤ 1
    dsimp only [u]
    rw [div_le_one hpow_pos]
    linarith
  have htend_lb : Tendsto lb atTop (𝓝 (1 / ((r : ℝ) * ((r : ℝ) + 1)))) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((r : ℝ) - 1) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [lb] using (tendsto_const_nhds (x := 1 / ((r : ℝ) * ((r : ℝ) + 1)))).sub h0
  have hev : lb ≤ᶠ[atTop] u :=
    (Filter.eventually_ge_atTop 1).mono fun n hn ↦ packing_covering_density_gap_sub_le hn hr
  exact htend_lb.liminf_eq.symm.trans_le
    (liminf_le_liminf hev htend_lb.isBoundedUnder_ge hbdd_above.isCoboundedUnder_ge)

end Papers.arxiv_2409_06425
