module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimal Communication-Cost Statistical Learning", arXiv:2406.08193 (v1),
   https://arxiv.org/abs/2406.08193v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Papers.arxiv_2406_08193.ExpectedLogRankLimit
public import Papers.arxiv_2406_08193.ZetaPrefixCode

import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Expected Communication Rate for Ordered Random Coding (Theorem 1 Part iii and Remark 4)

This module completes the expected communication-rate proof for Ordered Random Coding (ORC) in
Section III (`thm1_part_iii_comm_rate`, Remark 4, lines 157–163, 179, 184) and Section V Part iii
(line 328) of `arXiv:2406.08193v1`, combining the expected log-rank bound from
`ExpectedLogRankLimit` (`Theis & Yosri 2022`, Theorem 3.2) with the universal Zeta prefix code
and concave envelope `commRateBound` from `ZetaPrefixCode` (`Theis & Yosri 2022`, Theorem 3.3 and
Corollary 3.4):

* **Joint measurability via kernel Radon–Nikodym derivatives**: under
  `MeasurableSpace.CountableOrCountablyGenerated W W`, `Kernel.rnDeriv_eq_rnDeriv_measure` and
  `Kernel.measurable_rnDeriv` establish measurability of `w ↦ ∫ p, f (orcEncoder P Q w p.1 p.2)`,
  of `w ↦ (orcIndexLaw P Q w).real {k}`, of `w ↦ shannonEntropyReal (orcIndexLaw P Q w)`, and
  almost-everywhere measurability for variable-size codebooks `M : W → ℕ`.
* **Pointwise and expected entropy bounds**: `shannonEntropyReal_orcIndexLaw_le` and
  `thm1_part_iii_entropy_comm_rate`.
* **Theorem 1 Part iii & Remark 4 binary prefix-code rates**: fixed-codebook and variable-codebook
  expected communication-rate bounds `thm1_part_iii_comm_rate`, `thm1_part_iii_comm_rate_var`,
  `remark_conditional_comm_rate`, and `remark_conditional_comm_rate_var`, together with the
  abstract Kraft prefix-code rate bound `expected_zetaPrefixCodeLength_le_commRateBound`.

## Main declarations

* `Papers.arxiv_2406_08193.integral_orcEncoder_eq_integral_orcIndexLaw`
* `Papers.arxiv_2406_08193.measurable_integral_orcEncoder`
* `Papers.arxiv_2406_08193.measurable_orcIndexLaw_real_singleton`
* `Papers.arxiv_2406_08193.measurable_shannonEntropyReal_orcIndexLaw`
* `Papers.arxiv_2406_08193.aestronglyMeasurable_integral_orcEncoder_var`
* `Papers.arxiv_2406_08193.shannonEntropyReal_orcIndexLaw_le`
* `Papers.arxiv_2406_08193.thm1_part_iii_comm_rate`
* `Papers.arxiv_2406_08193.thm1_part_iii_comm_rate_var`
* `Papers.arxiv_2406_08193.remark_conditional_comm_rate`
* `Papers.arxiv_2406_08193.remark_conditional_comm_rate_var`
* `Papers.arxiv_2406_08193.thm1_part_iii_entropy_comm_rate`
* `Papers.arxiv_2406_08193.expected_zetaPrefixCodeLength_le_commRateBound`

## Source correspondence

* `main.tex`, Section III Theorem 1 Part iii (lines 157–163),
  Remark 4 (lines 179, 184), and Section V Part iii (line 328), after `Theis & Yosri 2022`,
  Theorems 3.1–3.3 and Corollary 3.4.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_08193

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2406_08193

/-! ### 1. Joint Measurability of ORC Expectations, Index Laws, and Entropy -/

section Measurability

variable {W : Type*} [MeasurableSpace W]

/-- Expectation of an observable `f : Fin N → ℝ` evaluated at `orcEncoder P Q w p.1 p.2` equals
its expectation under the marginal pushforward law `orcIndexLaw P Q w`. -/
theorem integral_orcEncoder_eq_integral_orcIndexLaw {N : ℕ} [NeZero N] (P : Kernel W W)
    (Q : Measure W) (w : W) (f : Fin N → ℝ) :
    ∫ p : (Fin N → W) × (Fin N → ℝ), f (orcEncoder P Q w p.1 p.2)
        ∂((codebookMeasure Q N).prod (orcGumbelTupleLaw N)) =
      ∫ k : Fin N, f k ∂(orcIndexLaw P Q w) := by
  rw [orcIndexLaw_def,
    integral_map (measurable_orcEncoder P Q w).aemeasurable
      measurable_from_top.aestronglyMeasurable]

private def kernelOrcEncoder [MeasurableSpace.CountableOrCountablyGenerated W W]
    {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) (w : W) (c : Fin N → W)
    (g : Fin N → ℝ) : Fin N :=
  firstArgmax fun i : Fin N ↦
    let r := (Kernel.rnDeriv P (Kernel.const W Q) w (c i)).toReal
    if r = 0 then (⊥ : WithBot ℝ) else ↑(Real.log r + orderedGumbel g i)

private lemma kernelScore_le_iff {r₁ r₂ g₁ g₂ : ℝ} :
    (if r₁ = 0 then (⊥ : WithBot ℝ) else ↑(Real.log r₁ + g₁)) ≤
        (if r₂ = 0 then (⊥ : WithBot ℝ) else ↑(Real.log r₂ + g₂)) ↔
      r₁ = 0 ∨ (r₂ ≠ 0 ∧ Real.log r₁ + g₁ ≤ Real.log r₂ + g₂) := by
  split_ifs with h1 h2 h2
  · simp [h1]
  · simp [h1]
  · simp [h1, h2]
  · simp only [WithBot.coe_le_coe, h1, false_or, h2, ne_eq, not_false_eq_true, true_and]

private theorem measurable_kernelOrcEncoder [MeasurableSpace.CountableOrCountablyGenerated W W]
    {N : ℕ} [NeZero N] (P : Kernel W W) (Q : Measure W) :
    Measurable (fun q : W × ((Fin N → W) × (Fin N → ℝ)) ↦
      kernelOrcEncoder P Q q.1 q.2.1 q.2.2) := by
  let kρ : W × ((Fin N → W) × (Fin N → ℝ)) → Fin N → ℝ := fun q i ↦
    (Kernel.rnDeriv P (Kernel.const W Q) q.1 (q.2.1 i)).toReal
  let kG : W × ((Fin N → W) × (Fin N → ℝ)) → Fin N → ℝ := fun q i ↦
    orderedGumbel q.2.2 i
  have hkρ : ∀ i : Fin N, Measurable (fun q ↦ kρ q i) := fun i ↦
    (Kernel.measurable_rnDeriv P (Kernel.const W Q)).ennreal_toReal.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
  have hkG : ∀ i : Fin N, Measurable (fun q ↦ kG q i) := fun i ↦
    (measurable_orderedGumbel_apply i).comp (measurable_snd.comp measurable_snd)
  refine measurable_firstArgmax fun j k ↦ ?_
  have heq : {q : W × ((Fin N → W) × (Fin N → ℝ)) |
        (if kρ q j = 0 then (⊥ : WithBot ℝ) else ↑(Real.log (kρ q j) + kG q j)) ≤
          (if kρ q k = 0 then (⊥ : WithBot ℝ) else ↑(Real.log (kρ q k) + kG q k))} =
      {q | kρ q j = 0} ∪
        ({q | kρ q k ≠ 0} ∩
          {q | Real.log (kρ q j) + kG q j ≤ Real.log (kρ q k) + kG q k}) := by
    ext q
    simp only [mem_ofPred_eq, kernelScore_le_iff, mem_union, mem_inter_iff]
  rw [heq]
  exact ((hkρ j) (measurableSet_singleton 0)).union
    (((hkρ k) (measurableSet_singleton 0)).compl.inter
      (measurableSet_le ((Real.measurable_log.comp (hkρ j)).add (hkG j))
        ((Real.measurable_log.comp (hkρ k)).add (hkG k))))

private theorem kernelOrcEncoder_ae_eq_orcEncoder
    [MeasurableSpace.CountableOrCountablyGenerated W W] {N : ℕ} [NeZero N]
    (P : Kernel W W) [IsMarkovKernel P] (Q : Measure W) [IsProbabilityMeasure Q] (w : W) :
    ∀ᵐ p ∂((codebookMeasure Q N).prod (orcGumbelTupleLaw N)),
      kernelOrcEncoder P Q w p.1 p.2 = orcEncoder P Q w p.1 p.2 := by
  have hae0 : Kernel.rnDeriv P (Kernel.const W Q) w =ᵐ[(Kernel.const W Q) w]
      (P w).rnDeriv ((Kernel.const W Q) w) := Kernel.rnDeriv_eq_rnDeriv_measure
  rw [Kernel.const_apply] at hae0
  have hae_Q : (fun x ↦ (Kernel.rnDeriv P (Kernel.const W Q) w x).toReal) =ᵐ[Q]
      rnDensity P Q w :=
    hae0.mono fun x hx ↦ by
      change (Kernel.rnDeriv P (Kernel.const W Q) w x).toReal = ((P w).rnDeriv Q x).toReal
      rw [hx]
  have hae_cb : ∀ᵐ c : Fin N → W ∂(codebookMeasure Q N), ∀ i : Fin N,
      (Kernel.rnDeriv P (Kernel.const W Q) w (c i)).toReal = rnDensity P Q w (c i) := by
    rw [codebookMeasure_def]
    exact ae_all_iff.mpr fun i ↦
      (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ Q) i).quasiMeasurePreserving.ae hae_Q
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_cb] with ⟨c, g⟩ hc
  simp only [kernelOrcEncoder, orcEncoder_def, orcScore_def]
  congr 1
  ext i
  simp only [hc i]

/-- Under `MeasurableSpace.CountableOrCountablyGenerated W W`, the expected value of any function
`f : Fin N → ℝ` of `orcEncoder P Q w` is measurable in `w`. -/
theorem measurable_integral_orcEncoder [MeasurableSpace.CountableOrCountablyGenerated W W]
    {N : ℕ} [NeZero N] (P : Kernel W W) [IsMarkovKernel P] (Q : Measure W)
    [IsProbabilityMeasure Q] (f : Fin N → ℝ) :
    Measurable (fun w ↦
      ∫ p : (Fin N → W) × (Fin N → ℝ), f (orcEncoder P Q w p.1 p.2)
        ∂((codebookMeasure Q N).prod (orcGumbelTupleLaw N))) := by
  have heq : (fun w ↦ ∫ p : (Fin N → W) × (Fin N → ℝ), f (orcEncoder P Q w p.1 p.2)
        ∂((codebookMeasure Q N).prod (orcGumbelTupleLaw N))) =
      fun w ↦ ∫ p : (Fin N → W) × (Fin N → ℝ), f (kernelOrcEncoder P Q w p.1 p.2)
        ∂((codebookMeasure Q N).prod (orcGumbelTupleLaw N)) := by
    ext w
    refine integral_congr_ae ?_
    filter_upwards [kernelOrcEncoder_ae_eq_orcEncoder P Q w] with p hp
    rw [hp]
  rw [heq]
  have hm : Measurable (fun q : W × ((Fin N → W) × (Fin N → ℝ)) ↦
      f (kernelOrcEncoder P Q q.1 q.2.1 q.2.2)) :=
    measurable_from_top.comp (measurable_kernelOrcEncoder P Q)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Under `MeasurableSpace.CountableOrCountablyGenerated W W`, each atom probability
`w ↦ (orcIndexLaw P Q w).real {k}` is measurable in `w`. -/
theorem measurable_orcIndexLaw_real_singleton [MeasurableSpace.CountableOrCountablyGenerated W W]
    {N : ℕ} [NeZero N] (P : Kernel W W) [IsMarkovKernel P] (Q : Measure W)
    [IsProbabilityMeasure Q] (k : Fin N) :
    Measurable (fun w ↦ (orcIndexLaw (N := N) P Q w).real {k}) := by
  have heq : (fun w ↦ (orcIndexLaw (N := N) P Q w).real {k}) =
      fun w ↦ ∫ p : (Fin N → W) × (Fin N → ℝ),
        (if orcEncoder P Q w p.1 p.2 = k then (1 : ℝ) else 0)
        ∂((codebookMeasure Q N).prod (orcGumbelTupleLaw N)) := by
    ext w
    calc (orcIndexLaw (N := N) P Q w).real {k}
        = ∫ j : Fin N, (if j = k then (1 : ℝ) else 0) ∂(orcIndexLaw P Q w) := by
          have hind : (fun j : Fin N ↦ if j = k then (1 : ℝ) else 0) =
              ({k} : Set (Fin N)).indicator (fun _ ↦ (1 : ℝ)) := by
            ext j
            simp [Set.indicator]
          rw [hind, integral_indicator_const 1 (measurableSet_singleton k), smul_eq_mul, mul_one]
      _ = ∫ p : (Fin N → W) × (Fin N → ℝ),
            (if orcEncoder P Q w p.1 p.2 = k then (1 : ℝ) else 0)
            ∂((codebookMeasure Q N).prod (orcGumbelTupleLaw N)) :=
          (integral_orcEncoder_eq_integral_orcIndexLaw P Q w
            (fun j ↦ if j = k then 1 else 0)).symm
  rw [heq]
  exact measurable_integral_orcEncoder P Q fun j ↦ if j = k then 1 else 0

/-- Under `MeasurableSpace.CountableOrCountablyGenerated W W`, the discrete Shannon entropy
`w ↦ shannonEntropyReal (orcIndexLaw P Q w)` is measurable in `w`. -/
theorem measurable_shannonEntropyReal_orcIndexLaw
    [MeasurableSpace.CountableOrCountablyGenerated W W] {N : ℕ} [NeZero N]
    (P : Kernel W W) [IsMarkovKernel P] (Q : Measure W) [IsProbabilityMeasure Q] :
    Measurable (fun w ↦ InformationTheory.shannonEntropyReal (orcIndexLaw (N := N) P Q w)) := by
  simp_rw [InformationTheory.shannonEntropyReal_def]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    Real.continuous_negMulLog.measurable.comp (measurable_orcIndexLaw_real_singleton P Q k)

/-- Under `MeasurableSpace.CountableOrCountablyGenerated W W`, for any variable codebook size
`M : W → ℕ` with `1 ≤ M w` everywhere and `AEMeasurable M ν`, the variable-size expected
functional `w ↦ ∫ p, f (orcEncoder P Q w p.1 p.2 : ℕ)` is `AEStronglyMeasurable` with respect
to `ν`. -/
theorem aestronglyMeasurable_integral_orcEncoder_var
    [MeasurableSpace.CountableOrCountablyGenerated W W]
    (P : Kernel W W) [IsMarkovKernel P] (Q : Measure W) [IsProbabilityMeasure Q]
    (ν : Measure W) {M : W → ℕ} (hM_ge : ∀ w, 1 ≤ M w) (hM_meas : AEMeasurable M ν)
    (f : ℕ → ℝ) :
    AEStronglyMeasurable (fun w ↦
      have : NeZero (M w) := ⟨Nat.ne_of_gt (hM_ge w)⟩
      ∫ p : (Fin (M w) → W) × (Fin (M w) → ℝ), f (orcEncoder P Q w p.1 p.2 : ℕ)
        ∂((codebookMeasure Q (M w)).prod (orcGumbelTupleLaw (M w)))) ν := by
  let g : ℕ → W → ℝ := fun m w ↦
    if hm : m = 0 then 0 else
      have : NeZero m := ⟨hm⟩
      ∫ p : (Fin m → W) × (Fin m → ℝ), f (orcEncoder P Q w p.1 p.2 : ℕ)
        ∂((codebookMeasure Q m).prod (orcGumbelTupleLaw m))
  have hg_meas : ∀ m : ℕ, Measurable (g m) := fun m ↦ by
    dsimp only [g]
    split_ifs with hm
    · exact measurable_const
    · have : NeZero m := ⟨hm⟩
      exact measurable_integral_orcEncoder P Q fun k : Fin m ↦ f (k : ℕ)
  let M' : W → ℕ := hM_meas.mk M
  have hM'_meas : Measurable M' := hM_meas.measurable_mk
  have hM'_ae : M =ᵐ[ν] M' := hM_meas.ae_eq_mk
  have hcomp_meas : Measurable (fun w ↦ g (M' w) w) := by
    intro s hs
    have hpre : (fun w ↦ g (M' w) w) ⁻¹' s = ⋃ m : ℕ, (M' ⁻¹' {m}) ∩ (g m ⁻¹' s) := by
      ext w
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
      exact ⟨fun h ↦ ⟨M' w, rfl, h⟩, fun ⟨m, hm, h⟩ ↦ hm ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun m ↦
      (hM'_meas (measurableSet_singleton m)).inter ((hg_meas m) hs)
  have hae : (fun w ↦
      have : NeZero (M w) := ⟨Nat.ne_of_gt (hM_ge w)⟩
      ∫ p : (Fin (M w) → W) × (Fin (M w) → ℝ), f (orcEncoder P Q w p.1 p.2 : ℕ)
        ∂((codebookMeasure Q (M w)).prod (orcGumbelTupleLaw (M w)))) =ᵐ[ν]
      fun w ↦ g (M' w) w :=
    hM'_ae.mono fun w hw ↦ by
      have hm0 : M w ≠ 0 := Nat.ne_of_gt (hM_ge w)
      calc (have : NeZero (M w) := ⟨hm0⟩
            ∫ p : (Fin (M w) → W) × (Fin (M w) → ℝ), f (orcEncoder P Q w p.1 p.2 : ℕ)
              ∂((codebookMeasure Q (M w)).prod (orcGumbelTupleLaw (M w))))
          = g (M w) w := by simp only [g, hm0, ↓reduceDIte]
        _ = g (M' w) w := congrArg (fun m ↦ g m w) hw
  exact hcomp_meas.aestronglyMeasurable.congr hae.symm

end Measurability

/-! ### 2. Pointwise Entropy Bound and Measurability-Abstracted Integral Helpers -/

section AbstractCommunicationRate

variable {W : Type*} [MeasurableSpace W]

/-- **Pointwise Entropy Bound for the ORC Index Law** (`Theis & Yosri 2022`, Theorems 3.2–3.3):
for any codebook size $N \ge 1$ and $w \in \mathcal{W}$ with $D_{\mathrm{KL}}(P_{\hat{W}|W=w} \| Q)
< \infty$,
$$H(K_{\mathrm{ORC}}) \le L_w + \log(L_w + 1) + 4.$$ -/
theorem shannonEntropyReal_orcIndexLaw_le {N : ℕ} [NeZero N] (P : Kernel W W)
    [IsMarkovKernel P] (Q : Measure W) [IsProbabilityMeasure Q] (w : W)
    (hkl : klDiv (P w) Q ≠ ⊤) :
    InformationTheory.shannonEntropyReal (orcIndexLaw (N := N) P Q w) ≤
      commRateBound (pointwiseKL P Q w) := by
  have hrank := expectedLogRank_orcIndexLaw_le (N := N) P Q w hkl
  have hkl_nn : 0 ≤ pointwiseKL P Q w := pointwiseKL_nonneg P Q w
  have hμ : 0 ≤ pointwiseKL P Q w + (1 + Real.exp (-1)) := by positivity
  have hent := shannonEntropyReal_le_of_expectedLogRank_le (orcIndexLaw (N := N) P Q w) hμ hrank
  have hshift := shift_one_add_exp_neg_one_le_commRateBound hkl_nn
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  linarith

private theorem integrable_commRateBound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_nn : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (hX_int : Integrable X P) :
    Integrable (fun ω ↦ commRateBound (X ω)) P := by
  have hm : AEStronglyMeasurable (fun ω ↦ commRateBound (X ω)) P := by
    simp_rw [commRateBound_def]
    exact (hX_int.aestronglyMeasurable.add ((Real.measurable_log.comp_aemeasurable
      (hX_int.aemeasurable.add aemeasurable_const)).aestronglyMeasurable)).add
      aestronglyMeasurable_const
  refine ((hX_int.const_mul 2).fun_add (integrable_const 4)).mono' hm ?_
  filter_upwards [hX_nn] with ω hω
  simp only [commRateBound_def, Real.norm_eq_abs]
  have h1 := Real.log_nonneg (by linarith : 1 ≤ X ω + 1)
  have h2 := (Real.log_le_log (by linarith) (Real.add_one_le_exp (X ω))).trans_eq
    (Real.log_exp (X ω))
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Pointwise affine upper bound on the expected `natZetaBinaryCode` length under `orcEncoder`. -/
theorem log_two_mul_integral_natZetaBinaryCode_orcEncoder_le {N : ℕ} [NeZero N]
    (P : Kernel W W) [IsMarkovKernel P] (Q : Measure W) [IsProbabilityMeasure Q]
    (w : W) (hkl : klDiv (P w) Q ≠ ⊤) {C : ℝ} (hC : 0 ≤ C) :
    Real.log 2 * ∫ p : (Fin N → W) × (Fin N → ℝ),
      ((natZetaBinaryCode (C + (1 + Real.exp (-1)))
        (orcEncoder P Q w p.1 p.2 : ℕ)).length : ℝ)
      ∂((codebookMeasure Q N).prod (orcGumbelTupleLaw N)) ≤
      Real.log (C + (1 + Real.exp (-1)) + 2) +
        (1 + (C + (1 + Real.exp (-1)) + 1)⁻¹) *
          (pointwiseKL P Q w + (1 + Real.exp (-1))) + Real.log 2 := by
  set μ_rank : ℝ := C + (1 + Real.exp (-1))
  have hμ : 0 ≤ μ_rank := by positivity
  simp_rw [length_natZetaBinaryCode]
  have h_eq : ∫ p : (Fin N → W) × (Fin N → ℝ),
        (zetaBinaryCodeLength μ_rank (orcEncoder P Q w p.1 p.2 : ℕ) : ℝ)
        ∂((codebookMeasure Q N).prod (orcGumbelTupleLaw N)) =
      ∫ k : Fin N, (zetaBinaryCodeLength μ_rank (k : ℕ) : ℝ) ∂(orcIndexLaw P Q w) :=
    integral_orcEncoder_eq_integral_orcIndexLaw P Q w
      (fun k ↦ (zetaBinaryCodeLength μ_rank (k : ℕ) : ℝ))
  rw [h_eq]
  have hlin := integral_zetaBinaryCodeLength_le_linear (orcIndexLaw (N := N) P Q w) hμ
  have hrank := expectedLogRank_orcIndexLaw_le (N := N) P Q w hkl
  have hcoeff : 0 ≤ 1 + (μ_rank + 1)⁻¹ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hrank hcoeff
  linarith

/-- `[CountableOrCountablyGenerated]`-free variable-size communication-rate bound assuming explicit
`AEStronglyMeasurable` on the outer `w`-integral. -/
theorem integral_natZetaBinaryCode_orcEncoder_var_le_of_aestronglyMeasurable
    (P : Kernel W W) [IsMarkovKernel P] (Q P_W : Measure W) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P_W] (M : W → ℕ) (hM_ge : ∀ w, 1 ≤ M w)
    (hkl : ∀ w, klDiv (P w) Q ≠ ⊤) (hKL_int : Integrable (pointwiseKL P Q) P_W)
    (h_meas : AEStronglyMeasurable (fun w ↦
      have : NeZero (M w) := ⟨Nat.ne_of_gt (hM_ge w)⟩
      ∫ p : (Fin (M w) → W) × (Fin (M w) → ℝ),
        ((natZetaBinaryCode ((∫ w', pointwiseKL P Q w' ∂P_W) + (1 + Real.exp (-1)))
          (orcEncoder P Q w p.1 p.2 : ℕ)).length : ℝ)
        ∂((codebookMeasure Q (M w)).prod (orcGumbelTupleLaw (M w)))) P_W) :
    Real.log 2 * ∫ w,
      (have : NeZero (M w) := ⟨Nat.ne_of_gt (hM_ge w)⟩
       ∫ p : (Fin (M w) → W) × (Fin (M w) → ℝ),
         ((natZetaBinaryCode ((∫ w', pointwiseKL P Q w' ∂P_W) + (1 + Real.exp (-1)))
           (orcEncoder P Q w p.1 p.2 : ℕ)).length : ℝ)
         ∂((codebookMeasure Q (M w)).prod (orcGumbelTupleLaw (M w)))) ∂P_W ≤
      commRateBound (∫ w, pointwiseKL P Q w ∂P_W) := by
  set C : ℝ := ∫ w, pointwiseKL P Q w ∂P_W
  set μ_rank : ℝ := C + (1 + Real.exp (-1))
  set c_bin := natZetaBinaryCode μ_rank
  have hC : 0 ≤ C := integral_nonneg fun w ↦ pointwiseKL_nonneg P Q w
  have hμ : 0 ≤ μ_rank := by positivity
  let a : ℝ := Real.log (μ_rank + 2)
  let b : ℝ := 1 + (μ_rank + 1)⁻¹
  let rhs : W → ℝ := fun w ↦ a + b * (pointwiseKL P Q w + (1 + Real.exp (-1))) + Real.log 2
  have hrhs_int : Integrable rhs P_W :=
    ((integrable_const a).fun_add ((hKL_int.fun_add (integrable_const _)).const_mul b)).fun_add
      (integrable_const _)
  let g : W → ℝ := fun w ↦
    have : NeZero (M w) := ⟨Nat.ne_of_gt (hM_ge w)⟩
    ∫ p : (Fin (M w) → W) × (Fin (M w) → ℝ),
      ((c_bin (orcEncoder P Q w p.1 p.2 : ℕ)).length : ℝ)
      ∂((codebookMeasure Q (M w)).prod (orcGumbelTupleLaw (M w)))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hg_nn : ∀ w, 0 ≤ g w := fun w ↦ by
    dsimp only [g]
    have : NeZero (M w) := ⟨Nat.ne_of_gt (hM_ge w)⟩
    exact integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hpt : ∀ w, Real.log 2 * g w ≤ rhs w := fun w ↦ by
    have : NeZero (M w) := ⟨Nat.ne_of_gt (hM_ge w)⟩
    exact log_two_mul_integral_natZetaBinaryCode_orcEncoder_le (N := M w) P Q w (hkl w) hC
  have hg_int : Integrable g P_W := by
    refine (hrhs_int.const_mul (Real.log 2)⁻¹).mono' h_meas (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn w)]
    have hle := mul_le_mul_of_nonneg_left (hpt w) (inv_nonneg.mpr hlog2_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hlog2_pos.ne', one_mul] at hle
  rw [← integral_const_mul]
  have hmono := integral_mono (hg_int.const_mul (Real.log 2)) hrhs_int hpt
  have hrhs_val : ∫ w, rhs w ∂P_W = a + b * μ_rank + Real.log 2 := by
    dsimp only [rhs]
    rw [integral_add ((integrable_const a).fun_add
          ((hKL_int.fun_add (integrable_const _)).const_mul b)) (integrable_const _),
      integral_add (integrable_const a) ((hKL_int.fun_add (integrable_const _)).const_mul b),
      integral_const, integral_const, integral_const_mul,
      integral_add hKL_int (integrable_const _), integral_const, probReal_univ]
    simp only [smul_eq_mul, one_mul, C, μ_rank]
  have hlog_bd := log_add_two_add_mul_le hμ
  have hshift := shift_one_add_exp_neg_one_le_commRateBound hC
  dsimp only [a, b, μ_rank] at hrhs_val hmono
  linarith

/-- `[CountableOrCountablyGenerated]`-free fixed-size communication-rate bound assuming explicit
`AEStronglyMeasurable` on the outer `w`-integral. -/
theorem integral_natZetaBinaryCode_orcEncoder_le_of_aestronglyMeasurable {N : ℕ} [NeZero N]
    (P : Kernel W W) [IsMarkovKernel P] (Q P_W : Measure W) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P_W] (hkl : ∀ w, klDiv (P w) Q ≠ ⊤)
    (hKL_int : Integrable (pointwiseKL P Q) P_W)
    (h_meas : AEStronglyMeasurable (fun w ↦
      ∫ p : (Fin N → W) × (Fin N → ℝ),
        ((natZetaBinaryCode ((∫ w', pointwiseKL P Q w' ∂P_W) + (1 + Real.exp (-1)))
          (orcEncoder P Q w p.1 p.2 : ℕ)).length : ℝ)
        ∂((codebookMeasure Q N).prod (orcGumbelTupleLaw N))) P_W) :
    ∃ c_bin : Fin N → List Bool, InformationTheory.IsPrefixFreeCode c_bin ∧
      Real.log 2 * ∫ w, (∫ p : (Fin N → W) × (Fin N → ℝ),
        ((c_bin (orcEncoder P Q w p.1 p.2)).length : ℝ)
        ∂((codebookMeasure Q N).prod (orcGumbelTupleLaw N))) ∂P_W ≤
        commRateBound (∫ w, pointwiseKL P Q w ∂P_W) := by
  set C : ℝ := ∫ w, pointwiseKL P Q w ∂P_W
  have hC : 0 ≤ C := integral_nonneg fun w ↦ pointwiseKL_nonneg P Q w
  have hμ : 0 ≤ C + (1 + Real.exp (-1)) := by positivity
  refine ⟨fun k : Fin N ↦ natZetaBinaryCode (C + (1 + Real.exp (-1))) (k : ℕ),
    isPrefixFreeCode_fin_natZetaBinaryCode hμ, ?_⟩
  exact integral_natZetaBinaryCode_orcEncoder_var_le_of_aestronglyMeasurable P Q P_W
    (fun _ ↦ N) (fun _ ↦ Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) hkl hKL_int h_meas

/-- `[CountableOrCountablyGenerated]`-free expected Shannon entropy bound assuming explicit
`AEStronglyMeasurable` on `w ↦ shannonEntropyReal (orcIndexLaw P Q w)`. -/
theorem integral_shannonEntropyReal_orcIndexLaw_le_of_aestronglyMeasurable
    {N : ℕ} [NeZero N] (P : Kernel W W) [IsMarkovKernel P] (Q P_W : Measure W)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P_W]
    (hkl : ∀ w, klDiv (P w) Q ≠ ⊤) (hKL_int : Integrable (pointwiseKL P Q) P_W)
    (h_meas : AEStronglyMeasurable (fun w ↦
      InformationTheory.shannonEntropyReal (orcIndexLaw (N := N) P Q w)) P_W) :
    ∫ w, InformationTheory.shannonEntropyReal (orcIndexLaw (N := N) P Q w) ∂P_W ≤
      commRateBound (∫ w, pointwiseKL P Q w ∂P_W) := by
  have hcomm_int := integrable_commRateBound (ae_of_all _ (pointwiseKL_nonneg P Q)) hKL_int
  have hent_int : Integrable (fun w ↦
      InformationTheory.shannonEntropyReal (orcIndexLaw (N := N) P Q w)) P_W := by
    refine hcomm_int.mono' h_meas (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (InformationTheory.shannonEntropyReal_nonneg _)]
    exact shannonEntropyReal_orcIndexLaw_le P Q w (hkl w)
  have hmono := integral_mono hent_int hcomm_int fun w ↦
    shannonEntropyReal_orcIndexLaw_le (N := N) P Q w (hkl w)
  exact hmono.trans (integral_commRateBound_le P_W (ae_of_all _ (pointwiseKL_nonneg P Q)) hKL_int)

end AbstractCommunicationRate

/-! ### 3. Theorem 1 Part iii and Remark 4 Communication Rate Guarantees -/

section CommunicationRate

variable {W : Type*} [MeasurableSpace W]

/-- **Variable-Size Expected Communication Rate (`main.tex`, Theorem 1 Part iii, lines 157–163,
328)**: for any variable codebook size `M : W → ℕ` (`1 ≤ M w`, `AEMeasurable M P_W`), the
constructive universal prefix code `natZetaBinaryCode (C + 1 + e⁻¹)` is prefix-free on `ℕ` and
achieves expected bit-length scaled by `log 2` at most `commRateBound C`. -/
theorem thm1_part_iii_comm_rate_var [MeasurableSpace.CountableOrCountablyGenerated W W]
    (P : Kernel W W) [IsMarkovKernel P] (Q P_W : Measure W) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P_W] (M : W → ℕ) (hM_ge : ∀ w, 1 ≤ M w)
    (hM_meas : AEMeasurable M P_W) (hkl : ∀ w, klDiv (P w) Q ≠ ⊤)
    (hKL_int : Integrable (pointwiseKL P Q) P_W) :
    let C := ∫ w, pointwiseKL P Q w ∂P_W
    let c_bin := natZetaBinaryCode (C + (1 + Real.exp (-1)))
    InformationTheory.IsPrefixFreeCode c_bin ∧
      Real.log 2 * ∫ w,
        (have : NeZero (M w) := ⟨Nat.ne_of_gt (hM_ge w)⟩
         ∫ p : (Fin (M w) → W) × (Fin (M w) → ℝ),
           ((c_bin (orcEncoder P Q w p.1 p.2 : ℕ)).length : ℝ)
           ∂((codebookMeasure Q (M w)).prod (orcGumbelTupleLaw (M w)))) ∂P_W ≤
        commRateBound C := by
  have hC : 0 ≤ ∫ w, pointwiseKL P Q w ∂P_W := integral_nonneg fun w ↦ pointwiseKL_nonneg P Q w
  have hμ : 0 ≤ (∫ w, pointwiseKL P Q w ∂P_W) + (1 + Real.exp (-1)) := by positivity
  refine ⟨isPrefixFreeCode_natZetaBinaryCode hμ, ?_⟩
  exact integral_natZetaBinaryCode_orcEncoder_var_le_of_aestronglyMeasurable P Q P_W M hM_ge
    hkl hKL_int (aestronglyMeasurable_integral_orcEncoder_var P Q P_W hM_ge hM_meas
      fun k ↦ ((natZetaBinaryCode ((∫ w', pointwiseKL P Q w' ∂P_W) +
        (1 + Real.exp (-1))) k).length : ℝ))

/-- **Theorem 1 Part iii (Expected Communication Rate)** (`main.tex`, lines 157–163, 328):
for $C = \mathbb{E}_{W \sim P_W}[D_{\mathrm{KL}}(P_{\hat{W}|W} \| Q)]$, there exists an injective
binary prefix-free code `c_bin : Fin N → List Bool` such that the expected communication cost
`(log 2) * 𝔼_W[𝔼[|c_bin (orcEncoder P Q W U G)|]]` under `marginalModelMeasure μ n P_W_S` is at
most `C + log(C + 1) + 4`. -/
theorem thm1_part_iii_comm_rate [MeasurableSpace.CountableOrCountablyGenerated W W]
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ)
    (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] (P : Kernel W W) [IsMarkovKernel P]
    (Q : Measure W) [IsProbabilityMeasure Q] {N : ℕ} [NeZero N]
    (hkl : ∀ w, klDiv (P w) Q ≠ ⊤)
    (hKL_int : Integrable (pointwiseKL P Q) (marginalModelMeasure μ n P_W_S)) :
    ∃ c_bin : Fin N → List Bool, InformationTheory.IsPrefixFreeCode c_bin ∧
      Real.log 2 * ∫ w, (∫ p : (Fin N → W) × (Fin N → ℝ),
        ((c_bin (orcEncoder P Q w p.1 p.2)).length : ℝ)
        ∂((codebookMeasure Q N).prod (orcGumbelTupleLaw N)))
        ∂(marginalModelMeasure μ n P_W_S) ≤
        commRateBound (∫ w, pointwiseKL P Q w ∂(marginalModelMeasure μ n P_W_S)) :=
  integral_natZetaBinaryCode_orcEncoder_le_of_aestronglyMeasurable P Q
    (marginalModelMeasure μ n P_W_S) hkl hKL_int
    (measurable_integral_orcEncoder P Q fun k : Fin N ↦
      ((natZetaBinaryCode ((∫ w', pointwiseKL P Q w' ∂(marginalModelMeasure μ n P_W_S)) +
        (1 + Real.exp (-1))) (k : ℕ)).length : ℝ)).aestronglyMeasurable

/-- **Remark 4 Conditional Communication Rate** (`main.tex`, Section III, lines 179 and 184):
for any fixed sample $s$, there exists an injective binary prefix-free code
`c_bin : Fin N → List Bool` achieving conditional expected communication cost under `W ~ P_W_S s`
at most `C_s + log(C_s + 1) + 4`. -/
theorem remark_conditional_comm_rate [MeasurableSpace.CountableOrCountablyGenerated W W]
    {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] (P : Kernel W W) [IsMarkovKernel P]
    (Q : Measure W) [IsProbabilityMeasure Q] {N : ℕ} [NeZero N] (s : Fin n → Z)
    (hkl : ∀ w, klDiv (P w) Q ≠ ⊤) (hKL_int : Integrable (pointwiseKL P Q) (P_W_S s)) :
    ∃ c_bin : Fin N → List Bool, InformationTheory.IsPrefixFreeCode c_bin ∧
      Real.log 2 * ∫ w, (∫ p : (Fin N → W) × (Fin N → ℝ),
        ((c_bin (orcEncoder P Q w p.1 p.2)).length : ℝ)
        ∂((codebookMeasure Q N).prod (orcGumbelTupleLaw N)))
        ∂(P_W_S s) ≤
        commRateBound (∫ w, pointwiseKL P Q w ∂(P_W_S s)) :=
  integral_natZetaBinaryCode_orcEncoder_le_of_aestronglyMeasurable P Q (P_W_S s) hkl hKL_int
    (measurable_integral_orcEncoder P Q fun k : Fin N ↦
      ((natZetaBinaryCode ((∫ w', pointwiseKL P Q w' ∂(P_W_S s)) +
        (1 + Real.exp (-1))) (k : ℕ)).length : ℝ)).aestronglyMeasurable

/-- **Remark 4 Variable-Size Conditional Communication Rate** (`main.tex`, Section III, lines 179,
184): for any fixed sample $s$ and variable codebook size `M : W → ℕ` (`1 ≤ M w`,
`AEMeasurable M (P_W_S s)`), `natZetaBinaryCode (C_s + 1 + e⁻¹)` achieves conditional expected
communication cost under `W ~ P_W_S s` at most `C_s + log(C_s + 1) + 4`. -/
theorem remark_conditional_comm_rate_var [MeasurableSpace.CountableOrCountablyGenerated W W]
    {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] (P : Kernel W W) [IsMarkovKernel P]
    (Q : Measure W) [IsProbabilityMeasure Q] (M : W → ℕ) (hM_ge : ∀ w, 1 ≤ M w)
    (s : Fin n → Z) (hM_meas : AEMeasurable M (P_W_S s)) (hkl : ∀ w, klDiv (P w) Q ≠ ⊤)
    (hKL_int : Integrable (pointwiseKL P Q) (P_W_S s)) :
    let C := ∫ w, pointwiseKL P Q w ∂(P_W_S s)
    let c_bin := natZetaBinaryCode (C + (1 + Real.exp (-1)))
    InformationTheory.IsPrefixFreeCode c_bin ∧
      Real.log 2 * ∫ w,
        (have : NeZero (M w) := ⟨Nat.ne_of_gt (hM_ge w)⟩
         ∫ p : (Fin (M w) → W) × (Fin (M w) → ℝ),
           ((c_bin (orcEncoder P Q w p.1 p.2 : ℕ)).length : ℝ)
           ∂((codebookMeasure Q (M w)).prod (orcGumbelTupleLaw (M w))))
        ∂(P_W_S s) ≤
        commRateBound C :=
  thm1_part_iii_comm_rate_var P Q (P_W_S s) M hM_ge hM_meas hkl hKL_int

/-- **Theorem 1 Part iii Shannon Entropy Bound** (`main.tex`, lines 157–161, 328):
for $C = \mathbb{E}_{W \sim P_W}[D_{\mathrm{KL}}(P_{\hat{W}|W} \| Q)]$, the expected discrete
Shannon
entropy of `orcIndexLaw P Q W` over `W ~ marginalModelMeasure μ n P_W_S` is at most
`C + log(C + 1) + 4`. -/
theorem thm1_part_iii_entropy_comm_rate [MeasurableSpace.CountableOrCountablyGenerated W W]
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ)
    (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S] (P : Kernel W W) [IsMarkovKernel P]
    (Q : Measure W) [IsProbabilityMeasure Q] {N : ℕ} [NeZero N]
    (hkl : ∀ w, klDiv (P w) Q ≠ ⊤)
    (hKL_int : Integrable (pointwiseKL P Q) (marginalModelMeasure μ n P_W_S)) :
    ∫ w, InformationTheory.shannonEntropyReal (orcIndexLaw (N := N) P Q w)
        ∂(marginalModelMeasure μ n P_W_S) ≤
      commRateBound (∫ w, pointwiseKL P Q w ∂(marginalModelMeasure μ n P_W_S)) :=
  integral_shannonEntropyReal_orcIndexLaw_le_of_aestronglyMeasurable P Q
    (marginalModelMeasure μ n P_W_S) hkl hKL_int
    (measurable_shannonEntropyReal_orcIndexLaw P Q).aestronglyMeasurable

/-- **Universal Kraft Prefix-Code Rate Bound** (`Theis & Yosri 2022`, Theorem 3.3 &
Corollary 3.4): for any marginal index distribution $\nu$ on `Fin N` satisfying
$\mathbb{E}_{K \sim \nu}[\log(K + 1)] \le C + e^{-1}$ with $C \ge 0$, the universal prefix code
`zetaPrefixCodeLength (C + Real.exp (-1))` satisfies Kraft's inequality and achieves expected
integer codeword length at most `C + log(C + 1) + 4`. -/
theorem expected_zetaPrefixCodeLength_le_commRateBound {N : ℕ} (ν : Measure (Fin N))
    [IsProbabilityMeasure ν] {C : ℝ} (hC : 0 ≤ C)
    (hrank : ∫ k : Fin N, Real.log ((k : ℝ) + 1) ∂ν ≤ C + Real.exp (-1)) :
    (∑ k : Fin N, Real.exp (-(zetaPrefixCodeLength (C + Real.exp (-1)) k : ℝ)) ≤ 1) ∧
      (∫ k : Fin N, (zetaPrefixCodeLength (C + Real.exp (-1)) k : ℝ) ∂ν ≤ commRateBound C) := by
  have hμ : 0 ≤ C + Real.exp (-1) := add_nonneg hC (Real.exp_pos (-1)).le
  have hlen := integral_zetaPrefixCodeLength_le ν hμ hrank
  have hshift := shift_one_add_exp_neg_one_le_commRateBound hC
  have hlog : Real.log (C + Real.exp (-1) + 1) ≤ Real.log (C + (1 + Real.exp (-1)) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  exact ⟨kraft_sum_zetaPrefixCodeLength_le_one hμ, by linarith⟩

end CommunicationRate

end Papers.arxiv_2406_08193
