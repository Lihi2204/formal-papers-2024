module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cinquini, Isacco Beretta, Salvatore
   Ruggieri, Isabel Valera, "A Practical Approach to Causal Inference over Time",
   arXiv:2410.10502 (v1), https://arxiv.org/abs/2410.10502, DOI:
   https://doi.org/10.1609/aaai.v39i14.33626. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10502.LinearProcessBase
public import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Mathlib.Analysis.Matrix.LDL
public import TauCeti.Analysis.Matrix.LDL
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
public import TauCeti.MeasureTheory.Function.TendstoInDistribution

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Multivariate Linear Process CLT and Cholesky/LDL Identification

Formalizes Appendix B.1 (`appendices/B-svar-properties.tex`, lines 80–115) of
`arXiv:2410.10502v1`:

1. **Multivariate linear process CLT (`thm:teorem_hamilton`)**: `L²` truncation approximation
   of `tTransform` via white-noise cancellation + `MultivariateDelta` + `PolyaSlutsky`, for both
   general absolutely summable `MA(∞)` processes (`tendstoInDistribution_maSeries_centered`,
   `tendstoInDistribution_tTransform_maSeries`) and stable `VAR(p)` solutions
   (`VectorAR.IsStable.tendstoInDistribution_tTransform`).
2. **Cholesky and LDL factorization compatibility**: `varAsympCov`, `isSemidefLDLT_varAsympCov`,
   `ldl_lower_eq_lagOne_inv`, and `cholesky_eq_lagOne_inv_mul_sqrt` identifying `L = Φ(1)` and
   `D = Σ_u`.

## Main declarations

- `Papers.arxiv_2410_10502.tendstoInDistribution_maSeries_centered`,
  `Papers.arxiv_2410_10502.tendstoInDistribution_tTransform_maSeries`,
  `Papers.arxiv_2410_10502.VectorAR.IsStable.tendstoInDistribution_tTransform`
- `Papers.arxiv_2410_10502.varAsympCov`, `Papers.arxiv_2410_10502.isSemidefLDLT_varAsympCov`,
  `Papers.arxiv_2410_10502.ldl_lower_eq_lagOne_inv`,
  `Papers.arxiv_2410_10502.cholesky_eq_lagOne_inv_mul_sqrt`

## Source correspondence

- `appendices/B-svar-properties.tex`: Section B.1
  (`\label{thm:teorem_hamilton}`, lines 80–115).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix NNReal ENNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2410_10502

section HamiltonCLT

private lemma eLpNorm_diff_whiteNoise_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u : ℤ → Ω → EuclideanSpace ℝ ι}
    {covU : Matrix ι ι ℝ} (hu : IsVecWhiteNoise u covU P) {t l : ℕ} (ht : 1 ≤ t) :
    eLpNorm (fun ω ↦ (√(t : ℝ))⁻¹ •
      (∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u (i - (l : ℤ)) ω -
        ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω)) 2 P ≤
      ENNReal.ofReal (Real.sqrt (2 * ((min t l : ℝ) / (t : ℝ)) * covU.trace)) := by
  let A : Finset ℤ := Finset.Icc (1 - (l : ℤ)) ((t : ℤ) - (l : ℤ))
  let B : Finset ℤ := Finset.Icc (1 : ℤ) (t : ℤ)
  let c : ℤ → ℝ := fun j ↦ (if j ∈ A then (1 : ℝ) else 0) - (if j ∈ B then 1 else 0)
  have hdiff_eq (ω : Ω) :
      (∑ i ∈ B, u (i - (l : ℤ)) ω - ∑ i ∈ B, u i ω) = ∑ j ∈ A ∪ B, c j • u j ω := by
    have hshift : ∑ i ∈ B, u (i - (l : ℤ)) ω = ∑ j ∈ A, u j ω := by
      refine Finset.sum_bij (fun i _ ↦ i - (l : ℤ)) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨j + l, Finset.mem_Icc.2 (by
          have := Finset.mem_Icc.1 hj; constructor <;> omega), by omega⟩) (fun _ _ ↦ rfl)
      have := Finset.mem_Icc.1 hi
      exact Finset.mem_Icc.2 (by constructor <;> omega)
    rw [hshift]
    have hsumA : ∑ j ∈ A ∪ B, (if j ∈ A then (1 : ℝ) else 0) • u j ω = ∑ j ∈ A, u j ω := by
      simp_rw [ite_smul, one_smul, zero_smul]; rw [← Finset.sum_filter]
      have hf : Finset.filter (fun j ↦ j ∈ A) (A ∪ B) = A := by ext j; simp
      rw [hf]
    have hsumB : ∑ j ∈ A ∪ B, (if j ∈ B then (1 : ℝ) else 0) • u j ω = ∑ j ∈ B, u j ω := by
      simp_rw [ite_smul, one_smul, zero_smul]; rw [← Finset.sum_filter]
      have hf : Finset.filter (fun j ↦ j ∈ B) (A ∪ B) = B := by ext j; simp
      rw [hf]
    rw [← hsumA, ← hsumB, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [c, sub_smul]
  have hmem : MemLp (fun ω ↦ (√(t : ℝ))⁻¹ •
      (∑ i ∈ B, u (i - (l : ℤ)) ω - ∑ i ∈ B, u i ω)) 2 P := by
    have hsub : MemLp (fun ω ↦ ∑ i ∈ B, u (i - (l : ℤ)) ω - ∑ i ∈ B, u i ω) 2 P :=
      (memLp_finsetSum _ fun _ _ ↦ hu.1 _).sub (memLp_finsetSum _ fun _ _ ↦ hu.1 _)
    exact hsub.const_smul' (√(t : ℝ))⁻¹
  have hc_sq : ∑ j ∈ A ∪ B, c j ^ 2 = ((A \ B).card : ℝ) + ((B \ A).card : ℝ) := by
    have heq : ∀ j ∈ A ∪ B, c j ^ 2 =
        (if j ∈ A \ B then (1 : ℝ) else 0) + (if j ∈ B \ A then 1 else 0) := fun j _ ↦ by
      dsimp [c]; by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp [ha, hb]
    rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter]
    have hfa : Finset.filter (fun j ↦ j ∈ A \ B) (A ∪ B) = A \ B := by
      ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]; tauto
    have hfb : Finset.filter (fun j ↦ j ∈ B \ A) (A ∪ B) = B \ A := by
      ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [hfa, hfb, Finset.sum_const, Finset.sum_const, nsmul_one, nsmul_one]
  have hA_card : (A \ B).card ≤ min t l := by
    refine le_min ?_ ?_
    · refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
      simp only [A, Int.card_Icc]; omega
    · have hsub : A \ B ⊆ Finset.Icc (1 - (l : ℤ)) 0 := fun j hj ↦ by
        rw [Finset.mem_sdiff] at hj
        have hA := Finset.mem_Icc.1 hj.1
        have hnot : ¬ (1 ≤ j ∧ j ≤ (t : ℤ)) := fun h ↦ hj.2 (Finset.mem_Icc.2 h)
        exact Finset.mem_Icc.2 ⟨hA.1, by omega⟩
      refine (Finset.card_le_card hsub).trans ?_
      simp only [Int.card_Icc]; omega
  have hB_card : (B \ A).card ≤ min t l := by
    refine le_min ?_ ?_
    · refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
      simp only [B, Int.card_Icc]; omega
    · have hsub : B \ A ⊆ Finset.Icc ((t : ℤ) - (l : ℤ) + 1) (t : ℤ) := fun j hj ↦ by
        rw [Finset.mem_sdiff] at hj
        have hB := Finset.mem_Icc.1 hj.1
        have hnot : ¬ (1 - (l : ℤ) ≤ j ∧ j ≤ (t : ℤ) - (l : ℤ)) := fun h ↦
          hj.2 (Finset.mem_Icc.2 h)
        exact Finset.mem_Icc.2 ⟨by omega, hB.2⟩
      refine (Finset.card_le_card hsub).trans ?_
      simp only [Int.card_Icc]; omega
  have hint_eq : ∫ ω, ‖(√(t : ℝ))⁻¹ •
      (∑ i ∈ B, u (i - (l : ℤ)) ω - ∑ i ∈ B, u i ω)‖ ^ 2 ∂P =
      ((t : ℝ)⁻¹ * (((A \ B).card : ℝ) + ((B \ A).card : ℝ))) * covU.trace := by
    have hnorm_eq : (fun ω ↦ ‖(√(t : ℝ))⁻¹ •
        (∑ i ∈ B, u (i - (l : ℤ)) ω - ∑ i ∈ B, u i ω)‖ ^ 2) =
        fun ω ↦ (t : ℝ)⁻¹ * ‖∑ j ∈ A ∪ B, c j • u j ω‖ ^ 2 := by
      ext ω; rw [hdiff_eq ω, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg t)]
    rw [hnorm_eq, integral_const_mul, integral_norm_sum_smul_whiteNoise_sq hu (A ∪ B) c, hc_sq,
      mul_assoc]
  have hint_le : ∫ ω, ‖(√(t : ℝ))⁻¹ •
      (∑ i ∈ B, u (i - (l : ℤ)) ω - ∑ i ∈ B, u i ω)‖ ^ 2 ∂P ≤
      2 * ((min t l : ℝ) / (t : ℝ)) * covU.trace := by
    rw [hint_eq]
    have hsum_le : ((A \ B).card : ℝ) + ((B \ A).card : ℝ) ≤ 2 * (min t l : ℝ) := by
      have h1 : ((A \ B).card : ℝ) ≤ (min t l : ℝ) := by exact_mod_cast hA_card
      have h2 : ((B \ A).card : ℝ) ≤ (min t l : ℝ) := by exact_mod_cast hB_card
      linarith
    have htr := covU_trace_nonneg hu
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
    calc ((t : ℝ)⁻¹ * (((A \ B).card : ℝ) + ((B \ A).card : ℝ))) * covU.trace
        ≤ ((t : ℝ)⁻¹ * (2 * (min t l : ℝ))) * covU.trace :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity)) htr
      _ = 2 * ((min t l : ℝ) / (t : ℝ)) * covU.trace := by ring
  exact eLpNorm_two_le_sqrt_of_integral_sq_le hmem hint_le

private lemma tendsto_tsum_mul_sqrt_min_div {a : ℕ → ℝ} (ha0 : ∀ l, 0 ≤ a l) (ha : Summable a)
    {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun t : ℕ ↦ ∑' l : ℕ, a l * Real.sqrt (2 * ((min t l : ℝ) / (t : ℝ)) * M))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let g : ℕ → ℝ := fun l ↦ a l * Real.sqrt (2 * M)
  have hg : Summable g := ha.mul_right (Real.sqrt (2 * M))
  have htail_lim : Tendsto (fun N : ℕ ↦ ∑' l : ℕ, g (l + N)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ ∑' l : ℕ, g (l + N)) =
        fun N ↦ (∑' l : ℕ, g l) - ∑ l ∈ Finset.range N, g l := funext fun N ↦ by
      rw [← hg.sum_add_tsum_nat_add N, add_sub_cancel_left]
    rw [heq, ← sub_self (∑' l : ℕ, g l)]
    exact tendsto_const_nhds.sub hg.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htail_lim (ε / 2) (half_pos hε)
  have htail_bd : ∑' l : ℕ, g (l + N) < ε / 2 := by
    have hnn : 0 ≤ ∑' l : ℕ, g (l + N) :=
      tsum_nonneg fun l ↦ mul_nonneg (ha0 _) (Real.sqrt_nonneg _)
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hN N le_rfl
  let S : ℝ := (∑ l ∈ Finset.range N, a l) + 1
  have hS : 0 < S := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun l _ ↦ ha0 l) zero_lt_one
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (2 * ((N : ℝ) * M) * (2 * S / ε) ^ 2)
  refine ⟨max 1 T₀, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_left 1 T₀).trans ht
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
  have ht_gt : 2 * ((N : ℝ) * M) * (2 * S / ε) ^ 2 < (t : ℝ) :=
    hT₀.trans_le (by exact_mod_cast (le_max_right 1 T₀).trans ht)
  let f : ℕ → ℝ := fun l ↦ a l * Real.sqrt (2 * ((min t l : ℝ) / (t : ℝ)) * M)
  have hf_le (l : ℕ) : f l ≤ g l := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (ha0 l)
    have hdiv : (min t l : ℝ) / (t : ℝ) ≤ 1 :=
      (div_le_one htpos).2 (by exact_mod_cast min_le_left t l)
    calc 2 * ((min t l : ℝ) / (t : ℝ)) * M ≤ 2 * 1 * M := by gcongr
      _ = 2 * M := by ring
  have hf_sum : Summable f := Summable.of_nonneg_of_le
    (fun l ↦ mul_nonneg (ha0 l) (Real.sqrt_nonneg _)) hf_le hg
  have hsplit : ∑' l : ℕ, f l = (∑ l ∈ Finset.range N, f l) + ∑' l : ℕ, f (l + N) :=
    (hf_sum.sum_add_tsum_nat_add N).symm
  have hhead : ∑ l ∈ Finset.range N, f l < ε / 2 := by
    have hterm (l : ℕ) (hl : l ∈ Finset.range N) :
        f l ≤ a l * (ε / (2 * S)) := by
      refine mul_le_mul_of_nonneg_left ?_ (ha0 l)
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / (2 * S))]
      refine Real.sqrt_le_sqrt ?_
      have hlN : (min t l : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (min_le_right t l).trans (Finset.mem_range.1 hl).le
      have hdiv : 2 * ((min t l : ℝ) / (t : ℝ)) * M ≤ 2 * ((N : ℝ) * M) / (t : ℝ) := by
        have : 2 * ((min t l : ℝ) / (t : ℝ)) * M = (2 * ((min t l : ℝ) * M)) / (t : ℝ) := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by gcongr) htpos.le
      refine hdiv.trans ?_
      rw [div_le_iff₀ htpos]
      have hpos_eps : 0 < (2 * S / ε) ^ 2 := by positivity
      calc 2 * ((N : ℝ) * M) = (2 * ((N : ℝ) * M) * (2 * S / ε) ^ 2) * (ε / (2 * S)) ^ 2 := by
            field_simp [hS.ne', hε.ne']
        _ ≤ (t : ℝ) * (ε / (2 * S)) ^ 2 := by gcongr
        _ = (ε / (2 * S)) ^ 2 * (t : ℝ) := by ring
    calc ∑ l ∈ Finset.range N, f l ≤ ∑ l ∈ Finset.range N, a l * (ε / (2 * S)) :=
          Finset.sum_le_sum hterm
      _ = (∑ l ∈ Finset.range N, a l) * (ε / (2 * S)) := by rw [← Finset.sum_mul]
      _ < S * (ε / (2 * S)) := by
          refine mul_lt_mul_of_pos_right (by dsimp [S]; linarith) (by positivity)
      _ = ε / 2 := by field_simp [hS.ne']
  have htail : ∑' l : ℕ, f (l + N) < ε / 2 :=
    ((Summable.tsum_le_tsum (fun l ↦ hf_le (l + N)) ((summable_nat_add_iff N).2 hf_sum)
      ((summable_nat_add_iff N).2 hg))).trans_lt htail_bd
  have hf_nn : 0 ≤ ∑' l : ℕ, f l := tsum_nonneg fun l ↦ mul_nonneg (ha0 l) (Real.sqrt_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hf_nn, hsplit]
  linarith

private lemma tendsto_eLpNorm_tTransform_sub_maSum {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (μ : EuclideanSpace ℝ ι)
    {Ψ : ℕ → Matrix ι ι ℝ} (hΨ : ∀ i j : ι, Summable fun l : ℕ ↦ |Ψ l i j|)
    {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsVecWhiteNoise u covU P) :
    Tendsto (fun t : ℕ ↦ eLpNorm (fun ω ↦ tTransform μ (maSeries μ Ψ u) t ω -
      (μ + (maSum Ψ).toEuclideanLin ((√(t : ℝ))⁻¹ •
        ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω))) 2 P) atTop (𝓝 0) := by
  have hop := summable_toEuclideanLin_opNorm_of_entry_abs hΨ
  let a : ℕ → ℝ := fun l ↦ ‖(Ψ l).toEuclideanLin.toContinuousLinearMap‖
  have ha0 (l : ℕ) : 0 ≤ a l := norm_nonneg _
  have hsum_ae (s : ℤ) : ∀ᵐ ω ∂P, Summable fun l : ℕ ↦ (Ψ l).toEuclideanLin (u (s - (l : ℤ)) ω) :=
    (maSeries_memLp_and_tendsto hΨ hu s).1
  have hdiff_bd (t : ℕ) (ht : 1 ≤ t) :
      eLpNorm (fun ω ↦ tTransform μ (maSeries μ Ψ u) t ω -
        (μ + (maSum Ψ).toEuclideanLin ((√(t : ℝ))⁻¹ •
          ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω))) 2 P ≤
        ENNReal.ofReal
          (∑' l : ℕ, a l * Real.sqrt (2 * ((min t l : ℝ) / (t : ℝ)) * covU.trace)) := by
    let D : ℕ → Ω → EuclideanSpace ℝ ι := fun l ω ↦ (√(t : ℝ))⁻¹ •
      (∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u (i - (l : ℤ)) ω -
        ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω)
    let f : ℕ → Ω → EuclideanSpace ℝ ι := fun l ω ↦ (Ψ l).toEuclideanLin (D l ω)
    have hD_meas (l : ℕ) : AEStronglyMeasurable (D l) P := by
      have hsub : AEStronglyMeasurable (fun ω ↦
          ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u (i - (l : ℤ)) ω -
            ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω) P :=
        (Finset.aestronglyMeasurable_fun_sum _ fun _ _ ↦ (hu.1 _).aestronglyMeasurable).sub
          (Finset.aestronglyMeasurable_fun_sum _ fun _ _ ↦ (hu.1 _).aestronglyMeasurable)
      dsimp only [D]; exact hsub.const_smul (√(t : ℝ))⁻¹
    have hf_meas (l : ℕ) : AEStronglyMeasurable (f l) P :=
      (Ψ l).toEuclideanLin.toContinuousLinearMap.continuous.comp_aestronglyMeasurable (hD_meas l)
    have hbd_f (l : ℕ) : eLpNorm (f l) 2 P ≤
        ENNReal.ofReal (a l * Real.sqrt (2 * ((min t l : ℝ) / (t : ℝ)) * covU.trace)) := by
      have h1 := eLpNorm_clm_le ((Ψ l).toEuclideanLin.toContinuousLinearMap) (D l) (hD_meas l)
      have h2 : ENNReal.ofReal (a l) * eLpNorm (D l) 2 P ≤
          ENNReal.ofReal (a l) *
            ENNReal.ofReal (Real.sqrt (2 * ((min t l : ℝ) / (t : ℝ)) * covU.trace)) :=
        mul_le_mul_of_nonneg_left (eLpNorm_diff_whiteNoise_le hu (t := t) (l := l) ht) bot_le
      exact h1.trans (h2.trans_eq (ENNReal.ofReal_mul (ha0 l)).symm)
    have htsum_bound := (eLpNorm_tsum_le_of_bound hf_meas
      (fun l ↦ mul_nonneg (ha0 l) (Real.sqrt_nonneg _))
      ((hop.mul_right (Real.sqrt (2 * covU.trace))).of_nonneg_of_le
        (fun l ↦ mul_nonneg (ha0 l) (Real.sqrt_nonneg _)) fun l ↦
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
            have hdiv : (min t l : ℝ) / (t : ℝ) ≤ 1 :=
              (div_le_one (by exact_mod_cast ht)).2 (by exact_mod_cast min_le_left t l)
            have := covU_trace_nonneg hu
            calc 2 * ((min t l : ℝ) / (t : ℝ)) * covU.trace ≤ 2 * 1 * covU.trace := by gcongr
              _ = 2 * covU.trace := by ring)) (ha0 l)) hbd_f).2.2
    have hae_eq : (fun ω ↦ tTransform μ (maSeries μ Ψ u) t ω -
        (μ + (maSum Ψ).toEuclideanLin ((√(t : ℝ))⁻¹ •
          ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω))) =ᵐ[P] fun ω ↦ ∑' l : ℕ, f l ω := by
      have hae_all : ∀ᵐ ω ∂P, ∀ i ∈ Finset.Icc (1 : ℤ) (t : ℤ),
          Summable fun l : ℕ ↦ (Ψ l).toEuclideanLin (u (i - (l : ℤ)) ω) :=
        (ae_ball_iff (Finset.Icc (1 : ℤ) (t : ℤ)).countable_toSet).2 fun i _ ↦ hsum_ae i
      filter_upwards [hae_all] with ω hω
      let U_t : EuclideanSpace ℝ ι := (√(t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω
      have hs_sum : Summable fun l : ℕ ↦
          ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), (Ψ l).toEuclideanLin (u (i - (l : ℤ)) ω) :=
        summable_sum fun i hi ↦ hω i hi
      have hleft : (√(t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ),
          (maSeries μ Ψ u i ω - μ) =
          ∑' l : ℕ, (Ψ l).toEuclideanLin ((√(t : ℝ))⁻¹ •
            ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u (i - (l : ℤ)) ω) := by
        have hma_sub (i : ℤ) : maSeries μ Ψ u i ω - μ =
            ∑' l : ℕ, (Ψ l).toEuclideanLin (u (i - (l : ℤ)) ω) := by
          simp [maSeries_def]
        simp_rw [hma_sub]
        rw [← (hasSum_sum fun i hi ↦ (hω i hi).hasSum).tsum_eq,
          ← hs_sum.tsum_const_smul (√(t : ℝ))⁻¹]
        exact tsum_congr fun l ↦ by simp [map_sum, map_smul]
      have hright : (maSum Ψ).toEuclideanLin U_t = ∑' l : ℕ, (Ψ l).toEuclideanLin U_t :=
        maSum_toEuclideanLin_apply hΨ U_t
      have hs1 : Summable fun l : ℕ ↦ (Ψ l).toEuclideanLin ((√(t : ℝ))⁻¹ •
          ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u (i - (l : ℤ)) ω) := by
        simpa [map_sum, map_smul] using hs_sum.const_smul (√(t : ℝ))⁻¹
      have hs2 : Summable fun l : ℕ ↦ (Ψ l).toEuclideanLin U_t :=
        Summable.of_norm_bounded (hop.mul_right ‖U_t‖) fun l ↦
          (Ψ l).toEuclideanLin.toContinuousLinearMap.le_opNorm U_t
      rw [tTransform_apply, add_sub_add_left_eq_sub, hleft, hright, ← hs1.tsum_sub hs2]
      exact tsum_congr fun l ↦ by
        simp only [f, D, map_sub, map_smul, U_t, smul_sub]
    rw [eLpNorm_congr_ae hae_eq]
    exact htsum_bound
  have hlim_rhs := tendsto_tsum_mul_sqrt_min_div ha0 hop (covU_trace_nonneg hu)
  have hlim_enn : Tendsto (fun t : ℕ ↦ ENNReal.ofReal
      (∑' l : ℕ, a l * Real.sqrt (2 * ((min t l : ℝ) / (t : ℝ)) * covU.trace))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]; exact ENNReal.tendsto_ofReal hlim_rhs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_enn
    (Eventually.of_forall fun _ ↦ bot_le) ((eventually_ge_atTop 1).mono hdiff_bd)

private lemma tendstoInDistribution_inv_sqrt_whiteNoise {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsIIDWhiteNoise u covU P) :
    TendstoInDistribution
      (fun (t : ℕ) ω ↦ (√(t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω)
      atTop (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (fun _ ↦ P) (multivariateGaussian 0 covU) := by
  rcases hu with ⟨hind, hident, hL2, hmean0, hcov0⟩
  let u' : ℕ → Ω → EuclideanSpace ℝ ι := fun k ω ↦ u ((k : ℤ) + 1) ω
  have hu'0 : u' 0 = u 1 := by ext ω j; simp [u']
  have hu'_ind : iIndepFun u' P := hind.precomp fun a b h ↦ by omega
  have hu'_ident (k : ℕ) : IdentDistrib (u' k) (u' 0) P P :=
    (hident ((k : ℤ) + 1)).trans (hident 1).symm
  have hu'_Lp : MemLp (u' 0) 2 P := by rw [hu'0]; exact (hident 1).memLp_iff.mpr hL2
  have hu'_mean : ∫ ω, u' 0 ω ∂P = 0 := by rw [hu'0, (hident 1).integral_eq, hmean0]
  have hu'_cov : TauCeti.covMatrix (P.map (u' 0)) = covU := by
    rw [hu'0, (hident 1).map_eq, hcov0]
  have h0 := ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (P := P) (P' := multivariateGaussian 0 covU) (X := u') (Z := id)
    hu'_ind hu'_ident hu'_Lp (hu'_cov ▸ HasLaw.id)
  have hsum_eq (t : ℕ) (ω : Ω) :
      ∑ k ∈ Finset.range t, u' k ω = ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω := by
    refine Finset.sum_bij (fun k _ ↦ (k : ℤ) + 1) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ by omega) (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_Icc]; have := Finset.mem_range.1 hk; omega
    · rw [Finset.mem_Icc] at hi
      exact ⟨(i - 1).toNat, Finset.mem_range.2 (by omega), by omega⟩
  simpa only [hu'_mean, smul_zero, sub_zero, hsum_eq] using h0

/-- **Multivariate Linear Process CLT (`\label{thm:teorem_hamilton}`,
`appendices/B-svar-properties.tex`, lines 80–92)**:
For `X_t = μ + ∑_{l=0}^∞ Ψ_l u_{t-l}` with `∑ |Ψ_l| < ∞` and i.i.d. centered `L²` noise `u_t`,
`(√t)⁻¹ ∑_{i=1}^t (X_i - μ) →_d N(0, ∑_{i=-∞}^∞ γ_i)`. -/
theorem tendstoInDistribution_maSeries_centered {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (μ : EuclideanSpace ℝ ι) {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ i j : ι, Summable fun l : ℕ ↦ |Ψ l i j|)
    {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsIIDWhiteNoise u covU P)
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian 0 (∑' i : ℤ, maAutocov Ψ covU i)) P') :
    TendstoInDistribution
      (fun (t : ℕ) ω ↦ (√(t : ℝ))⁻¹ •
        ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), (maSeries μ Ψ u i ω - μ))
      atTop Z (fun _ ↦ P) P' := by
  have hu_wn : IsVecWhiteNoise u covU P := hu.isVecWhiteNoise
  have hcov_psd : covU.PosSemidef :=
    hu.2.2.2.2 ▸ ProbabilityTheory.posSemidef_covMatrix_map hu.2.2.1
  have hU_clt := tendstoInDistribution_inv_sqrt_whiteNoise hu
  let A_lin : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := (maSum Ψ).toEuclideanLin
  have hA_cont : Continuous A_lin := (maSum Ψ).toEuclideanLin.continuous_of_finiteDimensional
  have hA_dist := hU_clt.continuous_comp hA_cont
  have hA_map : (multivariateGaussian (0 : EuclideanSpace ℝ ι) covU).map A_lin =
      multivariateGaussian 0 (∑' i : ℤ, maAutocov Ψ covU i) := by
    rw [tsum_maAutocov_eq covU hΨ]
    simpa [A_lin] using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) hcov_psd (maSum Ψ) 0
  have hpm : (⟨(multivariateGaussian (0 : EuclideanSpace ℝ ι) covU).map A_lin, inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ ι)) = ⟨P'.map Z, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hA_map.trans hZ.map_eq.symm)
  have hA_Z : TendstoInDistribution
      (fun (t : ℕ) ω ↦ A_lin ((√(t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω))
      atTop Z (fun _ ↦ P) P' := by
    refine ⟨fun t ↦ hA_dist.forall_aemeasurable t, hZ.aemeasurable, ?_⟩
    have hlaw_seq : (fun t : ℕ ↦ (⟨P.map (fun ω ↦ A_lin ((√(t : ℝ))⁻¹ •
        ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω)), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ ι))) =
        fun t : ℕ ↦ ⟨P.map (A_lin ∘ fun ω ↦ (√(t : ℝ))⁻¹ •
          ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω), inferInstance⟩ := rfl
    rw [hlaw_seq, ← hpm]
    exact hA_dist.tendsto
  have hS_meas (t : ℕ) : AEMeasurable
      (fun ω ↦ (√(t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), (maSeries μ Ψ u i ω - μ)) P :=
    (measurable_const_smul _).comp_aemeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (aestronglyMeasurable_maSeries μ hΨ hu_wn i).sub aestronglyMeasurable_const).aemeasurable
  have heLp := tendsto_eLpNorm_tTransform_sub_maSum μ hΨ hu_wn
  have hdiff_eq (t : ℕ) (ω : Ω) :
      (√(t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), (maSeries μ Ψ u i ω - μ) -
        A_lin ((√(t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω) =
        tTransform μ (maSeries μ Ψ u) t ω - (μ + A_lin ((√(t : ℝ))⁻¹ •
          ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω)) := by
    rw [tTransform_apply]; abel
  have heLp' : Tendsto (fun t : ℕ ↦ eLpNorm
      (fun ω ↦ (√(t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), (maSeries μ Ψ u i ω - μ) -
        A_lin ((√(t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω)) 2 P) atTop (𝓝 0) := by
    simpa only [hdiff_eq] using heLp
  have hdist : ∀ ε > 0, Tendsto (fun t : ℕ ↦ P {ω | ε ≤ dist
      ((√(t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), (maSeries μ Ψ u i ω - μ))
      (A_lin ((√(t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω))}) atTop (𝓝 0) := by
    have hm : TendstoInMeasure P
        (fun (t : ℕ) ω ↦ (√(t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), (maSeries μ Ψ u i ω - μ) -
          A_lin ((√(t : ℝ))⁻¹ • ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), u i ω)) atTop 0 :=
      MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
        (by simpa only [Pi.zero_apply, sub_zero] using heLp')
    intro ε hε
    refine (MeasureTheory.tendstoInMeasure_iff_dist.1 hm ε hε).congr fun t ↦ ?_
    congr 1; ext ω; simp [dist_eq_norm]
  exact MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge' hA_Z hS_meas hdist

/-- Shifted `T`-transform CLT: `tTransform μ (maSeries μ Ψ u) t →_d N(μ, ∑_{i=-∞}^∞ γ_i)`. -/
theorem tendstoInDistribution_tTransform_maSeries {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (μ : EuclideanSpace ℝ ι) {Ψ : ℕ → Matrix ι ι ℝ}
    (hΨ : ∀ i j : ι, Summable fun l : ℕ ↦ |Ψ l i j|)
    {u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ} (hu : IsIIDWhiteNoise u covU P)
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian μ (∑' i : ℤ, maAutocov Ψ covU i)) P') :
    TendstoInDistribution (tTransform μ (maSeries μ Ψ u)) atTop Z (fun _ ↦ P) P' := by
  have hcov_psd : covU.PosSemidef :=
    hu.2.2.2.2 ▸ ProbabilityTheory.posSemidef_covMatrix_map hu.2.2.1
  have hcov_sum_psd : (∑' i : ℤ, maAutocov Ψ covU i).PosSemidef := by
    rw [tsum_maAutocov_eq covU hΨ]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hcov_psd.mul_mul_conjTranspose_same (maSum Ψ)
  have hc0 := tendstoInDistribution_maSeries_centered μ hΨ hu
    (Z := (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)) (P' := multivariateGaussian 0
      (∑' i : ℤ, maAutocov Ψ covU i)) HasLaw.id
  have hshift := hc0.continuous_comp (g := fun v : EuclideanSpace ℝ ι ↦ μ + v)
    (continuous_const.add continuous_id)
  have hmap_eq : (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (∑' i : ℤ, maAutocov Ψ covU i)).map (fun v ↦ μ + v) =
      multivariateGaussian μ (∑' i : ℤ, maAutocov Ψ covU i) := by
    simpa [zero_add] using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) hcov_sum_psd μ 1
  have hZ_eq : (⟨(multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (∑' i : ℤ, maAutocov Ψ covU i)).map (fun v ↦ μ + v), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ ι)) = ⟨P'.map Z, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hmap_eq.trans hZ.map_eq.symm)
  have hfun_eq (t : ℕ) : tTransform μ (maSeries μ Ψ u) t =
      (fun v : EuclideanSpace ℝ ι ↦ μ + v) ∘ (fun ω ↦ (√(t : ℝ))⁻¹ •
        ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), (maSeries μ Ψ u i ω - μ)) := by
    ext ω i; simp [tTransform_apply]
  refine ⟨fun t ↦ by rw [hfun_eq t]; exact hshift.forall_aemeasurable t, hZ.aemeasurable, ?_⟩
  have hlaw_seq : (fun t ↦ (⟨P.map (tTransform μ (maSeries μ Ψ u) t), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ ι))) =
      fun t ↦ ⟨P.map ((fun v : EuclideanSpace ℝ ι ↦ μ + v) ∘ (fun ω ↦ (√(t : ℝ))⁻¹ •
        ∑ i ∈ Finset.Icc (1 : ℤ) (t : ℤ), (maSeries μ Ψ u i ω - μ))), inferInstance⟩ :=
    funext fun t ↦ by rw [hfun_eq t]
  rw [hlaw_seq, ← hZ_eq]
  exact hshift.tendsto

/-- Asymptotic Gaussian equilibration of `tTransform V.woldMean X t` for every `L²`-bounded
solution `X` of a stable `VAR(p)` driven by i.i.d. centered `L²` noise `u`. -/
theorem VectorAR.IsStable.tendstoInDistribution_tTransform {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℕ} {V : VectorAR ι p} (hV : V.IsStable) {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X u : ℤ → Ω → EuclideanSpace ℝ ι} {covU : Matrix ι ι ℝ}
    (hu : IsIIDWhiteNoise u covU P) (hX : V.IsSolution P X u)
    (hX_bound : ∃ C : ℝ, ∀ t : ℤ, eLpNorm (X t) 2 P ≤ ENNReal.ofReal C)
    (hX_meas : ∀ t : ℤ, AEMeasurable (X t) P)
    {Z : Ω' → EuclideanSpace ℝ ι}
    (hZ : HasLaw Z (multivariateGaussian V.woldMean (V.lagOne⁻¹ * covU * (V.lagOne⁻¹)ᵀ)) P') :
    TendstoInDistribution (tTransform V.woldMean X) atTop Z (fun _ ↦ P) P' := by
  obtain ⟨C, ρ, hC0, hρ0, hρ1, hbd⟩ := hV.exists_irf_norm_bound
  have hΨ : ∀ i j : ι, Summable fun l : ℕ ↦ |V.irf l i j| := fun i j ↦
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun l ↦ hbd l i j)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left C)
  have hsum_cov : (∑' i : ℤ, maAutocov V.irf covU i) = V.lagOne⁻¹ * covU * (V.lagOne⁻¹)ᵀ := by
    rw [tsum_maAutocov_eq covU hΨ, hV.maSum_irf]
  have hW := tendstoInDistribution_tTransform_maSeries V.woldMean hΨ hu (hsum_cov ▸ hZ)
  have hu_wn := hu.isVecWhiteNoise
  have hae (t : ℤ) : X t =ᵐ[P] maSeries V.woldMean V.irf u t :=
    hV.eq_woldSeries_of_isSolution hX hX_bound hu_wn.exists_eLpNorm_le t
  have hae_t (t : ℕ) : tTransform V.woldMean X t =ᵐ[P]
      tTransform V.woldMean (maSeries V.woldMean V.irf u) t := by
    have hae_fin : ∀ᵐ ω ∂P, ∀ i ∈ Finset.Icc (1 : ℤ) (t : ℤ),
        X i ω = maSeries V.woldMean V.irf u i ω :=
      (ae_ball_iff (Finset.Icc (1 : ℤ) (t : ℤ)).countable_toSet).2 fun i _ ↦ hae i
    filter_upwards [hae_fin] with ω hω
    simp only [tTransform_apply]
    congr 2; exact Finset.sum_congr rfl fun i hi ↦ by rw [hω i hi]
  have hX_tmeas (t : ℕ) : AEMeasurable (tTransform V.woldMean X t) P :=
    (measurable_const_add _).comp_aemeasurable ((measurable_const_smul _).comp_aemeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (hX_meas i).sub_const _ |>.aestronglyMeasurable).aemeasurable)
  refine ⟨hX_tmeas, hZ.aemeasurable, ?_⟩
  have heq_pm : (fun t : ℕ ↦ (⟨P.map (tTransform V.woldMean X t), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ ι))) =
      fun t : ℕ ↦ ⟨P.map (tTransform V.woldMean (maSeries V.woldMean V.irf u) t), inferInstance⟩ :=
    funext fun t ↦ ProbabilityMeasure.toMeasure_injective (Measure.map_congr (hae_t t))
  rw [heq_pm]; exact hW.tendsto

end HamiltonCLT

section CholeskyLDL

/-- Asymptotic `T`-transform covariance matrix `Σ_Z = A(1)⁻¹ Σ_u (A(1)⁻¹)ᵀ`. -/
def varAsympCov {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} (V : VectorAR ι p)
    (covU : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  V.lagOne⁻¹ * covU * (V.lagOne⁻¹)ᵀ

/-- Canonical semidefinite `LDLT` identification (`appendices/B-svar-properties.tex`,
lines 110–114): when `A(1)⁻¹` is unit lower triangular and `Σ_u = diagonal d` (`d ≥ 0`),
`(A(1)⁻¹, d)` is the unique canonical semidefinite `LDLT` factorization of `Σ_Z`. -/
theorem isSemidefLDLT_varAsympCov {n p : ℕ} (V : VectorAR (Fin n) p) {d : Fin n → ℝ}
    (hL : V.lagOne⁻¹.IsUnitLowerTriangular) (hd0 : ∀ i, 0 ≤ d i)
    (hzero : ∀ i j : Fin n, d j = 0 → j < i → V.lagOne⁻¹ i j = 0) :
    (varAsympCov V (Matrix.diagonal d)).IsSemidefLDLT V.lagOne⁻¹ d ∧
      ∀ L d', (varAsympCov V (Matrix.diagonal d)).IsSemidefLDLT L d' →
        L = V.lagOne⁻¹ ∧ d' = d :=
  have hS : (varAsympCov V (Matrix.diagonal d)).IsSemidefLDLT V.lagOne⁻¹ d :=
    ⟨hL, hd0, hzero, rfl⟩
  ⟨hS, fun _ _ h' ↦ h'.unique hS⟩

/-- Positive-definite LDL identification: `LDL.lower` and `LDL.diagEntries` of `Σ_Z` equal
`A(1)⁻¹` and `d` (`Σ_u = diagonal d`, `d > 0`). -/
theorem ldl_lower_eq_lagOne_inv {n p : ℕ} (V : VectorAR (Fin n) p) {d : Fin n → ℝ}
    (hL : V.lagOne⁻¹.IsUnitLowerTriangular) (hd : ∀ i, 0 < d i) :
    ∃ hPos : (varAsympCov V (Matrix.diagonal d)).PosDef,
      LDL.lower hPos = V.lagOne⁻¹ ∧ LDL.diagEntries hPos = d := by
  have hPos : (varAsympCov V (Matrix.diagonal d)).PosDef := by
    have hdiag : (Matrix.diagonal d).PosDef := Matrix.PosDef.diagonal hd
    have hinj : Function.Injective V.lagOne⁻¹.vecMul :=
      Matrix.vecMul_injective_of_isUnit hL.isUnit
    simpa [varAsympCov, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag.mul_mul_conjTranspose_same hinj
  refine ⟨hPos, ?_⟩
  have hldl : (varAsympCov V (Matrix.diagonal d)).IsSemidefLDLT
      (LDL.lower hPos) (LDL.diagEntries hPos) := by
    refine ⟨⟨LDL.isLowerTriangular_lower hPos, fun i ↦ LDL.lower_apply_diag hPos i⟩,
      fun i ↦ (LDL.diagEntries_pos hPos i).le, fun i j h0 _ ↦ ?_, ?_⟩
    · exact absurd h0 (LDL.diagEntries_pos hPos j).ne'
    · simpa [LDL.diag, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (LDL.lower_conj_diag hPos).symm
  exact (isSemidefLDLT_varAsympCov V hL (fun i ↦ (hd i).le)
    fun i j h0 _ ↦ absurd h0 (hd j).ne').2 (LDL.lower hPos) (LDL.diagEntries hPos) hldl

/-- Cholesky identification (`appendices/B-svar-properties.tex`, lines 110–114):
the lower-triangular Cholesky factor of `Σ_Z` is `A(1)⁻¹ * diagonal (√d)`. -/
theorem cholesky_eq_lagOne_inv_mul_sqrt {n p : ℕ} (V : VectorAR (Fin n) p) {d : Fin n → ℝ}
    (hL : V.lagOne⁻¹.IsUnitLowerTriangular) (hd : ∀ i, 0 < d i) :
    ∃ hPos : (varAsympCov V (Matrix.diagonal d)).PosDef,
      (TauCeti.cholesky ⟨⟨varAsympCov V (Matrix.diagonal d),
          Matrix.isHermitian_iff_isSelfAdjoint.mp hPos.isHermitian⟩, hPos⟩).1 =
        V.lagOne⁻¹ * Matrix.diagonal fun i ↦ Real.sqrt (d i) := by
  obtain ⟨hPos, hlow, hdiag⟩ := ldl_lower_eq_lagOne_inv V hL hd
  refine ⟨hPos, ?_⟩
  rw [TauCeti.cholesky_coe, hlow, hdiag]

end CholeskyLDL

end Papers.arxiv_2410_10502
