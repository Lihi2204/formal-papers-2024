module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2403_16328.Basic
public import Papers.arxiv_2403_16328.MultiSampleCov
public import Papers.arxiv_2403_16328.MultiSampleSetup

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2403_16328.HoeffdingRemainder
import Papers.arxiv_2403_16328.QuadraticEigenDecomp
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Multi-Sample U-Statistic Integrability, Stacking, and `L²` Hájek Approximation

This module establishes sample-size growth, fourth-moment and second-moment integrability for
multi-sample rank statistics, the stacked group-rank representation `centeredGroupRankStack`, the
asymptotic-weight Hájek sum `asympHajekSum`, and uniform-over-dimension `L¹` / in-probability
equivalence with the independent-sum quadratic form `multiGroupNormSqStatUncentered`.

## Main declarations

* `Papers.arxiv_2403_16328.tendsto_nk_atTop_of_tendsto_ratio`,
  `Papers.arxiv_2403_16328.memLp_groupMeanRankVec_four`,
  `Papers.arxiv_2403_16328.memLp_centeredMultiSampleStat_two`,
  `Papers.arxiv_2403_16328.memLp_multiSampleStat_two`: sample-size growth and `L⁴`/`L²`
  integrability for the multi-sample rank vectors and quadratic statistics.
* `Papers.arxiv_2403_16328.centeredGroupRankStack`,
  `Papers.arxiv_2403_16328.asympHajekSum`,
  `Papers.arxiv_2403_16328.norm_centeredGroupRankStack_sq`,
  `Papers.arxiv_2403_16328.norm_asympHajekSum_sq_div`,
  `Papers.arxiv_2403_16328.integral_norm_sq_asympHajekSum_eq`: stacked group-rank and
  asymptotic Hájek representations on `EuclideanSpace ℝ (Fin (K * p))`.
* `Papers.arxiv_2403_16328.tendstoUniformlyInProb_centeredMultiSampleStat_div_sub`,
  `Papers.arxiv_2403_16328.eventually_integral_centeredMultiSampleStat_div_le`: uniform-over-`ι`
  `L¹` and in-probability equivalence with `multiGroupNormSqStatUncentered` and eventual uniform
  `L¹` boundedness.

## Source correspondence

Supports the proof of Theorem in the Appendix (`\eqref{thm1:eqcond}`–
`\eqref{thm1:eq4}`) of `arXiv:2403.16328` under standard Lean axioms.

## Formalization Notes

None for the decomposition itself; the uniform degenerate-kernel remainder bound required for
`\eqref{thm1:eq4}` is explicit via `M_deg`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16328

local notation:max "E[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Sample-Size Asymptotics, Integrability, and Stacked Decomposition -/

section SetupAndDecomposition

private lemma piLp_sum_apply {α : Type*} {m : ℕ} (s : Finset α) (f : α → E[m]) (u : Fin m) :
    (∑ a ∈ s, f a) u = ∑ a ∈ s, f a u := map_sum (EuclideanSpace.proj (𝕜 := ℝ) u) f s

/-- Under positive total sample growth `∑ r, nk n r → ∞` and positive asymptotic proportions
`nk n r / ∑ s, nk n s → lam r > 0`, every group size `nk n r` tends to infinity. -/
theorem tendsto_nk_atTop_of_tendsto_ratio {K : ℕ} {nk : ℕ → Fin K → ℕ}
    (hn_top : Tendsto (fun n ↦ ∑ r : Fin K, nk n r) atTop atTop)
    {lam : Fin K → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    (hlam_tend : ∀ r : Fin K,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)))
    (r : Fin K) : Tendsto (fun n ↦ nk n r) atTop atTop := by
  have hhalf : ∀ᶠ n in atTop,
      lam r / 2 < (nk n r : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ) :=
    (hlam_tend r).eventually (Ioi_mem_nhds (half_lt_self (hlam_pos r)))
  have hN_real : Tendsto (fun n ↦ ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn_top
  have hprod : Tendsto
      (fun n ↦ (lam r / 2) * ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop atTop :=
    hN_real.const_mul_atTop (half_pos (hlam_pos r))
  have hN_pos : ∀ᶠ n in atTop, (0 : ℝ) < ((∑ s : Fin K, nk n s : ℕ) : ℝ) :=
    (tendsto_atTop.mp hN_real 1).mono fun _ hn ↦ lt_of_lt_of_le zero_lt_one hn
  have hle : ∀ᶠ n in atTop,
      (lam r / 2) * ((∑ s : Fin K, nk n s : ℕ) : ℝ) ≤ (nk n r : ℝ) := by
    filter_upwards [hhalf, hN_pos] with n hn_r hn_p
    exact (lt_div_iff₀ hn_p).mp hn_r |>.le
  exact tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' atTop hle hprod)

private lemma memLp_kernel_sample {p K : ℕ} {q : ℝ≥0∞} {nk : Fin K → ℕ}
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)]
    {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) q ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) (k l : Fin K) (i : Fin (nk k)) (j : Fin (nk l)) :
    MemLp (fun Y : MultiSampleSpace p K nk ↦ h (Y k i) (Y l j)) q (multiSampleMeasure nk ν) := by
  by_cases hEq : (⟨k, i⟩ : Σ r, Fin (nk r)) = ⟨l, j⟩
  · have hkl : k = l := congrArg Sigma.fst hEq
    subst hkl
    have hij : i = j := by simpa using hEq
    subst hij
    have h0 : (fun Y : MultiSampleSpace p K nk ↦ h (Y k i) (Y k i)) = fun _ ↦ 0 := by
      ext Y u; simp [hh_anti.self_eq_zero]
    rw [h0]; exact memLp_const (0 : E[p])
  · have hmp := measurePreserving_pair_sample (nk := nk) (ν := ν) hEq
    simpa [Function.comp_def] using (hh_mem k l).comp_measurePreserving hmp

/-- `L⁴` integrability of `groupMeanRankVec nk h Y k` when pairwise kernels lie in `L⁴`. -/
theorem memLp_groupMeanRankVec_four {p K : ℕ} {nk : Fin K → ℕ}
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)]
    {h : E[p] → E[p] → E[p]}
    (hh_mem4 : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 4 ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) (k : Fin K) :
    MemLp (fun Y : MultiSampleSpace p K nk ↦ groupMeanRankVec nk h Y k)
      4 (multiSampleMeasure nk ν) := by
  let P := multiSampleMeasure nk ν
  have hm_l : ∀ (i : Fin (nk k)) (l : Fin K),
      MemLp (fun Y : MultiSampleSpace p K nk ↦ ∑ j : Fin (nk l), h (Y k i) (Y l j)) 4 P :=
    fun i l ↦
      (memLp_finsetSum' (Finset.univ : Finset (Fin (nk l))) fun j _ ↦
        memLp_kernel_sample hh_mem4 hh_anti k l i j).ae_eq
        (Eventually.of_forall fun Y ↦ (Finset.sum_apply Y Finset.univ _))
  have hm_emp : ∀ i : Fin (nk k),
      MemLp (fun Y : MultiSampleSpace p K nk ↦ empRankVec nk h Y (Y k i)) 4 P := fun i ↦ by
    have hsum : MemLp (fun Y : MultiSampleSpace p K nk ↦
        ∑ l : Fin K, ∑ j : Fin (nk l), h (Y k i) (Y l j)) 4 P :=
      (memLp_finsetSum' (Finset.univ : Finset (Fin K)) fun l _ ↦ hm_l i l).ae_eq
        (Eventually.of_forall fun Y ↦ Finset.sum_apply Y Finset.univ _)
    exact (hsum.const_smul (((∑ r : Fin K, nk r : ℕ) : ℝ)⁻¹)).ae_eq
      (Eventually.of_forall fun Y ↦ (empRankVec_def nk h Y (Y k i)).symm)
  have hsum_emp : MemLp (fun Y : MultiSampleSpace p K nk ↦
      ∑ i : Fin (nk k), empRankVec nk h Y (Y k i)) 4 P :=
    (memLp_finsetSum' (Finset.univ : Finset (Fin (nk k))) fun i _ ↦ hm_emp i).ae_eq
      (Eventually.of_forall fun Y ↦ Finset.sum_apply Y Finset.univ _)
  exact (hsum_emp.const_smul ((nk k : ℝ)⁻¹)).ae_eq
    (Eventually.of_forall fun Y ↦ (groupMeanRankVec_def nk h Y k).symm)

private lemma memLp_norm_sq_two_of_four {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 4 μ) :
    MemLp (fun x ↦ ‖f x‖ ^ 2) 2 μ := by
  have hm : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ 2) μ := hf.aestronglyMeasurable.norm.pow 2
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hint4 : Integrable (fun x ↦ ‖f x‖ ^ 4) μ := by
    simpa using hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  exact hint4.congr (Eventually.of_forall fun x ↦ by
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _), show (4 : ℕ) = 2 * 2 from rfl, pow_mul])

/-- `L²` integrability of `centeredMultiSampleStat nk ν h`. -/
theorem memLp_centeredMultiSampleStat_two {p K : ℕ} {nk : Fin K → ℕ}
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)]
    {h : E[p] → E[p] → E[p]}
    (hh_mem4 : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 4 ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) :
    MemLp (centeredMultiSampleStat nk ν h) 2 (multiSampleMeasure nk ν) := by
  let P := multiSampleMeasure nk ν
  have hterm : ∀ k : Fin K,
      MemLp (fun Y : MultiSampleSpace p K nk ↦ (nk k : ℝ) *
          ‖groupMeanRankVec nk h Y k - ∫ Y', groupMeanRankVec nk h Y' k ∂P‖ ^ 2) 2 P :=
    fun k ↦
      (memLp_norm_sq_two_of_four ((memLp_groupMeanRankVec_four hh_mem4 hh_anti k).sub
        (memLp_const _))).const_mul (nk k : ℝ)
  exact (memLp_finsetSum' (Finset.univ : Finset (Fin K)) fun k _ ↦ hterm k).ae_eq
    (Eventually.of_forall fun Y ↦ by rw [centeredMultiSampleStat_def]; exact Finset.sum_apply _ _ _)

/-- `L²` integrability of `multiSampleStat nk h`. -/
theorem memLp_multiSampleStat_two {p K : ℕ} {nk : Fin K → ℕ}
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)]
    {h : E[p] → E[p] → E[p]}
    (hh_mem4 : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 4 ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) :
    MemLp (multiSampleStat nk h) 2 (multiSampleMeasure nk ν) := by
  let P := multiSampleMeasure nk ν
  have hterm : ∀ k : Fin K,
      MemLp (fun Y : MultiSampleSpace p K nk ↦
        (nk k : ℝ) * ‖groupMeanRankVec nk h Y k‖ ^ 2) 2 P := fun k ↦
    (memLp_norm_sq_two_of_four (memLp_groupMeanRankVec_four hh_mem4 hh_anti k)).const_mul (nk k : ℝ)
  exact (memLp_finsetSum' (Finset.univ : Finset (Fin K)) fun k _ ↦ hterm k).ae_eq
    (Eventually.of_forall fun Y ↦ by rw [multiSampleStat_def]; exact Finset.sum_apply _ _ _)

/-- Stacked centered group-mean rank vector `(√(nk k) • (R̄_{p,k} - E[R̄_{p,k}]))_{k}`. -/
def centeredGroupRankStack {p K : ℕ} (nk : Fin K → ℕ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (Y : MultiSampleSpace p K nk) : E[K * p] :=
  stackEquiv K p fun k ↦
    √(nk k : ℝ) •
      (groupMeanRankVec nk h Y k - ∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν))

/-- Definitional unfolding of `centeredGroupRankStack`. -/
theorem centeredGroupRankStack_def {p K : ℕ} (nk : Fin K → ℕ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (Y : MultiSampleSpace p K nk) :
    centeredGroupRankStack nk ν h Y =
      stackEquiv K p fun k ↦
        √(nk k : ℝ) • (groupMeanRankVec nk h Y k -
          ∫ Y', groupMeanRankVec nk h Y' k ∂(multiSampleMeasure nk ν)) := by rfl

/-- Exact Euclidean squared-norm identity `‖centeredGroupRankStack‖² = centeredMultiSampleStat`. -/
theorem norm_centeredGroupRankStack_sq {p K : ℕ} (nk : Fin K → ℕ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (Y : MultiSampleSpace p K nk) :
    ‖centeredGroupRankStack nk ν h Y‖ ^ 2 = centeredMultiSampleStat nk ν h Y := by
  rw [centeredGroupRankStack_def, norm_stackEquiv_sq, centeredMultiSampleStat_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Asymptotic-weight stacked Hájek empirical sum built from `hajekSummandVec lam ν h`. -/
def asympHajekSum {p K : ℕ} (nk : Fin K → ℕ) (lam : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (Y : MultiSampleSpace p K nk) : E[K * p] :=
  ∑ m : Fin K, (√(nk m : ℝ))⁻¹ • ∑ j : Fin (nk m), hajekSummandVec lam ν h m (Y m j)

/-- Definitional unfolding of `asympHajekSum`. -/
theorem asympHajekSum_def {p K : ℕ} (nk : Fin K → ℕ) (lam : Fin K → ℝ) (ν : Fin K → Measure E[p])
    (h : E[p] → E[p] → E[p]) (Y : MultiSampleSpace p K nk) :
    asympHajekSum nk lam ν h Y =
      ∑ m : Fin K, (√(nk m : ℝ))⁻¹ • ∑ j : Fin (nk m), hajekSummandVec lam ν h m (Y m j) := by
  rfl

/-- Hilbert-space second-moment formula for independent centered empirical group sums. -/
private lemma integral_norm_sq_multiGroup_sum {p K m : ℕ} {nk : Fin K → ℕ} (hnk : ∀ k, 0 < nk k)
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)]
    {f : Fin K → E[p] → E[m]} (hf_mem : ∀ r, MemLp (f r) 2 (ν r))
    (hf_mean : ∀ r, ∫ z, f r z ∂(ν r) = 0) :
    Integrable (fun Y : MultiSampleSpace p K nk ↦
        ‖∑ r : Fin K, (√(nk r : ℝ))⁻¹ • ∑ j : Fin (nk r), f r (Y r j)‖ ^ 2)
      (multiSampleMeasure nk ν) ∧
    ∫ Y : MultiSampleSpace p K nk,
        ‖∑ r : Fin K, (√(nk r : ℝ))⁻¹ • ∑ j : Fin (nk r), f r (Y r j)‖ ^ 2
      ∂(multiSampleMeasure nk ν) =
      ∑ r : Fin K, ∫ z, ‖f r z‖ ^ 2 ∂(ν r) := by
  let P := multiSampleMeasure nk ν
  let Z : (Σ r : Fin K, Fin (nk r)) → MultiSampleSpace p K nk → E[m] :=
    fun s Y ↦ (√(nk s.1 : ℝ))⁻¹ • f s.1 (Y s.1 s.2)
  have hZ_mem : ∀ s : Σ r : Fin K, Fin (nk r), MemLp (Z s) 2 P := fun s ↦
    ((hf_mem s.1).comp_measurePreserving
      (measurePreserving_eval_sample (nk := nk) (ν := ν) s.1 s.2)).const_smul
      (√(nk s.1 : ℝ))⁻¹
  have hsum_mem : MemLp (fun Y : MultiSampleSpace p K nk ↦
      ∑ s : Σ r : Fin K, Fin (nk r), Z s Y) 2 P :=
    (memLp_finsetSum' (Finset.univ : Finset (Σ r : Fin K, Fin (nk r))) fun s _ ↦
      hZ_mem s).ae_eq (Eventually.of_forall fun Y ↦ Finset.sum_apply Y Finset.univ _)
  have hsum_eq : ∀ Y : MultiSampleSpace p K nk,
      (∑ r : Fin K, (√(nk r : ℝ))⁻¹ • ∑ j : Fin (nk r), f r (Y r j)) =
        ∑ s : Σ r : Fin K, Fin (nk r), Z s Y := fun Y ↦ by
    rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun r _ ↦ Finset.smul_sum
  simp_rw [hsum_eq]
  have hint_sq : Integrable (fun Y : MultiSampleSpace p K nk ↦
      ‖∑ s : Σ r : Fin K, Fin (nk r), Z s Y‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hsum_mem.aestronglyMeasurable).1 hsum_mem
  refine ⟨hint_sq, ?_⟩
  let f' : (r : Fin K) → E[p] → E[m] := fun r ↦ (hf_mem r).aestronglyMeasurable.mk (f r)
  have hf'_ae : ∀ r, f' r =ᵐ[ν r] f r := fun r ↦
    (hf_mem r).aestronglyMeasurable.ae_eq_mk.symm
  have hf'_meas : ∀ r, Measurable (f' r) := fun r ↦
    (hf_mem r).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf'_mem : ∀ r, MemLp (f' r) 2 (ν r) := fun r ↦ (hf_mem r).ae_eq (hf'_ae r).symm
  have hf'_mean : ∀ r, ∫ z, f' r z ∂(ν r) = 0 := fun r ↦
    (integral_congr_ae (hf'_ae r)).trans (hf_mean r)
  let Z' : (Σ r : Fin K, Fin (nk r)) → MultiSampleSpace p K nk → E[m] :=
    fun s Y ↦ (√(nk s.1 : ℝ))⁻¹ • f' s.1 (Y s.1 s.2)
  have hZ'_ae : ∀ s, Z' s =ᵐ[P] Z s := fun s ↦ by
    have hqmp := (measurePreserving_eval_sample (nk := nk) (ν := ν) s.1 s.2).quasiMeasurePreserving
    filter_upwards [hqmp.ae (hf'_ae s.1)] with Y hY
    simp only [Z', Z, hY]
  have hZ'_mem : ∀ s, MemLp (Z' s) 2 P := fun s ↦ (hZ_mem s).ae_eq (hZ'_ae s).symm
  have hZ'_coord_mem : ∀ (u : Fin m) (s : Σ r : Fin K, Fin (nk r)),
      MemLp (fun Y ↦ Z' s Y u) 2 P := fun u s ↦ (hZ'_mem s).eval_piLp u
  have hZ'_coord_mean : ∀ (u : Fin m) (s : Σ r : Fin K, Fin (nk r)),
      ∫ Y, Z' s Y u ∂P = 0 := fun u s ↦ by
    have hmp := measurePreserving_eval_sample (nk := nk) (ν := ν) s.1 s.2
    have hm1 : Integrable (fun z : E[p] ↦ f' s.1 z u) (ν s.1) :=
      ((hf'_mem s.1).eval_piLp u).integrable one_le_two
    have hf'_int : Integrable (f' s.1) (ν s.1) := (hf'_mem s.1).integrable one_le_two
    have hfz : ∫ z, f' s.1 z u ∂(ν s.1) = 0 := by
      rw [← eval_integral_piLp (fun v ↦ hf'_int.eval_piLp v) u, hf'_mean s.1, PiLp.zero_apply]
    have hmap : ∫ Y, f' s.1 (Y s.1 s.2) u ∂P = ∫ z, f' s.1 z u ∂(ν s.1) := by
      have hm := hm1.aestronglyMeasurable
      rw [← hmp.map_eq] at hm
      exact (integral_map hmp.measurable.aemeasurable hm).symm.trans
        (congrArg (∫ w, f' s.1 w u ∂·) hmp.map_eq)
    simp only [Z', PiLp.smul_apply, smul_eq_mul, integral_const_mul, hmap, hfz, mul_zero]
  have hind : iIndepFun (fun idx : Σ r, Fin (nk r) ↦ fun Y ↦ Y idx.1 idx.2) P :=
    iIndepFun_multiSample
  have hcoord : ∀ u : Fin m,
      ∫ Y, (∑ s : Σ r : Fin K, Fin (nk r), Z' s Y u) ^ 2 ∂P =
        ∑ s : Σ r : Fin K, Fin (nk r), ∫ Y, (Z' s Y u) ^ 2 ∂P := fun u ↦ by
    refine integral_finsetSum_sq_of_indep (Z := fun s Y ↦ Z' s Y u)
      (hind.comp (fun s x ↦ (√(nk s.1 : ℝ))⁻¹ * f' s.1 x u) fun s ↦
        measurable_const.mul ((EuclideanSpace.proj u).continuous.measurable.comp (hf'_meas s.1)))
      (hZ'_coord_mem u) (hZ'_coord_mean u) Finset.univ
  have hae_sum : ∀ᵐ Y ∂P,
      ‖∑ s : Σ r : Fin K, Fin (nk r), Z s Y‖ ^ 2 =
        ‖∑ s : Σ r : Fin K, Fin (nk r), Z' s Y‖ ^ 2 := by
    have hall : ∀ᵐ Y ∂P, ∀ s, Z' s Y = Z s Y := ae_all_iff.mpr hZ'_ae
    filter_upwards [hall] with Y hY
    simp_rw [hY]
  have hsum_coord_sq : ∀ u : Fin m,
      Integrable (fun Y ↦ (∑ s : Σ r : Fin K, Fin (nk r), Z' s Y u) ^ 2) P := fun u ↦
    (((memLp_finsetSum' (Finset.univ : Finset (Σ r : Fin K, Fin (nk r))) fun s _ ↦
      hZ'_coord_mem u s).ae_eq (Eventually.of_forall fun Y ↦
        Finset.sum_apply Y Finset.univ _))).integrable_sq
  have hf_coord_sq : ∀ (r : Fin K) (u : Fin m),
      Integrable (fun z : E[p] ↦ f' r z u ^ 2) (ν r) := fun r u ↦
    ((hf'_mem r).eval_piLp u).integrable_sq
  calc ∫ Y, ‖∑ s : Σ r : Fin K, Fin (nk r), Z s Y‖ ^ 2 ∂P
    _ = ∫ Y, ‖∑ s : Σ r : Fin K, Fin (nk r), Z' s Y‖ ^ 2 ∂P :=
        integral_congr_ae hae_sum
    _ = ∫ Y, ∑ u : Fin m, (∑ s : Σ r : Fin K, Fin (nk r), Z' s Y u) ^ 2 ∂P := by
        refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
        dsimp only
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [piLp_sum_apply]
    _ = ∑ u : Fin m, ∫ Y, (∑ s : Σ r : Fin K, Fin (nk r), Z' s Y u) ^ 2 ∂P :=
        integral_finsetSum Finset.univ fun u _ ↦ hsum_coord_sq u
    _ = ∑ u : Fin m, ∑ s : Σ r : Fin K, Fin (nk r), ∫ Y, (Z' s Y u) ^ 2 ∂P :=
        Finset.sum_congr rfl fun u _ ↦ hcoord u
    _ = ∑ s : Σ r : Fin K, Fin (nk r), ∑ u : Fin m, ∫ Y, (Z' s Y u) ^ 2 ∂P :=
        Finset.sum_comm
    _ = ∑ r : Fin K, ∑ j : Fin (nk r), ∑ u : Fin m, ∫ Y, (Z' ⟨r, j⟩ Y u) ^ 2 ∂P :=
        Fintype.sum_sigma (f := fun s : Σ r : Fin K, Fin (nk r) ↦
          ∑ u : Fin m, ∫ Y, (Z' s Y u) ^ 2 ∂P)
    _ = ∑ r : Fin K, ∑ j : Fin (nk r), (nk r : ℝ)⁻¹ * ∫ z, ‖f' r z‖ ^ 2 ∂(ν r) := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : ∀ u : Fin m, ∫ Y, (Z' ⟨r, j⟩ Y u) ^ 2 ∂P =
            (nk r : ℝ)⁻¹ * ∫ z, f' r z u ^ 2 ∂(ν r) := fun u ↦ by
          have hmp := measurePreserving_eval_sample (nk := nk) (ν := ν) r j
          have hm2 : AEStronglyMeasurable (fun z : E[p] ↦ f' r z u ^ 2) (ν r) :=
            (hf_coord_sq r u).aestronglyMeasurable
          have hmap : ∫ Y, f' r (Y r j) u ^ 2 ∂P = ∫ z, f' r z u ^ 2 ∂(ν r) := by
            rw [← hmp.map_eq] at hm2
            exact (integral_map hmp.measurable.aemeasurable hm2).symm.trans
              (congrArg (∫ w, f' r w u ^ 2 ∂·) hmp.map_eq)
          simp only [Z', PiLp.smul_apply, smul_eq_mul, mul_pow, inv_pow,
            Real.sq_sqrt (Nat.cast_nonneg _), integral_const_mul, hmap]
        simp_rw [hj, ← Finset.mul_sum, ← integral_finsetSum Finset.univ fun u _ ↦ hf_coord_sq r u]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun z ↦
          (EuclideanSpace.real_norm_sq_eq _).symm)
    _ = ∑ r : Fin K, ∫ z, ‖f' r z‖ ^ 2 ∂(ν r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hnr : (nk r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hnk r).ne'
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hnr,
          one_mul]
    _ = ∑ r : Fin K, ∫ z, ‖f r z‖ ^ 2 ∂(ν r) := by
        refine Finset.sum_congr rfl fun r _ ↦ integral_congr_ae ?_
        filter_upwards [hf'_ae r] with z hz
        rw [hz]

/-- Second moment of `‖asympHajekSum nk lam ν h Y‖²` equals the trace `∑ i, γ i`. -/
theorem integral_norm_sq_asympHajekSum_eq {p K : ℕ} {nk : Fin K → ℕ} (hnk : ∀ k, 0 < nk k)
    {lam : Fin K → ℝ} (hlam : ∀ r, 0 ≤ lam r) {ν : Fin K → Measure E[p]}
    [∀ k, IsProbabilityMeasure (ν k)] {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 2 ((ν k).prod (ν l))) :
    Integrable (fun Y : MultiSampleSpace p K nk ↦ ‖asympHajekSum nk lam ν h Y‖ ^ 2)
        (multiSampleMeasure nk ν) ∧
    ∫ Y : MultiSampleSpace p K nk, ‖asympHajekSum nk lam ν h Y‖ ^ 2 ∂(multiSampleMeasure nk ν) =
      ∑ i : Fin (K * p), multiSampleCovEigenvalues lam ν h i := by
  have hh_int := fun a b ↦ (hh_mem a b).integrable one_le_two
  have res := integral_norm_sq_multiGroup_sum hnk (ν := ν)
    (fun r ↦ memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top lam hh_mem r)
    (fun r ↦ integral_hajekSummandVec_eq_zero lam hh_int r)
  refine ⟨res.1, res.2.trans (sum_integral_norm_sq_hajekSummandVec_eq_sum_eigenvalues hlam hh_mem)⟩

end SetupAndDecomposition

/-! ### 2. Uniform `L²` Approximation and Quadratic Slutsky Equivalence -/

section L2Approximation

private lemma norm_sq_sum_le_card_mul {E : Type*} [SeminormedAddCommGroup E]
    {α : Type*} (s : Finset α) (f : α → E) :
    ‖∑ a ∈ s, f a‖ ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖f a‖ ^ 2 := by
  have h1 : ‖∑ a ∈ s, f a‖ ^ 2 ≤ (∑ a ∈ s, ‖f a‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s f) 2
  have h2 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun a ↦ ‖f a‖)
  exact h1.trans h2

/-- Uniform `L²` approximation of `centeredGroupRankStack - stackedHajekVec` normalized by `σ`. -/
private lemma integral_norm_sq_centeredStack_sub_stackedHajek_div_le
    {ι : Type*} {K : ℕ} {d : ι → ℕ} {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
    {ν : (p : ι) → (r : Fin K) → Measure E[d p]} [∀ p r, IsProbabilityMeasure (ν p r)]
    {h : (p : ι) → E[d p] → E[d p] → E[d p]}
    (hh_mem : ∀ p k l, MemLp (fun z : E[d p] × E[d p] ↦ h p z.1 z.2) 2 ((ν p k).prod (ν p l)))
    (hh_anti : ∀ p, IsAntisymmetricKernel (h p))
    {M_deg : ℝ} (hM_deg : 0 ≤ M_deg) {σ : ι → ℝ} (hσ_pos : ∀ p, 0 < σ p)
    (hdeg : ∀ p k l, k ≠ l →
      ∫ z : E[d p] × E[d p], ‖degenerateKernel (ν p) (h p) k l z.1 z.2‖ ^ 2
        ∂((ν p k).prod (ν p l)) ≤ M_deg * σ p)
    (n : ℕ) (p : ι) :
    Integrable (fun Y : MultiSampleSpace (d p) K (nk n) ↦
        ‖centeredGroupRankStack (nk n) (ν p) (h p) Y -
          stackedHajekVec (nk n) (ν p) (h p) Y‖ ^ 2 / σ p)
      (multiSampleMeasure (nk n) (ν p)) ∧
    ∫ Y : MultiSampleSpace (d p) K (nk n),
        ‖centeredGroupRankStack (nk n) (ν p) (h p) Y -
          stackedHajekVec (nk n) (ν p) (h p) Y‖ ^ 2 / σ p
      ∂(multiSampleMeasure (nk n) (ν p)) ≤
      (K : ℝ) * ((∑ r : Fin K, nk n r : ℕ) : ℝ)⁻¹ * M_deg := by
  let P := multiSampleMeasure (nk n) (ν p)
  have hh_int := fun a b ↦ (hh_mem p a b).integrable one_le_two
  let remBlock : MultiSampleSpace (d p) K (nk n) → Fin K → E[d p] := fun Y k ↦
    √(nk n k : ℝ) • (((∑ r : Fin K, nk n r : ℕ) : ℝ)⁻¹ •
      ∑ l : Fin K, (nk n l : ℝ) • uStatRemainder (nk n) (ν p) (h p) Y k l)
  have hdiff_eq : ∀ Y : MultiSampleSpace (d p) K (nk n),
      centeredGroupRankStack (nk n) (ν p) (h p) Y - stackedHajekVec (nk n) (ν p) (h p) Y =
        stackEquiv K (d p) (remBlock Y) := fun Y ↦ by
    rw [centeredGroupRankStack_def, stackedHajekVec_def, ← map_sub]
    refine congrArg (stackEquiv K (d p)) (funext fun k ↦ ?_)
    rw [Pi.sub_apply, ← smul_sub,
      groupMeanRankVec_sub_expectation_eq (hnk n) hh_int (hh_anti p) Y k, add_sub_cancel_left]
  have hnorm_eq : ∀ Y : MultiSampleSpace (d p) K (nk n),
      ‖centeredGroupRankStack (nk n) (ν p) (h p) Y -
          stackedHajekVec (nk n) (ν p) (h p) Y‖ ^ 2 =
        ∑ k : Fin K, ‖remBlock Y k‖ ^ 2 := fun Y ↦ by
    rw [hdiff_eq Y, norm_stackEquiv_sq]
  have hint_k : ∀ k : Fin K, Integrable (fun Y ↦ ‖remBlock Y k‖ ^ 2) P := fun k ↦
    integrable_norm_sq_weighted_uStatRemainder (hh_mem p) (hh_anti p) k
  simp_rw [hnorm_eq, div_eq_inv_mul]
  refine ⟨(integrable_finsetSum Finset.univ fun k _ ↦ hint_k k).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_k k, Finset.mul_sum]
  have hk_le : ∀ k : Fin K, (σ p)⁻¹ * ∫ Y, ‖remBlock Y k‖ ^ 2 ∂P ≤
      ((∑ r : Fin K, nk n r : ℕ) : ℝ)⁻¹ * M_deg := fun k ↦ by
    have hrem := integral_norm_sq_weighted_uStatRemainder_le (hnk n) (hh_mem p) (hh_anti p) k
      (mul_nonneg hM_deg (hσ_pos p).le) (fun l hlk ↦ hdeg p k l hlk.symm)
    calc (σ p)⁻¹ * ∫ Y, ‖remBlock Y k‖ ^ 2 ∂P
      _ ≤ (σ p)⁻¹ * (((∑ r : Fin K, nk n r : ℕ) : ℝ)⁻¹ * (M_deg * σ p)) :=
          mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr (hσ_pos p).le)
      _ = ((∑ r : Fin K, nk n r : ℕ) : ℝ)⁻¹ * M_deg := by
          field_simp [(hσ_pos p).ne']
  calc ∑ k : Fin K, (σ p)⁻¹ * ∫ Y, ‖remBlock Y k‖ ^ 2 ∂P
    _ ≤ ∑ _k : Fin K, ((∑ r : Fin K, nk n r : ℕ) : ℝ)⁻¹ * M_deg :=
        Finset.sum_le_sum fun k _ ↦ hk_le k
    _ = (K : ℝ) * (((∑ r : Fin K, nk n r : ℕ) : ℝ)⁻¹ * M_deg) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (K : ℝ) * ((∑ r : Fin K, nk n r : ℕ) : ℝ)⁻¹ * M_deg := by ring

/-- Pointwise bound on the difference of `hajekSummandVec` at two weight vectors `r` and `lam`
expressed via second moments of `condKernelRight` and bounded by `∑ i, γ i`. -/
private lemma integral_norm_sq_hajekSummandVec_sub_le
    {p K : ℕ} {r lam : Fin K → ℝ} (hr : ∀ m, 0 ≤ r m) (hlam_pos : ∀ m, 0 < lam m)
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)]
    {h : E[p] → E[p] → E[p]}
    (hh_mem : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 2 ((ν k).prod (ν l)))
    (m : Fin K) :
    ∫ z, ‖hajekSummandVec r ν h m z - hajekSummandVec lam ν h m z‖ ^ 2 ∂(ν m) ≤
      ((∑ k ∈ Finset.univ.erase m,
          (√(r k * r m) - √(lam k * lam m)) ^ 2 * (lam k * lam m)⁻¹) +
        ((K : ℝ) * ∑ l ∈ Finset.univ.erase m,
          (r l - lam l) ^ 2 * (lam l * lam m)⁻¹)) *
        ∑ i : Fin (K * p), multiSampleCovEigenvalues lam ν h i := by
  have hm_r := memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top r hh_mem m
  have hm_l := memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top lam hh_mem m
  have hm_sub : MemLp (fun z ↦ hajekSummandVec r ν h m z - hajekSummandVec lam ν h m z) 2 (ν m) :=
    hm_r.sub hm_l
  have hnorm_eq : ∀ z, ‖hajekSummandVec r ν h m z - hajekSummandVec lam ν h m z‖ ^ 2 =
      ∑ k : Fin K, ‖hajekSummandBlock r ν h m z k - hajekSummandBlock lam ν h m z k‖ ^ 2 :=
    fun z ↦ by
      rw [hajekSummandVec_def, hajekSummandVec_def, ← map_sub, norm_stackEquiv_sq]; rfl
  have hm_blk : ∀ k : Fin K,
      Integrable (fun z ↦ ‖hajekSummandBlock r ν h m z k - hajekSummandBlock lam ν h m z k‖ ^ 2)
        (ν m) := fun k ↦ by
    have hcond_mem : ∀ a : Fin K, MemLp (condKernelRight ν h a m) 2 (ν m) := fun a ↦
      memLp_condKernelRight hh_mem a m
    by_cases hkm : k = m
    · subst hkm
      have h_eq : ∀ z, hajekSummandBlock r ν h k z k - hajekSummandBlock lam ν h k z k =
          -∑ l ∈ Finset.univ.erase k, (r l - lam l) • condKernelRight ν h l k z := fun z ↦ by
        rw [hajekSummandBlock_self_eq ν h (hr k) z,
          hajekSummandBlock_self_eq ν h (hlam_pos k).le z]
        simp_rw [sub_smul, Finset.sum_sub_distrib]; abel
      simp_rw [h_eq, norm_neg]
      have hsum_mem : MemLp (fun z ↦ ∑ l ∈ Finset.univ.erase k,
          (r l - lam l) • condKernelRight ν h l k z) 2 (ν k) :=
        (memLp_finsetSum' (Finset.univ.erase k) fun l _ ↦
          (hcond_mem l).const_smul (r l - lam l)).ae_eq
          (Eventually.of_forall fun z ↦ Finset.sum_apply z (Finset.univ.erase k) _)
      exact (memLp_two_iff_integrable_sq_norm hsum_mem.aestronglyMeasurable).1 hsum_mem
    · have h_eq : ∀ z, hajekSummandBlock r ν h m z k - hajekSummandBlock lam ν h m z k =
          (√(r k * r m) - √(lam k * lam m)) • condKernelRight ν h k m z := fun z ↦ by
        rw [hajekSummandBlock_of_ne r ν h hkm z, hajekSummandBlock_of_ne lam ν h hkm z, sub_smul]
      simp_rw [h_eq, norm_smul, mul_pow]
      exact ((memLp_two_iff_integrable_sq_norm (hcond_mem k).aestronglyMeasurable).1
        (hcond_mem k)).const_mul _
  simp_rw [hnorm_eq]
  rw [integral_finsetSum Finset.univ fun k _ ↦ hm_blk k]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
  have hcond_sq_int : ∀ l : Fin K, Integrable (fun z ↦ ‖condKernelRight ν h l m z‖ ^ 2) (ν m) :=
    fun l ↦
      (memLp_two_iff_integrable_sq_norm (memLp_condKernelRight hh_mem l m).aestronglyMeasurable).1
        (memLp_condKernelRight hh_mem l m)
  have hlam_nn : ∀ a, 0 ≤ lam a := fun a ↦ (hlam_pos a).le
  have hself : ∫ z, ‖hajekSummandBlock r ν h m z m - hajekSummandBlock lam ν h m z m‖ ^ 2 ∂(ν m) ≤
      ((K : ℝ) * ∑ l ∈ Finset.univ.erase m, (r l - lam l) ^ 2 * (lam l * lam m)⁻¹) *
        ∑ i : Fin (K * p), multiSampleCovEigenvalues lam ν h i := by
    let g := fun z ↦ ((K : ℝ) * ∑ l ∈ Finset.univ.erase m,
      (r l - lam l) ^ 2 * ‖condKernelRight ν h l m z‖ ^ 2)
    have hg_int : Integrable g (ν m) :=
      (integrable_finsetSum (Finset.univ.erase m) fun l _ ↦
        (hcond_sq_int l).const_mul _).const_mul (K : ℝ)
    have hpt : ∀ z, ‖hajekSummandBlock r ν h m z m - hajekSummandBlock lam ν h m z m‖ ^ 2 ≤ g z :=
      fun z ↦ by
        rw [hajekSummandBlock_self_eq ν h (hr m) z,
          hajekSummandBlock_self_eq ν h (hlam_pos m).le z]
        have h_eq : (-∑ l ∈ Finset.univ.erase m, r l • condKernelRight ν h l m z) -
            (-∑ l ∈ Finset.univ.erase m, lam l • condKernelRight ν h l m z) =
            -(∑ l ∈ Finset.univ.erase m, (r l - lam l) • condKernelRight ν h l m z) := by
          simp_rw [sub_smul, Finset.sum_sub_distrib]; abel
        rw [h_eq, norm_neg]
        refine (norm_sq_sum_le_card_mul (Finset.univ.erase m) _).trans ?_
        have hcard : ((Finset.univ.erase m).card : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase m)).trans_eq (Fintype.card_fin K)
        have hsum_nn : 0 ≤ ∑ l ∈ Finset.univ.erase m,
            ‖(r l - lam l) • condKernelRight ν h l m z‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        refine (mul_le_mul_of_nonneg_right hcard hsum_nn).trans_eq ?_
        dsimp only [g]; congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    refine (integral_mono (hm_blk m) hg_int hpt).trans ?_
    dsimp only [g]
    rw [integral_const_mul, integral_finsetSum (Finset.univ.erase m) fun l _ ↦
      (hcond_sq_int l).const_mul _]
    simp_rw [integral_const_mul]
    rw [Finset.mul_sum]
    conv_rhs =>
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hlm : l ≠ m := Finset.ne_of_mem_erase hl
    have hcb := integral_norm_sq_condKernelRight_le_sum_eigenvalues hlam_nn hlm
      (hlam_pos l) (hlam_pos m) hh_mem
    calc (K : ℝ) * ((r l - lam l) ^ 2 * ∫ z, ‖condKernelRight ν h l m z‖ ^ 2 ∂(ν m))
      _ ≤ (K : ℝ) * ((r l - lam l) ^ 2 *
          ((lam l * lam m)⁻¹ * ∑ i : Fin (K * p), multiSampleCovEigenvalues lam ν h i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcb (sq_nonneg _))
            (Nat.cast_nonneg K)
      _ = (K : ℝ) * ((r l - lam l) ^ 2 * (lam l * lam m)⁻¹ *
          ∑ i : Fin (K * p), multiSampleCovEigenvalues lam ν h i) := by ring
  have hoff : ∑ k ∈ Finset.univ.erase m,
      ∫ z, ‖hajekSummandBlock r ν h m z k - hajekSummandBlock lam ν h m z k‖ ^ 2 ∂(ν m) ≤
      (∑ k ∈ Finset.univ.erase m, (√(r k * r m) - √(lam k * lam m)) ^ 2 * (lam k * lam m)⁻¹) *
        ∑ i : Fin (K * p), multiSampleCovEigenvalues lam ν h i := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkm : k ≠ m := Finset.ne_of_mem_erase hk
    have h_eq : ∀ z, ‖hajekSummandBlock r ν h m z k - hajekSummandBlock lam ν h m z k‖ ^ 2 =
        (√(r k * r m) - √(lam k * lam m)) ^ 2 * ‖condKernelRight ν h k m z‖ ^ 2 := fun z ↦ by
      rw [hajekSummandBlock_of_ne r ν h hkm z, hajekSummandBlock_of_ne lam ν h hkm z, ← sub_smul,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [h_eq, integral_const_mul]
    have hcb := integral_norm_sq_condKernelRight_le_sum_eigenvalues hlam_nn hkm
      (hlam_pos k) (hlam_pos m) hh_mem
    exact (mul_le_mul_of_nonneg_left hcb (sq_nonneg _)).trans_eq (by ring)
  have hcomb := add_le_add hself hoff
  linarith [hcomb, show (∑ k ∈ Finset.univ.erase m,
    (√(r k * r m) - √(lam k * lam m)) ^ 2 * (lam k * lam m)⁻¹) *
      ∑ i : Fin (K * p), multiSampleCovEigenvalues lam ν h i +
    ((K : ℝ) * ∑ l ∈ Finset.univ.erase m, (r l - lam l) ^ 2 * (lam l * lam m)⁻¹) *
      ∑ i : Fin (K * p), multiSampleCovEigenvalues lam ν h i =
    ((∑ k ∈ Finset.univ.erase m, (√(r k * r m) - √(lam k * lam m)) ^ 2 * (lam k * lam m)⁻¹) +
      ((K : ℝ) * ∑ l ∈ Finset.univ.erase m, (r l - lam l) ^ 2 * (lam l * lam m)⁻¹)) *
      ∑ i : Fin (K * p), multiSampleCovEigenvalues lam ν h i by ring]

/-- Uniform `L²` approximation between `stackedHajekVec` and `asympHajekSum` normalized by `σ`. -/
private lemma exists_tendsto_integral_norm_sq_stackedHajek_sub_asymp_div_le
    {ι : Type*} {K : ℕ} {d : ι → ℕ} {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
    {lam : Fin K → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    (hlam_tend : ∀ r : Fin K,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)))
    {ν : (p : ι) → (r : Fin K) → Measure E[d p]} [∀ p r, IsProbabilityMeasure (ν p r)]
    {h : (p : ι) → E[d p] → E[d p] → E[d p]}
    (hh_mem : ∀ p k l, MemLp (fun z : E[d p] × E[d p] ↦ h p z.1 z.2) 2 ((ν p k).prod (ν p l)))
    (hh_anti : ∀ p, IsAntisymmetricKernel (h p))
    {B_tr : ℝ} (hB_tr : ∀ p : ι,
      (∑ i : Fin (K * d p), multiSampleCovEigenvalues lam (ν p) (h p) i) /
        √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam (ν p) (h p) i) ^ 2) ≤ B_tr) :
    ∃ ε_seq : ℕ → ℝ, (∀ n, 0 ≤ ε_seq n) ∧ Tendsto ε_seq atTop (𝓝 0) ∧
      ∀ (n : ℕ) (p : ι),
        Integrable (fun Y : MultiSampleSpace (d p) K (nk n) ↦
            ‖stackedHajekVec (nk n) (ν p) (h p) Y -
              asympHajekSum (nk n) lam (ν p) (h p) Y‖ ^ 2 /
              √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam (ν p) (h p) i) ^ 2))
          (multiSampleMeasure (nk n) (ν p)) ∧
        ∫ Y : MultiSampleSpace (d p) K (nk n),
            ‖stackedHajekVec (nk n) (ν p) (h p) Y -
              asympHajekSum (nk n) lam (ν p) (h p) Y‖ ^ 2 /
              √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam (ν p) (h p) i) ^ 2)
          ∂(multiSampleMeasure (nk n) (ν p)) ≤ ε_seq n := by
  let r : ℕ → Fin K → ℝ := fun n s ↦ (nk n s : ℝ) / ((∑ t : Fin K, nk n t : ℕ) : ℝ)
  let c : ℕ → ℝ := fun n ↦ ∑ m : Fin K,
    ((∑ k ∈ Finset.univ.erase m,
        (√(r n k * r n m) - √(lam k * lam m)) ^ 2 * (lam k * lam m)⁻¹) +
      ((K : ℝ) * ∑ l ∈ Finset.univ.erase m,
        (r n l - lam l) ^ 2 * (lam l * lam m)⁻¹))
  let ε_seq : ℕ → ℝ := fun n ↦ c n * max B_tr 0
  have hc_nn : ∀ n, 0 ≤ c n := fun n ↦
    Finset.sum_nonneg fun m _ ↦ add_nonneg
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _)
        (inv_nonneg.mpr (mul_pos (hlam_pos k) (hlam_pos m)).le))
      (mul_nonneg (Nat.cast_nonneg K) (Finset.sum_nonneg fun l _ ↦ mul_nonneg (sq_nonneg _)
        (inv_nonneg.mpr (mul_pos (hlam_pos l) (hlam_pos m)).le)))
  have hc_tend : Tendsto c atTop (𝓝 0) := by
    have hc_lim : Tendsto c atTop (𝓝 (∑ m : Fin K,
        ((∑ k ∈ Finset.univ.erase m,
            (√(lam k * lam m) - √(lam k * lam m)) ^ 2 * (lam k * lam m)⁻¹) +
          ((K : ℝ) * ∑ l ∈ Finset.univ.erase m,
            (lam l - lam l) ^ 2 * (lam l * lam m)⁻¹)))) :=
      tendsto_finsetSum Finset.univ fun m _ ↦
        (tendsto_finsetSum (Finset.univ.erase m) fun k _ ↦
          (((Continuous.sqrt continuous_id).comp ((continuous_fst.mul continuous_snd))).tendsto
            (lam k, lam m) |>.comp ((hlam_tend k).prodMk_nhds (hlam_tend m)) |>.sub
            tendsto_const_nhds |>.pow 2).mul tendsto_const_nhds).add
          (tendsto_const_nhds.mul (tendsto_finsetSum (Finset.univ.erase m) fun l _ ↦
            (((hlam_tend l).sub tendsto_const_nhds).pow 2).mul tendsto_const_nhds))
    simpa [sub_self] using hc_lim
  refine ⟨ε_seq, fun n ↦ mul_nonneg (hc_nn n) (le_max_right B_tr 0), ?_, fun n p ↦ ?_⟩
  · simpa using hc_tend.mul_const (max B_tr 0)
  · let σ := √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam (ν p) (h p) i) ^ 2)
    have hh_int := fun a b ↦ (hh_mem p a b).integrable one_le_two
    have hr_nn : ∀ s, 0 ≤ r n s := fun s ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    let diffVec : Fin K → E[d p] → E[K * d p] := fun m z ↦
      hajekSummandVec (r n) (ν p) (h p) m z - hajekSummandVec lam (ν p) (h p) m z
    have hdiff_eq : ∀ Y : MultiSampleSpace (d p) K (nk n),
        stackedHajekVec (nk n) (ν p) (h p) Y - asympHajekSum (nk n) lam (ν p) (h p) Y =
          ∑ m : Fin K, (√(nk n m : ℝ))⁻¹ • ∑ j : Fin (nk n m), diffVec m (Y m j) := fun Y ↦ by
      rw [stackedHajekVec_eq_sum_hajekSummandVec (hnk n) (hh_anti p) Y, asympHajekSum_def,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← smul_sub, ← Finset.sum_sub_distrib]
    have hdiff_mem : ∀ m : Fin K, MemLp (diffVec m) 2 (ν p m) := fun m ↦
      (memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top (r n) (hh_mem p) m).sub
        (memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top lam (hh_mem p) m)
    have hdiff_mean : ∀ m : Fin K, ∫ z, diffVec m z ∂(ν p m) = 0 := fun m ↦ by
      have hi1 := (memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top (r n) (hh_mem p)
        m).integrable one_le_two
      have hi2 := (memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top lam (hh_mem p)
        m).integrable one_le_two
      rw [integral_sub hi1 hi2, integral_hajekSummandVec_eq_zero (r n) hh_int m,
        integral_hajekSummandVec_eq_zero lam hh_int m, sub_zero]
    have hms := integral_norm_sq_multiGroup_sum (hnk n) (ν := ν p) hdiff_mem hdiff_mean
    simp_rw [hdiff_eq]
    refine ⟨hms.1.div_const σ, ?_⟩
    rw [integral_div, hms.2]
    have hsum_le : ∑ m : Fin K, ∫ z, ‖diffVec m z‖ ^ 2 ∂(ν p m) ≤
        c n * ∑ i : Fin (K * d p), multiSampleCovEigenvalues lam (ν p) (h p) i := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun m _ ↦
        integral_norm_sq_hajekSummandVec_sub_le hr_nn hlam_pos (hh_mem p) m
    have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
    calc (∑ m : Fin K, ∫ z, ‖diffVec m z‖ ^ 2 ∂(ν p m)) / σ
      _ ≤ (c n * ∑ i : Fin (K * d p), multiSampleCovEigenvalues lam (ν p) (h p) i) / σ :=
          div_le_div_of_nonneg_right hsum_le hσ_nn
      _ = c n * ((∑ i : Fin (K * d p), multiSampleCovEigenvalues lam (ν p) (h p) i) / σ) :=
          mul_div_assoc _ _ _
      _ ≤ c n * max B_tr 0 :=
          mul_le_mul_of_nonneg_left ((hB_tr p).trans (le_max_left B_tr 0)) (hc_nn n)

private lemma memLp_centeredGroupRankStack_two {p K : ℕ} {nk : Fin K → ℕ}
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)]
    {h : E[p] → E[p] → E[p]}
    (hh_mem4 : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 4 ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h) :
    MemLp (centeredGroupRankStack nk ν h) 2 (multiSampleMeasure nk ν) := by
  let P := multiSampleMeasure nk ν
  have hstack : ∀ k : Fin K, MemLp (fun Y : MultiSampleSpace p K nk ↦
      √(nk k : ℝ) • (groupMeanRankVec nk h Y k -
        ∫ Y', groupMeanRankVec nk h Y' k ∂P)) 2 P := fun k ↦
    ((((memLp_groupMeanRankVec_four hh_mem4 hh_anti k).mono_exponent
      (by norm_num : (2 : ℝ≥0∞) ≤ 4)).sub (memLp_const _)).const_smul
      (√(nk k : ℝ))).ae_eq (Eventually.of_forall fun _ ↦ rfl)
  exact MemLp.of_eval_piLp fun idx ↦ by
    rw [← finProdFinEquiv.apply_symm_apply idx]
    rcases finProdFinEquiv.symm idx with ⟨k, u⟩
    exact ((hstack k).eval_piLp u).ae_eq (Eventually.of_forall fun Y ↦ by
      change _ = centeredGroupRankStack nk ν h Y (finProdFinEquiv (k, u))
      rw [centeredGroupRankStack_def, stackEquiv_apply_finProdFinEquiv])

private lemma memLp_asympHajekSum_two {p K : ℕ} {nk : Fin K → ℕ} (lam : Fin K → ℝ)
    {ν : Fin K → Measure E[p]} [∀ k, IsProbabilityMeasure (ν k)]
    {h : E[p] → E[p] → E[p]}
    (hh_mem2 : ∀ k l, MemLp (fun z : E[p] × E[p] ↦ h z.1 z.2) 2 ((ν k).prod (ν l))) :
    MemLp (asympHajekSum nk lam ν h) 2 (multiSampleMeasure nk ν) := by
  let P := multiSampleMeasure nk ν
  have hm_each : ∀ (m : Fin K) (j : Fin (nk m)),
      MemLp (fun Y : MultiSampleSpace p K nk ↦
        hajekSummandVec lam ν h m (Y m j)) 2 P := fun m j ↦
    (memLp_hajekSummandVec one_le_two ENNReal.ofNat_ne_top lam hh_mem2
      m).comp_measurePreserving (measurePreserving_eval_sample (nk := nk) (ν := ν) m j)
  have hm_grp : ∀ m : Fin K,
      MemLp (fun Y : MultiSampleSpace p K nk ↦
        (√(nk m : ℝ))⁻¹ • ∑ j : Fin (nk m),
          hajekSummandVec lam ν h m (Y m j)) 2 P := fun m ↦
    (((memLp_finsetSum' Finset.univ fun j _ ↦ hm_each m j).ae_eq
      (Eventually.of_forall fun Y ↦ Finset.sum_apply Y Finset.univ _)).const_smul
      (√(nk m : ℝ))⁻¹).ae_eq (Eventually.of_forall fun _ ↦ rfl)
  exact (memLp_finsetSum' Finset.univ fun m _ ↦ hm_grp m).ae_eq
    (Eventually.of_forall fun Y ↦ by
      rw [asympHajekSum_def]; exact Finset.sum_apply Y Finset.univ _)

private lemma centeredStat_sub_asymp_l1_le
    {K d : ℕ} {nk : Fin K → ℕ} (hnk : ∀ k, 0 < nk k)
    {lam : Fin K → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    {ν : (r : Fin K) → Measure E[d]} [∀ r, IsProbabilityMeasure (ν r)]
    {h : E[d] → E[d] → E[d]}
    (hh_mem4 : ∀ k l, MemLp (fun z : E[d] × E[d] ↦ h z.1 z.2) 4 ((ν k).prod (ν l)))
    (hh_anti : IsAntisymmetricKernel h)
    {σ B_tr err : ℝ} (hσ_pos : 0 < σ) (hB_tr_nn : 0 ≤ B_tr)
    (hB_tr_div : (∑ i : Fin (K * d), multiSampleCovEigenvalues lam ν h i) / σ ≤ B_tr)
    (hdiff2 : Integrable (fun Y : MultiSampleSpace d K nk ↦
      ‖centeredGroupRankStack nk ν h Y - asympHajekSum nk lam ν h Y‖ ^ 2 / σ)
      (multiSampleMeasure nk ν) ∧
      ∫ Y : MultiSampleSpace d K nk,
        ‖centeredGroupRankStack nk ν h Y - asympHajekSum nk lam ν h Y‖ ^ 2 / σ
        ∂(multiSampleMeasure nk ν) ≤ err) :
    Integrable (fun Y : MultiSampleSpace d K nk ↦
        |centeredMultiSampleStat nk ν h Y / σ - ‖asympHajekSum nk lam ν h Y‖ ^ 2 / σ|)
      (multiSampleMeasure nk ν) ∧
    ∫ Y : MultiSampleSpace d K nk,
        |centeredMultiSampleStat nk ν h Y / σ - ‖asympHajekSum nk lam ν h Y‖ ^ 2 / σ|
      ∂(multiSampleMeasure nk ν) ≤ 2 * √(B_tr * err) + err := by
  let P := multiSampleMeasure nk ν
  let A : MultiSampleSpace d K nk → E[K * d] := centeredGroupRankStack nk ν h
  let B : MultiSampleSpace d K nk → E[K * d] := asympHajekSum nk lam ν h
  have hh_mem2 : ∀ k l, MemLp (fun z : E[d] × E[d] ↦ h z.1 z.2) 2 ((ν k).prod (ν l)) :=
    fun k l ↦ (hh_mem4 k l).mono_exponent (by norm_num)
  have hstat_int : Integrable (fun Y ↦ ‖A Y‖ ^ 2 / σ) P := by
    simp_rw [A, norm_centeredGroupRankStack_sq]
    exact ((memLp_centeredMultiSampleStat_two hh_mem4 hh_anti).integrable one_le_two).div_const σ
  have hB_int := integral_norm_sq_asympHajekSum_eq hnk (fun m ↦ (hlam_pos m).le) hh_mem2
  have hB_div_int : Integrable (fun Y ↦ ‖B Y‖ ^ 2 / σ) P := hB_int.1.div_const σ
  have hB_vec_mem : MemLp B 2 P := memLp_asympHajekSum_two lam hh_mem2
  have hB_mem : MemLp (fun Y ↦ ‖B Y‖ / √σ) 2 P :=
    (hB_vec_mem.norm.const_mul (√σ)⁻¹).ae_eq
      (Eventually.of_forall fun _ ↦ (div_eq_inv_mul _ _).symm)
  have hA_vec_mem : MemLp A 2 P := memLp_centeredGroupRankStack_two hh_mem4 hh_anti
  have hAB_mem : MemLp (fun Y ↦ ‖A Y - B Y‖ / √σ) 2 P :=
    ((hA_vec_mem.sub hB_vec_mem).norm.const_mul (√σ)⁻¹).ae_eq
      (Eventually.of_forall fun _ ↦ (div_eq_inv_mul _ _).symm)
  have hAB_div_int : Integrable (fun Y ↦ ‖A Y - B Y‖ ^ 2 / σ) P := hdiff2.1
  have hAB_bound : ∫ Y, ‖A Y - B Y‖ ^ 2 / σ ∂P ≤ err := hdiff2.2
  have hstat_eq : ∀ Y, centeredMultiSampleStat nk ν h Y / σ -
      ‖asympHajekSum nk lam ν h Y‖ ^ 2 / σ = ‖A Y‖ ^ 2 / σ - ‖B Y‖ ^ 2 / σ := fun Y ↦ by
    rw [norm_centeredGroupRankStack_sq]
  simp_rw [hstat_eq]
  refine ⟨(hstat_int.sub hB_div_int).abs, ?_⟩
  have hprod_int : Integrable (fun Y ↦ (‖B Y‖ / √σ) * (‖A Y - B Y‖ / √σ)) P :=
    hB_mem.integrable_mul hAB_mem
  have hpt_abs : ∀ Y, |‖A Y‖ ^ 2 / σ - ‖B Y‖ ^ 2 / σ| ≤
      2 * ((‖B Y‖ / √σ) * (‖A Y - B Y‖ / √σ)) + ‖A Y - B Y‖ ^ 2 / σ := fun Y ↦ by
    have hnorm_diff : |‖A Y‖ - ‖B Y‖| ≤ ‖A Y - B Y‖ := abs_norm_sub_norm_le (A Y) (B Y)
    have hdiff_sq : |‖A Y‖ ^ 2 - ‖B Y‖ ^ 2| ≤ 2 * ‖B Y‖ * ‖A Y - B Y‖ + ‖A Y - B Y‖ ^ 2 := by
      have h1 : ‖A Y‖ ^ 2 - ‖B Y‖ ^ 2 =
          (‖A Y‖ - ‖B Y‖) * ((‖A Y‖ - ‖B Y‖) + 2 * ‖B Y‖) := by ring
      rw [h1, abs_mul]
      calc |‖A Y‖ - ‖B Y‖| * |(‖A Y‖ - ‖B Y‖) + 2 * ‖B Y‖|
        _ ≤ ‖A Y - B Y‖ * (|‖A Y‖ - ‖B Y‖| + |2 * ‖B Y‖|) :=
            mul_le_mul hnorm_diff (abs_add_le _ _) (abs_nonneg _) (norm_nonneg _)
        _ ≤ ‖A Y - B Y‖ * (‖A Y - B Y‖ + 2 * ‖B Y‖) := by
            gcongr; rw [abs_of_nonneg (mul_nonneg zero_le_two (norm_nonneg _))]
        _ = 2 * ‖B Y‖ * ‖A Y - B Y‖ + ‖A Y - B Y‖ ^ 2 := by ring
    have hdiv : |‖A Y‖ ^ 2 / σ - ‖B Y‖ ^ 2 / σ| = |‖A Y‖ ^ 2 - ‖B Y‖ ^ 2| / σ := by
      rw [← sub_div, abs_div, abs_of_pos hσ_pos]
    rw [hdiv]
    refine (div_le_div_of_nonneg_right hdiff_sq hσ_pos.le).trans_eq ?_
    have hsqσ : √σ ^ 2 = σ := Real.sq_sqrt hσ_pos.le
    field_simp [hσ_pos.ne', (Real.sqrt_pos.mpr hσ_pos).ne']
    rw [hsqσ]
    ring
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hB_mem hAB_mem
  have hB_sq : ∫ Y, (‖B Y‖ / √σ) ^ 2 ∂P ≤ B_tr := by
    have heq : (fun Y ↦ (‖B Y‖ / √σ) ^ 2) = fun Y ↦ ‖B Y‖ ^ 2 / σ := funext fun Y ↦ by
      rw [div_pow, Real.sq_sqrt hσ_pos.le]
    rw [heq, integral_div, hB_int.2]
    exact hB_tr_div
  have hAB_sq : ∫ Y, (‖A Y - B Y‖ / √σ) ^ 2 ∂P ≤ err := by
    have heq : (fun Y ↦ (‖A Y - B Y‖ / √σ) ^ 2) = fun Y ↦ ‖A Y - B Y‖ ^ 2 / σ :=
      funext fun Y ↦ by rw [div_pow, Real.sq_sqrt hσ_pos.le]
    rw [heq]; exact hAB_bound
  have hprod_bound : ∫ Y, (‖B Y‖ / √σ) * (‖A Y - B Y‖ / √σ) ∂P ≤ √(B_tr * err) := by
    have hint_nn : 0 ≤ ∫ Y, (‖B Y‖ / √σ) * (‖A Y - B Y‖ / √σ) ∂P :=
      integral_nonneg fun _ ↦ mul_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
        (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    have hsq_le : (∫ Y, (‖B Y‖ / √σ) * (‖A Y - B Y‖ / √σ) ∂P) ^ 2 ≤ B_tr * err :=
      hcs.trans (mul_le_mul hB_sq hAB_sq (integral_nonneg fun _ ↦ sq_nonneg _) hB_tr_nn)
    calc ∫ Y, (‖B Y‖ / √σ) * (‖A Y - B Y‖ / √σ) ∂P
      _ = √((∫ Y, (‖B Y‖ / √σ) * (‖A Y - B Y‖ / √σ) ∂P) ^ 2) := (Real.sqrt_sq hint_nn).symm
      _ ≤ √(B_tr * err) := Real.sqrt_le_sqrt hsq_le
  refine (integral_mono (hstat_int.sub hB_div_int).abs
    ((hprod_int.const_mul 2).add hAB_div_int) hpt_abs).trans ?_
  rw [integral_add' (hprod_int.const_mul 2) hAB_div_int, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hprod_bound zero_le_two) hAB_bound

/-- Uniform-over-`ι` `L¹` and in-probability equivalence between `centeredMultiSampleStat / σ` and
`‖asympHajekSum‖² / σ`. -/
theorem tendstoUniformlyInProb_centeredMultiSampleStat_div_sub_asymp
    {ι : Type*} {K : ℕ} {d : ι → ℕ} {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
    (hn_top : Tendsto (fun n ↦ ∑ r : Fin K, nk n r) atTop atTop)
    {lam : Fin K → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    (hlam_tend : ∀ r : Fin K,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)))
    {ν : (p : ι) → (r : Fin K) → Measure E[d p]} [∀ p r, IsProbabilityMeasure (ν p r)]
    {h : (p : ι) → E[d p] → E[d p] → E[d p]}
    (hh_mem4 : ∀ p k l, MemLp (fun z : E[d p] × E[d p] ↦ h p z.1 z.2) 4 ((ν p k).prod (ν p l)))
    (hh_anti : ∀ p, IsAntisymmetricKernel (h p))
    (hcov_ne : ∀ p : ι, multiSampleCovMatrix lam (ν p) (h p) ≠ 0)
    (htail : IsUniformEigenvalueTail (fun p ↦ K * d p)
      (fun p ↦ multiSampleCovEigenvalues lam (ν p) (h p)))
    {M_deg : ℝ} (hdeg : ∀ p k l, k ≠ l →
      ∫ z : E[d p] × E[d p], ‖degenerateKernel (ν p) (h p) k l z.1 z.2‖ ^ 2
        ∂((ν p k).prod (ν p l)) ≤
      M_deg * √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam (ν p) (h p) i) ^ 2)) :
    let γ : (p : ι) → Fin (K * d p) → ℝ := fun p ↦ multiSampleCovEigenvalues lam (ν p) (h p)
    let σ : ι → ℝ := fun p ↦ √(2 * ∑ i : Fin (K * d p), (γ p i) ^ 2)
    (∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p : ι,
      ∫ Y : MultiSampleSpace (d p) K (nk n),
          |centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p -
            ‖asympHajekSum (nk n) lam (ν p) (h p) Y‖ ^ 2 / σ p|
        ∂(multiSampleMeasure (nk n) (ν p)) < δ) ∧
    TendstoUniformlyInProb (fun n p ↦ multiSampleMeasure (nk n) (ν p))
      (fun n p Y ↦ centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p)
      (fun n p Y ↦ ‖asympHajekSum (nk n) lam (ν p) (h p) Y‖ ^ 2 / σ p) := by
  intro γ σ
  have hh_mem2 : ∀ p k l, MemLp (fun z : E[d p] × E[d p] ↦ h p z.1 z.2) 2 ((ν p k).prod (ν p l)) :=
    fun p k l ↦ (hh_mem4 p k l).mono_exponent (by norm_num)
  have hγ_nn : ∀ p i, 0 ≤ γ p i := fun p i ↦
    multiSampleCovEigenvalues_nonneg (fun m ↦ (hlam_pos m).le) (hh_mem2 p) i
  have hγ_sum_pos : ∀ p, 0 < ∑ i : Fin (K * d p), (γ p i) ^ 2 := fun p ↦
    sum_sq_multiSampleCovEigenvalues_pos_of_ne_zero (hcov_ne p)
  have hσ_pos : ∀ p, 0 < σ p := fun p ↦
    Real.sqrt_pos.mpr (mul_pos zero_lt_two (hγ_sum_pos p))
  obtain ⟨B_tr, hB_tr_nn, hB_tr⟩ := htail.exists_sum_normalizedWeights_le hγ_nn hγ_sum_pos
  have hB_tr_div : ∀ p : ι, (∑ i : Fin (K * d p), γ p i) / σ p ≤ B_tr := fun p ↦ by
    rw [← sum_normalizedWeights_eq]; exact hB_tr p
  obtain ⟨ε_seq, hε_nn, hε_tend, hε_bound⟩ :=
    exists_tendsto_integral_norm_sq_stackedHajek_sub_asymp_div_le hnk hlam_pos hlam_tend
      hh_mem2 hh_anti hB_tr_div
  let M_deg' := max M_deg 0
  have hM_deg' : 0 ≤ M_deg' := le_max_right _ _
  have hdeg' : ∀ p k l, k ≠ l →
      ∫ z : E[d p] × E[d p], ‖degenerateKernel (ν p) (h p) k l z.1 z.2‖ ^ 2
        ∂((ν p k).prod (ν p l)) ≤ M_deg' * σ p := fun p k l hkl ↦
    (hdeg p k l hkl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hσ_pos p).le)
  let err_seq : ℕ → ℝ := fun n ↦
    2 * ((K : ℝ) * ((∑ r : Fin K, nk n r : ℕ) : ℝ)⁻¹ * M_deg' + ε_seq n)
  have herr_nn : ∀ n, 0 ≤ err_seq n := fun n ↦
    mul_nonneg zero_le_two (add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg K) (inv_nonneg.mpr (Nat.cast_nonneg _))) hM_deg')
      (hε_nn n))
  have herr_tend : Tendsto err_seq atTop (𝓝 0) := by
    have hN_inv : Tendsto (fun n ↦ ((∑ r : Fin K, nk n r : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn_top)
    have h1 : Tendsto (fun n ↦ (K : ℝ) * ((∑ r : Fin K, nk n r : ℕ) : ℝ)⁻¹ * M_deg')
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (K : ℝ))).mul hN_inv).mul_const M_deg'
    simpa [err_seq] using (tendsto_const_nhds.mul (h1.add hε_tend))
  have h_diff_int : ∀ (n : ℕ) (p : ι),
      Integrable (fun Y : MultiSampleSpace (d p) K (nk n) ↦
          |centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p -
            ‖asympHajekSum (nk n) lam (ν p) (h p) Y‖ ^ 2 / σ p|)
        (multiSampleMeasure (nk n) (ν p)) ∧
      ∫ Y : MultiSampleSpace (d p) K (nk n),
          |centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p -
            ‖asympHajekSum (nk n) lam (ν p) (h p) Y‖ ^ 2 / σ p|
        ∂(multiSampleMeasure (nk n) (ν p)) ≤
        2 * √(B_tr * err_seq n) + err_seq n := fun n p ↦ by
    let P := multiSampleMeasure (nk n) (ν p)
    let A : MultiSampleSpace (d p) K (nk n) → E[K * d p] :=
      centeredGroupRankStack (nk n) (ν p) (h p)
    let B : MultiSampleSpace (d p) K (nk n) → E[K * d p] :=
      asympHajekSum (nk n) lam (ν p) (h p)
    let H : MultiSampleSpace (d p) K (nk n) → E[K * d p] :=
      stackedHajekVec (nk n) (ν p) (h p)
    have hAH_int := integral_norm_sq_centeredStack_sub_stackedHajek_div_le hnk hh_mem2 hh_anti
      hM_deg' hσ_pos hdeg' n p
    have hHB_int := hε_bound n p
    have hA_vec_mem : MemLp A 2 P := memLp_centeredGroupRankStack_two (hh_mem4 p) (hh_anti p)
    have hB_vec_mem : MemLp B 2 P := memLp_asympHajekSum_two lam (hh_mem2 p)
    have hAB_mem : MemLp (fun Y ↦ ‖A Y - B Y‖ / √(σ p)) 2 P :=
      ((hA_vec_mem.sub hB_vec_mem).norm.const_mul (√(σ p))⁻¹).ae_eq
        (Eventually.of_forall fun _ ↦ (div_eq_inv_mul _ _).symm)
    have hAB_div_int : Integrable (fun Y ↦ ‖A Y - B Y‖ ^ 2 / σ p) P := by
      have hsq := (memLp_two_iff_integrable_sq_norm hAB_mem.aestronglyMeasurable).1 hAB_mem
      refine hsq.congr (Eventually.of_forall fun Y ↦ ?_)
      dsimp only
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)), div_pow,
        Real.sq_sqrt (hσ_pos p).le]
    have hAB_bound : ∫ Y, ‖A Y - B Y‖ ^ 2 / σ p ∂P ≤ err_seq n := by
      have hdom : Integrable (fun Y ↦ 2 * (‖A Y - H Y‖ ^ 2 / σ p + ‖H Y - B Y‖ ^ 2 / σ p)) P :=
        (hAH_int.1.add hHB_int.1).const_mul 2
      have hpt : ∀ Y, ‖A Y - B Y‖ ^ 2 / σ p ≤
          2 * (‖A Y - H Y‖ ^ 2 / σ p + ‖H Y - B Y‖ ^ 2 / σ p) := fun Y ↦ by
        have htri : ‖A Y - B Y‖ ≤ ‖A Y - H Y‖ + ‖H Y - B Y‖ := by
          rw [show A Y - B Y = (A Y - H Y) + (H Y - B Y) by abel]; exact norm_add_le _ _
        have hsq2 : (‖A Y - H Y‖ + ‖H Y - B Y‖) ^ 2 ≤
            2 * (‖A Y - H Y‖ ^ 2 + ‖H Y - B Y‖ ^ 2) := by
          nlinarith [sq_nonneg (‖A Y - H Y‖ - ‖H Y - B Y‖)]
        have hpow : ‖A Y - B Y‖ ^ 2 ≤ 2 * (‖A Y - H Y‖ ^ 2 + ‖H Y - B Y‖ ^ 2) :=
          (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq2
        calc ‖A Y - B Y‖ ^ 2 / σ p
          _ ≤ (2 * (‖A Y - H Y‖ ^ 2 + ‖H Y - B Y‖ ^ 2)) / σ p :=
              div_le_div_of_nonneg_right hpow (hσ_pos p).le
          _ = 2 * (‖A Y - H Y‖ ^ 2 / σ p + ‖H Y - B Y‖ ^ 2 / σ p) := by ring
      have hAH_int' : Integrable (fun Y ↦ ‖A Y - H Y‖ ^ 2 / σ p) P := hAH_int.1
      have hHB_int' : Integrable (fun Y ↦ ‖H Y - B Y‖ ^ 2 / σ p) P := hHB_int.1
      refine (integral_mono hAB_div_int hdom hpt).trans ?_
      rw [integral_const_mul, integral_add hAH_int' hHB_int']
      exact mul_le_mul_of_nonneg_left (add_le_add hAH_int.2 hHB_int.2) zero_le_two
    exact centeredStat_sub_asymp_l1_le (hnk n) hlam_pos (hh_mem4 p) (hh_anti p) (hσ_pos p)
      hB_tr_nn (hB_tr_div p) ⟨hAB_div_int, hAB_bound⟩
  have hbound_tend : Tendsto (fun n ↦ 2 * √(B_tr * err_seq n) + err_seq n) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul herr_tend).sqrt)).add herr_tend)
  constructor
  · intro δ hδ
    have h0 := (Metric.tendsto_atTop.mp hbound_tend) δ hδ
    obtain ⟨N, hN⟩ := h0
    refine ⟨N, fun n hn p ↦ ?_⟩
    have hn_nn : 0 ≤ 2 * √(B_tr * err_seq n) + err_seq n :=
      add_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (herr_nn n)
    have hlt : 2 * √(B_tr * err_seq n) + err_seq n < δ := by
      simpa [Real.dist_eq, abs_of_nonneg hn_nn] using hN n hn
    exact (h_diff_int n p).2.trans_lt hlt
  · refine tendstoUniformlyInProb_of_forall_integral_norm ?_ ?_
    · intro n p
      simpa [Real.norm_eq_abs] using (h_diff_int n p).1
    · intro δ hδ
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbound_tend) δ hδ
      refine ⟨N, fun n hn p ↦ ?_⟩
      have hn_nn : 0 ≤ 2 * √(B_tr * err_seq n) + err_seq n :=
        add_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (herr_nn n)
      have hlt : 2 * √(B_tr * err_seq n) + err_seq n < δ := by
        simpa [Real.dist_eq, abs_of_nonneg hn_nn] using hN n hn
      simpa [Real.norm_eq_abs] using (h_diff_int n p).2.trans_lt hlt

/-- Eventual uniform-over-`ι` `L¹` upper bound on the normalized centered multi-sample statistic
`centeredMultiSampleStat / √(2 * ∑ γ²)`. -/
theorem eventually_integral_centeredMultiSampleStat_div_le
    {ι : Type*} {K : ℕ} {d : ι → ℕ} {nk : ℕ → Fin K → ℕ} (hnk : ∀ n k, 0 < nk n k)
    (hn_top : Tendsto (fun n ↦ ∑ r : Fin K, nk n r) atTop atTop)
    {lam : Fin K → ℝ} (hlam_pos : ∀ r, 0 < lam r)
    (hlam_tend : ∀ r : Fin K,
      Tendsto (fun n ↦ (nk n r : ℝ) / ((∑ s : Fin K, nk n s : ℕ) : ℝ)) atTop (𝓝 (lam r)))
    {ν : (p : ι) → (r : Fin K) → Measure E[d p]} [∀ p r, IsProbabilityMeasure (ν p r)]
    {h : (p : ι) → E[d p] → E[d p] → E[d p]}
    (hh_mem4 : ∀ p k l, MemLp (fun z : E[d p] × E[d p] ↦ h p z.1 z.2) 4 ((ν p k).prod (ν p l)))
    (hh_anti : ∀ p, IsAntisymmetricKernel (h p))
    (hcov_ne : ∀ p : ι, multiSampleCovMatrix lam (ν p) (h p) ≠ 0)
    (htail : IsUniformEigenvalueTail (fun p ↦ K * d p)
      (fun p ↦ multiSampleCovEigenvalues lam (ν p) (h p)))
    {M_deg : ℝ} (hdeg : ∀ p k l, k ≠ l →
      ∫ z : E[d p] × E[d p], ‖degenerateKernel (ν p) (h p) k l z.1 z.2‖ ^ 2
        ∂((ν p k).prod (ν p l)) ≤
      M_deg * √(2 * ∑ i : Fin (K * d p), (multiSampleCovEigenvalues lam (ν p) (h p) i) ^ 2)) :
    let γ : (p : ι) → Fin (K * d p) → ℝ := fun p ↦ multiSampleCovEigenvalues lam (ν p) (h p)
    let σ : ι → ℝ := fun p ↦ √(2 * ∑ i : Fin (K * d p), (γ p i) ^ 2)
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ p : ι,
      ∫ Y : MultiSampleSpace (d p) K (nk n),
          centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p
        ∂(multiSampleMeasure (nk n) (ν p)) ≤ C₀ := by
  intro γ σ
  have hh_mem2 : ∀ p k l, MemLp (fun z : E[d p] × E[d p] ↦ h p z.1 z.2) 2 ((ν p k).prod (ν p l)) :=
    fun p k l ↦ (hh_mem4 p k l).mono_exponent (by norm_num)
  have hγ_nn : ∀ p i, 0 ≤ γ p i := fun p i ↦
    multiSampleCovEigenvalues_nonneg (fun m ↦ (hlam_pos m).le) (hh_mem2 p) i
  have hγ_sum_pos : ∀ p, 0 < ∑ i : Fin (K * d p), (γ p i) ^ 2 := fun p ↦
    sum_sq_multiSampleCovEigenvalues_pos_of_ne_zero (hcov_ne p)
  obtain ⟨B_tr, hB_tr_nn, hB_tr⟩ := htail.exists_sum_normalizedWeights_le hγ_nn hγ_sum_pos
  have hB_tr_div : ∀ p : ι, (∑ i : Fin (K * d p), γ p i) / σ p ≤ B_tr := fun p ↦ by
    rw [← sum_normalizedWeights_eq]; exact hB_tr p
  have hl1 := (tendstoUniformlyInProb_centeredMultiSampleStat_div_sub_asymp hnk hn_top hlam_pos
    hlam_tend hh_mem4 hh_anti hcov_ne htail hdeg).1 1 zero_lt_one
  obtain ⟨N, hN⟩ := hl1
  refine ⟨B_tr + 1, by linarith, N, fun n hn p ↦ ?_⟩
  let P := multiSampleMeasure (nk n) (ν p)
  have hstat_int : Integrable (fun Y ↦ centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p) P :=
    ((memLp_centeredMultiSampleStat_two (hh_mem4 p) (hh_anti p)).integrable one_le_two).div_const _
  have hB_int := integral_norm_sq_asympHajekSum_eq (hnk n) (fun m ↦ (hlam_pos m).le) (hh_mem2 p)
  have hq_int : Integrable
      (fun Y ↦ ‖asympHajekSum (nk n) lam (ν p) (h p) Y‖ ^ 2 / σ p) P :=
    hB_int.1.div_const _
  have hq_exp : ∫ Y, ‖asympHajekSum (nk n) lam (ν p) (h p) Y‖ ^ 2 / σ p ∂P ≤ B_tr := by
    rw [integral_div, hB_int.2]
    exact hB_tr_div p
  have hdiff_le : ∫ Y, (centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p -
      ‖asympHajekSum (nk n) lam (ν p) (h p) Y‖ ^ 2 / σ p) ∂P ≤
      ∫ Y, |centeredMultiSampleStat (nk n) (ν p) (h p) Y / σ p -
        ‖asympHajekSum (nk n) lam (ν p) (h p) Y‖ ^ 2 / σ p| ∂P :=
    integral_mono (hstat_int.sub hq_int) (hstat_int.sub hq_int).abs fun _ ↦ le_abs_self _
  rw [integral_sub hstat_int hq_int] at hdiff_le
  linarith [hN n hn p]

end L2Approximation

end Papers.arxiv_2403_16328
