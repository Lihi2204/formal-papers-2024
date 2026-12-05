module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weilin Chen, Clifford Lam, "Factor Strength
   Estimation in Vector and Matrix Time Series Factor Models", arXiv:2405.07294 (v1),
   https://arxiv.org/abs/2405.07294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07294.LongMemoryProcess

/-!
# Erratum 2: Long-Memory $\ell^2$ Counterexamples for Causal Factor Fourth Moments and Theorem 2

This module establishes the Erratum 2 long-memory $\ell^2$ counterexamples against `main.tex`
lines 456--468 and 1138--1166 in Weilin Chen and Clifford Lam, *Factor Strength Estimation in
Vector and Matrix Time Series Factor Models* (`arXiv:2405.07294v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.07294».thm_causal_fourth_moment_counterexample`: refutation of the claim
  $\mathbb{E}[(\mathbf{f}_j^\top \mathbf{f}_j)^2] = T_n^2 + O(T_n)$ (`main.tex` lines 1138--1160)
  under general `(V2)` / `(M2)` square-summable causal linear filters (via `longMemCausalProcess`).
* `Papers.«arxiv-2405.07294».thm_causal_sample_sq_rate_counterexample`: refutation of the
  $O_{\mathbb{P}}(T_n^{-1/2})$ sample second-moment concentration rate (`main.tex` lines 1164--1166)
  without square-summable autocovariances (via `longMemCausalProcess`).
* `Papers.«arxiv-2405.07294».erratum2Model`,
  `Papers.«arxiv-2405.07294».erratum2Model_hasVectorV4Prime`,
  `Papers.«arxiv-2405.07294».erratum2Model_hasVectorV5Prime`: genuine `VectorFactorModelSeq`
  driven by `slowMemCausalProcess` ($a_q \propto (q+1)^{-5/8}$) with distinct factor strengths
  $\alpha = (1, 5/8)$ satisfying `(V1)`--`(V3)`, `(V4')`, `(V5')`, $\alpha_0 > \alpha_1 >
  \alpha_0/2$, and $C_0 = 1$.
* `Papers.«arxiv-2405.07294».thm_vector_theorem2_without_sq_rate_counterexample`,
  `Papers.«arxiv-2405.07294».thm_vector_theorem2_without_sq_rate_part2_counterexample`: literal
  refutations of both Theorem 2 Part 1 (`main.tex` eq. (2.8)) and Theorem 2 Part 2 (`main.tex`
  eq. (2.9)) on `erratum2Model` without `HasVectorFactorSqRate`.

## Source correspondence

* Section 2.2, Theorem 2 (`main.tex` lines 456--468) and Section 5 Appendix (`main.tex` lines
  1138--1166).
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology ENNReal

namespace Papers.arxiv_2405_07294

/-! ### Section 1: Sample Second-Moment Variance and Bonami--Paley--Zygmund Tails -/

private theorem rad_W_var_lower (a : ℕ → ℝ) (ha_sum : Summable (fun q ↦ (a q) ^ 2))
    (ha_tsum : ∑' q : ℕ, (a q) ^ 2 = 1) (T : ℕ) (hT : 0 < T) :
    let μ := rademacherMeasure 2
    let W : ((ℤ × Fin 2) → Bool) → ℝ :=
      fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T, (radCausalProcess a ha_sum ha_tsum (t : ℤ) 0 ω) ^ 2
    ((2 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T,
        (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 - 4 / (T : ℝ) ≤
      ProbabilityTheory.variance W μ) ∧
      Filter.Tendsto (fun N ↦ ∫ ω, (radWSeq a T N ω - radMuSeq a N) ^ 2 ∂μ)
        Filter.atTop (nhds (ProbabilityTheory.variance W μ)) := by
  intro μ W
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hz := isIidStdInnovation_rademacherArray 2
  have hf := isCausalLinearProcess_radCausal a ha_sum ha_tsum
  have hW_L2 : MemLp W 2 μ := hf.memLp_sample_sq_two hz T 0
  have hW_seq_L2 (N : ℕ) : MemLp (radWSeq a T N) 2 μ := by
    have h_eq : radWSeq a T N =
        fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T, (radS a N (t : ℤ) ω) ^ 2 := by
      ext ω; exact radWSeq_def a T N ω
    rw [h_eq]
    exact (memLp_finsetSum (Finset.univ : Finset (Fin T)) fun t _ ↦
      memLp_sq_two_of_memLp_four (radS_memLp_four a N (t : ℤ))).const_mul (1 / (T : ℝ))
  have hW_seq_mean (N : ℕ) : ∫ ω, radWSeq a T N ω ∂μ = radMuSeq a N := by
    simp only [radWSeq_def]
    rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Fin T)) fun t _ ↦
      ((radS_memLp_four a N (t : ℤ)).mono_exponent (by norm_num)).integrable_sq]
    simp_rw [radS_sq_int]; simp [hT_pos.ne']
  have hW_cvar_lim : Filter.Tendsto (fun N ↦ ∫ ω, (radWSeq a T N ω - radMuSeq a N) ^ 2 ∂μ)
      Filter.atTop (nhds (ProbabilityTheory.variance W μ)) := by
    have hW_var_eq : ProbabilityTheory.variance W μ = ∫ ω, (W ω - 1) ^ 2 ∂μ := by
      rw [ProbabilityTheory.variance_eq_integral hW_L2.aestronglyMeasurable.aemeasurable,
        hf.integral_sample_sq_eq_one hz hT 0]
    have hW_var_lim : Filter.Tendsto (fun N ↦ ∫ ω, (radWSeq a T N ω - 1) ^ 2 ∂μ)
        Filter.atTop (nhds (ProbabilityTheory.variance W μ)) := by
      rw [hW_var_eq]
      exact l2_integral_sq_tendsto (hW_L2.sub (memLp_const 1))
        (fun N ↦ (hW_seq_L2 N).sub (memLp_const 1))
        (by simpa [W, μ, one_div, sub_sub_sub_cancel_right] using
          rad_W_L2_conv ha_sum ha_tsum T hT)
    have hμ_lim : Filter.Tendsto (radMuSeq a) Filter.atTop (nhds 1) := by
      rw [← ha_tsum]
      have h_eq : radMuSeq a = fun N ↦ ∑ q ∈ Finset.range N, (a q) ^ 2 := by
        ext N; exact radMuSeq_def a N
      rw [h_eq]; exact ha_sum.hasSum.tendsto_sum_nat
    have hbias (N : ℕ) : ∫ ω, (radWSeq a T N ω - radMuSeq a N) ^ 2 ∂μ =
        ∫ ω, (radWSeq a T N ω - 1) ^ 2 ∂μ - (radMuSeq a N - 1) ^ 2 := by
      let g : ((ℤ × Fin 2) → Bool) → ℝ := fun ω ↦ radWSeq a T N ω - radMuSeq a N
      have hg2 : MemLp g 2 μ := (hW_seq_L2 N).sub (memLp_const _)
      have hgm : ∫ ω, g ω ∂μ = 0 := by
        dsimp [g]; rw [integral_sub ((hW_seq_L2 N).integrable one_le_two) (integrable_const _),
          integral_const, hW_seq_mean]; simp
      have hexp : (fun ω ↦ (radWSeq a T N ω - 1) ^ 2) =
          fun ω ↦ ((g ω) ^ 2 + 2 * (radMuSeq a N - 1) * g ω) + (radMuSeq a N - 1) ^ 2 := by
        ext ω; dsimp [g]; ring
      rw [hexp, integral_add (hg2.integrable_sq.fun_add ((hg2.integrable one_le_two).const_mul _))
          (integrable_const _),
        integral_add hg2.integrable_sq ((hg2.integrable one_le_two).const_mul _),
        integral_const_mul, hgm, integral_const]; simp [g]
    simp_rw [hbias]
    simpa only [sub_self, zero_pow two_ne_zero, sub_zero] using
      hW_var_lim.sub ((hμ_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2)
  have h_lower_N (N : ℕ) : (2 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T,
        (radGammaPart a N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 - 4 / (T : ℝ) ≤
      ∫ ω, (radWSeq a T N ω - radMuSeq a N) ^ 2 ∂μ := by
    let I_N := Finset.Icc (-(N : ℤ)) (T : ℤ)
    have h_pair (t s : Fin T) : (-2 : ℝ) * linearFilterSqMatrix a T t s +
          2 * (radGammaPart a N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 ≤
        ∫ ω, ((radS a N (t : ℤ) ω) ^ 2 - radMuSeq a N) *
          ((radS a N (s : ℤ) ω) ^ 2 - radMuSeq a N) ∂μ := by
      have hSt2 := memLp_sq_two_of_memLp_four (radS_memLp_four a N (t : ℤ))
      have hSs2 := memLp_sq_two_of_memLp_four (radS_memLp_four a N (s : ℤ))
      have hprod := integrable_mul_of_memLp_two hSt2 hSs2
      have hcov_eq : ∫ ω, ((radS a N (t : ℤ) ω) ^ 2 - radMuSeq a N) *
            ((radS a N (s : ℤ) ω) ^ 2 - radMuSeq a N) ∂μ =
          (∫ ω, (radS a N (t : ℤ) ω) ^ 2 * (radS a N (s : ℤ) ω) ^ 2 ∂μ) -
            (radMuSeq a N) ^ 2 := by
        have hexp : (fun ω ↦ ((radS a N (t : ℤ) ω) ^ 2 - radMuSeq a N) *
              ((radS a N (s : ℤ) ω) ^ 2 - radMuSeq a N)) = fun ω ↦
            (((radS a N (t : ℤ) ω) ^ 2 * (radS a N (s : ℤ) ω) ^ 2 -
              radMuSeq a N * (radS a N (t : ℤ) ω) ^ 2) -
              radMuSeq a N * (radS a N (s : ℤ) ω) ^ 2) + (radMuSeq a N) ^ 2 := by ext ω; ring
        rw [hexp, integral_add ((hprod.sub' ((hSt2.integrable one_le_two).const_mul _)).sub'
            ((hSs2.integrable one_le_two).const_mul _)) (integrable_const _),
          integral_sub (hprod.sub' ((hSt2.integrable one_le_two).const_mul _))
            ((hSs2.integrable one_le_two).const_mul _),
          integral_sub hprod ((hSt2.integrable one_le_two).const_mul _),
          integral_const_mul, integral_const_mul, integral_const, radS_sq_int, radS_sq_int]
        simp; ring
      have h_id := integral_sq_mul_sq_sub_eq I_N (radCoeff a N (t : ℤ))
        (radCoeff a N (s : ℤ)) longMem_z_indep (fun u _ ↦ hz.memLp_four u 0)
        (fun u _ ↦ hz.mean_zero u 0) (fun u _ ↦ hz.sq_mean_one u 0)
      have hSt_eq (ω : (ℤ × Fin 2) → Bool) :
          ∑ u ∈ I_N, radCoeff a N (t : ℤ) u * rademacherArray 2 u 0 ω =
            radS a N (t : ℤ) ω := by
        rw [radS_def]; exact sum_radCoeff_mul_eq a t (fun u ↦ rademacherArray 2 u 0 ω)
      have hSs_eq (ω : (ℤ × Fin 2) → Bool) :
          ∑ u ∈ I_N, radCoeff a N (s : ℤ) u * rademacherArray 2 u 0 ω =
            radS a N (s : ℤ) ω := by
        rw [radS_def]; exact sum_radCoeff_mul_eq a s (fun u ↦ rademacherArray 2 u 0 ω)
      have hct : ∑ u ∈ I_N, (radCoeff a N (t : ℤ) u) ^ 2 = radMuSeq a N := by
        simpa [radMuSeq_def, Nat.sub_zero, sq] using
          sum_radCoeff_symm_eq a t t (fun x y ↦ x * y) zero_mul mul_zero mul_comm
      have hcs : ∑ u ∈ I_N, (radCoeff a N (s : ℤ) u) ^ 2 = radMuSeq a N := by
        simpa [radMuSeq_def, Nat.sub_zero, sq] using
          sum_radCoeff_symm_eq a s s (fun x y ↦ x * y) zero_mul mul_zero mul_comm
      have hcross : ∑ u ∈ I_N, radCoeff a N (t : ℤ) u * radCoeff a N (s : ℤ) u =
          radGammaPart a N (Int.natAbs ((t : ℤ) - (s : ℤ))) := by
        rw [radGammaPart_def]
        exact sum_radCoeff_symm_eq a t s (fun x y ↦ x * y) zero_mul mul_zero mul_comm
      have hz4_eq (u : ℤ) : ∫ ω, (rademacherArray 2 u 0 ω) ^ 4 ∂rademacherMeasure 2 - 3 = -2 := by
        simp_rw [rademacherArray_pow_four]; simp; norm_num
      simp only [hSt_eq, hSs_eq, hct, hcs, ← sq, hcross, hz4_eq] at h_id
      have h_ent : Summable (fun q : ℕ ↦ (a q) ^ 2 *
          (a (q + Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_)
          (ha_sum.mul_right 1)
        rw [← ha_tsum]
        exact mul_le_mul_of_nonneg_left
          (ha_sum.le_tsum _ (fun _ _ ↦ sq_nonneg _)) (sq_nonneg _)
      have h_kurt : (-2 : ℝ) * linearFilterSqMatrix a T t s ≤
          ∑ u ∈ I_N, (-2 : ℝ) * (radCoeff a N (t : ℤ) u) ^ 2 *
            (radCoeff a N (s : ℤ) u) ^ 2 := by
        rw [show ∑ u ∈ I_N, (-2 : ℝ) * (radCoeff a N (t : ℤ) u) ^ 2 *
              (radCoeff a N (s : ℤ) u) ^ 2 =
            (-2 : ℝ) * ∑ q ∈ Finset.range (N - Int.natAbs ((t : ℤ) - (s : ℤ))),
              (a q) ^ 2 * (a (q + Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 by
          simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
          exact sum_radCoeff_symm_eq a t s (fun x y ↦ x ^ 2 * y ^ 2)
            (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ _ ↦ mul_comm _ _),
          linearFilterSqMatrix_apply]
        exact mul_le_mul_of_nonpos_left
          (h_ent.sum_le_tsum _ (fun _ _ ↦ by positivity)) (by norm_num)
      linarith
    have h_var_eq : ∫ ω, (radWSeq a T N ω - radMuSeq a N) ^ 2 ∂μ =
        (1 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T,
          ∫ ω, ((radS a N (t : ℤ) ω) ^ 2 - radMuSeq a N) *
            ((radS a N (s : ℤ) ω) ^ 2 - radMuSeq a N) ∂μ := by
      have hsq_exp (ω : (ℤ × Fin 2) → Bool) : (radWSeq a T N ω - radMuSeq a N) ^ 2 =
          (1 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T,
            ((radS a N (t : ℤ) ω) ^ 2 - radMuSeq a N) *
              ((radS a N (s : ℤ) ω) ^ 2 - radMuSeq a N) := by
        have hdiff : radWSeq a T N ω - radMuSeq a N =
            (1 / (T : ℝ)) * ∑ t : Fin T, ((radS a N (t : ℤ) ω) ^ 2 - radMuSeq a N) := by
          rw [radWSeq_def, Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hT_pos.ne']
        rw [hdiff, mul_pow, _root_.one_div_pow, sq (∑ t : Fin T, _), Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      have hint (t s : Fin T) : Integrable (fun ω ↦
          ((radS a N (t : ℤ) ω) ^ 2 - radMuSeq a N) *
            ((radS a N (s : ℤ) ω) ^ 2 - radMuSeq a N)) μ :=
        integrable_mul_of_memLp_two
          ((memLp_sq_two_of_memLp_four (radS_memLp_four a N (t : ℤ))).sub (memLp_const _))
          ((memLp_sq_two_of_memLp_four (radS_memLp_four a N (s : ℤ))).sub (memLp_const _))
      simp_rw [hsq_exp]
      rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Fin T))
        (f := fun t ω ↦ ∑ s : Fin T, _)
        (fun t _ ↦ integrable_finsetSum Finset.univ fun s _ ↦ hint t s)]
      exact congrArg ((1 / (T : ℝ) ^ 2) * ·) (Finset.sum_congr rfl fun t _ ↦
        integral_finsetSum (Finset.univ : Finset (Fin T))
          (f := fun s ω ↦ ((radS a N (t : ℤ) ω) ^ 2 - radMuSeq a N) *
            ((radS a N (s : ℤ) ω) ^ 2 - radMuSeq a N)) (fun s _ ↦ hint t s))
    rw [h_var_eq]
    have hB := sum_linearFilterSqMatrix_le_two_mul T ha_sum ha_tsum.le
    have h_sum_ge : (-2 : ℝ) * (2 * (T : ℝ)) + 2 * ∑ t : Fin T, ∑ s : Fin T,
          (radGammaPart a N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 ≤
        ∑ t : Fin T, ∑ s : Fin T, ∫ ω, ((radS a N (t : ℤ) ω) ^ 2 - radMuSeq a N) *
          ((radS a N (s : ℤ) ω) ^ 2 - radMuSeq a N) ∂μ := by
      calc (-2 : ℝ) * (2 * (T : ℝ)) + 2 * ∑ t : Fin T, ∑ s : Fin T,
              (radGammaPart a N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2
          ≤ (-2 : ℝ) * (∑ t : Fin T, ∑ s : Fin T, linearFilterSqMatrix a T t s) +
              2 * ∑ t : Fin T, ∑ s : Fin T,
                (radGammaPart a N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 := by linarith
        _ = ∑ t : Fin T, ∑ s : Fin T, ((-2 : ℝ) * linearFilterSqMatrix a T t s +
              2 * (radGammaPart a N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦ h_pair t s
    have hmul := mul_le_mul_of_nonneg_left h_sum_ge (by positivity : 0 ≤ 1 / (T : ℝ) ^ 2)
    rwa [show (1 / (T : ℝ) ^ 2) * ((-2 : ℝ) * (2 * (T : ℝ)) + 2 * ∑ t : Fin T, ∑ s : Fin T,
        (radGammaPart a N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2) =
      (2 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T,
        (radGammaPart a N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 - 4 / (T : ℝ) by
      field_simp [hT_pos.ne']; ring] at hmul
  have h_lower_lim : Filter.Tendsto (fun N ↦ (2 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T,
        (radGammaPart a N (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 - 4 / (T : ℝ))
      Filter.atTop (nhds ((2 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T,
        (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 - 4 / (T : ℝ))) := by
    have hγ (h : ℕ) : Filter.Tendsto (fun N ↦ (radGammaPart a N h) ^ 2) Filter.atTop
        (nhds ((linearFilterAutocov a h) ^ 2)) := by
      have hsub : Filter.Tendsto (fun N : ℕ ↦ N - h) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b + h, fun N hN ↦ by omega⟩
      rw [linearFilterAutocov_def]
      simpa only [radGammaPart_def, Function.comp_apply] using
        (((summable_mul_shift ha_sum h).hasSum.tendsto_sum_nat).comp hsub).pow 2
    exact ((tendsto_finsetSum Finset.univ fun t _ ↦ tendsto_finsetSum Finset.univ fun s _ ↦
      hγ _).const_mul _).sub tendsto_const_nhds
  exact ⟨le_of_tendsto_of_tendsto h_lower_lim hW_cvar_lim (Filter.Eventually.of_forall h_lower_N),
    hW_cvar_lim⟩

private theorem rad_sampleSq_moments (a : ℕ → ℝ) (ha_sum : Summable (fun q ↦ (a q) ^ 2))
    (ha_tsum : ∑' q : ℕ, (a q) ^ 2 = 1) (T : ℕ) (hT : 0 < T) :
    let μ := rademacherMeasure 2
    let W : ((ℤ × Fin 2) → Bool) → ℝ :=
      fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T, (radCausalProcess a ha_sum ha_tsum (t : ℤ) 0 ω) ^ 2
    ((2 / (T : ℝ) ^ 2) * ∑ t : Fin T, ∑ s : Fin T,
        (linearFilterAutocov a (Int.natAbs ((t : ℤ) - (s : ℤ)))) ^ 2 -
        4 / (T : ℝ) ≤ ProbabilityTheory.variance W μ) ∧
      MemLp (fun ω ↦ W ω - 1) 4 μ ∧
      (∫ ω, (W ω - 1) ^ 4 ∂μ ≤ 81 * (ProbabilityTheory.variance W μ) ^ 2) := by
  intro μ W
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hz := isIidStdInnovation_rademacherArray 2
  have hf := isCausalLinearProcess_radCausal a ha_sum ha_tsum
  obtain ⟨hvar, hW_cvar_lim⟩ := rad_W_var_lower a ha_sum ha_tsum T hT
  refine ⟨hvar, ?_⟩
  let z : ℤ → ((ℤ × Fin 2) → Bool) → ℝ := fun u ω ↦ rademacherArray 2 u 0 ω
  let I_N (N : ℕ) := Finset.Icc (-(N : ℤ)) (T : ℤ)
  let c₂ (N : ℕ) : Finset ℤ → ℝ := fun A ↦ if A.card = 2 then
    (2 / (T : ℝ)) * ∑ t : Fin T, ∏ x ∈ A, radCoeff a N (t : ℤ) x else 0
  have hpoly (N : ℕ) (ω : (ℤ × Fin 2) → Bool) :
      radWSeq a T N ω - radMuSeq a N = rademacherPoly (I_N N) 2 (c₂ N) z ω := by
    have h_t (t : Fin T) : (radS a N (t : ℤ) ω) ^ 2 - radMuSeq a N =
        2 * ∑ A ∈ (I_N N).powerset.filter (·.card = 2),
          (∏ x ∈ A, radCoeff a N (t : ℤ) x) * (∏ x ∈ A, z x ω) := by
      have hS_eq : radS a N (t : ℤ) ω =
          ∑ x ∈ I_N N, radCoeff a N (t : ℤ) x * z x ω := by
        rw [radS_def]; exact (sum_radCoeff_mul_eq a t (fun u ↦ z u ω)).symm
      have hdiag : ∑ x ∈ I_N N, (radCoeff a N (t : ℤ) x * z x ω) ^ 2 = radMuSeq a N := by
        simp_rw [mul_pow, show ∀ u, (z u ω) ^ 2 = 1 from fun u ↦ rademacherArray_sq 2 u 0 ω,
          mul_one]
        simpa [radMuSeq_def, Nat.sub_zero, sq] using
          sum_radCoeff_symm_eq a t t (fun x y ↦ x * y) zero_mul mul_zero mul_comm
      have h_card2 := two_mul_sum_powerset_card_two_eq (I_N N)
        (fun x ↦ radCoeff a N (t : ℤ) x * z x ω)
      rw [← hS_eq, hdiag] at h_card2; rw [← h_card2]
      exact congrArg (2 * ·) (Finset.sum_congr rfl fun A _ ↦ Finset.prod_mul_distrib)
    have hW_eq : radWSeq a T N ω - radMuSeq a N = (2 / (T : ℝ)) * ∑ t : Fin T,
        ∑ A ∈ (I_N N).powerset.filter (·.card = 2),
          (∏ x ∈ A, radCoeff a N (t : ℤ) x) * (∏ x ∈ A, z x ω) := by
      rw [radWSeq_def]
      have hμ_eq : radMuSeq a N = (1 / (T : ℝ)) * ∑ _t : Fin T, radMuSeq a N := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hT_pos.ne']
      nth_rw 1 [hμ_eq]; rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [h_t, ← Finset.mul_sum]; ring
    rw [hW_eq, Finset.sum_comm, Finset.mul_sum, rademacherPoly_def]
    have hfilt : ((I_N N).powerset.filter (·.card ≤ 2)).filter (·.card = 2) =
        (I_N N).powerset.filter (·.card = 2) := by
      ext A; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨h, hc⟩ ↦ ⟨h.1, hc⟩, fun ⟨h, hc⟩ ↦ ⟨⟨h, by omega⟩, hc⟩⟩
    rw [show (∑ A ∈ (I_N N).powerset.filter (·.card ≤ 2), c₂ N A * ∏ u ∈ A, z u ω) =
        ∑ A ∈ (I_N N).powerset.filter (·.card ≤ 2), if A.card = 2 then
          ((2 / (T : ℝ)) * ∑ t : Fin T, ∏ x ∈ A, radCoeff a N (t : ℤ) x) *
            ∏ u ∈ A, z u ω else 0 by
      refine Finset.sum_congr rfl fun A _ ↦ ?_; dsimp [c₂]; split_ifs <;> simp,
      ← Finset.sum_filter, hfilt]
    exact Finset.sum_congr rfl fun A _ ↦ by rw [← Finset.sum_mul]; ring
  have hW_seq_bon (N : ℕ) : ∫ ω, (radWSeq a T N ω - radMuSeq a N) ^ 4 ∂μ ≤
      81 * (∫ ω, (radWSeq a T N ω - radMuSeq a N) ^ 2 ∂μ) ^ 2 := by
    simp_rw [hpoly N]
    simpa [show (9 : ℝ) ^ 2 = 81 by norm_num] using bonami_rademacherPoly_L4_le longMem_z_indep
      longMem_z_meas (fun u ω ↦ rademacherArray_sq 2 u 0 ω) (fun u ↦ hz.mean_zero u 0) (I_N N) 2
      (c₂ N)
  have hW_seq_int4 (N : ℕ) : Integrable (fun ω ↦ (radWSeq a T N ω - radMuSeq a N) ^ 4) μ := by
    simp_rw [hpoly N]
    exact (memLp_sq_two_of_memLp_four (rademacherPoly_memLp longMem_z_meas
      (fun u ω ↦ rademacherArray_sq 2 u 0 ω) (I_N N) 2 (c₂ N) 4)).integrable_sq.congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring)
  have hW_L2 : MemLp W 2 μ := hf.memLp_sample_sq_two hz T 0
  have hW_seq_L2 (N : ℕ) : MemLp (radWSeq a T N) 2 μ := by
    have h_eq : radWSeq a T N =
        fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T, (radS a N (t : ℤ) ω) ^ 2 := by
      ext ω; exact radWSeq_def a T N ω
    rw [h_eq]
    exact (memLp_finsetSum (Finset.univ : Finset (Fin T)) fun t _ ↦
      memLp_sq_two_of_memLp_four (radS_memLp_four a N (t : ℤ))).const_mul (1 / (T : ℝ))
  have h_diff_W (N : ℕ) :
      Integrable (fun ω ↦ ((W ω - 1) - (radWSeq a T N ω - radMuSeq a N)) ^ 2) μ :=
    ((hW_L2.sub (memLp_const 1)).sub ((hW_seq_L2 N).sub (memLp_const _))).integrable_sq
  have h_L2_W :
      Filter.Tendsto (fun N ↦ ∫ ω, ((W ω - 1) - (radWSeq a T N ω - radMuSeq a N)) ^ 2 ∂μ)
        Filter.atTop (nhds 0) := by
    have hμ_lim : Filter.Tendsto (radMuSeq a) Filter.atTop (nhds 1) := by
      rw [← ha_tsum]
      have h_eq : radMuSeq a = fun N ↦ ∑ q ∈ Finset.range N, (a q) ^ 2 := by
        ext N; exact radMuSeq_def a N
      rw [h_eq]; exact ha_sum.hasSum.tendsto_sum_nat
    have h_le (N : ℕ) : ∫ ω, ((W ω - 1) - (radWSeq a T N ω - radMuSeq a N)) ^ 2 ∂μ ≤
        2 * ∫ ω, (W ω - radWSeq a T N ω) ^ 2 ∂μ + 2 * (radMuSeq a N - 1) ^ 2 := by
      have hpt (ω : (ℤ × Fin 2) → Bool) :
          ((W ω - 1) - (radWSeq a T N ω - radMuSeq a N)) ^ 2 ≤
            2 * (W ω - radWSeq a T N ω) ^ 2 + 2 * (radMuSeq a N - 1) ^ 2 := by
        have h : (W ω - 1) - (radWSeq a T N ω - radMuSeq a N) =
            (W ω - radWSeq a T N ω) + (radMuSeq a N - 1) := by ring
        rw [h]; nlinarith [sq_nonneg ((W ω - radWSeq a T N ω) - (radMuSeq a N - 1))]
      refine (integral_mono (h_diff_W N) (((hW_L2.sub (hW_seq_L2 N)).integrable_sq.const_mul
        2).fun_add (integrable_const _)) hpt).trans_eq ?_
      rw [integral_add ((hW_L2.sub (hW_seq_L2 N)).integrable_sq.const_mul 2) (integrable_const _),
        integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
      simp only [Pi.sub_apply]
    have hL2_conv : Filter.Tendsto (fun N ↦ ∫ ω, (W ω - radWSeq a T N ω) ^ 2 ∂μ)
        Filter.atTop (nhds 0) := rad_W_L2_conv ha_sum ha_tsum T hT
    have h_lim := (hL2_conv.const_mul 2).add
      (((hμ_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).pow 2).const_mul 2)
    rw [mul_zero, sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at h_lim
    exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) h_le h_lim
  exact fatou_pow_four_le (hW_L2.sub (memLp_const 1)).aestronglyMeasurable
    (fun N ↦ ((hW_seq_L2 N).sub (memLp_const _)).aestronglyMeasurable)
    hW_seq_int4 h_diff_W h_L2_W hW_seq_bon ((hW_cvar_lim.pow 2).const_mul 81) (by positivity)

private theorem rad_sampleSq_tail_pz_step (a : ℕ → ℝ) (ha_sum : Summable (fun q ↦ (a q) ^ 2))
    (ha_tsum : ∑' q : ℕ, (a q) ^ 2 = 1) (T : ℕ) (hT : 0 < T) (thresh : ℝ)
    (h_var : 4 * thresh ^ 2 < ProbabilityTheory.variance
      (fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T, (radCausalProcess a ha_sum ha_tsum (t : ℤ) 0 ω) ^ 2)
      (rademacherMeasure 2)) :
    (9 / 16 : ℝ) / 81 ≤ (rademacherMeasure 2).real
      {ω | thresh < |((1 / (T : ℝ)) *
        ∑ t : Fin T, (radCausalProcess a ha_sum ha_tsum (t : ℤ) 0 ω) ^ 2) - 1|} := by
  let μ := rademacherMeasure 2
  let W : ((ℤ × Fin 2) → Bool) → ℝ :=
    fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T, (radCausalProcess a ha_sum ha_tsum (t : ℤ) 0 ω) ^ 2
  obtain ⟨_, hm2, hm3⟩ := rad_sampleSq_moments a ha_sum ha_tsum T hT
  have hf := isCausalLinearProcess_radCausal a ha_sum ha_tsum
  have hv_eq : ∫ ω, (W ω - 1) ^ 2 ∂μ = ProbabilityTheory.variance W μ := by
    rw [ProbabilityTheory.variance_eq_integral (hf.memLp_sample_sq_two
      (isIidStdInnovation_rademacherArray 2) T 0).aestronglyMeasurable.aemeasurable,
      hf.integral_sample_sq_eq_one (isIidStdInnovation_rademacherArray 2) hT 0]
  rw [← hv_eq] at hm3 h_var
  have hpz := paley_zygmund_sq hm2 (by norm_num : (0 : ℝ) < 81)
    (lt_of_le_of_lt (by positivity) h_var) hm3
  have h_thr : thresh < (1 / 2 : ℝ) * Real.sqrt (∫ ω, (W ω - 1) ^ 2 ∂μ) := by
    have h1 : (2 * thresh) ^ 2 < ∫ ω, (W ω - 1) ^ 2 ∂μ := by linarith
    rcases le_or_gt thresh 0 with hle | hgt
    · exact hle.trans_lt
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr (lt_of_le_of_lt (by positivity) h_var)))
    · linarith [Real.lt_sqrt_of_sq_lt h1]
  exact hpz.trans (measureReal_mono fun _ hω ↦ h_thr.trans hω)

private theorem longMem_sampleSq_tail_pz (M : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (9 / 16 : ℝ) / 81 ≤ (rademacherMeasure 2).real
        {ω | M * |(erratum2T n : ℝ) ^ (- (1 / 2 : ℝ))| <
          |((1 / (erratum2T n : ℝ)) *
            ∑ t : Fin (erratum2T n), (longMemCausalProcess (t : ℤ) 0 ω) ^ 2) - 1|} := by
  obtain ⟨c_lower, hc_pos, hc_ev⟩ := longMem_toeplitz_lower
  have h_large : ∀ᶠ n : ℕ in Filter.atTop, 4 * M ^ 2 < c_lower * (n + 1 : ℝ) :=
    (Filter.Tendsto.const_mul_atTop hc_pos
      (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))).eventually_gt_atTop _
  refine (hc_ev.and h_large).mono fun n ⟨hn_toep, hn_large⟩ ↦ ?_
  have hT_pos : 0 < erratum2T n := erratum2T_pos n
  have hT_rpos : (0 : ℝ) < (erratum2T n : ℝ) := by exact_mod_cast hT_pos
  have h_var : 4 * (M * |(erratum2T n : ℝ) ^ (- (1 / 2 : ℝ))|) ^ 2 <
      ProbabilityTheory.variance (fun ω ↦ (1 / (erratum2T n : ℝ)) * ∑ t : Fin (erratum2T n),
        (radCausalProcess longMemFilter summable_sq_longMemFilter
          tsum_sq_longMemFilter (t : ℤ) 0 ω) ^ 2) (rademacherMeasure 2) := by
    have h4 : 4 * (M * |(erratum2T n : ℝ) ^ (- (1 / 2 : ℝ))|) ^ 2 =
        4 * M ^ 2 / (erratum2T n : ℝ) := by
      rw [mul_pow, sq_abs, ← Real.rpow_natCast ((erratum2T n : ℝ) ^ (- (1 / 2 : ℝ))) 2,
        ← Real.rpow_mul hT_rpos.le]
      norm_num; rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
    rw [h4]
    exact (div_lt_div_of_pos_right hn_large hT_rpos).trans_le
      (hn_toep.trans (rad_sampleSq_moments longMemFilter summable_sq_longMemFilter
        tsum_sq_longMemFilter (erratum2T n) hT_pos).1)
  simpa only [longMemCausalProcess_def] using
    rad_sampleSq_tail_pz_step longMemFilter summable_sq_longMemFilter tsum_sq_longMemFilter
      (erratum2T n) hT_pos (M * |(erratum2T n : ℝ) ^ (- (1 / 2 : ℝ))|) h_var

private theorem slowMem_sampleSq_tail_pz (M : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (9 / 16 : ℝ) / 81 ≤ (rademacherMeasure 2).real
        {ω | M * |(erratum2T n : ℝ) ^ (- (3 / 8 : ℝ))| <
          |((1 / (erratum2T n : ℝ)) *
            ∑ t : Fin (erratum2T n), (slowMemCausalProcess (t : ℤ) 0 ω) ^ 2) - 1|} := by
  obtain ⟨c_lower, hc_pos, hc_ev⟩ := slowMem_toeplitz_lower
  have h_large : ∀ᶠ n : ℕ in Filter.atTop,
      4 * M ^ 2 < c_lower * (erratum2T n : ℝ) ^ (1 / 4 : ℝ) := by
    have h_tend := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp erratum2T_tendsto
    exact (Filter.Tendsto.const_mul_atTop hc_pos h_tend).eventually_gt_atTop (4 * M ^ 2)
  refine (hc_ev.and h_large).mono fun n ⟨hn_toep, hn_large⟩ ↦ ?_
  have hT_pos : 0 < erratum2T n := erratum2T_pos n
  have hT_rpos : (0 : ℝ) < (erratum2T n : ℝ) := by exact_mod_cast hT_pos
  have h_var : 4 * (M * |(erratum2T n : ℝ) ^ (- (3 / 8 : ℝ))|) ^ 2 <
      ProbabilityTheory.variance (fun ω ↦ (1 / (erratum2T n : ℝ)) * ∑ t : Fin (erratum2T n),
        (radCausalProcess slowMemFilter summable_sq_slowMemFilter
          tsum_sq_slowMemFilter (t : ℤ) 0 ω) ^ 2) (rademacherMeasure 2) := by
    have h14 : (erratum2T n : ℝ) ^ (1 / 4 : ℝ) * (erratum2T n : ℝ) ^ (- (3 / 4 : ℝ)) =
        (erratum2T n : ℝ) ^ (- (1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hT_rpos]; norm_num
    have h4 : 4 * (M * |(erratum2T n : ℝ) ^ (- (3 / 8 : ℝ))|) ^ 2 =
        4 * M ^ 2 * (erratum2T n : ℝ) ^ (- (3 / 4 : ℝ)) := by
      rw [mul_pow, sq_abs, ← Real.rpow_natCast ((erratum2T n : ℝ) ^ (- (3 / 8 : ℝ))) 2,
        ← Real.rpow_mul hT_rpos.le, show (- (3 / 8 : ℝ)) * (2 : ℕ) = - (3 / 4 : ℝ) by norm_num]
      ring
    rw [h4]
    have h_pow_lt : 4 * M ^ 2 * (erratum2T n : ℝ) ^ (- (3 / 4 : ℝ)) <
        c_lower * (erratum2T n : ℝ) ^ (- (1 / 2 : ℝ)) := by
      calc 4 * M ^ 2 * (erratum2T n : ℝ) ^ (- (3 / 4 : ℝ))
          < (c_lower * (erratum2T n : ℝ) ^ (1 / 4 : ℝ)) * (erratum2T n : ℝ) ^ (- (3 / 4 : ℝ)) :=
            mul_lt_mul_of_pos_right hn_large (Real.rpow_pos_of_pos hT_rpos _)
        _ = c_lower * (erratum2T n : ℝ) ^ (- (1 / 2 : ℝ)) := by rw [mul_assoc, h14]
    exact h_pow_lt.trans_le (hn_toep.trans (rad_sampleSq_moments slowMemFilter
      summable_sq_slowMemFilter tsum_sq_slowMemFilter (erratum2T n) hT_pos).1)
  simpa only [slowMemCausalProcess_def] using
    rad_sampleSq_tail_pz_step slowMemFilter summable_sq_slowMemFilter tsum_sq_slowMemFilter
      (erratum2T n) hT_pos (M * |(erratum2T n : ℝ) ^ (- (3 / 8 : ℝ))|) h_var

/-! ### Section 2: Erratum 2 Model Sequence and Counterexamples -/

private noncomputable def erratum2Alpha : Fin 2 → ℝ := ![1, 5 / 8]
private def erratum2C : Fin 2 → ℝ := fun _ ↦ 1

private def erratum2Q (n : ℕ) : Matrix (Fin (erratum2T n)) (Fin 2) ℝ :=
  basisMat (erratum2T n) 0 1

private noncomputable def erratum2A (n : ℕ) : Matrix (Fin (erratum2T n)) (Fin 2) ℝ :=
  erratum2Q n * diagSqrt (fun j ↦ erratum2C j * (erratum2T n : ℝ) ^ (erratum2Alpha j))

private theorem erratum2Q_ortho (n : ℕ) : (erratum2Q n)ᵀ * erratum2Q n = 1 := by
  have hge : 2 ≤ erratum2T n := by
    rw [erratum2T_def]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ n + 3))
  exact basisMat_ortho (by omega) (by omega) (by omega)

private theorem erratum2V1 :
    VectorAssumptionV1 erratum2T erratum2Alpha erratum2C erratum2A erratum2Q :=
  { hd_gt_one := fun n ↦ by
      rw [erratum2T_def]
      exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ n + 3))
    hα_pos := fun j ↦ by fin_cases j <;> norm_num [erratum2Alpha]
    hα_le_one := fun j ↦ by fin_cases j <;> norm_num [erratum2Alpha]
    hα_antitone := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [erratum2Alpha]
    hC_pos := fun _ ↦ zero_lt_one
    hQ_ortho := erratum2Q_ortho
    hA_eq := fun _ ↦ rfl }

private theorem erratum2V3 :
    VectorAssumptionV3 (rademacherMeasure 2) erratum2T erratum2T (fun _ _ ↦ 0) := by
  rw [vectorAssumptionV3_iff]
  exact isBigOInProb_of_bdd zero_le_one (Filter.Eventually.of_forall fun _ _ ↦ by
    simp only [Matrix.transpose_zero, Matrix.mul_zero, smul_zero, norm_zero, abs_zero]; positivity)

/-- Genuine `VectorFactorModelSeq` counterexample with `(V1)`--`(V3)`, `(V4')`, `(V5')`,
$C_0 = 1$, and distinct strengths $\alpha = (1, 5/8)$ ($\alpha_0 > \alpha_1 > \alpha_0 / 2$) driven
by `slowMemCausalProcess`, refuting both Part 1 and Part 2 of Theorem 2 without
`HasVectorFactorSqRate`. -/
noncomputable def erratum2Model :
    VectorFactorModelSeq ((ℤ × Fin 2) → Bool) (rademacherMeasure 2) 2 :=
  VectorFactorModelSeq.ofCausal (by norm_num : 0 < 2) erratum2T_pos erratum2T_tendsto erratum2V1
    (fun _ ↦ isIidStdInnovation_rademacherArray 2) (fun _ ↦ isCausalLinearProcess_slowMem)
    erratum2V3 (fun n _ ↦ erratum2Q_ortho n)

/-- `erratum2Model` satisfies `C_const 0 = 1`. -/
theorem erratum2Model_C_eq_one : erratum2Model.C_const 0 = 1 := by
  change erratum2C 0 = 1; rfl

/-- `erratum2Model` has strictly distinct strengths $\alpha_1 < \alpha_0$ (satisfying Part 1's
strict-strength hypothesis `M.α M.i_min < M.α 0`). -/
theorem erratum2Model_alpha_stronger : erratum2Model.α erratum2Model.i_min < erratum2Model.α 0 := by
  have hi1 : erratum2Model.i_min = 1 := by
    change vecWeakIdx (by norm_num : 0 < 2) = 1; rw [vecWeakIdx_def]; rfl
  rw [hi1]; change erratum2Alpha 1 < erratum2Alpha 0; norm_num [erratum2Alpha]

/-- `erratum2Model` satisfies Assumption `(V4')`. -/
theorem erratum2Model_hasVectorV4Prime : HasVectorV4Prime erratum2Model := by
  refine HasVectorV4Prime.of_causal_assumption (by norm_num : 0 < 2) erratum2T_pos
    erratum2T_tendsto erratum2V1 (fun _ ↦ isIidStdInnovation_rademacherArray 2)
    (fun _ ↦ isCausalLinearProcess_slowMem) erratum2V3 ⟨fun n _ ↦ erratum2Q_ortho n, ?_⟩
  rw [isLittleOInProb_iff]; intro δ _
  have hemp (n : ℕ) : {ω : (ℤ × Fin 2) → Bool |
      δ * |(erratum2T n : ℝ) ^ (erratum2Alpha (vecWeakIdx (by norm_num : 0 < 2)) -
        erratum2Alpha (vecStrongIdx (by norm_num : 0 < 2)))| <
      |‖erratum2Q n - erratum2Q n‖|} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    rw [sub_self, norm_zero, abs_zero]; positivity
  simp_rw [hemp, measureReal_empty]; exact tendsto_const_nhds

/-- `erratum2Model` satisfies Assumption `(V5')`. -/
theorem erratum2Model_hasVectorV5Prime : HasVectorV5Prime erratum2Model := by
  have hstrong : vecStrongIdx (by norm_num : 0 < 2) = 0 := by rw [vecStrongIdx_def]; rfl
  have hweak : vecWeakIdx (by norm_num : 0 < 2) = 1 := by rw [vecWeakIdx_def]; rfl
  refine HasVectorV5Prime.of_causal_assumption (by norm_num : 0 < 2) erratum2T_pos
    erratum2T_tendsto erratum2V1 (fun _ ↦ isIidStdInnovation_rademacherArray 2)
    (fun _ ↦ isCausalLinearProcess_slowMem) erratum2V3 (fun n _ ↦ erratum2Q_ortho n)
    erratum2T_tendsto ⟨erratum2T_pos, by
      rw [hstrong, hweak]; norm_num [erratum2Alpha], ?_⟩
  have heq : (fun n ↦ (erratum2T n : ℝ) ^ (1 + erratum2Alpha (vecStrongIdx (by norm_num : 0 < 2)) -
      2 * erratum2Alpha (vecWeakIdx (by norm_num : 0 < 2))) / (erratum2T n : ℝ)) =
      fun n ↦ (erratum2T n : ℝ) ^ (- (1 / 4 : ℝ)) := by
    ext n
    have hT_pos : (0 : ℝ) < (erratum2T n : ℝ) := by exact_mod_cast erratum2T_pos n
    have hexp : (1 + erratum2Alpha (vecStrongIdx (by norm_num : 0 < 2)) -
        2 * erratum2Alpha (vecWeakIdx (by norm_num : 0 < 2)) : ℝ) = 3 / 4 := by
      rw [hstrong, hweak]; norm_num [erratum2Alpha]
    rw [hexp, ← Real.rpow_sub_one hT_pos.ne']; congr 1; norm_num
  rw [heq]; exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp erratum2T_tendsto

/-- **Erratum 2 fourth-moment counterexample**: For `longMemCausalProcess` under the $\ell^2$
filter $a_q \asymp (q + 1)^{-3/4}$, $\mathbb{E}[(\mathbf{f}_0^\top \mathbf{f}_0)^2] - T_n^2$
grows at least as $c \, (n + 1) \, T_n$ (so is not $O(T_n)$). -/
theorem thm_causal_fourth_moment_counterexample :
    ∃ C₀ > 0, ∀ᶠ n : ℕ in Filter.atTop,
      C₀ * (n + 1 : ℝ) * (erratum2T n : ℝ) ≤
        (∫ ω, (∑ t : Fin (erratum2T n), (longMemCausalProcess (t : ℤ) 0 ω) ^ 2) ^ 2
          ∂rademacherMeasure 2) - (erratum2T n : ℝ) ^ 2 := by
  obtain ⟨c_lower, hc_pos, hc_ev⟩ := longMem_toeplitz_lower
  refine ⟨c_lower, hc_pos, hc_ev.mono fun n hn ↦ ?_⟩
  let T : ℕ := erratum2T n
  have hT_pos : 0 < T := erratum2T_pos n
  have hT_rpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  let μ := rademacherMeasure 2
  let W : ((ℤ × Fin 2) → Bool) → ℝ :=
    fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T, (longMemCausalProcess (t : ℤ) 0 ω) ^ 2
  have hW_eq : W = fun ω ↦ (1 / (T : ℝ)) *
      ∑ t : Fin T, (radCausalProcess longMemFilter summable_sq_longMemFilter
        tsum_sq_longMemFilter (t : ℤ) 0 ω) ^ 2 := by
    ext ω; dsimp [W]; rw [longMemCausalProcess_def]
  have hm1 := (rad_sampleSq_moments longMemFilter summable_sq_longMemFilter
    tsum_sq_longMemFilter T hT_pos).1
  rw [← hW_eq] at hm1
  have h_var_ge : c_lower * (n + 1 : ℝ) / (T : ℝ) ≤ ProbabilityTheory.variance W μ :=
    hn.trans hm1
  have hW_L2 := isCausalLinearProcess_longMem.memLp_sample_sq_two
    (isIidStdInnovation_rademacherArray 2) T 0
  have hW_mean := isCausalLinearProcess_longMem.integral_sample_sq_eq_one
    (isIidStdInnovation_rademacherArray 2) hT_pos 0
  have h_var_id : (T : ℝ) ^ 2 * ProbabilityTheory.variance W μ =
      (∫ ω, (∑ t : Fin T, (longMemCausalProcess (t : ℤ) 0 ω) ^ 2) ^ 2 ∂μ) - (T : ℝ) ^ 2 := by
    rw [ProbabilityTheory.variance_eq_sub hW_L2, hW_mean, one_pow]
    have h_sq_eq : (fun ω ↦ (∑ t : Fin T, (longMemCausalProcess (t : ℤ) 0 ω) ^ 2) ^ 2) =
        fun ω ↦ (T : ℝ) ^ 2 * (W ^ 2) ω := by
      ext ω; simp only [Pi.pow_apply, W, mul_pow]; field_simp [hT_rpos.ne']
    rw [h_sq_eq, integral_const_mul]; ring
  have h_mul := mul_le_mul_of_nonneg_left h_var_ge (sq_nonneg (T : ℝ))
  rwa [h_var_id, show (T : ℝ) ^ 2 * (c_lower * (n + 1 : ℝ) / (T : ℝ)) =
      c_lower * (n + 1 : ℝ) * (T : ℝ) by field_simp [hT_rpos.ne']] at h_mul

/-- **Erratum 2 sample second-moment rate counterexample**: `longMemCausalProcess` fails the
$O_{\mathbb{P}}(T_n^{-1/2})$ sample second-moment concentration rate. -/
theorem thm_causal_sample_sq_rate_counterexample :
    ¬ IsBigOInProb (rademacherMeasure 2)
      (fun n ω ↦ ((1 / (erratum2T n : ℝ)) *
        ∑ t : Fin (erratum2T n), (longMemCausalProcess (t : ℤ) 0 ω) ^ 2) - 1)
      (fun n ↦ (erratum2T n : ℝ) ^ (- (1 / 2 : ℝ))) := by
  intro hbig
  obtain ⟨M, _, hMe⟩ := (isBigOInProb_iff _ _ _).mp hbig (1 / 200) (by norm_num)
  obtain ⟨n, hn1, hn2⟩ := (hMe.and (longMem_sampleSq_tail_pz M)).exists
  have hle := hn2.trans hn1
  norm_num at hle

/-- **Erratum 2 Theorem 2 Part 1 counterexample**: `erratum2Model` satisfies `(V1)`--`(V3)`,
`(V4')`, `(V5')`, $C_0 = 1$, and $\alpha_0 > \alpha_1 > \alpha_0 / 2$, yet refutes Theorem 2
Part 1 (`main.tex` eq. (2.8)) without `HasVectorFactorSqRate`. -/
theorem thm_vector_theorem2_without_sq_rate_counterexample :
    ¬ IsBigOInProb (rademacherMeasure 2)
      (fun n ω ↦ |erratum2Model.estAlpha n ω 0 - erratum2Model.α 0|)
      (fun n ↦ (vectorRateC erratum2Model.d erratum2Model.T erratum2Model.α
        erratum2Model.i_max 0 n + (erratum2Model.d n : ℝ) ^ (erratum2Model.α erratum2Model.i_min -
          erratum2Model.α 0)) / Real.log (erratum2Model.d n : ℝ)) := by
  intro hbig
  obtain ⟨M, hM, hMe⟩ := (isBigOInProb_iff _ _ _).mp hbig (1 / 200) (by norm_num)
  have h_tend : Filter.Tendsto (fun n ↦ 15 * M * (erratum2T n : ℝ) ^ (- (3 / 8 : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
      erratum2T_tendsto).const_mul (15 * M)
    rwa [mul_zero] at h0
  have h_small : ∀ᶠ n : ℕ in Filter.atTop, 15 * M * (erratum2T n : ℝ) ^ (- (3 / 8 : ℝ)) < 1 :=
    h_tend.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, hn_meas, hn_tail, hn_small⟩ :=
    (hMe.and ((slowMem_sampleSq_tail_pz (10 * M)).and h_small)).exists
  let T : ℕ := erratum2T n
  have hT_pos : 0 < T := erratum2T_pos n
  have hT_rpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT_pos
  have hdT : (erratum2Model.d n : ℝ) = (T : ℝ) := rfl
  let W : ((ℤ × Fin 2) → Bool) → ℝ :=
    fun ω ↦ (1 / (T : ℝ)) * ∑ t : Fin T, (slowMemCausalProcess (t : ℤ) 0 ω) ^ 2
  have hW_projS (ω : (ℤ × Fin 2) → Bool) : erratum2Model.projS n ω 0 0 = (T : ℝ) * W ω := by
    rw [VectorFactorModelSeq.projS_def, VectorFactorModelSeq.obsX_def,
      VectorFactorModelSeq.loadingA_def, vectorProjectedCov_eq_add, vectorS11_eq_add]
    have hQ : (erratum2Model.Q_hat n ω)ᵀ * erratum2Model.Q n ω = 1 := erratum2Q_ortho n
    have hE0 : erratum2Model.E n ω = 0 := rfl
    simp only [vectorS12_def, vectorS21_def, vectorS22_def, vectorS11_2_def, vectorS11_3_def,
      vectorS11_4_def, hE0, hQ, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
      smul_zero, add_zero, sub_self]
    rw [vectorS11_1_diag_apply _ 0 (erratum2Model.dDiag_nonneg n 0)]
    have hdDiag0 : erratum2Model.dDiag n 0 = (T : ℝ) := by
      rw [VectorFactorModelSeq.dDiag_def]
      have hα0 : erratum2Model.α 0 = 1 := by
        change erratum2Alpha 0 = 1; norm_num [erratum2Alpha]
      have hC0 : erratum2Model.C_const 0 = 1 := rfl
      rw [hα0, hC0, hdT]; simp
    rw [hdDiag0]; dsimp [W]; simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]; rfl
  have h_rate_le : vectorRateC erratum2Model.d erratum2Model.T erratum2Model.α
      erratum2Model.i_max 0 n + (erratum2Model.d n : ℝ) ^ (erratum2Model.α erratum2Model.i_min -
        erratum2Model.α 0) ≤ 5 * (T : ℝ) ^ (- (3 / 8 : ℝ)) := by
    have himax : erratum2Model.i_max = 0 := by
      change vecStrongIdx (by norm_num : 0 < 2) = 0; rw [vecStrongIdx_def]; rfl
    have himin : erratum2Model.i_min = 1 := by
      change vecWeakIdx (by norm_num : 0 < 2) = 1; rw [vecWeakIdx_def]; rfl
    have hα0 : erratum2Model.α 0 = 1 := by
      change erratum2Alpha 0 = 1; norm_num [erratum2Alpha]
    have hα1 : erratum2Model.α 1 = 5 / 8 := by
      change erratum2Alpha 1 = 5 / 8; norm_num [erratum2Alpha]
    rw [vectorRateC_def, himax, himin, hdT, hα0, hα1]
    change (T : ℝ) ^ (1 / 2 - 1 : ℝ) * (1 + (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (- (1 / 2 : ℝ))) +
        (T : ℝ) ^ (- (1 : ℝ)) * (1 + (T : ℝ) * (T : ℝ) ^ (- (1 : ℝ))) +
        (T : ℝ) ^ (5 / 8 - 1 : ℝ) ≤ 5 * (T : ℝ) ^ (- (3 / 8 : ℝ))
    have ht1 : (T : ℝ) ^ (1 / 2 : ℝ) * (T : ℝ) ^ (- (1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hT_rpos]; simp
    have ht2 : (T : ℝ) * (T : ℝ) ^ (- (1 : ℝ)) = 1 := by
      rw [Real.rpow_neg_one]; exact mul_inv_cancel₀ hT_rpos.ne'
    have h_inv_le : (T : ℝ) ^ (- (1 : ℝ)) ≤ (T : ℝ) ^ (- (3 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
    have h_half_le : (T : ℝ) ^ (- (1 / 2 : ℝ)) ≤ (T : ℝ) ^ (- (3 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by norm_num)
    rw [ht1, ht2, show (1 / 2 - 1 : ℝ) = - (1 / 2 : ℝ) by norm_num,
      show (5 / 8 - 1 : ℝ) = - (3 / 8 : ℝ) by norm_num]
    linarith
  have h_log8 : 1 ≤ Real.log (T : ℝ) := by
    have h_half := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have h_log2 : 1 / 2 ≤ Real.log 2 := by rw [one_div, Real.log_inv] at h_half; linarith
    have h_ge8 : (8 : ℝ) ≤ (T : ℝ) := by
      dsimp [T]; rw [erratum2T_def]
      exact_mod_cast (show 2 ^ 3 ≤ 2 ^ (n + 3) from
        Nat.pow_le_pow_right (by norm_num) (by omega))
    have h_log_8 : 3 / 2 ≤ Real.log (2 ^ 3 : ℝ) := by rw [Real.log_pow]; norm_num; linarith
    linarith [Real.log_le_log (by norm_num) h_ge8]
  have h_log_abs (ω : (ℤ × Fin 2) → Bool) :
      min (|W ω - 1| / 2) (1 / 3) / Real.log (T : ℝ) ≤
        |erratum2Model.estAlpha n ω 0 - erratum2Model.α 0| := by
    have hα0 : erratum2Model.α 0 = 1 := by
      change erratum2Alpha 0 = 1; norm_num [erratum2Alpha]
    have hW_nn : 0 ≤ W ω := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rcases eq_or_lt_of_le hW_nn with h0 | hpos
    · have hp : erratum2Model.projS n ω 0 0 = 0 := by rw [hW_projS, ← h0, mul_zero]
      rw [VectorFactorModelSeq.estAlpha_def, vectorEstStrength_def, hp, Real.log_zero, zero_div,
        hα0, zero_sub, abs_neg, abs_one]
      exact (div_le_one (by linarith)).mpr (le_trans (min_le_right _ _) (by linarith))
    · have hp_pos : 0 < erratum2Model.projS n ω 0 0 := by rw [hW_projS]; exact mul_pos hT_rpos hpos
      rw [VectorFactorModelSeq.estAlpha_def,
        vectorEstStrength_sub_eq _ _ 0 (erratum2Model.hd_gt_one n) hp_pos, hα0, hdT,
        show erratum2Model.projS n ω 0 0 / (T : ℝ) ^ (1 : ℝ) = W ω by
          rw [hW_projS, Real.rpow_one, mul_div_cancel_left₀ _ hT_rpos.ne'],
        abs_div, abs_of_pos (by linarith : 0 < Real.log (T : ℝ))]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      rcases le_or_gt (W ω) 1 with hle1 | hgt1
      · rw [abs_of_nonpos (Real.log_nonpos hpos.le hle1), abs_of_nonpos (by linarith)]
        exact (min_le_left _ _).trans (by linarith [Real.log_le_sub_one_of_pos hpos])
      · rcases le_or_gt (W ω) (3 / 2) with hle32 | hgt32
        · rw [abs_of_nonneg (Real.log_nonneg hgt1.le), abs_of_nonneg (by linarith)]
          have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
          rw [Real.log_inv] at hinv
          have h_div : (W ω - 1) / W ω ≤ Real.log (W ω) := by
            linarith [show (W ω)⁻¹ - 1 = -((W ω - 1) / W ω) by field_simp [hpos.ne']; ring]
          have h_geo : (W ω - 1) / 2 ≤ (W ω - 1) / W ω := by
            rw [div_le_div_iff_of_pos_left (by linarith) (by norm_num) hpos]; linarith
          exact (min_le_left _ _).trans (by linarith)
        · rw [abs_of_nonneg (Real.log_nonneg hgt1.le)]
          have h23 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
          rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h23
          exact (min_le_right _ _).trans
            (le_trans (by linarith) (Real.log_le_log (by norm_num) hgt32.le))
  have h_sub : {ω | 10 * M * |(T : ℝ) ^ (- (3 / 8 : ℝ))| < |W ω - 1|} ⊆
      {ω | M * |(vectorRateC erratum2Model.d erratum2Model.T erratum2Model.α
        erratum2Model.i_max 0 n + (erratum2Model.d n : ℝ) ^ (erratum2Model.α erratum2Model.i_min -
          erratum2Model.α 0)) / Real.log (erratum2Model.d n : ℝ)| <
        |(|erratum2Model.estAlpha n ω 0 - erratum2Model.α 0|)|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, abs_abs] at hω ⊢
    rw [abs_of_pos (Real.rpow_pos_of_pos hT_rpos _)] at hω
    have hnum_nn : 0 ≤ vectorRateC erratum2Model.d erratum2Model.T erratum2Model.α
        erratum2Model.i_max 0 n + (erratum2Model.d n : ℝ) ^ (erratum2Model.α erratum2Model.i_min -
          erratum2Model.α 0) :=
      add_nonneg (vectorRateC_nonneg _ _ _ _ _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [abs_of_nonneg (div_nonneg hnum_nn (by rw [hdT]; linarith))]
    have h_min : M * (5 * (T : ℝ) ^ (- (3 / 8 : ℝ))) < min (|W ω - 1| / 2) (1 / 3) :=
      lt_min (by linarith) (by linarith)
    have h_rate_mul : M * ((vectorRateC erratum2Model.d erratum2Model.T erratum2Model.α
        erratum2Model.i_max 0 n + (erratum2Model.d n : ℝ) ^ (erratum2Model.α erratum2Model.i_min -
          erratum2Model.α 0)) / Real.log (erratum2Model.d n : ℝ)) ≤
        (M * (5 * (T : ℝ) ^ (- (3 / 8 : ℝ)))) / Real.log (T : ℝ) := by
      rw [mul_div_assoc', hdT]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_rate_le hM.le) (by linarith)
    exact h_rate_mul.trans_lt ((div_lt_div_of_pos_right h_min (by linarith)).trans_le (h_log_abs ω))
  have hle := hn_tail.trans ((measureReal_mono h_sub).trans hn_meas)
  norm_num at hle

/-- **Erratum 2 Theorem 2 Part 2 counterexample**: `erratum2Model` also refutes Theorem 2
Part 2 (`main.tex` eq. (2.9)) without `HasVectorFactorSqRate`. -/
theorem thm_vector_theorem2_without_sq_rate_part2_counterexample :
    ¬ ∃ U V : ℕ → ((ℤ × Fin 2) → Bool) → ℝ,
      (∀ n ω, erratum2Model.estAlpha n ω 0 - erratum2Model.α 0 = U n ω + V n ω) ∧
      IsBigOInProb (rademacherMeasure 2) U
        (fun n ↦ vectorRateC erratum2Model.d erratum2Model.T erratum2Model.α
          erratum2Model.i_max 0 n / Real.log (erratum2Model.d n : ℝ)) ∧
      IsLittleOInProb (rademacherMeasure 2) V
        (fun n ↦ (erratum2Model.d n : ℝ) ^ (erratum2Model.α erratum2Model.i_min -
          erratum2Model.α 0) / Real.log (erratum2Model.d n : ℝ)) := by
  rintro ⟨U, V, h_eq, hU, hV⟩
  let r : ℕ → ℝ := fun n ↦
    (vectorRateC erratum2Model.d erratum2Model.T erratum2Model.α erratum2Model.i_max 0 n +
      (erratum2Model.d n : ℝ) ^ (erratum2Model.α erratum2Model.i_min - erratum2Model.α 0)) /
      Real.log (erratum2Model.d n : ℝ)
  have hU' : IsBigOInProb (rademacherMeasure 2) U r :=
    hU.mono_rate zero_le_one (Filter.Eventually.of_forall fun n ↦ by
      have hlog : 0 < Real.log (erratum2Model.d n : ℝ) :=
        Real.log_pos (by exact_mod_cast erratum2Model.hd_gt_one n)
      have hc_nn := vectorRateC_nonneg erratum2Model.d erratum2Model.T erratum2Model.α
        erratum2Model.i_max 0 n
      have hd_nn : 0 ≤ (erratum2Model.d n : ℝ) ^ (erratum2Model.α erratum2Model.i_min -
          erratum2Model.α 0) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      rw [one_mul, abs_of_nonneg (div_nonneg hc_nn hlog.le),
        abs_of_nonneg (div_nonneg (add_nonneg hc_nn hd_nn) hlog.le)]
      exact div_le_div_of_nonneg_right (by linarith) hlog.le)
  have hV' : IsBigOInProb (rademacherMeasure 2) V r :=
    hV.isBigOInProb.mono_rate zero_le_one (Filter.Eventually.of_forall fun n ↦ by
      have hlog : 0 < Real.log (erratum2Model.d n : ℝ) :=
        Real.log_pos (by exact_mod_cast erratum2Model.hd_gt_one n)
      have hc_nn := vectorRateC_nonneg erratum2Model.d erratum2Model.T erratum2Model.α
        erratum2Model.i_max 0 n
      have hd_nn : 0 ≤ (erratum2Model.d n : ℝ) ^ (erratum2Model.α erratum2Model.i_min -
          erratum2Model.α 0) := Real.rpow_nonneg (Nat.cast_nonneg _) _
      rw [one_mul, abs_of_nonneg (div_nonneg hd_nn hlog.le),
        abs_of_nonneg (div_nonneg (add_nonneg hc_nn hd_nn) hlog.le)]
      exact div_le_div_of_nonneg_right (by linarith) hlog.le)
  have hsum : IsBigOInProb (rademacherMeasure 2)
      (fun n ω ↦ |erratum2Model.estAlpha n ω 0 - erratum2Model.α 0|) r :=
    (hU'.add hV').mono_bound (Filter.Eventually.of_forall fun n ω ↦ by rw [abs_abs, h_eq n ω])
  exact thm_vector_theorem2_without_sq_rate_counterexample hsum

end Papers.arxiv_2405_07294

end
