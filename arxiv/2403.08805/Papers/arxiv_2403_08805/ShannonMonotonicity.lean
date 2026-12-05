module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymyr Braiman, Anatoliy Malyarenko,
   Yuliya Mishura, Yevheniia Anastasiia Rudyk, "Properties of Shannon and R\'{e}nyi entropies of
   the Poisson distribution as the functions of intensity parameter", arXiv:2403.08805 (v1),
   https://arxiv.org/abs/2403.08805. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08805.ShannonDerivatives

/-!
# Asymptotic Derivative Lower Bound and Monotonicity of Poisson Shannon Entropy (`arXiv:2403.08805`)

Formalization of Appendix Lemma A.1 (Poisson variance, Chebyshev lower-tail bound, and asymptotic
lower bound `liminf_{λ → ∞} e^{-λ} (log λ)^{-1} ∑_{k=1}^∞ λ^k log(k+1)/k! ≥ 1`) and Section 2
Theorem 1 (positivity of `H_S'(λ)` and strict monotonicity of `H_S(λ)` on `(0, ∞)`, with bridges
to `InformationTheory.pmfShannonEntropy` and `InformationTheory.shannonEntropy`), following
`Poisson.tex` (`arXiv:2403.08805v1`).

## Main declarations

- `Papers.arxiv_2403_08805.tsum_sub_sq_mul_poissonWeight`,
  `Papers.arxiv_2403_08805.sum_range_poissonWeight_le`,
  `Papers.arxiv_2403_08805.liminf_exp_neg_mul_inv_log_tsum_nat_log_succ_ge_one`,
  `Papers.arxiv_2403_08805.liminf_exp_neg_mul_inv_log_tsum_log_succ_ge_one`,
  `Papers.arxiv_2403_08805.tendsto_deriv_poissonShannonEntropy_atTop`,
  `Papers.arxiv_2403_08805.liminf_deriv_poissonShannonEntropy_eq_zero`,
  `Papers.arxiv_2403_08805.liminf_deriv_poissonShannonEntropy_nonneg`.
- `Papers.arxiv_2403_08805.deriv_poissonShannonEntropy_pos`,
  `Papers.arxiv_2403_08805.strictMonoOn_poissonShannonEntropy`,
  `Papers.arxiv_2403_08805.strictMono_pmfShannonEntropy_poissonPMF`,
  `Papers.arxiv_2403_08805.strictMono_shannonEntropy_poissonMeasure`,
  `Papers.arxiv_2403_08805.exists_poissonShannon_monotonicity_witness`.

## Source correspondence

In `Poisson.tex` (`arXiv:2403.08805v1`):
- Appendix: `tsum_sub_sq_mul_poissonWeight`, `sum_range_poissonWeight_le`,
  `liminf_exp_neg_mul_inv_log_tsum_nat_log_succ_ge_one`,
  `liminf_exp_neg_mul_inv_log_tsum_log_succ_ge_one`,
  `tendsto_deriv_poissonShannonEntropy_atTop`,
  `liminf_deriv_poissonShannonEntropy_eq_zero`,
  `liminf_deriv_poissonShannonEntropy_nonneg`.
- Section 2 (Theorem 1 monotonicity): `deriv_poissonShannonEntropy_pos`,
  `strictMonoOn_poissonShannonEntropy`, `strictMono_pmfShannonEntropy_poissonPMF`,
  `strictMono_shannonEntropy_poissonMeasure`.
- Concrete non-vacuity witness: `exists_poissonShannon_monotonicity_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_08805

open scoped BigOperators ENNReal NNReal Topology
open Filter ProbabilityTheory InformationTheory

/-! ### Poisson second moment, Chebyshev tail bound, and Appendix Lemma A.1 -/

/-- Variance identity `∑' k, (k - lam) ^ 2 * poissonWeight lam k = lam` for `0 < lam`. -/
theorem tsum_sub_sq_mul_poissonWeight {lam : ℝ} (hlam : 0 < lam) :
    ∑' k : ℕ, ((k : ℝ) - lam) ^ 2 * poissonWeight lam k = lam := by
  have s0 : Summable (fun k : ℕ ↦ poissonWeight lam k) := summable_poissonWeight lam hlam.le
  have s1 : Summable (fun k : ℕ ↦ (k : ℝ) * poissonWeight lam k) := by
    simpa using summable_poly_mul_poissonWeight_rpow 1 zero_lt_one lam hlam 1
  have s2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * poissonWeight lam k) := by
    simpa using summable_poly_mul_poissonWeight_rpow 1 zero_lt_one lam hlam 2
  let f2 : ℕ → ℝ := fun k ↦ (k : ℝ) * ((k : ℝ) - 1) * poissonWeight lam k
  have hf2_eq : f2 = fun k : ℕ ↦ (k : ℝ) ^ 2 * poissonWeight lam k -
      (k : ℝ) * poissonWeight lam k := by
    ext k
    dsimp only [f2]
    ring
  have hf2 : Summable f2 := hf2_eq ▸ s2.sub s1
  have hf2_succ : Summable (fun k : ℕ ↦ f2 (k + 1)) := hf2.comp_injective Nat.succ_injective
  have hshift2 : ∀ k : ℕ, f2 (k + 2) = lam ^ 2 * poissonWeight lam k := by
    intro k
    dsimp only [f2]
    rw [poissonWeight_succ lam (k + 1), poissonWeight_succ lam k]
    push_cast
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have htsum_f2 : ∑' k : ℕ, f2 k = lam ^ 2 := by
    rw [hf2.tsum_eq_zero_add, hf2_succ.tsum_eq_zero_add]
    have h0 : f2 0 = 0 := by simp [f2]
    have h1 : f2 1 = 0 := by simp [f2]
    simp_rw [hshift2]
    rw [h0, h1, zero_add, zero_add, tsum_mul_left,
      (hasSum_poissonWeight lam hlam.le).tsum_eq, mul_one]
  have htsum_sq : ∑' k : ℕ, (k : ℝ) ^ 2 * poissonWeight lam k = lam ^ 2 + lam := by
    have hsub := s2.tsum_sub s1
    rw [← hf2_eq, htsum_f2, tsum_nat_mul_poissonWeight lam hlam.le] at hsub
    linarith
  have hexp : (fun k : ℕ ↦ ((k : ℝ) - lam) ^ 2 * poissonWeight lam k) =
      fun k : ℕ ↦ ((k : ℝ) ^ 2 * poissonWeight lam k -
        (2 * lam) * ((k : ℝ) * poissonWeight lam k)) + lam ^ 2 * poissonWeight lam k := by
    ext k
    ring
  rw [hexp, (s2.sub (s1.mul_left (2 * lam))).tsum_add (s0.mul_left (lam ^ 2)),
    s2.tsum_sub (s1.mul_left (2 * lam)), tsum_mul_left, tsum_mul_left,
    htsum_sq, tsum_nat_mul_poissonWeight lam hlam.le, (hasSum_poissonWeight lam hlam.le).tsum_eq]
  ring

/-- Chebyshev lower-tail bound for Poisson weights: if `0 < lam`, `0 < δ`, and
`(M : ℝ) ≤ (1 - δ) * lam + 1`, then
`∑ k ∈ Finset.range M, poissonWeight lam k ≤ (δ ^ 2 * lam)⁻¹`. -/
theorem sum_range_poissonWeight_le {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {M : ℕ}
    (hM : (M : ℝ) ≤ (1 - δ) * lam + 1) :
    ∑ k ∈ Finset.range M, poissonWeight lam k ≤ (δ ^ 2 * lam)⁻¹ := by
  have hsum_var : Summable (fun k : ℕ ↦ ((k : ℝ) - lam) ^ 2 * poissonWeight lam k) := by
    have s0 : Summable (fun k : ℕ ↦ poissonWeight lam k) := summable_poissonWeight lam hlam.le
    have s1 : Summable (fun k : ℕ ↦ (k : ℝ) * poissonWeight lam k) := by
      simpa using summable_poly_mul_poissonWeight_rpow 1 zero_lt_one lam hlam 1
    have s2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * poissonWeight lam k) := by
      simpa using summable_poly_mul_poissonWeight_rpow 1 zero_lt_one lam hlam 2
    have hexp : (fun k : ℕ ↦ ((k : ℝ) - lam) ^ 2 * poissonWeight lam k) =
        fun k : ℕ ↦ ((k : ℝ) ^ 2 * poissonWeight lam k -
          (2 * lam) * ((k : ℝ) * poissonWeight lam k)) + lam ^ 2 * poissonWeight lam k := by
      ext k
      ring
    rw [hexp]
    exact (s2.sub (s1.mul_left (2 * lam))).add (s0.mul_left (lam ^ 2))
  have hle_sum : (δ * lam) ^ 2 * ∑ k ∈ Finset.range M, poissonWeight lam k ≤
      ∑ k ∈ Finset.range M, ((k : ℝ) - lam) ^ 2 * poissonWeight lam k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkM : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    have hk_le : (k : ℝ) ≤ (1 - δ) * lam := by linarith
    have hdiff : δ * lam ≤ lam - (k : ℝ) := by linarith
    have hsq : (δ * lam) ^ 2 ≤ ((k : ℝ) - lam) ^ 2 := by
      nlinarith [mul_pos hδ hlam]
    exact mul_le_mul_of_nonneg_right hsq (poissonWeight_nonneg lam hlam.le k)
  have hle_tsum : ∑ k ∈ Finset.range M, ((k : ℝ) - lam) ^ 2 * poissonWeight lam k ≤ lam := by
    refine (hsum_var.sum_le_tsum (Finset.range M) fun k _ ↦ ?_).trans_eq
      (tsum_sub_sq_mul_poissonWeight hlam)
    exact mul_nonneg (sq_nonneg _) (poissonWeight_nonneg lam hlam.le k)
  have hmul_le : (δ * lam) ^ 2 * ∑ k ∈ Finset.range M, poissonWeight lam k ≤ lam :=
    hle_sum.trans hle_tsum
  have hpos : 0 < (δ * lam) ^ 2 := sq_pos_of_pos (mul_pos hδ hlam)
  calc
    ∑ k ∈ Finset.range M, poissonWeight lam k
      ≤ lam / (δ * lam) ^ 2 := (le_div_iff₀' hpos).mpr hmul_le
    _ = (δ ^ 2 * lam)⁻¹ := by
        field_simp [hδ.ne', hlam.ne']

private lemma lower_bound_exp_neg_mul_tsum_log_succ {lam δ : ℝ} (hlam : 2 ≤ lam)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    Real.log ((1 - δ) * lam) * (1 - (δ ^ 2 * lam)⁻¹) ≤
      Real.exp (-lam) * ∑' k : ℕ, lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ) := by
  have hlam_pos : 0 < lam := by linarith
  have h1d_pos : 0 < 1 - δ := by linarith
  have h1d_lam : 1 ≤ (1 - δ) * lam := by nlinarith
  have hlog_nn : 0 ≤ Real.log ((1 - δ) * lam) := Real.log_nonneg h1d_lam
  let M : ℕ := Nat.floor ((1 - δ) * lam) + 1
  have hM_le : (M : ℝ) ≤ (1 - δ) * lam + 1 := by
    dsimp only [M]
    push_cast
    linarith [Nat.floor_le (mul_nonneg h1d_pos.le hlam_pos.le)]
  have htail : ∑ k ∈ Finset.range M, poissonWeight lam k ≤ (δ ^ 2 * lam)⁻¹ :=
    sum_range_poissonWeight_le hlam_pos hδ0 hM_le
  let f : ℕ → ℝ := fun k ↦ poissonWeight lam k * Real.log ((k : ℝ) + 1)
  have hf_eq : f = fun k : ℕ ↦
      Real.exp (-lam) * (lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)) := by
    ext k
    dsimp only [f]
    rw [poissonWeight_def]
    ring
  have hf_sum : Summable f := by
    rw [hf_eq]
    exact (summable_pow_mul_log_succ_div_factorial lam hlam_pos.le).mul_left (Real.exp (-lam))
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦
    mul_nonneg (poissonWeight_nonneg lam hlam_pos.le k)
      (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k)))
  have hpartial : ∀ N : ℕ, M ≤ N →
      Real.log ((1 - δ) * lam) * (∑ k ∈ Finset.range N, poissonWeight lam k - (δ ^ 2 * lam)⁻¹) ≤
        ∑ k ∈ Finset.range N, f k := by
    intro N hMN
    have hsub : Finset.range M ⊆ Finset.range N := Finset.range_mono hMN
    have hsdiff_pw : ∑ k ∈ Finset.range N \ Finset.range M, poissonWeight lam k =
        ∑ k ∈ Finset.range N, poissonWeight lam k - ∑ k ∈ Finset.range M, poissonWeight lam k :=
      eq_sub_of_add_eq (Finset.sum_sdiff hsub)
    have hstep1 : Real.log ((1 - δ) * lam) *
        (∑ k ∈ Finset.range N, poissonWeight lam k - (δ ^ 2 * lam)⁻¹) ≤
        Real.log ((1 - δ) * lam) *
          (∑ k ∈ Finset.range N, poissonWeight lam k - ∑ k ∈ Finset.range M, poissonWeight lam k) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left htail _) hlog_nn
    have hstep2 : Real.log ((1 - δ) * lam) *
        ∑ k ∈ Finset.range N \ Finset.range M, poissonWeight lam k ≤
        ∑ k ∈ Finset.range N \ Finset.range M, f k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range, not_lt] at hk
      have hkM : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.2
      have hlt_M : (1 - δ) * lam < (M : ℝ) := by
        dsimp only [M]
        push_cast
        exact Nat.lt_floor_add_one ((1 - δ) * lam)
      have harg : (1 - δ) * lam ≤ (k : ℝ) + 1 := by linarith
      have hlog_le : Real.log ((1 - δ) * lam) ≤ Real.log ((k : ℝ) + 1) :=
        Real.log_le_log (by linarith) harg
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hlog_le (poissonWeight_nonneg lam hlam_pos.le k)
    have hstep3 : ∑ k ∈ Finset.range N \ Finset.range M, f k ≤ ∑ k ∈ Finset.range N, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun k _ _ ↦ hf_nn k
    rw [← hsdiff_pw] at hstep1
    exact (hstep1.trans hstep2).trans hstep3
  have htend_lhs : Tendsto
      (fun N : ℕ ↦ Real.log ((1 - δ) * lam) *
        (∑ k ∈ Finset.range N, poissonWeight lam k - (δ ^ 2 * lam)⁻¹))
      atTop (𝓝 (Real.log ((1 - δ) * lam) * (1 - (δ ^ 2 * lam)⁻¹))) := by
    have hpw_tend :
        Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, poissonWeight lam k) atTop (𝓝 1) := by
      simpa [(hasSum_poissonWeight lam hlam_pos.le).tsum_eq] using
        (summable_poissonWeight lam hlam_pos.le).hasSum.tendsto_sum_nat
    exact (hpw_tend.sub tendsto_const_nhds).const_mul (Real.log ((1 - δ) * lam))
  have htend_rhs : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k) atTop (𝓝 (∑' k : ℕ, f k)) :=
    hf_sum.hasSum.tendsto_sum_nat
  have hle_lim : Real.log ((1 - δ) * lam) * (1 - (δ ^ 2 * lam)⁻¹) ≤ ∑' k : ℕ, f k :=
    le_of_tendsto_of_tendsto' htend_lhs htend_rhs fun N ↦ by
      by_cases hMN : M ≤ N
      · exact hpartial N hMN
      · have hNM : N ≤ M := le_of_not_ge hMN
        have hpw_le : ∑ k ∈ Finset.range N, poissonWeight lam k ≤
            ∑ k ∈ Finset.range M, poissonWeight lam k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM) fun k _ _ ↦
            poissonWeight_nonneg lam hlam_pos.le k
        have hneg : ∑ k ∈ Finset.range N, poissonWeight lam k - (δ ^ 2 * lam)⁻¹ ≤ 0 := by
          linarith
        have h1 : Real.log ((1 - δ) * lam) *
            (∑ k ∈ Finset.range N, poissonWeight lam k - (δ ^ 2 * lam)⁻¹) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hlog_nn hneg
        have h2 : 0 ≤ ∑ k ∈ Finset.range N, f k := Finset.sum_nonneg fun k _ ↦ hf_nn k
        exact h1.trans h2
  rw [hf_eq, tsum_mul_left] at hle_lim
  exact hle_lim

private lemma upper_bound_exp_neg_mul_tsum_log_succ {lam : ℝ} (hlam : 0 < lam) :
    Real.exp (-lam) * (∑' k : ℕ, lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)) ≤
      Real.log (lam + 1) := by
  let f : ℕ → ℝ := fun k ↦ poissonWeight lam k * Real.log ((k : ℝ) + 1)
  have hf_eq : f = fun k : ℕ ↦
      Real.exp (-lam) * (lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)) := by
    ext k
    dsimp only [f]
    rw [poissonWeight_def]
    ring
  have hf_sum : Summable f := by
    rw [hf_eq]
    exact (summable_pow_mul_log_succ_div_factorial lam hlam.le).mul_left (Real.exp (-lam))
  have hs0 : Summable (fun k : ℕ ↦ poissonWeight lam k) := summable_poissonWeight lam hlam.le
  have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) * poissonWeight lam k) := by
    simpa using summable_poly_mul_poissonWeight_rpow 1 zero_lt_one lam hlam 1
  let g : ℕ → ℝ := fun k ↦
    Real.log (lam + 1) * poissonWeight lam k +
      (lam + 1)⁻¹ * ((k : ℝ) * poissonWeight lam k - lam * poissonWeight lam k)
  have hg_sum : Summable g :=
    (hs0.mul_left (Real.log (lam + 1))).add ((hs1.sub (hs0.mul_left lam)).mul_left (lam + 1)⁻¹)
  have hle : ∀ k : ℕ, f k ≤ g k := by
    intro k
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlam1 : (0 : ℝ) < lam + 1 := by positivity
    have hlog_div : Real.log (((k : ℝ) + 1) / (lam + 1)) ≤ ((k : ℝ) + 1) / (lam + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hk1 hlam1)
    rw [Real.log_div hk1.ne' hlam1.ne'] at hlog_div
    have hlog_le : Real.log ((k : ℝ) + 1) ≤
        Real.log (lam + 1) + (lam + 1)⁻¹ * ((k : ℝ) - lam) := by
      have hdiv_eq : ((k : ℝ) + 1) / (lam + 1) - 1 = (lam + 1)⁻¹ * ((k : ℝ) - lam) := by
        field_simp [hlam1.ne']
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_le (poissonWeight_nonneg lam hlam.le k)
    refine hmul.trans_eq ?_
    dsimp only [g]
    ring
  have htsum_le : ∑' k : ℕ, f k ≤ ∑' k : ℕ, g k := hf_sum.tsum_le_tsum hle hg_sum
  have htsum_g : ∑' k : ℕ, g k = Real.log (lam + 1) := by
    dsimp only [g]
    rw [(hs0.mul_left (Real.log (lam + 1))).tsum_add
      ((hs1.sub (hs0.mul_left lam)).mul_left (lam + 1)⁻¹),
      tsum_mul_left, tsum_mul_left, hs1.tsum_sub (hs0.mul_left lam), tsum_mul_left,
      (hasSum_poissonWeight lam hlam.le).tsum_eq, tsum_nat_mul_poissonWeight lam hlam.le]
    ring
  rw [hf_eq, tsum_mul_left] at htsum_le
  exact htsum_le.trans_eq htsum_g

private lemma eventually_ge_deriv_poissonShannonEntropy {b : ℝ} (hb : b < 0) :
    ∀ᶠ lam : ℝ in atTop, b ≤ deriv poissonShannonEntropy lam := by
  let ε : ℝ := -b
  have hε : 0 < ε := neg_pos.mpr hb
  let δ : ℝ := min (1 / 2) (ε / 4)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eps : δ ≤ ε / 4 := min_le_right _ _
  have h1d_pos : 0 < 1 - δ := by linarith
  have hlog_1d : -2 * δ ≤ Real.log (1 - δ) := by
    have hlog_inv : Real.log ((1 - δ)⁻¹) ≤ (1 - δ)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1d_pos)
    rw [Real.log_inv] at hlog_inv
    have hinv_le : (1 - δ)⁻¹ - 1 ≤ 2 * δ := by
      have hdiv : (1 - δ)⁻¹ - 1 = δ / (1 - δ) := by
        field_simp [h1d_pos.ne']
        ring
      rw [hdiv, div_le_iff₀ h1d_pos]
      nlinarith
    linarith
  have htend_div : Tendsto (fun lam : ℝ ↦ (δ ^ 2)⁻¹ * (Real.log lam / lam)) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul (δ ^ 2)⁻¹
  have hev_div : ∀ᶠ lam : ℝ in atTop, (δ ^ 2)⁻¹ * (Real.log lam / lam) ≤ ε / 2 :=
    htend_div.eventually (ge_mem_nhds (by positivity))
  have hev_ge2 : ∀ᶠ lam : ℝ in atTop, (2 : ℝ) ≤ lam := eventually_ge_atTop 2
  have hev_inv : ∀ᶠ lam : ℝ in atTop, (δ ^ 2)⁻¹ ≤ lam := eventually_ge_atTop (δ ^ 2)⁻¹
  filter_upwards [hev_div, hev_ge2, hev_inv] with lam hdiv hlam2 hlam_inv
  have hlam_pos : 0 < lam := by linarith
  rw [deriv_poissonShannonEntropy hlam_pos]
  have hlow := lower_bound_exp_neg_mul_tsum_log_succ hlam2 hδ0 hδ_half
  rw [Real.log_mul h1d_pos.ne' hlam_pos.ne'] at hlow
  have h1d_le1 : 1 - δ ≤ 1 := by linarith
  have hlog_nonpos : Real.log (1 - δ) ≤ 0 := Real.log_nonpos h1d_pos.le h1d_le1
  have htail_le1 : 1 - (δ ^ 2 * lam)⁻¹ ≤ 1 := sub_le_self 1 (by positivity)
  have hterm1 : Real.log (1 - δ) ≤ Real.log (1 - δ) * (1 - (δ ^ 2 * lam)⁻¹) := by
    nlinarith
  have hterm2 : Real.log lam * (δ ^ 2 * lam)⁻¹ ≤ ε / 2 := by
    have heq : Real.log lam * (δ ^ 2 * lam)⁻¹ = (δ ^ 2)⁻¹ * (Real.log lam / lam) := by
      field_simp [hδ0.ne', hlam_pos.ne']
    linarith
  have halg : -Real.log lam + (Real.log (1 - δ) + Real.log lam) * (1 - (δ ^ 2 * lam)⁻¹) =
      Real.log (1 - δ) * (1 - (δ ^ 2 * lam)⁻¹) - Real.log lam * (δ ^ 2 * lam)⁻¹ := by
    ring
  linarith

/-- Lower bound `1 ≤ liminf_{λ → ∞} exp (-λ) * (log λ)⁻¹ * ∑' k : ℕ, λ ^ k * log (k + 1) / k!`. -/
theorem liminf_exp_neg_mul_inv_log_tsum_nat_log_succ_ge_one :
    1 ≤ Filter.liminf
      (fun lam : ℝ ↦ Real.exp (-lam) * (Real.log lam)⁻¹ *
        ∑' k : ℕ, lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ))
      Filter.atTop := by
  let g : ℝ → ℝ := fun lam ↦ Real.exp (-lam) * (Real.log lam)⁻¹ *
    ∑' k : ℕ, lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop g := by
    refine Filter.isBoundedUnder_of_eventually_le (a := (2 : ℝ)) ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with lam hlam2
    have hlam_pos : 0 < lam := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_lam : 0 < Real.log lam := hlog2.trans_le (Real.log_le_log (by norm_num) hlam2)
    have hup := upper_bound_exp_neg_mul_tsum_log_succ hlam_pos
    have hlog_sq : Real.log (lam + 1) ≤ 2 * Real.log lam := by
      have hle_sq : lam + 1 ≤ lam ^ 2 := by nlinarith
      calc
        Real.log (lam + 1) ≤ Real.log (lam ^ 2) := Real.log_le_log (by positivity) hle_sq
        _ = 2 * Real.log lam := by rw [Real.log_pow]; norm_num
    have hmul := mul_le_mul_of_nonneg_left (hup.trans hlog_sq) (inv_pos.mpr hlog_lam).le
    have heq : (Real.log lam)⁻¹ * (2 * Real.log lam) = 2 := by
      field_simp [hlog_lam.ne']
    calc
      g lam = (Real.log lam)⁻¹ *
          (Real.exp (-lam) * ∑' k : ℕ, lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)) := by
        dsimp only [g]; ring
      _ ≤ (Real.log lam)⁻¹ * (2 * Real.log lam) := hmul
      _ = 2 := heq
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  refine Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge ?_
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : (a - 1) * Real.log 2 < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr ha) hlog2
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_ge_deriv_poissonShannonEntropy hb] with lam hlam2 hderiv
  have hlam_pos : 0 < lam := by linarith
  have hlog_le : Real.log 2 ≤ Real.log lam := Real.log_le_log (by norm_num) hlam2
  have hlog_lam : 0 < Real.log lam := hlog2.trans_le hlog_le
  have hinv_le : (Real.log lam)⁻¹ ≤ (Real.log 2)⁻¹ :=
    (inv_le_inv₀ hlog_lam hlog2).mpr hlog_le
  rw [deriv_poissonShannonEntropy hlam_pos] at hderiv
  have hg_eq : g lam = 1 + (Real.log lam)⁻¹ *
      (-Real.log lam + Real.exp (-lam) *
        ∑' k : ℕ, lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)) := by
    dsimp only [g]
    field_simp [hlog_lam.ne']
    ring
  have hmul1 : (Real.log lam)⁻¹ * ((a - 1) * Real.log 2) ≤ (Real.log lam)⁻¹ *
      (-Real.log lam + Real.exp (-lam) *
        ∑' k : ℕ, lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)) :=
    mul_le_mul_of_nonneg_left hderiv (inv_pos.mpr hlog_lam).le
  have hmul2 : a - 1 ≤ (Real.log lam)⁻¹ * ((a - 1) * Real.log 2) := by
    calc
      a - 1 = (Real.log 2)⁻¹ * ((a - 1) * Real.log 2) := by field_simp [hlog2.ne']
      _ ≤ (Real.log lam)⁻¹ * ((a - 1) * Real.log 2) :=
        mul_le_mul_of_nonpos_right hinv_le hb.le
  linarith

/-- Appendix Lemma A.1:
`1 ≤ liminf_{λ → ∞} exp (-λ) * (log λ)⁻¹ * ∑' k : ℕ+, λ ^ k * log (k + 1) / k!`. -/
theorem liminf_exp_neg_mul_inv_log_tsum_log_succ_ge_one :
    1 ≤ Filter.liminf
      (fun lam : ℝ ↦ Real.exp (-lam) * (Real.log lam)⁻¹ *
        ∑' k : ℕ+, lam ^ (k : ℕ) * Real.log ((k : ℝ) + 1) / ((k : ℕ).factorial : ℝ))
      Filter.atTop := by
  have hcongr : (fun lam : ℝ ↦ Real.exp (-lam) * (Real.log lam)⁻¹ *
      ∑' k : ℕ, lam ^ k * Real.log ((k : ℝ) + 1) / (k.factorial : ℝ)) =
      fun lam : ℝ ↦ Real.exp (-lam) * (Real.log lam)⁻¹ *
        ∑' k : ℕ+, lam ^ (k : ℕ) * Real.log ((k : ℝ) + 1) / ((k : ℕ).factorial : ℝ) := by
    ext lam
    rw [tsum_pow_mul_log_succ_div_factorial_eq_pnat lam]
  rw [← hcongr]
  exact liminf_exp_neg_mul_inv_log_tsum_nat_log_succ_ge_one

/-- For `0 < lam`, `deriv poissonShannonEntropy lam ≤ lam⁻¹`. -/
private lemma deriv_poissonShannonEntropy_le_inv {lam : ℝ} (hlam : 0 < lam) :
    deriv poissonShannonEntropy lam ≤ lam⁻¹ := by
  rw [deriv_poissonShannonEntropy hlam]
  have hup := upper_bound_exp_neg_mul_tsum_log_succ hlam
  have hlog_div : Real.log (lam + 1) - Real.log lam ≤ lam⁻¹ := by
    rw [← Real.log_div (by positivity) hlam.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < lam + 1) hlam)
    have heq : (lam + 1) / lam - 1 = lam⁻¹ := by
      field_simp [hlam.ne']
      ring
    exact hle.trans_eq heq
  linarith

/-- Convergence `lim_{λ → ∞} deriv poissonShannonEntropy λ = 0`. -/
theorem tendsto_deriv_poissonShannonEntropy_atTop :
    Filter.Tendsto (deriv poissonShannonEntropy) Filter.atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun c hc ↦ ?_⟩
  · have hev_low := eventually_ge_deriv_poissonShannonEntropy (by linarith : b / 2 < 0)
    filter_upwards [hev_low] with lam hlam
    linarith
  have hev_inv : ∀ᶠ lam : ℝ in atTop, lam⁻¹ < c :=
    tendsto_inv_atTop_zero.eventually (gt_mem_nhds hc)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev_inv] with lam hlam_pos hinv
  exact (deriv_poissonShannonEntropy_le_inv hlam_pos).trans_lt hinv

/-- Exact `liminf` evaluation `Filter.liminf (deriv poissonShannonEntropy) Filter.atTop = 0`. -/
theorem liminf_deriv_poissonShannonEntropy_eq_zero :
    Filter.liminf (deriv poissonShannonEntropy) Filter.atTop = 0 :=
  tendsto_deriv_poissonShannonEntropy_atTop.liminf_eq

/-- Guarded nonnegativity of `liminf_{λ → ∞} deriv poissonShannonEntropy λ`, paired with explicit
lower boundedness and upper coboundedness along `Filter.atTop` so `Filter.liminf` cannot evaluate
to the `Real.sSup` junk default `0`. -/
theorem liminf_deriv_poissonShannonEntropy_nonneg :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (deriv poissonShannonEntropy) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (deriv poissonShannonEntropy) ∧
      0 ≤ Filter.liminf (deriv poissonShannonEntropy) Filter.atTop := by
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (deriv poissonShannonEntropy) :=
    Filter.isBoundedUnder_of_eventually_ge (a := (-1 : ℝ))
      (eventually_ge_deriv_poissonShannonEntropy (by norm_num))
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (deriv poissonShannonEntropy) := by
    refine Filter.isBoundedUnder_of_eventually_le (a := (1 : ℝ)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam1
    exact (deriv_poissonShannonEntropy_le_inv (by linarith)).trans (inv_le_one_of_one_le₀ hlam1)
  exact ⟨hbdd_ge, hbdd_le.isCoboundedUnder_ge,
    liminf_deriv_poissonShannonEntropy_eq_zero.ge⟩

/-! ### Section 2, Theorem 1: Strict monotonicity of Poisson Shannon entropy -/

/-- For `0 < lam`, `deriv poissonShannonEntropy lam` is strictly positive. -/
theorem deriv_poissonShannonEntropy_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < deriv poissonShannonEntropy lam := by
  by_contra hnot
  push Not at hnot
  have hlt1 : lam < lam + 1 := lt_add_one lam
  have hc : deriv poissonShannonEntropy (lam + 1) < deriv poissonShannonEntropy lam :=
    strictAntiOn_deriv_poissonShannonEntropy hlam (by linarith : (0 : ℝ) < lam + 1) hlt1
  have hc_neg : deriv poissonShannonEntropy (lam + 1) < 0 := hc.trans_le hnot
  have hev := eventually_ge_deriv_poissonShannonEntropy
    (by linarith : deriv poissonShannonEntropy (lam + 1) / 2 < 0)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hev
  let x : ℝ := max (lam + 1) R
  have hx_ge1 : lam + 1 ≤ x := le_max_left _ _
  have hx_geR : R ≤ x := le_max_right _ _
  have hlow : deriv poissonShannonEntropy (lam + 1) / 2 ≤ deriv poissonShannonEntropy x :=
    hR x hx_geR
  have hhigh : deriv poissonShannonEntropy x ≤ deriv poissonShannonEntropy (lam + 1) :=
    strictAntiOn_deriv_poissonShannonEntropy.antitoneOn
      (by linarith : (0 : ℝ) < lam + 1) (by linarith : (0 : ℝ) < x) hx_ge1
  linarith

/-- Section 2, Theorem 1: `poissonShannonEntropy` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_poissonShannonEntropy :
    StrictMonoOn poissonShannonEntropy (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · exact (hasDerivAt_poissonShannonEntropy hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    exact deriv_poissonShannonEntropy_pos hx

/-- Strict monotonicity of `InformationTheory.pmfShannonEntropy (poissonPMF lam)` for
`0 < lam₁ < lam₂`. -/
theorem strictMono_pmfShannonEntropy_poissonPMF {lam₁ lam₂ : ℝ≥0}
    (h1 : 0 < lam₁) (h12 : lam₁ < lam₂) :
    pmfShannonEntropy (poissonPMF lam₁) < pmfShannonEntropy (poissonPMF lam₂) := by
  have h2 : 0 < lam₂ := h1.trans h12
  rw [pmfShannonEntropy_poissonPMF lam₁ h1, pmfShannonEntropy_poissonPMF lam₂ h2]
  exact (ENNReal.ofReal_lt_ofReal_iff (poissonShannonEntropy_pos h2)).mpr
    (strictMonoOn_poissonShannonEntropy h1 h2 h12)

/-- Strict monotonicity of `InformationTheory.shannonEntropy (poissonMeasure lam)` for
`0 < lam₁ < lam₂`. -/
theorem strictMono_shannonEntropy_poissonMeasure {lam₁ lam₂ : ℝ≥0}
    (h1 : 0 < lam₁) (h12 : lam₁ < lam₂) :
    shannonEntropy (poissonMeasure lam₁) < shannonEntropy (poissonMeasure lam₂) := by
  have h2 : 0 < lam₂ := h1.trans h12
  rw [shannonEntropy_poissonMeasure lam₁ h1, shannonEntropy_poissonMeasure lam₂ h2]
  exact (ENNReal.ofReal_lt_ofReal_iff (poissonShannonEntropy_pos h2)).mpr
    (strictMonoOn_poissonShannonEntropy h1 h2 h12)

/-- Concrete non-vacuity witness verifying `poissonShannonEntropy 1 < poissonShannonEntropy 2` and
`InformationTheory.pmfShannonEntropy (poissonPMF 1) <
InformationTheory.pmfShannonEntropy (poissonPMF 2)`. -/
theorem exists_poissonShannon_monotonicity_witness :
    poissonShannonEntropy 1 < poissonShannonEntropy 2 ∧
      pmfShannonEntropy (poissonPMF 1) < pmfShannonEntropy (poissonPMF 2) :=
  ⟨strictMonoOn_poissonShannonEntropy zero_lt_one (by norm_num) (by norm_num),
    strictMono_pmfShannonEntropy_poissonPMF zero_lt_one (by norm_num)⟩

end Papers.arxiv_2403_08805
