module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monse Guedes-Ayala, Pierre-Louis Poirion,
   Lars Schewe, Akiko Takeda, "Sparse Sub-gaussian Random Projections for Semidefinite
   Programming Relaxations", arXiv:2406.14249v1, https://arxiv.org/abs/2406.14249v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Papers.arxiv_2406_14249.Defs
public import Papers.arxiv_2406_14249.FeasibilityLifting
public import Papers.arxiv_2406_14249.MatrixConcentration
public import Papers.arxiv_2406_14249.SparseSubgaussian

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Moments.SubGaussian.Basic

/-!
# Counterexamples to Unrepaired Statements in `arXiv:2406.14249`

Standing-assumption-compliant counterexamples for Items 1–5 and 7 documented in
`README.md#formalization-notes` (with Item 6 in `ErrataDualityCounterexamples.lean`), built
strictly on canonical Mathlib and paper-local carriers (`canonicalSparseProjector`,
`sparseSubgaussianMeasure`, `SdpData`, `DualBounds`, `Matrix.spectralNorm`) and proved in Lean
with standard axioms:

1. **Item 1 (Spectral bound)**: deterministic rank obstruction for `n = 1, k ≥ 2` and Markov `1 / k`
   collapse for `n = k ≥ 5` under the `(1/k) P P^T` scaling.
2. **Item 2 (`k^5 γ^4` exponent and double `1 / √k` scaling)**: Markov collapse under double
   scaling `P = (√k)⁻¹ • canonicalSparseProjector` and Bernoulli column-zeroing event of probability
   `(1/2)^k` refuting `1 - 2 exp(-C ε^2 k^5 γ^4)`.
3. **Item 3 (Missing `√rank` factor in matrix bounds)**: `400 ≤ k, n = k^4` Paley–Zygmund
   counterexample refuting both quadratic-form and Frobenius–nuclear bounds without `√rank`.
4. **Item 4 (Approximate feasibility `k^5` exponent)**: `1 × 1` SDP witness with `w = 1, δ = 1/12`
   whose projected problem is not `(1/2)`-feasible on the `P = 0` event of probability `(1/2)^k`.
5. **Item 5 (Strict positive-definiteness non-preservation)**: deterministic and
   positive-probability (`≥ 1/8` for `2 × 3`) counterexamples showing `congruenceMap P X` need not
   be positive definite even when `X ≻ 0`.
6. **Item 7 (Approximate optimality `k^5` exponent)**: `1 × 1` regularized SDP witness where
   `regPrimalOptVal (S.project 0) B - E = 1 > 0 = regPrimalOptVal S B = S.primalOptVal` on the
   event `P = 0` of probability `(1/2)^k`.

## Main declarations

- `erratum_spectral_bound_rank_n_one`, `erratum_spectral_bound_k_inv`.
- `erratum_jll_double_scaling`, `erratum_subgaussian_k5_exponent`.
- `erratum_quadratic_and_frobenius_nuclear_prob_le`,
  `erratum_quadratic_and_frobenius_nuclear_missing_sqrt_rank`.
- `erratum_approx_feasibility_k5_exponent`.
- `erratum_lemma10_congruence_not_posDef_det`, `erratum_lemma10_congruence_not_posDef_prob`.
- `erratum_thm11_cor2_k5_exponent`.

## Formalization notes

See `README.md#formalization-notes` for full correspondence with
`main.tex`, and `ErrataDualityCounterexamples.lean` for Item 6.
-/

@[expose] public section

namespace Papers.arxiv_2406_14249

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix NNReal unitInterval Matrix.Norms.Frobenius InnerProductSpace

/-! ### Shared Probability, Asymptotic, and Positivity Helpers -/

section Helpers

private lemma isProb_canonical (k n : ℕ) (γ : ℝ) (hk : 0 < k) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    IsProbabilityMeasure (sparseSubgaussianMeasure k n γ) :=
  isProbabilityMeasure_of_isSparseSubgaussianProjector
    (isSparseSubgaussianProjector_canonical (k := k) (n := n) hk hγ0 hγ1)

private lemma subset_zero_event_prob {k n : ℕ} (hk : 0 < k) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (S : Finset (Fin k × Fin n)) :
    ∃ E : Set (SparseSubgaussianSampleSpace k n),
      NullMeasurableSet E (sparseSubgaussianMeasure k n γ) ∧
      (∀ ω ∈ E, ∀ p ∈ S, canonicalSparseProjector k n ω p.1 p.2 = 0) ∧
      (sparseSubgaussianMeasure k n γ).real E = (1 - γ) ^ S.card := by
  let μ := sparseSubgaussianMeasure k n γ
  have := isProb_canonical k n γ hk hγ0 hγ1
  obtain ⟨_, _, _, B, G, q, hq, hPeq, hindep, hB, _⟩ :=
    isSparseSubgaussianProjector_canonical (k := k) (n := n) hk hγ0 hγ1
  let E : Set (SparseSubgaussianSampleSpace k n) := ⋂ p ∈ S, B p.1 p.2 ⁻¹' {0}
  have hE_null : NullMeasurableSet E μ :=
    S.nullMeasurableSet_biInter fun p _ ↦
      (hB p.1 p.2).aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 0)
  refine ⟨E, hE_null, fun ω hω p hp ↦ ?_, ?_⟩
  · have hp0 : B p.1 p.2 ω = 0 := by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using Set.mem_iInter₂.mp hω p hp
    rw [hPeq p.1 p.2 ω, hp0, zero_mul]
  · let T : Finset ((Fin k × Fin n) ⊕ (Fin k × Fin n)) := S.map ⟨Sum.inl, Sum.inl_injective⟩
    let sets : ((Fin k × Fin n) ⊕ (Fin k × Fin n)) → Set ℝ := fun _ ↦ {0}
    have hE_eq : E =
        ⋂ idx ∈ T, Sum.elim (Function.uncurry B) (Function.uncurry G) idx ⁻¹' sets idx := by
      ext ω; simp only [E, T, sets, Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun h idx hidx ↦ ?_, fun h p hp ↦ h (Sum.inl p) (Finset.mem_map.mpr ⟨p, hp, rfl⟩)⟩
      rcases Finset.mem_map.mp hidx with ⟨p, hp, rfl⟩; exact h p hp
    have hmul :=
      hindep.measure_inter_preimage_eq_mul T (sets := sets) fun _ _ ↦ measurableSet_singleton 0
    rw [← hE_eq] at hmul
    have hreal : μ.real E = ∏ idx ∈ T,
        μ.real (Sum.elim (Function.uncurry B) (Function.uncurry G) idx ⁻¹' sets idx) := by
      rw [Measure.real, hmul, ENNReal.toReal_prod]; rfl
    rw [hreal, Finset.prod_map]
    have heach (p : Fin k × Fin n) :
        μ.real (Sum.elim (Function.uncurry B) (Function.uncurry G) (Sum.inl p) ⁻¹'
          sets (Sum.inl p)) = 1 - γ := by
      change μ.real {ω | B p.1 p.2 ω = 0} = 1 - γ
      rw [(hB p.1 p.2).measureReal_eq (p := fun x ↦ x = 0) (by simp),
        bernoulliMeasure_real_apply_of_notMem_of_mem _ (by simp) (by simp) (by simp), hq]
    simp only [Function.Embedding.coeFn_mk, heach, Finset.prod_const]

private lemma col0_zero_event_prob (k : ℕ) :
    ∃ E : Set (SparseSubgaussianSampleSpace k 1),
      (∀ ω ∈ E, canonicalSparseProjector k 1 ω = 0) ∧
      (sparseSubgaussianMeasure k 1 (1 / 2)).real Eᶜ = 1 - (1 / 2 : ℝ) ^ k := by
  by_cases hk : 0 < k
  · have := isProb_canonical k 1 (1 / 2) hk (by norm_num) (by norm_num)
    let S : Finset (Fin k × Fin 1) := Finset.univ.image (fun i : Fin k ↦ (i, 0))
    have hS_card : S.card = k := by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).1, Finset.card_fin]
    obtain ⟨E, hE_null, hE0, hEprob⟩ :=
      subset_zero_event_prob hk (n := 1) (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) S
    refine ⟨E, fun ω hω ↦ ?_, ?_⟩
    · ext i j; fin_cases j
      exact hE0 ω hω (i, 0) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · rw [probReal_compl_eq_one_sub₀ hE_null, hEprob, hS_card]; norm_num
  · obtain rfl : k = 0 := by omega
    exact ⟨Set.univ, fun _ _ ↦ Matrix.ext fun i _ ↦ i.elim0, by
      rw [Set.compl_univ, measureReal_empty]; norm_num⟩

private lemma mat1_norm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  have hsq : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2 = 1 := by
    rw [← frobeniusInner_self_eq_norm_sq, frobeniusInner_def]; simp
  nlinarith [norm_nonneg (1 : Matrix (Fin 1) (Fin 1) ℝ)]

private lemma exists_pow_half_lt_exp_k5 {M c : ℝ} (hM : 0 < M) (hc : 0 < c) :
    ∃ k : ℕ, 1 ≤ k ∧ M * Real.exp (-c * (k : ℝ) ^ 5) < (1 / 2 : ℝ) ^ k := by
  let k : ℕ := max 1 (max (Nat.ceil M) (Nat.ceil (2 / c)))
  have hk1 : 1 ≤ k := le_max_left _ _; have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_M : M ≤ (k : ℝ) :=
    (Nat.le_ceil M).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
  have h2_le_ck : 2 ≤ c * (k : ℝ) := by
    have hk_c : 2 / c ≤ (k : ℝ) :=
      (Nat.le_ceil (2 / c)).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
    linarith [(div_le_iff₀ hc).mp hk_c]
  have hk_le_k4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
  have hlin : M + (k : ℝ) ≤ c * (k : ℝ) ^ 5 :=
    calc M + (k : ℝ) ≤ 2 * (k : ℝ) := by linarith
      _ ≤ (c * (k : ℝ)) * (k : ℝ) ^ 4 := mul_le_mul h2_le_ck hk_le_k4 (by linarith) (by positivity)
      _ = c * (k : ℝ) ^ 5 := by ring
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hs; linarith
  have h2pow : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) :=
    (pow_le_pow_left₀ (by norm_num) hexp1 k).trans_eq (by rw [← Real.exp_nat_mul, mul_one])
  have hmul_lt : M * (2 : ℝ) ^ k < Real.exp (c * (k : ℝ) ^ 5) :=
    ((mul_le_mul_of_nonneg_left h2pow hM.le).trans_lt (mul_lt_mul_of_pos_right
      (by linarith [Real.add_one_le_exp M]) (Real.exp_pos _))).trans_le
      ((Real.exp_add M (k : ℝ)).symm ▸ Real.exp_le_exp.mpr hlin)
  refine ⟨k, hk1, ?_⟩
  rw [show -c * (k : ℝ) ^ 5 = -(c * (k : ℝ) ^ 5) by ring, Real.exp_neg, one_div, inv_pow,
    ← div_eq_mul_inv, ← one_div, div_lt_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  exact hmul_lt

end Helpers

/-! ### Item 1: Spectral Bound (`\label{lemma: sub-gaussian spectral bound}`) -/

section Item1

/-- Deterministic rank obstruction for the unscaled `(1/k) P P^T` spectral-norm bound:
whenever `2 ≤ k` and `n = 1`, for ANY `P : Matrix (Fin k) (Fin 1) ℝ` and any scalar `c : ℝ`,
the rank-`≤ 1` matrix `c • (P * P^T)` has a unit eigenvector of `c • (P * P^T) - 1` with
eigenvalue `-1`, forcing `1 ≤ Matrix.spectralNorm (c • (P * P^T) - 1)`. -/
theorem erratum_spectral_bound_rank_n_one {k : ℕ} (hk : 2 ≤ k)
    (P : Matrix (Fin k) (Fin 1) ℝ) (c : ℝ) :
    1 ≤ Matrix.spectralNorm (c • (P * Pᵀ) - 1) := by
  let i0 : Fin k := ⟨0, by omega⟩; let i1 : Fin k := ⟨1, by omega⟩
  have hne01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let v : Fin k → ℝ :=
    if P i0 0 = 0 then Pi.single i0 1
    else fun i ↦ if i = i0 then P i1 0 else if i = i1 then -P i0 0 else 0
  have hv_ne : v ≠ 0 := by
    by_cases h0 : P i0 0 = 0
    · intro h; have hi := congrFun h i0; simp [v, h0] at hi
    · intro h; have hi := congrFun h i1; simp [v, h0, hne01.symm] at hi
  have hPTv : Pᵀ *ᵥ v = 0 := by
    ext j; fin_cases j; change (∑ i : Fin k, P i 0 * v i) = 0
    by_cases h0 : P i0 0 = 0
    · simp [v, h0, Pi.single_apply]
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩)]
      rw [Finset.sum_eq_zero fun i hi ↦ by
        simp [v, h0, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1,
          (Finset.mem_erase.mp hi).1], add_zero]
      simp [v, h0, hne01.symm]; ring
  have hmv : (c • (P * Pᵀ) - 1) *ᵥ v = -v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hPTv,
      Matrix.mulVec_zero, smul_zero, Matrix.one_mulVec, zero_sub]
  let x : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 v
  have hx_pos : 0 < ‖x‖ :=
    norm_pos_iff.mpr fun h0 ↦ hv_ne (funext fun i ↦ congrFun (congrArg WithLp.ofLp h0) i)
  have hnorm_mv : ‖(c • (P * Pᵀ) - 1).toEuclideanLin x‖ = ‖x‖ := by
    have heq : (c • (P * Pᵀ) - 1).toEuclideanLin x = -x := by
      ext i; change ((c • (P * Pᵀ) - 1) *ᵥ v) i = -v i; rw [hmv, Pi.neg_apply]
    rw [heq, norm_neg]
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (c • (P * Pᵀ) - 1) x
  rw [hnorm_mv] at hle; nlinarith

/-- Empty good-event corollary of `erratum_spectral_bound_rank_n_one` for
`canonicalSparseProjector` when `2 ≤ k`, `n = 1`, and `ε < 1`. -/
theorem erratum_spectral_bound_rank_n_one_empty {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : ε < 1) :
    {ω : SparseSubgaussianSampleSpace k 1 |
      Matrix.spectralNorm ((k : ℝ)⁻¹ •
        (canonicalSparseProjector k 1 ω * (canonicalSparseProjector k 1 ω)ᵀ) - 1) ≤ ε} = ∅ := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  exact lt_of_lt_of_le hε (erratum_spectral_bound_rank_n_one hk (canonicalSparseProjector k 1 ω) _)

/-- Quantitative `n = k` counterexample to the unscaled `(1/k) P P^T` spectral bound:
`E[((1/k) P P^T) 0 0] = 1 / k`, forcing the good event probability to be at most `2 / k` for
`ε = 1 / 2` and `γ = 1 / 2`. -/
theorem erratum_spectral_bound_k_inv_prob_le {k : ℕ} (hk : 5 ≤ k) :
    let μ := sparseSubgaussianMeasure k k (1 / 2)
    let P := canonicalSparseProjector k k
    μ.real {ω | Matrix.spectralNorm ((k : ℝ)⁻¹ • (P ω * (P ω)ᵀ) - 1) ≤ 1 / 2} ≤
      2 / (k : ℝ) := by
  intro μ P; have := isProb_canonical k k (1 / 2) (by omega) (by norm_num) (by norm_num)
  have hk_pos : 0 < k := by omega
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hP := isSparseSubgaussianProjector_canonical (k := k) (n := k) hk_pos
    (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  let i0 : Fin k := ⟨0, hk_pos⟩
  let f : SparseSubgaussianSampleSpace k k → ℝ := fun ω ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, (P ω i0 j) ^ 2
  have hf_nonneg : 0 ≤ᵐ[μ] f := ae_of_all _ fun ω ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hf_int : Integrable f μ :=
    (integrable_finsetSum Finset.univ fun j _ ↦ (hP.integral_entry_sq i0 j).1).const_mul _
  have hf_integral : ∫ ω, f ω ∂μ = (k : ℝ)⁻¹ := by
    simp only [f, integral_const_mul]
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hP.integral_entry_sq i0 j).1,
      show ∑ j : Fin k, ∫ ω, (P ω i0 j) ^ 2 ∂μ = 1 by
        have hent (j : Fin k) : ∫ ω, (P ω i0 j) ^ 2 ∂μ = (k : ℝ)⁻¹ := (hP.integral_entry_sq i0 j).2
        simp_rw [hent]; simp [hk_ne], mul_one]
  have hsub : {ω | Matrix.spectralNorm ((k : ℝ)⁻¹ • (P ω * (P ω)ᵀ) - 1) ≤ 1 / 2} ⊆
      {ω | (1 / 2 : ℝ) ≤ f ω} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    let e0 : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (Pi.single i0 (1 : ℝ))
    have he0_norm : ‖e0‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e0, Pi.single_apply]
    have hinner_eq : ⟪e0, ((k : ℝ)⁻¹ • (P ω * (P ω)ᵀ) - 1).toEuclideanLin e0⟫_ℝ = f ω - 1 := by
      have hcoord : (((k : ℝ)⁻¹ • (P ω * (P ω)ᵀ) - 1).toEuclideanLin e0).ofLp i0 = f ω - 1 := by
        change (((k : ℝ)⁻¹ • (P ω * (P ω)ᵀ) - 1) *ᵥ Pi.single i0 (1 : ℝ)) i0 = f ω - 1
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, f, sq]
      simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, e0, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hcoord
    have hle_spec : |f ω - 1| ≤ Matrix.spectralNorm ((k : ℝ)⁻¹ • (P ω * (P ω)ᵀ) - 1) := by
      have hspec :=
        Matrix.norm_toEuclideanLin_le_spectralNorm ((k : ℝ)⁻¹ • (P ω * (P ω)ᵀ) - 1) e0
      rw [he0_norm, mul_one] at hspec; rw [← hinner_eq]
      exact (abs_real_inner_le_norm e0 _).trans (by rw [he0_norm, one_mul]; exact hspec)
    linarith only [(abs_le.mp (hle_spec.trans hω)).1]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int (1 / 2 : ℝ)
  rw [hf_integral] at hmarkov
  exact (measureReal_mono hsub).trans (by
    have h2 : μ.real {ω | (1 / 2 : ℝ) ≤ f ω} ≤ 2 * (k : ℝ)⁻¹ := by linarith
    simpa [div_eq_mul_inv] using h2)

/-- Asymptotic refutation of the unscaled `(1/k) P P^T` spectral bound for every universal
constant `C > 0` at `n = k`, `γ = 1 / 2`, `ε = 1 / 2`. -/
theorem erratum_spectral_bound_k_inv :
    ∀ C > 0, ∃ k : ℕ, 5 ≤ k ∧
      (sparseSubgaussianMeasure k k (1 / 2)).real
        {ω | Matrix.spectralNorm ((k : ℝ)⁻¹ •
          (canonicalSparseProjector k k ω * (canonicalSparseProjector k k ω)ᵀ) - 1) ≤ 1 / 2} <
        1 - 2 * Real.exp (-((√(1 / 2) * (1 / 2) * (k : ℝ) / C - √(k : ℝ)) ^ 2)) := by
  intro C hC
  let a : ℝ := √(1 / 2) * (1 / 2) / C; have ha_pos : 0 < a := by positivity
  let k : ℕ := max 5 (Nat.ceil ((3 / a) ^ 2)); have hk5 : 5 ≤ k := le_max_left _ _
  have h3_le : 3 ≤ a * √(k : ℝ) := by
    have hk_ceil : (3 / a) ^ 2 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    linarith [(div_le_iff₀ ha_pos).mp (Real.le_sqrt_of_sq_le hk_ceil)]
  have hk1 : (1 : ℝ) ≤ √(k : ℝ) := by rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ k)
  have harg_ge : 2 ≤ a * (k : ℝ) - √(k : ℝ) := by
    have hfact : a * (k : ℝ) - √(k : ℝ) = √(k : ℝ) * (a * √(k : ℝ) - 1) := by
      calc a * (k : ℝ) - √(k : ℝ) = a * (√(k : ℝ) * √(k : ℝ)) - √(k : ℝ) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg k)]
        _ = √(k : ℝ) * (a * √(k : ℝ) - 1) := by ring
    rw [hfact]; nlinarith
  have hsq_ge : 4 ≤ (√(1 / 2) * (1 / 2) * (k : ℝ) / C - √(k : ℝ)) ^ 2 := by
    rw [show √(1 / 2) * (1 / 2) * (k : ℝ) / C - √(k : ℝ) = a * (k : ℝ) - √(k : ℝ) by
      dsimp [a]; ring]; nlinarith
  have hexp_le : Real.exp (-((√(1 / 2) * (1 / 2) * (k : ℝ) / C - √(k : ℝ)) ^ 2)) ≤ 1 / 5 := by
    rw [Real.exp_neg]
    have h5 : (5 : ℝ) ≤ Real.exp ((√(1 / 2) * (1 / 2) * (k : ℝ) / C - √(k : ℝ)) ^ 2) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 5) h5
    linarith [show (5 : ℝ)⁻¹ = 1 / 5 by norm_num]
  have h2k_le : 2 / (k : ℝ) ≤ 2 / 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hk5)
  exact ⟨k, hk5, (erratum_spectral_bound_k_inv_prob_le hk5).trans_lt (by linarith)⟩

end Item1

/-! ### Item 2: Double Scaling & `k^5 γ^4` Exponent (`\label{lemma: jll sub-gaussian}`,
`\label{lemma: squared result}`) -/

section Item2

/-- Markov collapse of the sparse sub-Gaussian Johnson--Lindenstrauss bound under the double
`1 / √k` scaling `P = (√k)⁻¹ • canonicalSparseProjector k n`: `E[‖P *ᵥ e₀‖₂^2] = 1 / k`, so
`‖P *ᵥ e₀‖₂^2 ≥ 1 - ε` has probability at most `(k (1 - ε))⁻¹`. -/
theorem erratum_jll_double_scaling {k n : ℕ} (hk : 0 < k) (hn : 0 < n) {γ ε : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : ε < 1) :
    let μ := sparseSubgaussianMeasure k n γ
    let Q := canonicalSparseProjector k n
    let P := fun ω ↦ (√(k : ℝ))⁻¹ • Q ω
    let x : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
    (∫ ω, ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 ∂μ) = (k : ℝ)⁻¹ ∧
      μ.real {ω | 1 - ε ≤ ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2} ≤ ((k : ℝ) * (1 - ε))⁻¹ := by
  intro μ Q P x; have := isProb_canonical k n γ hk hγ0 hγ1
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hQ := isSparseSubgaussianProjector_canonical (k := k) (n := n) hk hγ0 hγ1
  have hval (ω : SparseSubgaussianSampleSpace k n) :
      ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 = (k : ℝ)⁻¹ * ∑ i : Fin k, (Q ω i ⟨0, hn⟩) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    have hrow (i : Fin k) : ((P ω *ᵥ x) i) ^ 2 = (k : ℝ)⁻¹ * (Q ω i ⟨0, hn⟩) ^ 2 := by
      have hi : (P ω *ᵥ x) i = (√(k : ℝ))⁻¹ * Q ω i ⟨0, hn⟩ := by
        simp [P, x, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [hi, mul_pow, inv_pow, Real.sq_sqrt hk_pos.le]
    simp_rw [hrow, ← Finset.mul_sum]
  have hint_sum : Integrable (fun ω ↦ ∑ i : Fin k, (Q ω i ⟨0, hn⟩) ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hQ.integral_entry_sq i ⟨0, hn⟩).1
  have hint : Integrable (fun ω ↦ ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2) μ := by
    simpa [hval] using hint_sum.const_mul (k : ℝ)⁻¹
  have hmean : (∫ ω, ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2 ∂μ) = (k : ℝ)⁻¹ := by
    simp_rw [hval]; rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      (hQ.integral_entry_sq i ⟨0, hn⟩).1, show ∑ i : Fin k, ∫ ω, (Q ω i ⟨0, hn⟩) ^ 2 ∂μ = 1 by
        have hent (i : Fin k) : ∫ ω, (Q ω i ⟨0, hn⟩) ^ 2 ∂μ = (k : ℝ)⁻¹ :=
          (hQ.integral_entry_sq i ⟨0, hn⟩).2
        simp_rw [hent]; simp [hk_ne], mul_one]
  refine ⟨hmean, ?_⟩
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hint (1 - ε)
  rw [hmean] at hmarkov; rw [← one_div, le_div_iff₀ (mul_pos hk_pos (sub_pos.mpr hε))]
  calc μ.real {ω | 1 - ε ≤ ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2} * ((k : ℝ) * (1 - ε))
      = (k : ℝ) * ((1 - ε) * μ.real {ω | 1 - ε ≤ ‖WithLp.toLp 2 (P ω *ᵥ x)‖ ^ 2}) := by ring
    _ ≤ (k : ℝ) * (k : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hmarkov hk_pos.le
    _ = 1 := mul_inv_cancel₀ hk_ne

/-- Column-zeroing counterexample refuting the `k^5 γ^4` exponent in the sparse sub-Gaussian
vector concentration bounds for every universal constant `C > 0`. -/
theorem erratum_subgaussian_k5_exponent :
    ∀ C > 0, ∃ k : ℕ, 1 ≤ k ∧
      (sparseSubgaussianMeasure k 1 (1 / 2)).real
        {ω | (1 / 2 : ℝ) ≤ ‖WithLp.toLp 2 (canonicalSparseProjector k 1 ω *ᵥ ![1])‖ ^ 2} <
        1 - 2 * Real.exp (-C * (1 / 2 : ℝ) ^ 2 * (k : ℝ) ^ 5 * (1 / 2 : ℝ) ^ 4) := by
  intro C hC
  have hc : 0 < C * (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 4 := by positivity
  obtain ⟨k, hk1, hlt⟩ := exists_pow_half_lt_exp_k5 (by norm_num : (0 : ℝ) < 2) hc
  have := isProb_canonical k 1 (1 / 2) hk1 (by norm_num) (by norm_num)
  obtain ⟨E, hE0, hEprob⟩ := col0_zero_event_prob k
  have hsub :
      {ω | (1 / 2 : ℝ) ≤ ‖WithLp.toLp 2 (canonicalSparseProjector k 1 ω *ᵥ ![1])‖ ^ 2} ⊆ Eᶜ := by
    intro ω hω hmem; simp only [Set.mem_ofPred_eq] at hω
    rw [hE0 ω hmem, Matrix.zero_mulVec, show WithLp.toLp 2 (0 : Fin k → ℝ) = 0 from rfl,
      norm_zero, sq, mul_zero] at hω; linarith
  have hexp_eq : -C * (1 / 2 : ℝ) ^ 2 * (k : ℝ) ^ 5 * (1 / 2 : ℝ) ^ 4 =
      -(C * (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 4) * (k : ℝ) ^ 5 := by ring
  exact ⟨k, hk1, (measureReal_mono hsub).trans_lt (by rw [hEprob, hexp_eq]; linarith)⟩

end Item2

/-! ### Item 3: Missing `√rank` Factor in Matrix Bounds
(`\label{lemma: sub-gaussian quadratic form}`, `\label{lemma: frobenious and nuclear bound}`) -/

section Item3

private lemma measurable_canonical_entry (k n : ℕ) (i : Fin k) (j : Fin n) :
    Measurable (fun ω : SparseSubgaussianSampleSpace k n ↦
      canonicalSparseProjector k n ω i j) :=
  (measurable_pi_apply (Sum.inl (i, j))).mul (measurable_pi_apply (Sum.inr (i, j)))

private lemma indepFun_disjoint {k n : ℕ} (hk : 1 ≤ k) (S T : Finset (Fin k × Fin n))
    (hST : Disjoint S T) (f : (S → ℝ) → ℝ) (g : (T → ℝ) → ℝ)
    (hf : Measurable f) (hg : Measurable g) :
    (fun ω ↦ f fun p ↦ canonicalSparseProjector k n ω p.1.1 p.1.2) ⟂ᵢ[
        sparseSubgaussianMeasure k n (1 / 2)]
      (fun ω ↦ g fun p ↦ canonicalSparseProjector k n ω p.1.1 p.1.2) := by
  have hP := isSparseSubgaussianProjector_canonical (k := k) (n := n) (by omega)
    (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  exact (hP.iIndepFun_entries.indepFun_finset₀ S T hST
    fun p ↦ (measurable_canonical_entry k n p.1 p.2).aemeasurable).comp hf hg

private lemma integrable_and_fourth_moment_le {k n : ℕ} (hk : 1 ≤ k) (i : Fin k) (j : Fin n) :
    let μ := sparseSubgaussianMeasure k n (1 / 2)
    let P := canonicalSparseProjector k n
    Integrable (fun ω ↦ (P ω i j) ^ 4) μ ∧ ∫ ω, (P ω i j) ^ 4 ∂μ ≤ 192 / (k : ℝ) ^ 2 := by
  intro μ P; have := isProb_canonical k n (1 / 2) (by omega) (by norm_num) (by norm_num)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hP := isSparseSubgaussianProjector_canonical (k := k) (n := n) (by omega)
    (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  have hsg := hP.hasSubgaussianMGF_entry i j; let t : ℝ := √(k : ℝ)
  have hpt (x : ℝ) : x ^ 4 ≤ (24 / (k : ℝ) ^ 2) * (Real.exp (t * x) + Real.exp ((-t) * x)) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := t * |x|)
      (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg x)) 5
    have hterm : (t * |x|) ^ 4 / (Nat.factorial 4 : ℝ) ≤
        ∑ r ∈ Finset.range 5, (t * |x|) ^ r / (r.factorial : ℝ) :=
      Finset.single_le_sum (f := fun r : ℕ ↦ (t * |x|) ^ r / (r.factorial : ℝ))
        (fun r _ ↦ by positivity) (by decide : 4 ∈ Finset.range 5)
    have hpow4 : (t * |x|) ^ 4 = (k : ℝ) ^ 2 * x ^ 4 := by
      rw [mul_pow, show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sq_sqrt hk_pos.le,
        show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring
    have hexp_abs : Real.exp (t * |x|) ≤ Real.exp (t * x) + Real.exp ((-t) * x) := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]; linarith [Real.exp_pos ((-t) * x)]
      · rw [abs_of_nonpos hx, show t * -x = (-t) * x by ring]; linarith [Real.exp_pos (t * x)]
    have hle24 := (show (k : ℝ) ^ 2 * x ^ 4 / 24 = (t * |x|) ^ 4 / (Nat.factorial 4 : ℝ) by
      rw [hpow4]; norm_num [Nat.factorial]).le.trans (hterm.trans (hsum.trans hexp_abs))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  let g : SparseSubgaussianSampleSpace k n → ℝ :=
    fun ω ↦ (24 / (k : ℝ) ^ 2) * (Real.exp (t * P ω i j) + Real.exp ((-t) * P ω i j))
  have hg_int : Integrable g μ :=
    ((hsg.integrable_exp_mul t).add (hsg.integrable_exp_mul (-t))).const_mul _
  have hf_int : Integrable (fun ω ↦ (P ω i j) ^ 4) μ :=
    hg_int.mono' ((measurable_canonical_entry k n i j).pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg
          (by rw [show P ω i j ^ 4 = (P ω i j ^ 2) ^ 2 by ring]; exact sq_nonneg _)]
        exact hpt (P ω i j))
  refine ⟨hf_int, (integral_mono hf_int hg_int fun ω ↦ hpt (P ω i j)).trans ?_⟩
  have hmgf (s : ℝ) (hs : s = t ∨ s = -t) : ∫ ω, Real.exp (s * P ω i j) ∂μ ≤ Real.exp 1 := by
    have hs2 : s ^ 2 = k := by
      rcases hs with rfl | rfl <;> [skip; rw [neg_sq]] <;> exact Real.sq_sqrt hk_pos.le
    have harg : ((Real.toNNReal ((k : ℝ) * (1 / 2))⁻¹ : ℝ≥0) : ℝ) * s ^ 2 / 2 = 1 := by
      rw [Real.coe_toNNReal _ (by positivity), hs2]; field_simp [hk_ne]
    exact (hsg.mgf_le s).trans_eq (by rw [harg])
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.add_one_le_exp (-1 / 2 : ℝ)
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg] at h
    have hmul := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ by linarith)
      (Real.exp_pos (1 / 2 : ℝ)).le
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul; linarith
  have hexp1 : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, Real.exp_add]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hg_eq : ∫ ω, g ω ∂μ = (24 / (k : ℝ) ^ 2) *
      ((∫ ω, Real.exp (t * P ω i j) ∂μ) + ∫ ω, Real.exp ((-t) * P ω i j) ∂μ) := by
    simp only [g, integral_const_mul]
    rw [integral_add (hsg.integrable_exp_mul t) (hsg.integrable_exp_mul (-t))]
  have hm1 := (hmgf t (Or.inl rfl)).trans hexp1; have hm2 := (hmgf (-t) (Or.inr rfl)).trans hexp1
  have hsum8 : (∫ ω, Real.exp (t * P ω i j) ∂μ) + ∫ ω, Real.exp ((-t) * P ω i j) ∂μ ≤ 8 := by
    linarith
  rw [hg_eq]; exact (mul_le_mul_of_nonneg_left hsum8 (by positivity)).trans_eq (by ring)

private lemma integrable_and_integral_col_prod_two {k n : ℕ} (hk : 1 ≤ k) (r : Fin n)
    (a b : Fin k) :
    let μ := sparseSubgaussianMeasure k n (1 / 2)
    let P := canonicalSparseProjector k n
    Integrable (fun ω ↦ P ω a r * P ω b r) μ ∧
      ∫ ω, P ω a r * P ω b r ∂μ = if a = b then (k : ℝ)⁻¹ else 0 := by
  intro μ P; have := isProb_canonical k n (1 / 2) (by omega) (by norm_num) (by norm_num)
  have hP := isSparseSubgaussianProjector_canonical (k := k) (n := n) (by omega)
    (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  have hint : Integrable (fun ω ↦ P ω a r * P ω b r) μ :=
    (((hP.integral_entry_sq a r).1.add (hP.integral_entry_sq b r).1).const_mul (1 / 2 : ℝ)).mono'
      ((measurable_canonical_entry k n a r).mul
        (measurable_canonical_entry k n b r)).aestronglyMeasurable (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        change |P ω a r| * |P ω b r| ≤ 1 / 2 * (P ω a r ^ 2 + P ω b r ^ 2)
        nlinarith [sq_nonneg (|P ω a r| - |P ω b r|), sq_abs (P ω a r), sq_abs (P ω b r)])
  refine ⟨hint, ?_⟩
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, ← sq]; exact (hP.integral_entry_sq a r).2
  · simp only [hab, ↓reduceIte]
    have hind : (fun ω ↦ P ω a r) ⟂ᵢ[μ] (fun ω ↦ P ω b r) :=
      hP.iIndepFun_entries.indepFun (i := (a, r)) (j := (b, r)) (fun h ↦ hab (congrArg Prod.fst h))
    rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_canonical_entry k n a r).aestronglyMeasurable
      (measurable_canonical_entry k n b r).aestronglyMeasurable,
      (hP.hasSubgaussianMGF_entry a r).integral_eq_zero,
      (hP.hasSubgaussianMGF_entry b r).integral_eq_zero, mul_zero]

private lemma integrable_col_prod_four {k n : ℕ} (hk : 1 ≤ k) (r : Fin n) (a b c d : Fin k) :
    let μ := sparseSubgaussianMeasure k n (1 / 2)
    let P := canonicalSparseProjector k n
    Integrable (fun ω ↦ P ω a r * P ω b r * P ω c r * P ω d r) μ := by
  intro μ P; have := isProb_canonical k n (1 / 2) (by omega) (by norm_num) (by norm_num)
  have hg : Integrable (fun ω ↦ (1 / 4 : ℝ) *
      ((P ω a r) ^ 4 + (P ω b r) ^ 4 + (P ω c r) ^ 4 + (P ω d r) ^ 4)) μ :=
    ((((integrable_and_fourth_moment_le (k := k) (n := n) hk a r).1.add
      (integrable_and_fourth_moment_le (k := k) (n := n) hk b r).1).add
      (integrable_and_fourth_moment_le (k := k) (n := n) hk c r).1).add
      (integrable_and_fourth_moment_le (k := k) (n := n) hk d r).1).const_mul _
  refine hg.mono' ((((measurable_canonical_entry k n a r).mul
    (measurable_canonical_entry k n b r)).mul (measurable_canonical_entry k n c r)).mul
    (measurable_canonical_entry k n d r)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, show P ω a r * P ω b r * P ω c r * P ω d r =
    (P ω a r * P ω b r) * (P ω c r * P ω d r) by ring, abs_mul]
  nlinarith [sq_nonneg (|P ω a r * P ω b r| - |P ω c r * P ω d r|),
    sq_abs (P ω a r * P ω b r), sq_abs (P ω c r * P ω d r),
    sq_nonneg (P ω a r ^ 2 - P ω b r ^ 2), sq_nonneg (P ω c r ^ 2 - P ω d r ^ 2)]

private lemma integral_col_sq_prod_sq_le {k n : ℕ} (hk : 1 ≤ k) (r : Fin n) (a c : Fin k) :
    let μ := sparseSubgaussianMeasure k n (1 / 2)
    let P := canonicalSparseProjector k n
    ∫ ω, P ω a r ^ 2 * P ω c r ^ 2 ∂μ ≤
      if a = c then 192 / (k : ℝ) ^ 2 else (k : ℝ)⁻¹ ^ 2 := by
  intro μ P
  have := isProb_canonical k n (1 / 2) (by omega) (by norm_num) (by norm_num)
  have hP := isSparseSubgaussianProjector_canonical (k := k) (n := n) (by omega)
    (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  by_cases hac : a = c
  · subst hac; simp only [↓reduceIte]
    rw [show (fun ω ↦ P ω a r ^ 2 * P ω a r ^ 2) = fun ω ↦ P ω a r ^ 4 from funext fun _ ↦ by ring]
    exact (integrable_and_fourth_moment_le (k := k) (n := n) hk a r).2
  · simp only [hac, ↓reduceIte]
    have hne : (a, r) ≠ (c, r) := fun h ↦ hac (congrArg Prod.fst h)
    have hind : (fun ω ↦ P ω a r ^ 2) ⟂ᵢ[μ] (fun ω ↦ P ω c r ^ 2) :=
      (hP.iIndepFun_entries.indepFun hne).comp
        (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    rw [hind.integral_fun_mul_eq_mul_integral
      ((measurable_canonical_entry k n a r).pow_const 2).aestronglyMeasurable
      ((measurable_canonical_entry k n c r).pow_const 2).aestronglyMeasurable,
      (hP.integral_entry_sq a r).2, (hP.integral_entry_sq c r).2, sq]

private def erratumQuadOffDiag {k n : ℕ} [NeZero n] (P : Matrix (Fin k) (Fin n) ℝ) : ℝ :=
  ∑ j : Fin n, if j = 0 then 0 else (∑ i : Fin k, P i 0 * P i j) ^ 2

private lemma measurable_erratumQuadOffDiag {k n : ℕ} [NeZero n] :
    Measurable (fun ω : SparseSubgaussianSampleSpace k n ↦
      erratumQuadOffDiag (canonicalSparseProjector k n ω)) := by
  refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
  by_cases hj : j = 0 <;> [simp [hj]; simp only [hj, ↓reduceIte]]
  exact (Finset.measurable_fun_sum Finset.univ fun i _ ↦
    (measurable_canonical_entry k n i 0).mul (measurable_canonical_entry k n i j)).pow_const 2

private lemma erratumQuadOffDiag_mean {k n : ℕ} [NeZero n] (hk : 1 ≤ k) :
    let μ := sparseSubgaussianMeasure k n (1 / 2)
    let P := canonicalSparseProjector k n
    Integrable (fun ω ↦ erratumQuadOffDiag (P ω)) μ ∧
      ∫ ω, erratumQuadOffDiag (P ω) ∂μ = ((n : ℝ) - 1) / (k : ℝ) := by
  intro μ P; have := isProb_canonical k n (1 / 2) (by omega) (by norm_num) (by norm_num)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm (j : Fin n) (hj : j ≠ 0) (a b : Fin k) :
      Integrable (fun ω ↦ (P ω a 0 * P ω b 0) * (P ω a j * P ω b j)) μ ∧
        ∫ ω, (P ω a 0 * P ω b 0) * (P ω a j * P ω b j) ∂μ = if a = b then (k : ℝ)⁻¹ ^ 2 else 0 := by
    let S₁ : Finset (Fin k × Fin n) := {(a, 0), (b, 0)}
    let S₂ : Finset (Fin k × Fin n) := {(a, j), (b, j)}
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hp1
      simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;> exact hj (congrArg Prod.snd h).symm
    have hind := indepFun_disjoint hk S₁ S₂ hdisj
      (fun x : S₁ → ℝ ↦ x ⟨(a, 0), by simp [S₁]⟩ * x ⟨(b, 0), by simp [S₁]⟩)
      (fun y : S₂ → ℝ ↦ y ⟨(a, j), by simp [S₂]⟩ * y ⟨(b, j), by simp [S₂]⟩)
      (by fun_prop) (by fun_prop)
    have h0 := integrable_and_integral_col_prod_two (n := n) hk 0 a b
    have hj_m := integrable_and_integral_col_prod_two (n := n) hk j a b
    refine ⟨hind.integrable_mul h0.1 hj_m.1, ?_⟩
    rw [hind.integral_fun_mul_eq_mul_integral
      ((measurable_canonical_entry k n a 0).mul
        (measurable_canonical_entry k n b 0)).aestronglyMeasurable
      ((measurable_canonical_entry k n a j).mul
        (measurable_canonical_entry k n b j)).aestronglyMeasurable, h0.2, hj_m.2]
    split_ifs <;> ring
  have hexp (j : Fin n) (ω : SparseSubgaussianSampleSpace k n) :
      (∑ i : Fin k, P ω i 0 * P ω i j) ^ 2 =
        ∑ a : Fin k, ∑ b : Fin k, (P ω a 0 * P ω b 0) * (P ω a j * P ω b j) := by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  have hcol_int (j : Fin n) :
      Integrable (fun ω ↦ if j = 0 then 0 else (∑ i : Fin k, P ω i 0 * P ω i j) ^ 2) μ := by
    by_cases hj : j = 0 <;> [simp [hj]; simp only [hj, ↓reduceIte, hexp j]]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hterm j hj a b).1
  refine ⟨integrable_finsetSum Finset.univ fun j _ ↦ hcol_int j, ?_⟩
  dsimp only [erratumQuadOffDiag]; rw [integral_finsetSum Finset.univ fun j _ ↦ hcol_int j]
  have hcol_val (j : Fin n) :
      (∫ ω, (if j = 0 then 0 else (∑ i : Fin k, P ω i 0 * P ω i j) ^ 2) ∂μ) =
        if j = 0 then 0 else (k : ℝ)⁻¹ := by
    by_cases hj : j = 0 <;> [simp [hj]; simp only [hj, ↓reduceIte, hexp j]]
    rw [integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hterm j hj a b).1]
    have hinner (a : Fin k) :
        (∫ ω, ∑ b : Fin k, (P ω a 0 * P ω b 0) * (P ω a j * P ω b j) ∂μ) = (k : ℝ)⁻¹ ^ 2 := by
      rw [integral_finsetSum Finset.univ fun b _ ↦ (hterm j hj a b).1]
      simp_rw [fun b ↦ (hterm j hj a b).2]; simp
    simp_rw [hinner]; simp [hk_ne, sq]
  simp_rw [hcol_val, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
  simp only [↓reduceIte, zero_add]
  have h1 : (∑ j ∈ Finset.univ.erase (0 : Fin n), if j = 0 then (0 : ℝ) else (k : ℝ)⁻¹) =
      ∑ _ ∈ Finset.univ.erase (0 : Fin n), (k : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
  rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
    nsmul_eq_mul, Nat.cast_sub (NeZero.pos n), Nat.cast_one, div_eq_mul_inv]

private lemma erratumQuadOffDiag_diag_le {k n : ℕ} [NeZero n] (hk : 1 ≤ k) (j : Fin n)
    (hj : j ≠ 0) :
    let μ := sparseSubgaussianMeasure k n (1 / 2)
    let P := canonicalSparseProjector k n
    Integrable (fun ω ↦ (∑ i : Fin k, P ω i 0 * P ω i j) ^ 4) μ ∧
      ∫ ω, (∑ i : Fin k, P ω i 0 * P ω i j) ^ 4 ∂μ ≤ 36864 := by
  intro μ P; have := isProb_canonical k n (1 / 2) (by omega) (by norm_num) (by norm_num)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let U : Fin n → SparseSubgaussianSampleSpace k n → ℝ :=
    fun r ω ↦ (k : ℝ) * ∑ i : Fin k, P ω i r ^ 4
  have hU_int (r : Fin n) : Integrable (U r) μ ∧ ∫ ω, U r ω ∂μ ≤ 192 := by
    refine ⟨(integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_and_fourth_moment_le hk i r).1).const_mul _, ?_⟩
    simp only [U, integral_const_mul]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (integrable_and_fourth_moment_le hk i r).1]
    have hsum_le : (∑ i : Fin k, ∫ ω, P ω i r ^ 4 ∂μ) ≤ (k : ℝ) * (192 / (k : ℝ) ^ 2) :=
      (Finset.sum_le_sum fun i _ ↦ (integrable_and_fourth_moment_le hk i r).2).trans_eq (by simp)
    calc (k : ℝ) * ∑ i : Fin k, ∫ ω, P ω i r ^ 4 ∂μ
        ≤ (k : ℝ) * ((k : ℝ) * (192 / (k : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hsum_le hk_pos.le
      _ = 192 := by field_simp [hk_pos.ne']
  let S₀ : Finset (Fin k × Fin n) := Finset.univ.image (fun i ↦ (i, 0))
  let Sⱼ : Finset (Fin k × Fin n) := Finset.univ.image (fun i ↦ (i, j))
  have hdisj : Disjoint S₀ Sⱼ := by
    rw [Finset.disjoint_left]; intro p hp0 hpj
    simp only [S₀, Sⱼ, Finset.mem_image, Finset.mem_univ, true_and] at hp0 hpj
    rcases hp0 with ⟨a, rfl⟩; rcases hpj with ⟨b, hb⟩; exact hj (congrArg Prod.snd hb)
  have hindU : U 0 ⟂ᵢ[μ] U j := indepFun_disjoint hk S₀ Sⱼ hdisj
    (fun x : S₀ → ℝ ↦ (k : ℝ) * ∑ i : Fin k,
      x ⟨(i, 0), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ ^ 4)
    (fun x : Sⱼ → ℝ ↦ (k : ℝ) * ∑ i : Fin k,
      x ⟨(i, j), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ ^ 4)
    (by fun_prop) (by fun_prop)
  have hU0j_int := hindU.integrable_mul (hU_int 0).1 (hU_int j).1
  have hpt (ω : SparseSubgaussianSampleSpace k n) :
      (∑ i : Fin k, P ω i 0 * P ω i j) ^ 4 ≤ U 0 ω * U j ω := by
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ P ω i 0) (fun i ↦ P ω i j)
    have hcs2 (r : Fin n) : (∑ i : Fin k, P ω i r ^ 2) ^ 2 ≤ U r ω := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin k ↦ (1 : ℝ))
        (fun i ↦ P ω i r ^ 2)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
        ← pow_mul] at h; exact h
    calc (∑ i : Fin k, P ω i 0 * P ω i j) ^ 4
        = ((∑ i : Fin k, P ω i 0 * P ω i j) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ i : Fin k, P ω i 0 ^ 2) * (∑ i : Fin k, P ω i j ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ = (∑ i : Fin k, P ω i 0 ^ 2) ^ 2 * (∑ i : Fin k, P ω i j ^ 2) ^ 2 := by ring
      _ ≤ U 0 ω * U j ω := mul_le_mul (hcs2 0) (hcs2 j) (sq_nonneg _) (mul_nonneg hk_pos.le
          (Finset.sum_nonneg fun _ _ ↦ by
            rw [show P ω _ 0 ^ 4 = (P ω _ 0 ^ 2) ^ 2 by ring]; exact sq_nonneg _))
  have hZ4_int : Integrable (fun ω ↦ (∑ i : Fin k, P ω i 0 * P ω i j) ^ 4) μ :=
    hU0j_int.mono' ((Finset.measurable_fun_sum Finset.univ fun i _ ↦
      (measurable_canonical_entry k n i 0).mul
        (measurable_canonical_entry k n i j)).pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (by rw [show _ ^ 4 = (_ ^ 2) ^ 2 by ring]; exact sq_nonneg _)]
        exact hpt ω)
  refine ⟨hZ4_int, (integral_mono hZ4_int hU0j_int hpt).trans ?_⟩
  have hmU (r : Fin n) : Measurable (U r) :=
    (Finset.measurable_fun_sum Finset.univ fun i _ ↦
      (measurable_canonical_entry k n i r).pow_const 4).const_mul _
  change ∫ ω, U 0 ω * U j ω ∂μ ≤ 36864
  rw [hindU.integral_fun_mul_eq_mul_integral
    (hmU 0).aestronglyMeasurable (hmU j).aestronglyMeasurable]
  have hU_nn (r : Fin n) : 0 ≤ ∫ ω, U r ω ∂μ := integral_nonneg fun ω ↦ mul_nonneg hk_pos.le
    (Finset.sum_nonneg fun _ _ ↦ by rw [show _ ^ 4 = (_ ^ 2) ^ 2 by ring]; exact sq_nonneg _)
  nlinarith [(hU_int 0).2, (hU_int j).2, hU_nn 0, hU_nn j]

private lemma erratumQuadOffDiag_off_le {k n : ℕ} [NeZero n] (hk : 400 ≤ k) (j₁ j₂ : Fin n)
    (hj1 : j₁ ≠ 0) (hj2 : j₂ ≠ 0) (hj12 : j₁ ≠ j₂) :
    let μ := sparseSubgaussianMeasure k n (1 / 2)
    let P := canonicalSparseProjector k n
    Integrable (fun ω ↦ (∑ i : Fin k, P ω i 0 * P ω i j₁) ^ 2 *
        (∑ i : Fin k, P ω i 0 * P ω i j₂) ^ 2) μ ∧
      ∫ ω, (∑ i : Fin k, P ω i 0 * P ω i j₁) ^ 2 *
          (∑ i : Fin k, P ω i 0 * P ω i j₂) ^ 2 ∂μ ≤ (7 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2 := by
  intro μ P; have := isProb_canonical k n (1 / 2) (by omega) (by norm_num) (by norm_num)
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let term : Fin k → Fin k → Fin k → Fin k → SparseSubgaussianSampleSpace k n → ℝ :=
    fun a b c d ω ↦
      (P ω a 0 * P ω b 0 * P ω c 0 * P ω d 0) * (P ω a j₁ * P ω b j₁) * (P ω c j₂ * P ω d j₂)
  have hexp (ω : SparseSubgaussianSampleSpace k n) :
      (∑ i : Fin k, P ω i 0 * P ω i j₁) ^ 2 * (∑ i : Fin k, P ω i 0 * P ω i j₂) ^ 2 =
        ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ d : Fin k, term a b c d ω := by
    have hsq (j : Fin n) : (∑ i : Fin k, P ω i 0 * P ω i j) ^ 2 =
        ∑ a : Fin k, ∑ b : Fin k, P ω a 0 * P ω b 0 * (P ω a j * P ω b j) := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsq j₁, hsq j₂, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by dsimp [term]; ring
  have hterm (a b c d : Fin k) : Integrable (term a b c d) μ ∧ ∫ ω, term a b c d ω ∂μ =
      (∫ ω, P ω a 0 * P ω b 0 * P ω c 0 * P ω d 0 ∂μ) *
        (if a = b then (k : ℝ)⁻¹ else 0) * (if c = d then (k : ℝ)⁻¹ else 0) := by
    let S₀ : Finset (Fin k × Fin n) := {(a, 0), (b, 0), (c, 0), (d, 0)}
    let S₁ : Finset (Fin k × Fin n) := {(a, j₁), (b, j₁)}
    let S₂ : Finset (Fin k × Fin n) := {(c, j₂), (d, j₂)}
    have hdisj12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at h1
      simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> exact hj12 (congrArg Prod.snd h)
    have hdisj0 : Disjoint S₀ (S₁ ∪ S₂) := by
      rw [Finset.disjoint_left]; intro p h0 h12
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at h0
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_insert, Finset.mem_singleton] at h12
      rcases h0 with rfl | rfl | rfl | rfl <;> rcases h12 with (h | h) | (h | h) <;>
        first | exact hj1 (congrArg Prod.snd h).symm | exact hj2 (congrArg Prod.snd h).symm
    have hind12 := indepFun_disjoint hk1 S₁ S₂ hdisj12
      (fun x : S₁ → ℝ ↦ x ⟨(a, j₁), by simp [S₁]⟩ * x ⟨(b, j₁), by simp [S₁]⟩)
      (fun y : S₂ → ℝ ↦ y ⟨(c, j₂), by simp [S₂]⟩ * y ⟨(d, j₂), by simp [S₂]⟩)
      (by fun_prop) (by fun_prop)
    have hind0 := indepFun_disjoint hk1 S₀ (S₁ ∪ S₂) hdisj0
      (fun x : S₀ → ℝ ↦ x ⟨(a, 0), by simp [S₀]⟩ * x ⟨(b, 0), by simp [S₀]⟩ *
        x ⟨(c, 0), by simp [S₀]⟩ * x ⟨(d, 0), by simp [S₀]⟩)
      (fun y : (S₁ ∪ S₂ : Finset (Fin k × Fin n)) → ℝ ↦
        y ⟨(a, j₁), by simp [S₁]⟩ * y ⟨(b, j₁), by simp [S₁]⟩ *
          (y ⟨(c, j₂), by simp [S₂]⟩ * y ⟨(d, j₂), by simp [S₂]⟩))
      (by fun_prop) (by fun_prop)
    have hi0 := integrable_col_prod_four (n := n) hk1 0 a b c d
    have hi1 := integrable_and_integral_col_prod_two hk1 j₁ a b
    have hi2 := integrable_and_integral_col_prod_two hk1 j₂ c d
    have hmul_eq : (fun ω ↦ (P ω a 0 * P ω b 0 * P ω c 0 * P ω d 0) *
        ((P ω a j₁ * P ω b j₁) * (P ω c j₂ * P ω d j₂))) = term a b c d :=
      funext fun ω ↦ by dsimp [term]; ring
    refine ⟨hmul_eq ▸ hind0.integrable_mul hi0 (hind12.integrable_mul hi1.1 hi2.1), ?_⟩
    have hm0 : AEStronglyMeasurable (fun ω ↦ P ω a 0 * P ω b 0 * P ω c 0 * P ω d 0) μ :=
      ((((measurable_canonical_entry k n a 0).mul (measurable_canonical_entry k n b 0)).mul
        (measurable_canonical_entry k n c 0)).mul
        (measurable_canonical_entry k n d 0)).aestronglyMeasurable
    have hm1 : AEStronglyMeasurable (fun ω ↦ P ω a j₁ * P ω b j₁) μ :=
      ((measurable_canonical_entry k n a j₁).mul
        (measurable_canonical_entry k n b j₁)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun ω ↦ P ω c j₂ * P ω d j₂) μ :=
      ((measurable_canonical_entry k n c j₂).mul
        (measurable_canonical_entry k n d j₂)).aestronglyMeasurable
    rw [← hmul_eq, hind0.integral_fun_mul_eq_mul_integral hm0 (hm1.mul hm2),
      hind12.integral_fun_mul_eq_mul_integral hm1 hm2, hi1.2, hi2.2, mul_assoc]
  simp_rw [hexp]
  have hint_all : Integrable (fun ω ↦ ∑ a, ∑ b, ∑ c, ∑ d, term a b c d ω) μ :=
    integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun c _ ↦
        integrable_finsetSum Finset.univ fun d _ ↦ (hterm a b c d).1
  refine ⟨hint_all, ?_⟩
  have hreord : (∫ ω, ∑ a, ∑ b, ∑ c, ∑ d, term a b c d ω ∂μ) =
      ∑ a : Fin k, ∑ c : Fin k, ∑ b : Fin k, ∑ d : Fin k, ∫ ω, term a b c d ω ∂μ := by
    rw [integral_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun c _ ↦
        integrable_finsetSum Finset.univ fun d _ ↦ (hterm a b c d).1]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun b _ ↦ integrable_finsetSum Finset.univ fun c _ ↦
      integrable_finsetSum Finset.univ fun d _ ↦ (hterm a b c d).1]
    simp_rw [fun b ↦ integral_finsetSum Finset.univ fun c _ ↦
      integrable_finsetSum Finset.univ fun d _ ↦ (hterm a b c d).1,
      fun b c ↦ integral_finsetSum Finset.univ fun d _ ↦ (hterm a b c d).1]
    rw [Finset.sum_comm]
  rw [hreord]
  have h_ac (a c : Fin k) : (∑ b : Fin k, ∑ d : Fin k, ∫ ω, term a b c d ω ∂μ) ≤
      (k : ℝ)⁻¹ ^ 2 * (if a = c then 192 / (k : ℝ) ^ 2 else (k : ℝ)⁻¹ ^ 2) := by
    simp_rw [fun b d ↦ (hterm a b c d).2]
    rw [show (∑ b : Fin k, ∑ d : Fin k, (∫ ω, P ω a 0 * P ω b 0 * P ω c 0 * P ω d 0 ∂μ) *
          (if a = b then (k : ℝ)⁻¹ else 0) * (if c = d then (k : ℝ)⁻¹ else 0)) =
        (k : ℝ)⁻¹ ^ 2 * ∫ ω, P ω a 0 ^ 2 * P ω c 0 ^ 2 ∂μ by
      simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [show (fun ω ↦ P ω a 0 * P ω a 0 * P ω c 0 * P ω c 0) = fun ω ↦ P ω a 0 ^ 2 * P ω c 0 ^ 2
        from funext fun _ ↦ by ring]; ring]
    exact mul_le_mul_of_nonneg_left (integral_col_sq_prod_sq_le hk1 0 a c) (by positivity)
  have hsum_ac : (∑ a : Fin k, ∑ c : Fin k, ∑ b : Fin k, ∑ d : Fin k, ∫ ω, term a b c d ω ∂μ) ≤
      (k : ℝ)⁻¹ ^ 2 *
        ∑ a : Fin k, ∑ c : Fin k, (if a = c then 192 / (k : ℝ) ^ 2 else (k : ℝ)⁻¹ ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ ↦ h_ac a c
  have hsum_eval :
      (∑ a : Fin k, ∑ c : Fin k, (if a = c then 192 / (k : ℝ) ^ 2 else (k : ℝ)⁻¹ ^ 2)) ≤ 7 / 4 := by
    have h1 : (∑ a : Fin k, ∑ c : Fin k, (if a = c then 192 / (k : ℝ) ^ 2 else (k : ℝ)⁻¹ ^ 2)) ≤
        ∑ a : Fin k, ∑ c : Fin k, ((if a = c then 192 / (k : ℝ) ^ 2 else 0) + (k : ℝ)⁻¹ ^ 2) :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ by
        split_ifs <;> [exact le_add_of_nonneg_right (by positivity);
          exact le_add_of_nonneg_left (by positivity)]
    have h2 : (∑ a : Fin k, ∑ c : Fin k,
          ((if a = c then 192 / (k : ℝ) ^ 2 else 0) + (k : ℝ)⁻¹ ^ 2)) = 192 / (k : ℝ) + 1 := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hk_ne]
    have hk400 : (400 : ℝ) ≤ k := by exact_mod_cast hk
    exact h1.trans (h2.le.trans (by rw [div_add_one hk_ne, div_le_iff₀ hk_pos]; linarith))
  have h74 := mul_le_mul_of_nonneg_left hsum_eval (by positivity : 0 ≤ (k : ℝ)⁻¹ ^ 2)
  exact hsum_ac.trans (by linarith)

private lemma erratumQuadOffDiag_second_moment_le {k n : ℕ} [NeZero n] (hk : 400 ≤ k)
    (hn : n = k ^ 4) :
    let μ := sparseSubgaussianMeasure k n (1 / 2)
    let P := canonicalSparseProjector k n
    Integrable (fun ω ↦ erratumQuadOffDiag (P ω) ^ 2) μ ∧
      ∫ ω, erratumQuadOffDiag (P ω) ^ 2 ∂μ ≤ 2 * (((n : ℝ) - 1) / (k : ℝ)) ^ 2 := by
  intro μ P
  have := isProb_canonical k n (1 / 2) (by omega) (by norm_num) (by norm_num)
  let Z : Fin n → SparseSubgaussianSampleSpace k n → ℝ :=
    fun j ω ↦ if j = 0 then 0 else (∑ i : Fin k, P ω i 0 * P ω i j) ^ 2
  have hexp_sq (ω : SparseSubgaussianSampleSpace k n) :
      erratumQuadOffDiag (P ω) ^ 2 = ∑ j₁ : Fin n, ∑ j₂ : Fin n, Z j₁ ω * Z j₂ ω := by
    dsimp [erratumQuadOffDiag, Z]; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.mul_sum _ _ _
  have hpair (j₁ j₂ : Fin n) :
      Integrable (fun ω ↦ Z j₁ ω * Z j₂ ω) μ ∧
        ∫ ω, Z j₁ ω * Z j₂ ω ∂μ ≤
          (if j₁ = 0 ∨ j₂ = 0 then 0 else
            (7 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2 + if j₁ = j₂ then 36864 else 0) := by
    by_cases h0 : j₁ = 0 ∨ j₂ = 0
    · have hzero : (fun ω ↦ Z j₁ ω * Z j₂ ω) = 0 := by ext ω; rcases h0 with rfl | rfl <;> simp [Z]
      simp [h0, hzero]
    · push Not at h0; simp only [h0.1, h0.2, ↓reduceIte, or_self]
      by_cases hj12 : j₁ = j₂
      · subst hj12
        have hd := erratumQuadOffDiag_diag_le (k := k) (n := n) (by omega) j₁ h0.1
        rw [show (fun ω ↦ Z j₁ ω * Z j₁ ω) = fun ω ↦ (∑ i : Fin k, P ω i 0 * P ω i j₁) ^ 4 from
          funext fun ω ↦ by simp only [Z, h0.1, ↓reduceIte]; ring]
        exact ⟨hd.1, hd.2.trans (by
          simp only [↓reduceIte]
          linarith [show (0 : ℝ) ≤ (7 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2 by positivity])⟩
      · have ho := erratumQuadOffDiag_off_le hk j₁ j₂ h0.1 h0.2 hj12
        rw [show (fun ω ↦ Z j₁ ω * Z j₂ ω) = fun ω ↦ (∑ i : Fin k, P ω i 0 * P ω i j₁) ^ 2 *
            (∑ i : Fin k, P ω i 0 * P ω i j₂) ^ 2 from
          funext fun ω ↦ by simp only [Z, h0.1, h0.2, ↓reduceIte]]
        exact ⟨ho.1, by simp only [hj12, ↓reduceIte, add_zero]; exact ho.2⟩
  have hsq_int : Integrable (fun ω ↦ erratumQuadOffDiag (P ω) ^ 2) μ := by
    simp_rw [hexp_sq]; exact integrable_finsetSum Finset.univ fun j₁ _ ↦
      integrable_finsetSum Finset.univ fun j₂ _ ↦ (hpair j₁ j₂).1
  refine ⟨hsq_int, ?_⟩; simp_rw [hexp_sq]
  rw [integral_finsetSum Finset.univ fun j₁ _ ↦
    integrable_finsetSum Finset.univ fun j₂ _ ↦ (hpair j₁ j₂).1,
    Finset.sum_congr rfl fun j₁ _ ↦ integral_finsetSum Finset.univ fun j₂ _ ↦ (hpair j₁ j₂).1]
  have hsum1 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, ∫ ω, Z j₁ ω * Z j₂ ω ∂μ) ≤
      ∑ j₁ : Fin n, ∑ j₂ : Fin n, (if j₁ = 0 ∨ j₂ = 0 then 0 else
        (7 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2 + if j₁ = j₂ then 36864 else 0) :=
    Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ _ ↦ (hpair j₁ j₂).2
  have hcard_nz : (∑ j : Fin n, if j = 0 then (0 : ℝ) else 1) = (n : ℝ) - 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
    simp only [↓reduceIte, zero_add]
    have h1 : (∑ j ∈ Finset.univ.erase (0 : Fin n), if j = 0 then (0 : ℝ) else (1 : ℝ)) =
        ∑ _ ∈ Finset.univ.erase (0 : Fin n), (1 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_sub (NeZero.pos n), Nat.cast_one]
  have hsplit : (∑ j₁ : Fin n, ∑ j₂ : Fin n, (if j₁ = 0 ∨ j₂ = 0 then 0 else
        (7 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2 + if j₁ = j₂ then 36864 else 0)) =
      ((n : ℝ) - 1) ^ 2 * ((7 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2) + ((n : ℝ) - 1) * 36864 := by
    have hin (j₁ j₂ : Fin n) :
        (if j₁ = 0 ∨ j₂ = 0 then (0 : ℝ) else
            (7 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2 + if j₁ = j₂ then 36864 else 0) =
          (if j₁ = 0 then 0 else 1) * (if j₂ = 0 then 0 else 1) * ((7 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2) +
          (if j₁ = 0 then 0 else 1) * (if j₁ = j₂ then 36864 else 0) := by
      by_cases h1 : j₁ = 0 <;> by_cases h2 : j₂ = 0 <;> simp [h1, h2]
    simp_rw [hin, Finset.sum_add_distrib]
    have hp1 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, (if j₁ = 0 then 0 else 1) *
          (if j₂ = 0 then 0 else 1) * ((7 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2)) =
        ((n : ℝ) - 1) ^ 2 * ((7 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2) := by
      have hi1 (j₁ : Fin n) : (∑ j₂ : Fin n, (if j₁ = 0 then 0 else 1) *
            (if j₂ = 0 then 0 else 1) * ((7 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2)) =
          (if j₁ = 0 then 0 else 1) * ((n : ℝ) - 1) * ((7 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2) := by
        simp_rw [mul_assoc, ← Finset.mul_sum]; rw [← Finset.sum_mul, hcard_nz]
      simp_rw [hi1]; rw [← Finset.sum_mul, ← Finset.sum_mul, hcard_nz]; ring
    have hp2 : (∑ j₁ : Fin n, ∑ j₂ : Fin n, (if j₁ = 0 then 0 else 1) *
          (if j₁ = j₂ then 36864 else 0)) = ((n : ℝ) - 1) * 36864 := by
      have hi (j₁ : Fin n) : (∑ j₂ : Fin n, (if j₁ = 0 then 0 else 1) *
            (if j₁ = j₂ then 36864 else 0)) = (if j₁ = 0 then (0 : ℝ) else 1) * 36864 := by
        rw [← Finset.mul_sum, Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_congr rfl fun j₁ _ ↦ hi j₁, ← Finset.sum_mul, hcard_nz]
    rw [hp1, hp2]
  have hk_r : (400 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_eq : (n : ℝ) = (k : ℝ) ^ 4 := by subst hn; norm_cast
  have h147 : 147456 * (k : ℝ) ^ 2 ≤ (n : ℝ) - 1 := by
    rw [hn_eq]; nlinarith [sq_nonneg ((k : ℝ) - 400), sq_nonneg ((k : ℝ) ^ 2 - 160000)]
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hn_nn : 0 ≤ (n : ℝ) - 1 := by linarith [show (0 : ℝ) ≤ 147456 * (k : ℝ) ^ 2 by positivity]
  have hdiag_bd : ((n : ℝ) - 1) * 36864 ≤ ((n : ℝ) - 1) ^ 2 * ((1 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2) := by
    calc ((n : ℝ) - 1) * 36864
        = ((n : ℝ) - 1) * (147456 * (k : ℝ) ^ 2) * ((1 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2) := by
          field_simp [hk_ne]; ring
      _ ≤ ((n : ℝ) - 1) * ((n : ℝ) - 1) * ((1 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2) := by gcongr
      _ = ((n : ℝ) - 1) ^ 2 * ((1 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2) := by ring
  exact hsum1.trans (hsplit.le.trans (by
    linarith [show ((n : ℝ) - 1) ^ 2 * ((7 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2) +
        ((n : ℝ) - 1) ^ 2 * ((1 / 4 : ℝ) * (k : ℝ)⁻¹ ^ 2) =
      2 * (((n : ℝ) - 1) / (k : ℝ)) ^ 2 by ring]))

private lemma paley_zyg_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg_meas : Measurable g)
    (hg1 : Integrable g μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ)
    (hm_pos : 0 < ∫ ω, g ω ∂μ) (h2nd : ∫ ω, g ω ^ 2 ∂μ ≤ 2 * (∫ ω, g ω ∂μ) ^ 2) :
    (1 / 8 : ℝ) ≤ μ.real {ω | (∫ ω, g ω ∂μ) / 2 ≤ g ω} := by
  let m : ℝ := ∫ ω, g ω ∂μ; let E : Set Ω := {ω | m / 2 ≤ g ω}
  have hE : MeasurableSet E := hg_meas measurableSet_Ici
  have hsplit := integral_add_compl hE hg1
  have hcompl_le : (∫ ω in Eᶜ, g ω ∂μ) ≤ m / 2 := by
    have hmono := setIntegral_mono_on hg1.integrableOn (integrableOn_const (C := m / 2)) hE.compl
      fun ω hω ↦ by simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, E] at hω; exact hω.le
    rw [setIntegral_const, smul_eq_mul] at hmono
    exact hmono.trans (mul_le_of_le_one_left (by linarith) measureReal_le_one)
  have hE_ge : m / 2 ≤ ∫ ω in E, g ω ∂μ := by linarith
  let f : Ω → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hf2 : (fun ω ↦ f ω ^ 2) = f := by ext ω; dsimp [f]; by_cases hω : ω ∈ E <;> simp [hω]
  have hf_int2 : Integrable (fun ω ↦ f ω ^ 2) μ := by
    rw [hf2]; exact (integrable_const (1 : ℝ)).indicator hE
  have hfg_eq : (fun ω ↦ f ω * g ω) = E.indicator g := by
    ext ω; dsimp [f]; by_cases hω : ω ∈ E <;> simp [hω]
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) μ := by rw [hfg_eq]; exact hg1.indicator hE
  let B : ℝ := ∫ ω, f ω * g ω ∂μ; let A : ℝ := ∫ ω, g ω ^ 2 ∂μ
  have hB_ge : m / 2 ≤ B := by simpa [B, hfg_eq, integral_indicator hE] using hE_ge
  have hB_pos : 0 < B := by linarith
  have hf_mean : ∫ ω, f ω ^ 2 ∂μ = μ.real E := by rw [hf2]; simp [f, integral_indicator hE]
  have hcs : B ^ 2 ≤ A * μ.real E := by
    by_cases hA : A = 0
    · exfalso; let t : ℝ := (μ.real E + 1) / (2 * B)
      have hquad_nonneg :
          0 ≤ ∫ ω, ((f ω ^ 2 - (2 * t) * (f ω * g ω)) + t ^ 2 * g ω ^ 2) ∂μ := by
        rw [show (fun ω ↦ (f ω ^ 2 - (2 * t) * (f ω * g ω)) + t ^ 2 * g ω ^ 2) =
          fun ω ↦ (f ω - t * g ω) ^ 2 from funext fun _ ↦ by ring]
        exact integral_nonneg fun _ ↦ sq_nonneg _
      have hsub_int : Integrable (fun ω ↦ f ω ^ 2 - (2 * t) * (f ω * g ω)) μ :=
        hf_int2.sub (hfg_int.const_mul _)
      rw [integral_add hsub_int (hg2.const_mul _), integral_sub hf_int2 (hfg_int.const_mul _),
        integral_const_mul, integral_const_mul, hf_mean] at hquad_nonneg
      change 0 ≤ μ.real E - 2 * t * B + t ^ 2 * A at hquad_nonneg
      rw [hA, mul_zero, add_zero] at hquad_nonneg
      have hval : μ.real E - 2 * t * B = -1 := by dsimp [t]; field_simp [hB_pos.ne']; ring
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hA)
      have hquad_nonneg :
          0 ≤ ∫ ω, ((A ^ 2 * f ω ^ 2 - (2 * A * B) * (f ω * g ω)) + B ^ 2 * g ω ^ 2) ∂μ := by
        rw [show (fun ω ↦ (A ^ 2 * f ω ^ 2 - (2 * A * B) * (f ω * g ω)) + B ^ 2 * g ω ^ 2) =
          fun ω ↦ (A * f ω - B * g ω) ^ 2 from funext fun _ ↦ by ring]
        exact integral_nonneg fun _ ↦ sq_nonneg _
      have hsub_int : Integrable (fun ω ↦ A ^ 2 * f ω ^ 2 - (2 * A * B) * (f ω * g ω)) μ :=
        (hf_int2.const_mul _).sub (hfg_int.const_mul _)
      rw [integral_add hsub_int (hg2.const_mul _),
        integral_sub (hf_int2.const_mul _) (hfg_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hf_mean] at hquad_nonneg
      change 0 ≤ A ^ 2 * μ.real E - 2 * A * B * B + B ^ 2 * A at hquad_nonneg
      rw [show A ^ 2 * μ.real E - 2 * A * B * B + B ^ 2 * A = A * (A * μ.real E - B ^ 2) by ring]
        at hquad_nonneg; nlinarith
  have hm_sq_pos : 0 < m ^ 2 := sq_pos_of_pos hm_pos
  have h1 : (m / 2) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (by linarith) hB_ge 2
  have h2 : A * μ.real E ≤ (2 * m ^ 2) * μ.real E :=
    mul_le_mul_of_nonneg_right h2nd measureReal_nonneg
  nlinarith

private lemma erratumQuadOffDiag_le_quad_and_frob {k n : ℕ} [NeZero n]
    (P : Matrix (Fin k) (Fin n) ℝ) :
    let x : Fin n → ℝ := Pi.single 0 1
    let B : Matrix (Fin n) (Fin n) ℝ := diagUnit n 0
    erratumQuadOffDiag P ≤ (P *ᵥ x) ⬝ᵥ ((P * (1 : Matrix (Fin n) (Fin n) ℝ) * Pᵀ) *ᵥ (P *ᵥ x)) ∧
      erratumQuadOffDiag P ≤ frobeniusInner (congruenceMap P 1) (congruenceMap P B) := by
  intro x B
  have hmv : P *ᵥ x = fun i ↦ P i 0 := by
    ext i; simp [x, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsum_eq :
      (∑ a : Fin k, ∑ b : Fin k, (∑ j : Fin n, P a j * P b j) * (P a 0 * P b 0)) =
        ∑ j : Fin n, (∑ i : Fin k, P i 0 * P i j) ^ 2 := by
    calc (∑ a : Fin k, ∑ b : Fin k, (∑ j : Fin n, P a j * P b j) * (P a 0 * P b 0))
        = ∑ a : Fin k, ∑ b : Fin k, ∑ j : Fin n, (P a 0 * P a j) * (P b 0 * P b j) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ a : Fin k, ∑ j : Fin n, ∑ b : Fin k, (P a 0 * P a j) * (P b 0 * P b j) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ j : Fin n, ∑ a : Fin k, ∑ b : Fin k, (P a 0 * P a j) * (P b 0 * P b j) :=
            Finset.sum_comm
      _ = ∑ j : Fin n, (∑ i : Fin k, P i 0 * P i j) ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hquad_eq : (P *ᵥ x) ⬝ᵥ ((P * (1 : Matrix (Fin n) (Fin n) ℝ) * Pᵀ) *ᵥ (P *ᵥ x)) =
      ∑ j : Fin n, (∑ i : Fin k, P i 0 * P i j) ^ 2 := by
    rw [Matrix.mul_one, hmv, ← hsum_eq]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hfrob_eq : frobeniusInner (congruenceMap P 1) (congruenceMap P B) =
      ∑ j : Fin n, (∑ i : Fin k, P i 0 * P i j) ^ 2 := by
    rw [congruenceMap_apply, Matrix.mul_one, congruenceMap_diagUnit,
      frobeniusInner_eq_sum, ← hsum_eq]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
  have hle_sum : erratumQuadOffDiag P ≤ ∑ j : Fin n, (∑ i : Fin k, P i 0 * P i j) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl]
  exact ⟨hquad_eq ▸ hle_sum, hfrob_eq ▸ hle_sum⟩

/-- Constant-probability (`≤ 7 / 8`) failure bound for the quadratic-form and Frobenius--nuclear
error bounds without the `√rank` factor (`3 ε ‖·‖_F ‖·‖_*`) at `400 ≤ k`, `n = k^4`, `ε = 1/2`,
`γ = 1/2`. -/
theorem erratum_quadratic_and_frobenius_nuclear_prob_le {k n : ℕ} [NeZero n]
    (hk : 400 ≤ k) (hn : n = k ^ 4) :
    let μ := sparseSubgaussianMeasure k n (1 / 2)
    let P := canonicalSparseProjector k n
    let x : Fin n → ℝ := Pi.single 0 1
    let B : Matrix (Fin n) (Fin n) ℝ := diagUnit n 0
    μ.real {ω | |(P ω *ᵥ x) ⬝ᵥ
        ((P ω * (1 : Matrix (Fin n) (Fin n) ℝ) * (P ω)ᵀ) *ᵥ (P ω *ᵥ x)) -
        x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)| ≤
        3 * (1 / 2 : ℝ) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 x‖ *
          ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖} ≤ 7 / 8 ∧
      μ.real {ω | |frobeniusInner (congruenceMap (P ω) 1) (congruenceMap (P ω) B) -
          frobeniusInner 1 B| ≤
        3 * (1 / 2 : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * Matrix.nuclearNorm B} ≤ 7 / 8 := by
  intro μ P x B
  have := isProb_canonical k n (1 / 2) (by omega) (by norm_num) (by norm_num)
  have hmean := erratumQuadOffDiag_mean (k := k) (n := n) (by omega)
  have h2nd := erratumQuadOffDiag_second_moment_le (k := k) (n := n) hk hn
  have hk_r : (400 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_eq : (n : ℝ) = (k : ℝ) ^ 4 := by subst hn; norm_cast
  have hm_pos : 0 < ((n : ℝ) - 1) / (k : ℝ) :=
    div_pos (by rw [hn_eq]; nlinarith [sq_nonneg ((k : ℝ) - 400)]) (by linarith)
  have hpz := paley_zyg_half measurable_erratumQuadOffDiag hmean.1 h2nd.1
    (hmean.2.symm ▸ hm_pos) (hmean.2.symm ▸ h2nd.2)
  rw [hmean.2] at hpz
  have hnorm_x : ‖WithLp.toLp 2 x‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [x, Pi.single_apply]
  have hnorm_id : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ = √(n : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _),
      show ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 = n by
        rw [← frobeniusInner_self_eq_norm_sq, frobeniusInner_def]; simp]
  have hx1x : x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) = 1 := by
    simp [x, dotProduct, Pi.single_apply]
  have h1B : frobeniusInner 1 B = 1 := by simp [B, frobeniusInner_diagUnit_right]
  have hgap : 1 + 3 * (1 / 2 : ℝ) * √(n : ℝ) < (((n : ℝ) - 1) / (k : ℝ)) / 2 := by
    rw [show √(n : ℝ) = (k : ℝ) ^ 2 by
      rw [hn_eq, show (k : ℝ) ^ 4 = ((k : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)],
      lt_div_iff₀ (by norm_num), lt_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((k : ℝ) - 400), sq_nonneg ((k : ℝ) ^ 2 - 160000)]
  let E : Set (SparseSubgaussianSampleSpace k n) :=
    {ω | (((n : ℝ) - 1) / (k : ℝ)) / 2 ≤ erratumQuadOffDiag (P ω)}
  have hE_meas : MeasurableSet E := measurable_erratumQuadOffDiag measurableSet_Ici
  have hcompl : μ.real Eᶜ ≤ 7 / 8 := by
    rw [probReal_compl_eq_one_sub₀ hE_meas.nullMeasurableSet]; linarith
  have hsub1 : {ω | |(P ω *ᵥ x) ⬝ᵥ
      ((P ω * (1 : Matrix (Fin n) (Fin n) ℝ) * (P ω)ᵀ) *ᵥ (P ω *ᵥ x)) -
      x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)| ≤
      3 * (1 / 2 : ℝ) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 x‖ *
        ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖} ⊆ Eᶜ := by
    intro ω hω hmem; dsimp only [E] at hmem; simp only [Set.mem_ofPred_eq] at hω hmem
    rw [hnorm_x, hnorm_id, hx1x] at hω
    have hle := (abs_le.mp hω).2; have hS := (erratumQuadOffDiag_le_quad_and_frob (P ω)).1
    dsimp only [x] at hle; linarith
  have hsub2 : {ω | |frobeniusInner (congruenceMap (P ω) 1) (congruenceMap (P ω) B) -
      frobeniusInner 1 B| ≤
      3 * (1 / 2 : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * Matrix.nuclearNorm B} ⊆ Eᶜ := by
    intro ω hω hmem; dsimp only [E] at hmem; simp only [Set.mem_ofPred_eq] at hω hmem
    rw [hnorm_id, nuclearNorm_diagUnit, h1B] at hω
    have hle := (abs_le.mp hω).2; have hS := (erratumQuadOffDiag_le_quad_and_frob (P ω)).2
    dsimp only [B] at hle; linarith
  exact ⟨(measureReal_mono hsub1).trans hcompl, (measureReal_mono hsub2).trans hcompl⟩

/-- Asymptotic refutation of the quadratic-form and Frobenius--nuclear bounds without the `√rank`
factor for every universal constant `C > 0`. -/
theorem erratum_quadratic_and_frobenius_nuclear_missing_sqrt_rank :
    ∀ C > 0, ∃ k n : ℕ, 1 ≤ k ∧ 1 ≤ n ∧
      let μ := sparseSubgaussianMeasure k n (1 / 2)
      let P := canonicalSparseProjector k n
      let x : Fin n → ℝ := fun j ↦ if j.1 = 0 then 1 else 0
      let B : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun a b ↦ if a.1 = 0 ∧ b.1 = 0 then 1 else 0
      μ.real {ω | |(P ω *ᵥ x) ⬝ᵥ
          ((P ω * (1 : Matrix (Fin n) (Fin n) ℝ) * (P ω)ᵀ) *ᵥ (P ω *ᵥ x)) -
          x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)| ≤
          3 * (1 / 2 : ℝ) * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 x‖ *
            ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖} <
          1 - 8 * (n : ℝ) * Real.exp (-C * (1 / 2 : ℝ) ^ 2 * (k : ℝ) ^ 5 * (1 / 2 : ℝ) ^ 4) ∧
        μ.real {ω | |frobeniusInner (congruenceMap (P ω) 1) (congruenceMap (P ω) B) -
            frobeniusInner 1 B| ≤
          3 * (1 / 2 : ℝ) * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * Matrix.nuclearNorm B} <
          1 - 8 * (n : ℝ) * Real.exp (-C * (1 / 2 : ℝ) ^ 2 * (k : ℝ) ^ 5 * (1 / 2 : ℝ) ^ 4) := by
  intro C hC
  let c : ℝ := C * (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 4; have hc_pos : 0 < c := by positivity
  let k : ℕ := max 400 (Nat.ceil (64 / c)); let n : ℕ := k ^ 4
  have hk400 : 400 ≤ k := le_max_left _ _; have hk1 : 1 ≤ k := by omega
  have hn1 : 1 ≤ n := one_le_pow₀ hk1; have : NeZero n := ⟨by omega⟩
  have hprob := erratum_quadratic_and_frobenius_nuclear_prob_le (k := k) (n := n) hk400 rfl
  have hx_eq : (fun j : Fin n ↦ if j.1 = 0 then (1 : ℝ) else 0) = Pi.single (0 : Fin n) 1 := by
    ext j; by_cases hj : j = 0 <;> simp [hj, Fin.val_eq_zero_iff]
  have hB_eq :
      (Matrix.of fun a b : Fin n ↦ if a.1 = 0 ∧ b.1 = 0 then (1 : ℝ) else 0) = diagUnit n 0 := by
    ext a b; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp [diagUnit_apply, ha, hb, Fin.val_eq_zero_iff]
  have hc_le : 64 ≤ c * (k : ℝ) := by
    linarith [(div_le_iff₀ hc_pos).mp
      ((Nat.le_ceil (64 / c)).trans (Nat.cast_le.mpr (le_max_right 400 _)))]
  have hn_eq : (n : ℝ) = (k : ℝ) ^ 4 := by dsimp [n]; norm_cast
  have h64_lt : 64 * (n : ℝ) < Real.exp (c * (k : ℝ) ^ 5) :=
    (by linarith [Real.add_one_le_exp (64 * (n : ℝ))] :
      64 * (n : ℝ) < Real.exp (64 * (n : ℝ))).trans_le
      (Real.exp_le_exp.mpr (by rw [hn_eq]; nlinarith [show (0 : ℝ) ≤ (k : ℝ) ^ 4 by positivity]))
  have htail_lt : 8 * (n : ℝ) * Real.exp (-c * (k : ℝ) ^ 5) < 1 / 8 := by
    rw [show -c * (k : ℝ) ^ 5 = -(c * (k : ℝ) ^ 5) by ring, Real.exp_neg]
    have hden_pos : 0 < 8 * Real.exp (c * (k : ℝ) ^ 5) := by positivity
    calc 8 * (n : ℝ) * (Real.exp (c * (k : ℝ) ^ 5))⁻¹
        = (64 * (n : ℝ)) * (8 * Real.exp (c * (k : ℝ) ^ 5))⁻¹ := by ring
      _ < Real.exp (c * (k : ℝ) ^ 5) * (8 * Real.exp (c * (k : ℝ) ^ 5))⁻¹ :=
          mul_lt_mul_of_pos_right h64_lt (inv_pos.mpr hden_pos)
      _ = 1 / 8 := by field_simp
  refine ⟨k, n, hk1, hn1, ?_⟩; dsimp only
  rw [hx_eq, hB_eq, show -C * (1 / 2 : ℝ) ^ 2 * (k : ℝ) ^ 5 * (1 / 2 : ℝ) ^ 4 = -c * (k : ℝ) ^ 5
    by dsimp [c]; ring]
  exact ⟨lt_of_le_of_lt hprob.1 (by linarith), lt_of_le_of_lt hprob.2 (by linarith)⟩

end Item3

/-! ### Item 4: Approximate Feasibility (`\label{lemma: approx feasibility}`) -/

section Item4

/-- Counterexample refuting the `k^5 γ^4` failure exponent in projected approximate feasibility:
for the `1 × 1` SDP `⟨0, ![1], ![1]⟩` (`w = 1`, `δ = 1/12`, `ε = 1/2`, `γ = 1/2`), `P ω = 0` occurs
with probability `(1/2)^k` and makes `(S.project (P ω))` not `(1/2)`-feasible. -/
theorem erratum_approx_feasibility_k5_exponent :
    let S : SdpData 1 1 := ⟨0, ![1], ![1]⟩
    S.primalFeasibleSet.Nonempty ∧
      (∀ X ∈ S.primalFeasibleSet, X.trace ≤ (1 : ℝ) ^ 2) ∧
      3 * ((1 : ℝ) + 1) * (1 / 12 : ℝ) * (1 : ℝ) ^ 2 * ‖S.A 0‖ = (1 / 2 : ℝ) ∧
      ∀ C > 0, ∃ k : ℕ, 1 ≤ k ∧
        (sparseSubgaussianMeasure k 1 (1 / 2)).real
          {ω | (S.project (canonicalSparseProjector k 1 ω)).IsEpsFeasible (1 / 2)} <
          1 - 16 * (1 : ℝ) * Real.exp (-C * (1 / 12 : ℝ) ^ 2 * (k : ℝ) ^ 5 * (1 / 2 : ℝ) ^ 4) := by
  dsimp only
  let S : SdpData 1 1 := ⟨0, ![1], ![1]⟩
  refine ⟨⟨1, ⟨Matrix.PosSemidef.one, fun i ↦ by fin_cases i; simp [frobeniusInner_def]⟩⟩,
    fun X hX ↦ by simpa [S, frobeniusInner_def] using (hX.2 0).le,
    by change 3 * ((1 : ℝ) + 1) * (1 / 12 : ℝ) * (1 : ℝ) ^ 2 *
        ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 / 2; rw [mat1_norm]; norm_num,
    fun C hC ↦ ?_⟩
  have hc : 0 < C * (1 / 12 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 4 := by positivity
  obtain ⟨k, hk1, hlt⟩ := exists_pow_half_lt_exp_k5 (by norm_num : (0 : ℝ) < 16) hc
  have := isProb_canonical k 1 (1 / 2) hk1 (by norm_num) (by norm_num)
  obtain ⟨E, hE0, hEprob⟩ := col0_zero_event_prob k
  have hsub : {ω | (S.project (canonicalSparseProjector k 1 ω)).IsEpsFeasible (1 / 2)} ⊆ Eᶜ := by
    intro ω ⟨Y, hY⟩ hmem
    have hA0 : (S.project (canonicalSparseProjector k 1 ω)).A 0 = 0 := by
      simp [SdpData.project_A, congruenceMap_apply, hE0 ω hmem]
    have h0_lo := (hY.2 0).1
    rw [hA0, frobeniusInner_zero_left] at h0_lo; simp [S] at h0_lo; linarith
  have hexp_eq : -C * (1 / 12 : ℝ) ^ 2 * (k : ℝ) ^ 5 * (1 / 2 : ℝ) ^ 4 =
      -(C * (1 / 12 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 4) * (k : ℝ) ^ 5 := by ring
  exact ⟨k, hk1, (measureReal_mono hsub).trans_lt (by rw [hEprob, hexp_eq]; linarith)⟩

end Item4

/-! ### Item 5: Non-Preservation of Strict Positive Definiteness
(`\label{lemm: strong duality of projected}`) -/

section Item5

private lemma not_posDef_of_row0_zero (P : Matrix (Fin 2) (Fin 3) ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ)
    (hrow0 : ∀ j : Fin 3, P 0 j = 0) : ¬ (congruenceMap P X).PosDef := by
  intro hPD
  have hpos := hPD.dotProduct_mulVec_pos (x := ![1, 0]) (fun h ↦ by simpa using congrFun h 0)
  have h00 : congruenceMap P X 0 0 = 0 := by
    rw [congruenceMap_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun r _ ↦ by rw [hrow0 r, zero_mul], zero_mul]
  rw [show star ![1, 0] ⬝ᵥ congruenceMap P X *ᵥ ![1, 0] = congruenceMap P X 0 0 by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two], h00] at hpos
  exact absurd hpos (lt_irrefl 0)

/-- Deterministic counterexample showing congruence projection need not preserve strict positive
definiteness: there exists a nonzero `P : Matrix (Fin 2) (Fin 3) ℝ` such that `congruenceMap P 1`
is not positive definite, even though `1 : Matrix (Fin 3) (Fin 3) ℝ` is strictly positive definite.
-/
theorem erratum_lemma10_congruence_not_posDef_det :
    let P : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![1, 0, 0]]
    ¬ (congruenceMap P (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
  intro P; exact not_posDef_of_row0_zero P 1 fun j ↦ by fin_cases j <;> rfl

/-- Positive-probability counterexample showing congruence projection need not preserve strict
positive definiteness: for `canonicalSparseProjector 2 3` under `sparseSubgaussianMeasure 2 3
(1 / 2)`, row `0` vanishes with probability `(1 / 2)^3 = 1 / 8`, forcing
`¬ (congruenceMap (P ω) X).PosDef` for every `X : Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem erratum_lemma10_congruence_not_posDef_prob :
    1 / 8 ≤ (sparseSubgaussianMeasure 2 3 (1 / 2)).real
      {ω | ∀ X : Matrix (Fin 3) (Fin 3) ℝ,
        ¬ (congruenceMap (canonicalSparseProjector 2 3 ω) X).PosDef} := by
  have := isProb_canonical 2 3 (1 / 2) (by omega) (by norm_num) (by norm_num)
  let R : Finset (Fin 2 × Fin 3) :=
    Finset.univ.map ⟨fun j : Fin 3 ↦ (0, j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  obtain ⟨E, _, hE0, hEprob⟩ :=
    subset_zero_event_prob (k := 2) (n := 3) (γ := 1 / 2) (by omega) (by norm_num) (by norm_num) R
  have hsub : E ⊆ {ω | ∀ X : Matrix (Fin 3) (Fin 3) ℝ,
      ¬ (congruenceMap (canonicalSparseProjector 2 3 ω) X).PosDef} := fun ω hω X ↦
    not_posDef_of_row0_zero _ X fun j ↦
      hE0 ω hω (0, j) (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have hprob : (1 / 8 : ℝ) = (1 - (1 / 2 : ℝ)) ^ R.card := by simp [R]; norm_num
  exact hprob.le.trans (hEprob.symm.le.trans (measureReal_mono hsub))

end Item5

/-! ### Item 7: Approximate Optimality (`\label{thm: main projected sdp optimality theorem}`,
`\label{cor: optimality bounds of original problem}`) -/

section Item7

/-- Counterexample refuting the `k^5 γ^4` failure exponent in projected regularized SDP optimality:
for the `1 × 1` SDP `⟨0, ![1], ![1]⟩` with `B = ⟨![-1], ![2]⟩` and `ε = 1/6, γ = 1/2`, on the
Bernoulli zeroing event `P ω = 0` (probability `(1/2)^k`), `regPrimalOptVal (S.project 0) B = 2`,
`z* = ![2]` is dual optimal with error `E = 1`, yet `2 - 1 = 1 > 0 = regPrimalOptVal S B =
S.primalOptVal`. -/
theorem erratum_thm11_cor2_k5_exponent :
    let S : SdpData 1 1 := ⟨0, ![1], ![1]⟩
    let B : DualBounds 1 := ⟨![-1], ![2]⟩
    let Xstar : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Vstar : RegPrimalVar 1 1 := ⟨1, ![0], ![0]⟩
    S.IsPrimalOptimal Xstar ∧
      IsRegPrimalOptimal S B Vstar ∧
      S.primalOptVal = 0 ∧
      regPrimalOptVal S B = 0 ∧
      ∀ C > 0, ∃ k : ℕ, 1 ≤ k ∧
        (sparseSubgaussianMeasure k 1 (1 / 2)).real
          {ω | ∃ zstar : Fin 1 → ℝ, IsRegDualOptimal (S.project (canonicalSparseProjector k 1 ω))
              B zstar ∧
            regPrimalOptVal (S.project (canonicalSparseProjector k 1 ω)) B -
              ((3 * (1 / 6 : ℝ) * ‖S.C‖ * Matrix.nuclearNorm Xstar +
                max (3 * zstar 0 * (1 / 6 : ℝ) * ‖S.A 0‖ * Matrix.nuclearNorm Xstar)
                  (-(3 * zstar 0 * (1 / 6 : ℝ) * ‖S.A 0‖ * Matrix.nuclearNorm Xstar)) : ℝ) :
                EReal) ≤
              regPrimalOptVal S B} <
          1 - 8 * ((S.C.rank * Xstar.rank + (S.A 0).rank * Xstar.rank : ℕ) : ℝ) *
            Real.exp (-C * (1 / 6 : ℝ) ^ 2 * (k : ℝ) ^ 5 * (1 / 2 : ℝ) ^ 4) := by
  dsimp only
  let S : SdpData 1 1 := ⟨0, ![1], ![1]⟩; let B : DualBounds 1 := ⟨![-1], ![2]⟩
  let Xstar : Matrix (Fin 1) (Fin 1) ℝ := 1; let Vstar : RegPrimalVar 1 1 := ⟨1, ![0], ![0]⟩
  have hXstar_opt : S.IsPrimalOptimal Xstar :=
    ⟨⟨Matrix.PosSemidef.one, fun i ↦ by fin_cases i; simp [S, Xstar, frobeniusInner_def]⟩,
     fun X' _ ↦ by simp [S, SdpData.primalObj_def]⟩
  have hVstar_opt : IsRegPrimalOptimal S B Vstar := by
    refine ⟨⟨Matrix.PosSemidef.one, fun i ↦ by fin_cases i; simp [Vstar],
      fun i ↦ by fin_cases i; simp [Vstar],
      fun i ↦ by fin_cases i; simp [S, Vstar, frobeniusInner_def]⟩, fun V hV ↦ ?_⟩
    have hc := hV.2.2.2 0; have hl0 := hV.2.1 0; have hl1 := hV.2.2.1 0
    simp only [S, Matrix.cons_val_zero, frobeniusInner_def, Matrix.transpose_one,
      Matrix.one_mul, Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] at hc
    simp only [regPrimalObj_def, S, B, Vstar, frobeniusInner_zero_left, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero]; linarith
  have hP_val : S.primalOptVal = 0 := by
    simpa [S, SdpData.primalObj_def] using (S.isPrimalOptimal_iff_primalOptVal_eq.mp hXstar_opt).2
  have hPlam_val : regPrimalOptVal S B = 0 := by
    simpa [regPrimalObj_def, S, B, Vstar] using
      ((isRegPrimalOptimal_iff_regPrimalOptVal_eq (S := S) (B := B)).mp hVstar_opt).2
  refine ⟨hXstar_opt, hVstar_opt, hP_val, hPlam_val, fun C hC ↦ ?_⟩
  have hc : 0 < C * (1 / 6 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 4 := by positivity
  obtain ⟨k, hk1, hlt⟩ := exists_pow_half_lt_exp_k5 (by norm_num : (0 : ℝ) < 8) hc
  have := isProb_canonical k 1 (1 / 2) hk1 (by norm_num) (by norm_num)
  obtain ⟨E, hE0, hEprob⟩ := col0_zero_event_prob k
  have hnuc1 : Matrix.nuclearNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ) = diagUnit 1 0 by
      ext a b; fin_cases a; fin_cases b; simp [diagUnit_apply], nuclearNorm_diagUnit]
  have hsub :
      {ω | ∃ zstar : Fin 1 → ℝ, IsRegDualOptimal (S.project (canonicalSparseProjector k 1 ω))
        B zstar ∧
      regPrimalOptVal (S.project (canonicalSparseProjector k 1 ω)) B -
        ((3 * (1 / 6 : ℝ) * ‖S.C‖ * Matrix.nuclearNorm Xstar +
          max (3 * zstar 0 * (1 / 6 : ℝ) * ‖S.A 0‖ * Matrix.nuclearNorm Xstar)
            (-(3 * zstar 0 * (1 / 6 : ℝ) * ‖S.A 0‖ * Matrix.nuclearNorm Xstar)) : ℝ) :
          EReal) ≤
        regPrimalOptVal S B} ⊆ Eᶜ := by
    intro ω ⟨zstar, hzstar, hle⟩ hmem; let P0 : Matrix (Fin k) (Fin 1) ℝ := 0
    rw [show canonicalSparseProjector k 1 ω = P0 from hE0 ω hmem] at hzstar hle
    have hz_eq : zstar 0 = 2 := by
      have hge := hzstar.2 ![2] ⟨by
        simpa [S, P0, SdpData.project_C, SdpData.project_A, congruenceMap_apply] using
          (Matrix.PosSemidef.zero : Matrix.PosSemidef (0 : Matrix (Fin k) (Fin k) ℝ)),
        fun i ↦ by fin_cases i; simp [B]; norm_num⟩
      have hle2 := (hzstar.1.2 0).2; simp [SdpData.dualObj_def, S, B] at hge hle2; linarith
    have hRP_val : regPrimalOptVal (S.project P0) B = 2 := by
      let V0 : RegPrimalVar k 1 := ⟨0, ![1], ![0]⟩
      have hV0_opt : IsRegPrimalOptimal (S.project P0) B V0 := by
        refine ⟨⟨Matrix.PosSemidef.zero, fun i ↦ by fin_cases i; simp [V0],
          fun i ↦ by fin_cases i; simp [V0],
          fun i ↦ by fin_cases i; simp [S, P0, V0, SdpData.project_A, congruenceMap_apply]⟩,
          fun V hV ↦ ?_⟩
        have hc := hV.2.2.2 0; have hl1 := hV.2.2.1 0
        simp only [S, P0, SdpData.project_A, SdpData.project_b, congruenceMap_apply,
          Matrix.zero_mul, frobeniusInner_zero_left, zero_add, Matrix.cons_val_zero] at hc
        simp only [regPrimalObj_def, S, P0, B, V0, SdpData.project_C, congruenceMap_apply,
          Matrix.zero_mul, frobeniusInner_zero_left, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Matrix.cons_val_zero]; linarith
      have h := (isRegPrimalOptimal_iff_regPrimalOptVal_eq (S := S.project P0) (B := B)).mp hV0_opt
      exact h.2.trans (by
        simp [regPrimalObj_def, S, P0, B, V0, SdpData.project_C, congruenceMap_apply]; norm_cast)
    rw [hRP_val, show 3 * (1 / 6 : ℝ) * ‖S.C‖ * Matrix.nuclearNorm Xstar +
        max (3 * zstar 0 * (1 / 6 : ℝ) * ‖S.A 0‖ * Matrix.nuclearNorm Xstar)
          (-(3 * zstar 0 * (1 / 6 : ℝ) * ‖S.A 0‖ * Matrix.nuclearNorm Xstar)) = 1 by
      simp only [S, Matrix.cons_val_zero, norm_zero, mul_zero, zero_mul, zero_add]
      rw [hz_eq, show ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 from mat1_norm, hnuc1]; norm_num,
      hPlam_val, show (2 : EReal) = ((2 : ℝ) : EReal) by norm_cast,
      show (0 : EReal) = ((0 : ℝ) : EReal) by norm_cast, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hle; linarith
  have hrank : ((S.C.rank * Xstar.rank + (S.A 0).rank * Xstar.rank : ℕ) : ℝ) = 1 := by
    simp [S, Xstar, Matrix.rank_zero, Matrix.rank_one]
  refine ⟨k, hk1, ?_⟩
  rw [hrank, mul_one, show -C * (1 / 6 : ℝ) ^ 2 * (k : ℝ) ^ 5 * (1 / 2 : ℝ) ^ 4 =
    -(C * (1 / 6 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 4) * (k : ℝ) ^ 5 by ring]
  exact (measureReal_mono hsub).trans_lt (by rw [hEprob]; linarith)

end Item7

end Papers.arxiv_2406_14249
