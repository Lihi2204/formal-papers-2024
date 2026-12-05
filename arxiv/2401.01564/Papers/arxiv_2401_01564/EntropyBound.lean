module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Bo, Shuo Shao, Meixia Tao, "Deep
   Learning Based Superposition Coded Modulation for Hierarchical Semantic Communications over
   Broadcast Channels", arXiv:2401.01564 (v2), https://arxiv.org/abs/2401.01564. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import PaperLib.Probability.Moments.SecondMomentMatrix

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Differential Entropy Upper Bound for the Successive Refinement Vector (Proposition 1)

Formalization of Proposition 1 (Section III-B) and its complete four-step proof in Appendix A of
Yufei Bo, Shuo Shao, and Meixia Tao, *Deep Learning Based Superposition Coded Modulation for
Hierarchical Semantic Communications over Broadcast Channels* (`arXiv:2401.01564v2`).

## Main declarations

- `Papers.arxiv_2401_01564.posSemidef_det_le_prod_diag`: Hadamard's diagonal determinant
  inequality `det Σ ≤ ∏ i, Σ i i` for real positive-semidefinite matrices (Appendix A, step (b)).
- `Papers.arxiv_2401_01564.prod_diag_le_trace_div_pow`: arithmetic-geometric mean upper bound
  `∏ i, Σ i i ≤ (tr Σ / n) ^ n` on the diagonal product (Appendix A, step (c)).
- `Papers.arxiv_2401_01564.trace_covMatrix_map_le_integral_norm_sq`: variance-energy inequality
  `tr(Var[R]) ≤ E[‖R‖₂²]` (Appendix A, step (d)).
- `Papers.arxiv_2401_01564.proposition_upperbound_entropy`,
  `Papers.arxiv_2401_01564.proposition_upperbound_entropy_toReal`,
  `Papers.arxiv_2401_01564.proposition_upperbound_entropy_of_ae_ne_zero`: Proposition 1
  (`h(R) ≤ n log ((π e / n) E[‖R‖₂²])`) for any square-integrable `2n`-dimensional random vector
  `R` with positive second moment.
- `Papers.arxiv_2401_01564.stdGaussian_fin2_diffEntropy_eq_upperbound`: sharpness witness for
  `n = 1` under the two-dimensional standard Gaussian distribution where equality holds.

## Source correspondence

- Section III-B, Proposition 1 and Appendix A (`scm_journal.tex`):
  `posSemidef_det_le_prod_diag`, `prod_diag_le_trace_div_pow`,
  `trace_covMatrix_map_le_integral_norm_sq`, `proposition_upperbound_entropy`,
  `proposition_upperbound_entropy_toReal`, `proposition_upperbound_entropy_of_ae_ne_zero`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace
open MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace Papers.arxiv_2401_01564

/-! ### 1. Matrix Determinant and Variance Trace Inequalities (Appendix A Steps (b)–(d)) -/

section MatrixAndVarianceBounds

/-- **Hadamard's diagonal inequality for positive-semidefinite matrices** (Appendix A, step (b)):
for any `n × n` real positive-semidefinite matrix `A`, `det A ≤ ∏ i, A i i`. -/
theorem posSemidef_det_le_prod_diag :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A.PosSemidef → A.det ≤ ∏ i : Fin n, A i i
  | 0, A, _ => by
    simp [Matrix.det_eq_one_of_card_eq_zero]
  | n + 1, A, hA => by
    let e0 : Fin (n + 1) ≃ Fin (1 + n) := finCongr (Nat.add_comm n 1)
    let e : Fin (n + 1) ≃ Fin 1 ⊕ Fin n := e0.trans finSumFinEquiv.symm
    let B : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℝ := A.reindex e e
    have hB : B.PosSemidef := by
      simpa only [B, Matrix.reindex_apply] using hA.submatrix e.symm
    have hB_eq : B = Matrix.fromBlocks (B.submatrix Sum.inl Sum.inl) (B.submatrix Sum.inl Sum.inr)
        ((B.submatrix Sum.inl Sum.inr)ᴴ) (B.submatrix Sum.inr Sum.inr) := by
      ext (i | i) (j | j) <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply,
          Matrix.conjTranspose_apply, star_trivial]
      simpa using hB.isHermitian.apply (Sum.inl j) (Sum.inr i)
    have hblock_det :
        B.det ≤ (B.submatrix Sum.inl Sum.inl).det * (B.submatrix Sum.inr Sum.inr).det := by
      conv_lhs => rw [hB_eq]
      exact (hB_eq ▸ hB).det_fromBlocks_le
    have hdet11 : (B.submatrix Sum.inl Sum.inl).det = A 0 0 := by
      rw [Matrix.det_unique]
      simp only [B, e, e0, Matrix.submatrix_apply, Matrix.reindex_apply,
        Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm, finSumFinEquiv_apply_left]
      congr 1
    have hsub22 : B.submatrix Sum.inr Sum.inr = A.submatrix Fin.succ Fin.succ := by
      ext i j
      simp only [B, e, e0, Matrix.submatrix_apply, Matrix.reindex_apply,
        Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm, finSumFinEquiv_apply_right]
      congr 1 <;> (ext; simp)
    have hih : (A.submatrix Fin.succ Fin.succ).det ≤ ∏ i : Fin n, A i.succ i.succ :=
      posSemidef_det_le_prod_diag (hA.submatrix Fin.succ)
    have h00_nonneg : 0 ≤ A 0 0 := hA.diag_nonneg
    calc
      A.det = B.det := (Matrix.det_reindex_self e A).symm
      _ ≤ (B.submatrix Sum.inl Sum.inl).det * (B.submatrix Sum.inr Sum.inr).det := hblock_det
      _ = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by rw [hdet11, hsub22]
      _ ≤ A 0 0 * ∏ i : Fin n, A i.succ i.succ := mul_le_mul_of_nonneg_left hih h00_nonneg
      _ = ∏ i : Fin (n + 1), A i i := (Fin.prod_univ_succ fun i ↦ A i i).symm

/-- **AM–GM inequality on diagonal entries** (Appendix A, step (c)): for any `n × n` real
positive-semidefinite matrix `A`, `∏ i, A i i ≤ (tr A / n) ^ n`. -/
theorem prod_diag_le_trace_div_pow {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    ∏ i : Fin n, A i i ≤ (A.trace / (n : ℝ)) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hdiag : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ A i i :=
      fun _ _ ↦ hA.diag_nonneg
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin n ↦ (n : ℝ)⁻¹) (fun i ↦ A i i)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.card_univ, hn_ne])
      hdiag
    rw [Real.finsetProd_rpow _ _ hdiag, ← Finset.mul_sum, ← div_eq_inv_mul] at hamgm
    have hprod : 0 ≤ ∏ i : Fin n, A i i := Finset.prod_nonneg hdiag
    calc
      ∏ i : Fin n, A i i = ((∏ i : Fin n, A i i) ^ (n : ℝ)⁻¹) ^ n :=
        (Real.rpow_inv_natCast_pow hprod hn.ne').symm
      _ ≤ (A.trace / (n : ℝ)) ^ n :=
        pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hamgm n

/-- **Covariance trace vs. expected squared norm** (Appendix A, step (d)): for any
square-integrable random vector `R : Ω → EuclideanSpace ℝ (Fin d)` on a probability space,
`tr(Var[R]) ≤ E[‖R‖₂²]`. -/
theorem trace_covMatrix_map_le_integral_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {R : Ω → EuclideanSpace ℝ (Fin d)} (hR : MemLp R 2 μ) :
    (TauCeti.covMatrix (μ.map R)).trace ≤ ∫ ω, ‖R ω‖ ^ 2 ∂μ := by
  set m : EuclideanSpace ℝ (Fin d) := ∫ ω, R ω ∂μ
  have hstein := ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hR
  have htr : (ProbabilityTheory.secondMomentMatrix μ R).trace =
      (TauCeti.covMatrix (μ.map R)).trace + ∑ i : Fin d, m i * m i := by
    rw [hstein, Matrix.trace_add]
    dsimp only [m]
    simp [Matrix.trace, Matrix.vecMulVec_apply]
  have hm_nonneg : 0 ≤ ∑ i : Fin d, m i * m i :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (m i)
  have htr_le : (TauCeti.covMatrix (μ.map R)).trace ≤
      (ProbabilityTheory.secondMomentMatrix μ R).trace := by
    linarith
  have hint_coord : ∀ i : Fin d, Integrable (fun ω ↦ R ω i * R ω i) μ := fun i ↦ by
    have hcoord : MemLp (fun ω ↦ R ω i) 2 μ := by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hR
    exact hcoord.integrable_mul hcoord
  have htr_eq : (ProbabilityTheory.secondMomentMatrix μ R).trace = ∫ ω, ‖R ω‖ ^ 2 ∂μ := by
    simp only [Matrix.trace, Matrix.diag_apply, ProbabilityTheory.secondMomentMatrix_apply]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  exact htr_eq ▸ htr_le

end MatrixAndVarianceBounds

/-! ### 2. Proposition 1: Differential Entropy Upper Bound -/

section EntropyUpperBound

private lemma multivariateDiffEntropy_eq_bot_of_not_posDef_covMatrix
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {R : Ω → EuclideanSpace ℝ (Fin d)} (hR : MemLp R 2 μ)
    (hnot : ¬ (TauCeti.covMatrix (μ.map R)).PosDef) :
    InformationTheory.multivariateDiffEntropy (μ.map R) = ⊥ := by
  classical
  have hae_meas : AEMeasurable R μ := hR.aestronglyMeasurable.aemeasurable
  have hR_map : MemLp id 2 (μ.map R) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hae_meas).mpr hR
  set covR := TauCeti.covMatrix (μ.map R)
  have hcovR_psd : covR.PosSemidef := TauCeti.posSemidef_covMatrix (μ.map R) hR_map
  have hex : ∃ v : Fin d → ℝ, v ≠ 0 ∧ v ⬝ᵥ covR *ᵥ v = 0 := by
    by_contra hall
    push Not at hall
    apply hnot
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hcovR_psd.isHermitian, fun v hv ↦ ?_⟩
    simp only [star_trivial]
    have hnonneg : 0 ≤ v ⬝ᵥ covR *ᵥ v := by
      simpa using hcovR_psd.dotProduct_mulVec_nonneg v
    exact lt_of_le_of_ne hnonneg (Ne.symm (hall v hv))
  obtain ⟨v, hv_ne, hv_zero⟩ := hex
  set w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hw_ne : w ≠ 0 := fun hw ↦ hv_ne (congrArg WithLp.ofLp hw)
  set m : EuclideanSpace ℝ (Fin d) := ∫ ω, R ω ∂μ
  set Rc : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ R ω - m
  have hRc : MemLp Rc 2 μ := hR.sub (memLp_const m)
  have hRc_mean : ∫ ω, Rc ω ∂μ = 0 := by
    dsimp only [Rc, m]
    rw [integral_sub (hR.integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self]
  have hRc_cov : ProbabilityTheory.secondMomentMatrix μ Rc = covR := by
    have hstein := ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hRc
    have hint_coord : ∀ k : Fin d, Integrable (fun ω ↦ (R ω).ofLp k) μ := fun k ↦ by
      have hc : MemLp (fun ω ↦ R ω k) 2 μ := by
        simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
          (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hR
      exact hc.integrable one_le_two
    have hcov_shift : TauCeti.covMatrix (μ.map Rc) = covR := by
      ext i j
      dsimp only [covR]
      simp only [TauCeti.covMatrix_apply, ← EuclideanSpace.coe_proj]
      rw [covariance_map (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
          hRc.aestronglyMeasurable.aemeasurable,
        covariance_map (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
          (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable hae_meas]
      have hsub_i : (fun ω ↦ (Rc ω).ofLp i) = (fun ω ↦ (R ω).ofLp i) - fun _ ↦ m.ofLp i :=
        funext fun ω ↦ rfl
      have hsub_j : (fun ω ↦ (Rc ω).ofLp j) = (fun ω ↦ (R ω).ofLp j) - fun _ ↦ m.ofLp j :=
        funext fun ω ↦ rfl
      simp only [Function.comp_def, EuclideanSpace.coe_proj, hsub_i, hsub_j]
      change cov[fun ω ↦ (R ω).ofLp i - m.ofLp i, fun ω ↦ (R ω).ofLp j - m.ofLp j; μ] = _
      rw [covariance_sub_const_left, covariance_sub_const_right]
      · exact hint_coord j
      · exact hint_coord i
    rw [hRc_mean, WithLp.ofLp_zero, Matrix.vecMulVec_zero, add_zero, hcov_shift] at hstein
    exact hstein
  have hquad_zero : ∫ ω : Ω, (v ⬝ᵥ (Rc ω).ofLp) ^ 2 ∂μ = 0 := by
    rw [← ProbabilityTheory.dotProduct_secondMomentMatrix_mulVec hRc v, hRc_cov, hv_zero]
  have hint_sq : Integrable (fun ω : Ω ↦ (v ⬝ᵥ (Rc ω).ofLp) ^ 2) μ := by
    have hlin : MemLp (fun ω : Ω ↦ inner ℝ w (Rc ω)) 2 μ := (innerSL ℝ w).comp_memLp' hRc
    have heq : (fun ω : Ω ↦ (v ⬝ᵥ (Rc ω).ofLp) ^ 2) = fun ω ↦ ‖inner ℝ w (Rc ω)‖ ^ 2 :=
      funext fun ω ↦ by
        simp [w, PiLp.inner_apply, dotProduct, mul_comm, Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact hlin.norm.integrable_sq
  have hae_zero : ∀ᵐ ω ∂μ, inner ℝ w (R ω - m) = 0 := by
    have hsq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hquad_zero
    filter_upwards [hsq] with ω hω
    have hv0 : v ⬝ᵥ (Rc ω).ofLp = 0 := sq_eq_zero_iff.mp hω
    simpa [w, Rc, PiLp.inner_apply, dotProduct, mul_comm] using hv0
  let H₀ : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (Submodule.span ℝ {w})ᗮ
  have hH₀_ne_top : H₀ ≠ ⊤ := by
    intro htop
    have hw_mem : w ∈ H₀ := htop ▸ Submodule.mem_top
    have hw_span : w ∈ Submodule.span ℝ ({w} : Set (EuclideanSpace ℝ (Fin d))) :=
      Submodule.mem_span_singleton_self w
    have hinner0 : inner ℝ w w = 0 :=
      (Submodule.mem_orthogonal (Submodule.span ℝ {w}) w).mp hw_mem w hw_span
    exact hw_ne (inner_self_eq_zero.mp hinner0)
  have hvol_H₀ :
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (H₀ : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    Measure.addHaar_submodule volume H₀ hH₀_ne_top
  let H : Set (EuclideanSpace ℝ (Fin d)) := {y | inner ℝ w (y - m) = 0}
  have hH_meas : MeasurableSet H :=
    isClosed_eq ((continuous_const.inner (continuous_id.sub continuous_const))) continuous_const
      |>.measurableSet
  have hH_eq : H = (fun y ↦ y - m) ⁻¹' (H₀ : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y
    simp only [H, H₀, Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
  have hvol_H : (volume : Measure (EuclideanSpace ℝ (Fin d))) H = 0 := by
    rw [hH_eq, show (fun y : EuclideanSpace ℝ (Fin d) ↦ y - m) = fun y ↦ y + (-m) from
      funext fun y ↦ sub_eq_add_neg y m, measure_preimage_add_right]
    exact hvol_H₀
  have hnot_ac : ¬ (μ.map R) ≪ (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro hac
    have hmap_H0 : (μ.map R) H = 0 := hac hvol_H
    rw [Measure.map_apply_of_aemeasurable hae_meas hH_meas] at hmap_H0
    have hpre_univ : μ (R ⁻¹' H) = μ Set.univ := by
      refine measure_congr ?_
      filter_upwards [hae_zero] with ω hω
      simp [H, hω]
    rw [hpre_univ] at hmap_H0
    exact IsProbabilityMeasure.ne_zero μ (Measure.measure_univ_eq_zero.mp hmap_H0)
  rw [InformationTheory.multivariateDiffEntropy_def,
    InformationTheory.relDiffEntropy_of_not_absolutelyContinuous hnot_ac]

/-- **Proposition 1 (Upper bound on the differential entropy of the successive refinement vector
in `arXiv:2401.01564v2`)**:
for any integer `n ≥ 1` and any square-integrable `2n`-dimensional random vector
`R : Ω → EuclideanSpace ℝ (Fin (2 * n))` on a probability space with `0 < E[‖R‖₂²]`,
```
h(R) ≤ n * log ((π * e / n) * E[‖R‖₂²]).
```
The proof follows Appendix A steps (a)–(d): Gaussian maximum-entropy inequality, Hadamard's
diagonal inequality, AM–GM on the diagonal variances, and `Var[Rᵢ] ≤ E[Rᵢ²]`. -/
theorem proposition_upperbound_entropy {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {R : Ω → EuclideanSpace ℝ (Fin (2 * n))} (hR : MemLp R 2 μ)
    (hE_pos : 0 < ∫ ω, ‖R ω‖ ^ 2 ∂μ) :
    InformationTheory.multivariateDiffEntropy (μ.map R) ≤
      ((n : ℝ) * Real.log (Real.pi * Real.exp 1 / (n : ℝ) * ∫ ω, ‖R ω‖ ^ 2 ∂μ) : EReal) := by
  have hae_meas : AEMeasurable R μ := hR.aestronglyMeasurable.aemeasurable
  have hR_map : MemLp id 2 (μ.map R) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hae_meas).mpr hR
  set covR := TauCeti.covMatrix (μ.map R)
  by_cases hcovR_pd : covR.PosDef
  · -- Step (a): Gaussian maximizes differential entropy under a fixed covariance matrix
    have hstep_a1 := InformationTheory.multivariateDiffEntropy_le_multivariateGaussian_covMatrix
      hR_map hcovR_pd
    have hstep_a2 := InformationTheory.multivariateDiffEntropy_multivariateGaussian_eq_half_log
      (∫ y, y ∂(μ.map R)) hcovR_pd
    rw [Fintype.card_fin] at hstep_a2
    -- Steps (b) & (c): Hadamard diagonal bound + AM–GM bound on det covR
    have hcovR_psd : covR.PosSemidef := hcovR_pd.posSemidef
    have hdet_le_pow : covR.det ≤ (covR.trace / ((2 * n : ℕ) : ℝ)) ^ (2 * n) :=
      (posSemidef_det_le_prod_diag hcovR_psd).trans (prod_diag_le_trace_div_pow hcovR_psd)
    -- Step (d): tr covR ≤ E[‖R‖₂²]
    have htr_le : covR.trace ≤ ∫ ω, ‖R ω‖ ^ 2 ∂μ :=
      trace_covMatrix_map_le_integral_norm_sq hR
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2n_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by positivity
    have hdet_pos : 0 < covR.det := hcovR_pd.det_pos
    set E := ∫ ω, ‖R ω‖ ^ 2 ∂μ
    have hdet_bound : covR.det ≤ (E / ((2 * n : ℕ) : ℝ)) ^ (2 * n) :=
      hdet_le_pow.trans (pow_le_pow_left₀ (div_nonneg hcovR_psd.trace_nonneg h2n_pos.le)
        (div_le_div_of_nonneg_right htr_le h2n_pos.le) (2 * n))
    have hinside_pos : 0 < (2 * Real.pi * Real.exp 1) ^ (2 * n) * covR.det := by positivity
    have hinside_le : (2 * Real.pi * Real.exp 1) ^ (2 * n) * covR.det ≤
        (2 * Real.pi * Real.exp 1) ^ (2 * n) * (E / ((2 * n : ℕ) : ℝ)) ^ (2 * n) :=
      mul_le_mul_of_nonneg_left hdet_bound (by positivity)
    have hlog_le : 2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ (2 * n) * covR.det) ≤
        (n : ℝ) * Real.log (Real.pi * Real.exp 1 / (n : ℝ) * E) := by
      have hlog_mono := Real.log_le_log hinside_pos hinside_le
      have hprod_pow :
          (2 * Real.pi * Real.exp 1) ^ (2 * n) * (E / ((2 * n : ℕ) : ℝ)) ^ (2 * n) =
            (Real.pi * Real.exp 1 / (n : ℝ) * E) ^ (2 * n) := by
        rw [← mul_pow]
        congr 1
        push_cast
        field_simp [hn_pos.ne']
      rw [hprod_pow, Real.log_pow] at hlog_mono
      push_cast at hlog_mono
      linarith
    exact hstep_a1.trans (hstep_a2 ▸ EReal.coe_le_coe_iff.mpr hlog_le)
  · rw [multivariateDiffEntropy_eq_bot_of_not_posDef_covMatrix hR hcovR_pd]
    exact bot_le

/-- **Real-valued corollary of Proposition 1** when `R` has finite differential entropy
(`multivariateDiffEntropy (μ.map R) ≠ ⊥`). -/
theorem proposition_upperbound_entropy_toReal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {R : Ω → EuclideanSpace ℝ (Fin (2 * n))} (hR : MemLp R 2 μ)
    (hE_pos : 0 < ∫ ω, ‖R ω‖ ^ 2 ∂μ)
    (hne_bot : InformationTheory.multivariateDiffEntropy (μ.map R) ≠ ⊥) :
    (InformationTheory.multivariateDiffEntropy (μ.map R)).toReal ≤
      (n : ℝ) * Real.log (Real.pi * Real.exp 1 / (n : ℝ) * ∫ ω, ‖R ω‖ ^ 2 ∂μ) := by
  have hle := proposition_upperbound_entropy hn hR hE_pos
  have hae_meas : AEMeasurable R μ := hR.aestronglyMeasurable.aemeasurable
  have hR_map : MemLp id 2 (μ.map R) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hae_meas).mpr hR
  have hne_top : InformationTheory.multivariateDiffEntropy (μ.map R) ≠ ⊤ :=
    InformationTheory.multivariateDiffEntropy_ne_top_of_memLp_two hR_map
  have hcoe : ((InformationTheory.multivariateDiffEntropy (μ.map R)).toReal : EReal) =
      InformationTheory.multivariateDiffEntropy (μ.map R) :=
    EReal.coe_toReal hne_top hne_bot
  rw [← hcoe] at hle
  exact EReal.coe_le_coe_iff.mp hle

/-- **Proposition 1 under almost-everywhere non-vanishing** `¬ (R =ᵐ[μ] 0)`:
since `‖R ω‖² ≥ 0`, `¬ (R =ᵐ[μ] 0)` implies `0 < E[‖R‖₂²]`, so Proposition 1 holds without an
explicit positivity assumption on the second moment. -/
theorem proposition_upperbound_entropy_of_ae_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {R : Ω → EuclideanSpace ℝ (Fin (2 * n))} (hR : MemLp R 2 μ)
    (hR_ae : ¬ (R =ᵐ[μ] 0)) :
    InformationTheory.multivariateDiffEntropy (μ.map R) ≤
      ((n : ℝ) * Real.log (Real.pi * Real.exp 1 / (n : ℝ) * ∫ ω, ‖R ω‖ ^ 2 ∂μ) : EReal) := by
  refine proposition_upperbound_entropy hn hR ?_
  by_contra hle
  push Not at hle
  have hint_eq : ∫ ω, ‖R ω‖ ^ 2 ∂μ = 0 :=
    le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _)
  have hae_sq : ∀ᵐ ω ∂μ, ‖R ω‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hR.norm.integrable_sq).mp hint_eq
  apply hR_ae
  filter_upwards [hae_sq] with ω hω
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-! ### 3. Non-Vacuity and Sharpness Witness (`n = 1` Standard Gaussian) -/

/-- **Sharpness witness for Proposition 1 (`n = 1`)**: when `R = id` under the two-dimensional
standard Gaussian measure `multivariateGaussian 0 1`, both the differential entropy `h(R)` and
the Proposition 1 upper bound equal `log (2 π e)`. -/
theorem stdGaussian_fin2_diffEntropy_eq_upperbound :
    let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (2 * 1))) 1
    InformationTheory.multivariateDiffEntropy (μ.map id) =
      ((1 : ℝ) * Real.log (Real.pi * Real.exp 1 / (1 : ℝ) * ∫ ω, ‖(id ω)‖ ^ 2 ∂μ) : EReal) := by
  intro μ
  rw [Measure.map_id]
  have h1 : (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ).PosDef := Matrix.PosDef.one
  have hent := InformationTheory.multivariateDiffEntropy_multivariateGaussian_eq_half_log
    (0 : EuclideanSpace ℝ (Fin (2 * 1))) h1
  have hmem : MemLp id 2 μ := ProbabilityTheory.IsGaussian.memLp_two_id
  have hstein := ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer hmem
  have hcov : TauCeti.covMatrix (μ.map id) = 1 := by
    rw [Measure.map_id, covMatrix_multivariateGaussian _ h1.posSemidef]
  have hmean : ∫ ω, ω ∂μ = 0 := integral_id_multivariateGaussian
  have htr_eq : (ProbabilityTheory.secondMomentMatrix μ id).trace = ∫ ω, ‖ω‖ ^ 2 ∂μ := by
    have hint_coord : ∀ i : Fin (2 * 1), Integrable (fun ω : EuclideanSpace ℝ (Fin (2 * 1)) ↦
        ω i * ω i) μ := fun i ↦ by
      have hc : MemLp (fun ω : EuclideanSpace ℝ (Fin (2 * 1)) ↦ ω i) 2 μ := by
        simpa only [Function.comp_def, EuclideanSpace.coe_proj, id_eq] using
          (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hmem
      exact hc.integrable_mul hc
    simp only [Matrix.trace, Matrix.diag_apply, ProbabilityTheory.secondMomentMatrix_apply, id_eq]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have hnorm : ∫ ω, ‖ω‖ ^ 2 ∂μ = (2 : ℝ) := by
    simp only [id_eq] at hstein hcov
    rw [← htr_eq, hstein, hcov, hmean, WithLp.ofLp_zero,
      Matrix.vecMulVec_zero, add_zero, Matrix.trace_one, Fintype.card_fin]
    norm_num
  dsimp only [μ]
  simp only [id_eq]
  rw [hent, hnorm, Matrix.det_one, mul_one, Fintype.card_fin, Real.log_pow]
  congr 1
  push_cast
  have harg : 2 * Real.pi * Real.exp 1 = Real.pi * Real.exp 1 / (1 : ℝ) * 2 := by ring
  rw [harg]
  ring

end EntropyUpperBound

end Papers.arxiv_2401_01564
