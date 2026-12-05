module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08288/README.md.
-/

public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.LouniciMinimaxAux

import Mathlib.Analysis.Matrix.Order
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Papers.arxiv_2402_08288.LowerBoundAux
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Minimax Covariance Lower Bounds and Strong-Term Lower Bound

Formalizes Section 2 (`sec:Lower_Bound`, `main.tex:280-416`) of Abdalla & Mendelson
(`arXiv:2402.08288`):

* `counterexample_literal_lounici_fixed_cov`, `counterexample_literal_strongterm_no_abs`:
  counterexamples documenting the two typographical misstatements in the literal text of
  `lem:minimax_lounici_covariance` / `cor:minimax-modified` and
  `prop_lowerbound_strongterm`.
* `minimax_lounici_covariance`, `minimax_lounici_identity_covClassLe`: repaired Lounici-type
  operator-norm minimax lower bounds over the spectral class `covClassSpec S` (`r(S) ≤ N`) and
  over `covClassLe 1` (`d ≤ N`).
* `minimax_covariance_whitened`: repaired Corollary `cor:minimax-modified` via whitening
  `Y = S^{1/2} Z`.
* `lower_bound_strong_term`: repaired Theorem `prop_lowerbound_strongterm` establishing the
  two-regime lower bound on the direction-independent error term `S`.
-/

@[expose] public section

namespace Papers.arxiv_2402_08288

open MeasureTheory ProbabilityTheory InformationTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal MatrixOrder

private lemma cfc_sqrt_posSemidef {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt S).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)

private lemma cfc_sqrt_mul_self {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    CFC.sqrt S * CFC.sqrt S = S := by
  have hHerm : (CFC.sqrt S).IsHermitian := (cfc_sqrt_posSemidef S).isHermitian
  have hRt : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    ext i j
    simpa [Matrix.conjTranspose] using congrFun (congrFun hHerm i) j
  have h := hS.sqrt_mul_transpose_sqrt
  rwa [hRt] at h

private lemma posDef_cfc_sqrt {m : ℕ} {D : Matrix (Fin m) (Fin m) ℝ} (hD : D.PosDef) :
    (CFC.sqrt D).PosDef := by
  set A : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt D
  have hA_psd : A.PosSemidef := cfc_sqrt_posSemidef D
  have hA_sq : A * A = D := cfc_sqrt_mul_self hD.posSemidef
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA_psd.isHermitian, fun v hv ↦ ?_⟩
  have hDv : 0 < star v ⬝ᵥ D *ᵥ v := (Matrix.posDef_iff_dotProduct_mulVec.mp hD).2 hv
  set B : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt A
  have hB_tr : Bᵀ = B := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (cfc_sqrt_posSemidef A).isHermitian
  have hB_sq : B * B = A := by
    calc B * B = B * Bᵀ := by rw [hB_tr]
      _ = A := hA_psd.sqrt_mul_transpose_sqrt
  have heq : star v ⬝ᵥ A *ᵥ v = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
    rw [star_trivial, ← hB_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hB_tr]
  have hBv_ne : B *ᵥ v ≠ 0 := by
    intro h0
    have hAv0 : A *ᵥ v = 0 := by rw [← hB_sq, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    have hDv0 : D *ᵥ v = 0 := by rw [← hA_sq, ← Matrix.mulVec_mulVec, hAv0, Matrix.mulVec_zero]
    rw [hDv0, dotProduct_zero] at hDv
    exact lt_irrefl 0 hDv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hBv_ne
  have hpos_sum : 0 < ∑ j : Fin m, (B *ᵥ v) j * (B *ᵥ v) j :=
    lt_of_lt_of_le (mul_self_pos.mpr hi)
      (Finset.single_le_sum (f := fun j ↦ (B *ᵥ v) j * (B *ᵥ v) j)
        (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i))
  rw [heq]
  unfold dotProduct
  simpa only [star_trivial] using hpos_sum

private lemma pi_map_toEuclideanLin {m d N : ℕ}
    (L : Matrix (Fin d) (Fin m) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure ν] :
    (Measure.pi fun _ : Fin N ↦ ν.map L.toEuclideanLin) =
      (Measure.pi fun _ : Fin N ↦ ν).map (fun z i ↦ L.toEuclideanLin (z i)) := by
  have hcont : Continuous L.toEuclideanLin :=
    LinearMap.continuous_of_finiteDimensional L.toEuclideanLin
  have : IsProbabilityMeasure (ν.map L.toEuclideanLin) := ⟨by
    rw [Measure.map_apply hcont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas : Measurable (fun z : Fin N → EuclideanSpace ℝ (Fin m) ↦
      fun i ↦ L.toEuclideanLin (z i)) :=
    Measurable.of_eval fun i ↦ hcont.measurable.comp (measurable_pi_apply i)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs),
    show (fun z : Fin N → EuclideanSpace ℝ (Fin m) ↦ fun i ↦ L.toEuclideanLin (z i)) ⁻¹'
      Set.univ.pi s = Set.univ.pi (fun i ↦ L.toEuclideanLin ⁻¹' s i) by ext z; simp,
    Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply hcont.measurable (hs i)]

private lemma orthOffset_transpose_mul_S {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (offset : ℕ) (hm : offset + m ≤ d) :
    (eigenOrthMatrix hS * offsetEmbedMatrix offset hm)ᵀ * S *
      (eigenOrthMatrix hS * offsetEmbedMatrix offset hm) =
      Matrix.diagonal (fun j : Fin m ↦ orderedEigenvalue S (offset + j.1 + 1)) := by
  set U : Matrix (Fin d) (Fin d) ℝ := eigenOrthMatrix hS
  set P : Matrix (Fin d) (Fin m) ℝ := offsetEmbedMatrix offset hm
  set D : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal (fun j : Fin d ↦ orderedEigenvalue S (j.1 + 1))
  have hS_decomp : S = U * D * Uᵀ := (eigenOrthMatrix_conj_eq hS).symm
  calc (U * P)ᵀ * S * (U * P) = Pᵀ * (Uᵀ * U) * D * (Uᵀ * U) * P := by
        rw [hS_decomp]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Pᵀ * D * P := by
        rw [eigenOrthMatrix_transpose_mul_self hS, Matrix.mul_one, Matrix.mul_one]
    _ = Matrix.diagonal (fun j : Fin m ↦ orderedEigenvalue S (offset + j.1 + 1)) := by
        ext j₁ j₂
        let idx : Fin m → Fin d := fun j ↦ ⟨offset + j.1, by omega⟩
        have hP_eq : ∀ (i : Fin d) (j : Fin m), P i j = if i = idx j then 1 else 0 := by
          intro i j; simp only [P, offsetEmbedMatrix_apply, idx, Fin.ext_iff]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hP_eq, D, Matrix.diagonal_apply]
        have hinner : ∀ x : Fin d,
            (∑ x_1 : Fin d, (if x_1 = idx j₁ then (1 : ℝ) else 0) *
              if x_1 = x then orderedEigenvalue S (x_1.1 + 1) else 0) =
            if x = idx j₁ then orderedEigenvalue S (x.1 + 1) else 0 := by
          intro x
          rw [Finset.sum_eq_single x]
          · by_cases hx1 : x = idx j₁ <;> simp [hx1]
          · intro k _ hk; simp [hk]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        simp_rw [hinner]
        rw [Finset.sum_eq_single (idx j₂)]
        · by_cases h12 : j₁ = j₂
          · subst h12; simp [idx]
          · have hne : idx j₂ ≠ idx j₁ := fun h ↦ h12 (Fin.ext (by
              have hval : offset + j₂.1 = offset + j₁.1 := congrArg Fin.val h; omega))
            rw [ite_eq_right h12, ite_eq_right hne]; simp
        · intro x _ hx; simp [hx]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-! ### 1. Literal-Statement Counterexamples -/

private lemma continuous_opNorm' {m : ℕ} : Continuous (@opNorm m) := by
  let L : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun A ↦ A.toEuclideanLin.toContinuousLinearMap
      map_add' := fun A B ↦ by ext x; simp
      map_smul' := fun c A ↦ by ext x; simp }
  have h : (@opNorm m) = fun A : Matrix (Fin m) (Fin m) ℝ ↦ ‖L A‖ := by
    ext A; rfl
  rw [h]
  exact continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L)

private lemma opNorm_one_eq_one {m : ℕ} (hm : 1 ≤ m) :
    opNorm (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  refine le_antisymm (opNorm_one_le m) ?_
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single ⟨0, hm⟩ 1)
  have hu : u ∈ unitSphere m := by
    rw [mem_unitSphere_iff]
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, Pi.single_apply]
    nlinarith [norm_nonneg u, sq_nonneg (‖u‖ - 1)]
  calc (1 : ℝ) = quadForm (1 : Matrix (Fin m) (Fin m) ℝ) u := by
        simp [quadForm_eq_dotProduct, dotProduct, Matrix.mulVec, u]
    _ ≤ |quadForm (1 : Matrix (Fin m) (Fin m) ℝ) u| := le_abs_self _
    _ ≤ opNorm (1 : Matrix (Fin m) (Fin m) ℝ) * ‖u‖ * ‖u‖ :=
        abs_inner_toEuclideanLin_le_opNorm _ u u
    _ = opNorm (1 : Matrix (Fin m) (Fin m) ℝ) := by rw [mem_unitSphere_iff.mp hu]; ring

/-- Counterexample to the literal fixed-covariance statement of Theorem
`lem:minimax_lounici_covariance` (`main.tex:283,291`): when the supremum is taken over
`covClassEq S` (distributions whose covariance equals the fixed known matrix `S`), the constant
estimator `φ _ _ := S` achieves zero error identically. -/
theorem counterexample_literal_lounici_fixed_cov {d N : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosSemidef)
    {β κ₁ : ℝ} (hβ : 0 < β) (hκ₁ : 0 < κ₁)
    (hS_pos : 0 < opNorm S * Real.sqrt (effectiveRank S / (N : ℝ))) :
    ∃ φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ,
      IsCovEstimator φ ∧
      ∀ (δ : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))), μ ∈ covClassEq S →
        (Measure.pi fun _ : Fin N ↦ μ).real
          {x | κ₁ * opNorm S * Real.sqrt (effectiveRank S / (N : ℝ)) ≤
            opNorm (φ x δ - TauCeti.covMatrix μ)} < β := by
  refine ⟨fun _ _ ↦ S, fun _ _ _ _ ↦ hS, fun δ μ hμ ↦ ?_⟩
  rcases hμ with ⟨_, _, _, hcov⟩
  have hempty : {x : Fin N → EuclideanSpace ℝ (Fin d) |
      κ₁ * opNorm S * Real.sqrt (effectiveRank S / (N : ℝ)) ≤
        opNorm (S - TauCeti.covMatrix μ)} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hcov, sub_self,
      opNorm_zero]
    rw [mul_assoc]
    exact mul_pos hκ₁ hS_pos
  rw [hempty, measureReal_empty]
  exact hβ

/-- Counterexample to the literal one-sided statement of Theorem `prop_lowerbound_strongterm`
(`main.tex:334`, without `|·|` around `uᵀ (φ - Σ_X) u`): for any `S > 0` and `γ ≥ 0`, the zero
estimator `φ _ _ := 0` satisfies `uᵀ (0 - Σ_X) u = -σ²(u) ≤ 0 < γ σ²(u) √(log(1/δ)/N) + S`
everywhere, so the failure event is empty. -/
theorem counterexample_literal_strongterm_no_abs {d N : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) {γ s : ℝ} (hγ : 0 ≤ γ) (hs : 0 < s) :
    ∃ φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ,
      IsCovEstimator φ ∧
      ∀ (δ : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
        (x : Fin N → EuclideanSpace ℝ (Fin d)),
        μ ∈ covClassEq S →
        ¬ ∃ u ∈ unitSphere d,
          γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s ≤
            quadForm (φ x δ - TauCeti.covMatrix μ) u := by
  refine ⟨fun _ _ ↦ 0, fun _ _ _ _ ↦ Matrix.PosSemidef.zero, fun δ μ x hμ ↦ ?_⟩
  rcases hμ with ⟨hprob, hmem2, hmean, _⟩
  rintro ⟨u, _, hu_ge⟩
  have hq : quadForm ((0 : Matrix (Fin d) (Fin d) ℝ) - TauCeti.covMatrix μ) u =
      -marginalVar μ u := by
    rw [zero_sub, quadForm_def, map_neg, LinearMap.neg_apply, inner_neg_right,
      ← quadForm_def, marginalVar_eq_quadForm_covMatrix hmem2 hmean u]
  have hnonpos : quadForm ((0 : Matrix (Fin d) (Fin d) ℝ) - TauCeti.covMatrix μ) u ≤ 0 := by
    rw [hq]
    linarith [marginalVar_nonneg μ u]
  have hpos : 0 < γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s := by
    have h1 : 0 ≤ γ * marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) :=
      mul_nonneg (mul_nonneg hγ (marginalVar_nonneg μ u)) (Real.sqrt_nonneg _)
    linarith
  linarith

/-! ### 2. Repaired Lounici Covariance Minimax Theorem (`lem:minimax_lounici_covariance`) -/

private lemma effectiveRank_le_dim {d : ℕ} (hd_pos : 0 < d) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hS_pos : 0 < opNorm S) :
    effectiveRank S ≤ (d : ℝ) := by
  have hmul : opNorm S * effectiveRank S ≤ opNorm S * (d : ℝ) := by
    rw [opNorm_mul_effectiveRank_eq_trace hd_pos hS hS_pos,
      ← sum_orderedEigenvalue_eq_trace hS.isHermitian]
    calc ∑ i : Fin d, orderedEigenvalue S (i.1 + 1)
        ≤ ∑ _ : Fin d, orderedEigenvalue S 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact orderedEigenvalue_antitone hS (by omega) (by omega)
      _ = (d : ℝ) * orderedEigenvalue S 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = opNorm S * (d : ℝ) := by rw [orderedEigenvalue_one_eq_opNorm hd_pos hS]; ring
  exact le_of_mul_le_mul_left hmul hS_pos

/-- Repaired Theorem `lem:minimax_lounici_covariance` (`main.tex:286-294`): over the
spectral covariance class `covClassSpec S` with `effectiveRank S ≤ N`, every measurable
covariance estimator incurs operator-norm error at least
`louniciKappa * opNorm S * √(effectiveRank S / N)` with probability at least `louniciBeta`. -/
theorem minimax_lounici_covariance {d N : ℕ} (hN : 1 ≤ N)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (hr : effectiveRank S ≤ (N : ℝ))
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    {δ : ℝ} (hφ : Measurable fun x ↦ φ x δ) :
    ∃ μ ∈ covClassSpec S,
      louniciBeta ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {x | louniciKappa * opNorm S * Real.sqrt (effectiveRank S / (N : ℝ)) ≤
          opNorm (φ x δ - TauCeti.covMatrix μ)} := by
  by_cases hzero : opNorm S = 0 ∨ effectiveRank S = 0
  · refine ⟨multivariateGaussian 0 (0 : Matrix (Fin d) (Fin d) ℝ), ?_, ?_⟩
    · refine ⟨inferInstance, IsGaussian.memLp_two_id, integral_id_multivariateGaussian, ?_, ?_⟩
      · rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.zero,
          opNorm_zero]
        exact opNorm_nonneg S
      · rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.zero,
          Matrix.trace_zero]
        exact hS.trace_nonneg
    · have huniv : {x : Fin N → EuclideanSpace ℝ (Fin d) |
          louniciKappa * opNorm S * Real.sqrt (effectiveRank S / (N : ℝ)) ≤
            opNorm (φ x δ - TauCeti.covMatrix
              (multivariateGaussian 0 (0 : Matrix (Fin d) (Fin d) ℝ)))} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rcases hzero with hop | her
        · simp [hop, opNorm_nonneg]
        · simp [her, opNorm_nonneg]
      rw [huniv, probReal_univ, louniciBeta_def]
      norm_num
  · push Not at hzero
    have hS_pos : 0 < opNorm S := lt_of_le_of_ne (opNorm_nonneg S) (Ne.symm hzero.1)
    have her_pos : 0 < effectiveRank S :=
      lt_of_le_of_ne (effectiveRank_nonneg hS) (Ne.symm hzero.2)
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      have : opNorm S = 0 := by
        refine le_antisymm (opNorm_le_of_forall_quadForm hS.isHermitian le_rfl fun u hu ↦ ?_)
          (opNorm_nonneg S)
        exfalso
        have hn : ‖u‖ = 1 := mem_unitSphere_iff.mp hu
        have hz : u = 0 := Subsingleton.elim u 0
        simp [hz] at hn
      exact hS_pos.ne' this
    set m : ℕ := max 1 (min d ⌊effectiveRank S⌋₊)
    have hm1 : 1 ≤ m := le_max_left 1 _
    have hmd : m ≤ d := max_le hd_pos (min_le_left _ _)
    have hmN : m ≤ N := by
      refine max_le hN ?_
      have hfl : (min d ⌊effectiveRank S⌋₊ : ℝ) ≤ effectiveRank S := by
        calc (min d ⌊effectiveRank S⌋₊ : ℝ) ≤ (⌊effectiveRank S⌋₊ : ℝ) := by
              exact_mod_cast min_le_right _ _
          _ ≤ effectiveRank S := Nat.floor_le her_pos.le
      exact_mod_cast hfl.trans hr
    have hr_le : effectiveRank S ≤ 2 * (m : ℝ) := by
      by_cases hdfl : d ≤ ⌊effectiveRank S⌋₊
      · have hm_eq : m = d := by
          simp only [m, min_eq_left hdfl]
          omega
        rw [hm_eq]
        linarith [effectiveRank_le_dim hd_pos hS hS_pos,
          (show (0 : ℝ) ≤ d by exact_mod_cast hd_pos.le)]
      · push Not at hdfl
        have hlt : effectiveRank S < (⌊effectiveRank S⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hfl_le : (⌊effectiveRank S⌋₊ : ℝ) ≤ (m : ℝ) := by
          have : ⌊effectiveRank S⌋₊ ≤ m := by
            simp only [m, min_eq_right hdfl.le]
            exact le_max_right 1 _
          exact_mod_cast this
        have hm1_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        linarith
    have hm_le_er_of_ge2 : 2 ≤ m → (m : ℝ) ≤ effectiveRank S := by
      intro hm_gt1
      have hm_le_fl : m ≤ ⌊effectiveRank S⌋₊ := by
        have h1 : m = min d ⌊effectiveRank S⌋₊ := by omega
        rw [h1]
        exact min_le_right _ _
      exact (Nat.le_floor_iff her_pos.le).mp hm_le_fl
    have hm_trace : (m : ℝ) * (opNorm S / 2) ≤ S.trace := by
      by_cases hm_eq1 : m = 1
      · rw [hm_eq1, Nat.cast_one, one_mul]
        have hlam1 : opNorm S ≤ S.trace := by
          rw [← sum_orderedEigenvalue_eq_trace hS.isHermitian,
            ← orderedEigenvalue_one_eq_opNorm hd_pos hS]
          exact Finset.single_le_sum (fun i _ ↦ orderedEigenvalue_nonneg hS (i.1 + 1))
            (Finset.mem_univ (⟨0, hd_pos⟩ : Fin d))
        linarith
      · have hm_gt1 : 2 ≤ m := by omega
        have her_tr : opNorm S * (m : ℝ) ≤ S.trace := by
          rw [← opNorm_mul_effectiveRank_eq_trace hd_pos hS hS_pos]
          exact mul_le_mul_of_nonneg_left (hm_le_er_of_ge2 hm_gt1) hS_pos.le
        nlinarith
    by_cases hm16 : m ≤ 16
    · obtain ⟨_, _, _, hmem, hprob⟩ :=
        minimax_lounici_small_rank hN hm1 hmd hmN hm16 hS hS_pos hr_le hm_le_er_of_ge2 hm_trace φ hφ
      exact ⟨_, hmem, hprob⟩
    · obtain ⟨_, _, _, hmem, hprob⟩ :=
        minimax_lounici_high_rank hN (by omega) hmd hmN hS hS_pos hr_le hm_trace φ hφ
      exact ⟨_, hmem, hprob⟩

/-- Isotropic `covClassLe 1` version of Lounici's covariance minimax theorem for `d ≤ N`: the hard
Gaussian hypotheses satisfy `Σ_μ ⪯ I_d` and incur error `≥ louniciKappa * √(d / N)` with
probability at least `louniciBeta`. -/
theorem minimax_lounici_identity_covClassLe {d N : ℕ} (hN : 1 ≤ N) (hdN : d ≤ N)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    {δ : ℝ} (hφ : Measurable fun x ↦ φ x δ) :
    ∃ μ ∈ covClassLe (1 : Matrix (Fin d) (Fin d) ℝ),
      louniciBeta ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {x | louniciKappa * Real.sqrt ((d : ℝ) / (N : ℝ)) ≤
          opNorm (φ x δ - TauCeti.covMatrix μ)} := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨multivariateGaussian 0 (0 : Matrix (Fin 0) (Fin 0) ℝ), ?_, ?_⟩
    · refine ⟨inferInstance, IsGaussian.memLp_two_id, integral_id_multivariateGaussian, ?_⟩
      rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.zero, sub_zero]
      exact Matrix.PosSemidef.one
    · have huniv : {x : Fin N → EuclideanSpace ℝ (Fin 0) |
          louniciKappa * Real.sqrt (((0 : ℕ) : ℝ) / (N : ℝ)) ≤
            opNorm (φ x δ - TauCeti.covMatrix
              (multivariateGaussian 0 (0 : Matrix (Fin 0) (Fin 0) ℝ)))} = Set.univ := by
        ext x; simp [opNorm_nonneg]
      rw [huniv, probReal_univ, louniciBeta_def]
      norm_num
  · have hd_pos : 0 < d := by omega
    have hop1 : opNorm (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := opNorm_one_eq_one hd_pos
    have her1 : effectiveRank (1 : Matrix (Fin d) (Fin d) ℝ) = (d : ℝ) :=
      effectiveRank_one hd_pos
    have htr1 : (d : ℝ) * (opNorm (1 : Matrix (Fin d) (Fin d) ℝ) / 2) ≤
        (1 : Matrix (Fin d) (Fin d) ℝ).trace := by
      rw [hop1, Matrix.trace_one, Fintype.card_fin]
      linarith [(show (0 : ℝ) ≤ d by exact_mod_cast hd_pos.le)]
    have hsub : ∀ (A : Matrix (Fin d) (Fin d) ℝ),
        A.PosSemidef →
        (opNorm (1 : Matrix (Fin d) (Fin d) ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - A).PosSemidef →
        louniciBeta ≤ (Measure.pi fun _ : Fin N ↦ liftedGaussianMeasure (le_refl d) A).real
          {x | louniciKappa * opNorm (1 : Matrix (Fin d) (Fin d) ℝ) *
              Real.sqrt (effectiveRank (1 : Matrix (Fin d) (Fin d) ℝ) / (N : ℝ)) ≤
            opNorm (φ x δ - TauCeti.covMatrix (liftedGaussianMeasure (le_refl d) A))} →
        ∃ μ ∈ covClassLe (1 : Matrix (Fin d) (Fin d) ℝ),
          louniciBeta ≤ (Measure.pi fun _ : Fin N ↦ μ).real
            {x | louniciKappa * Real.sqrt ((d : ℝ) / (N : ℝ)) ≤
              opNorm (φ x δ - TauCeti.covMatrix μ)} := by
      intro A hA_psd hA_le hprob
      refine ⟨liftedGaussianMeasure (le_refl d) A, ?_, ?_⟩
      · refine ⟨isProbabilityMeasure_liftedGaussianMeasure (le_refl d) hA_psd,
          memLp_two_liftedGaussianMeasure (le_refl d) hA_psd,
          integral_id_liftedGaussianMeasure (le_refl d) hA_psd, ?_⟩
        rw [covMatrix_liftedGaussianMeasure (le_refl d) hA_psd]
        have hemb : embedMatrix (le_refl d) = (1 : Matrix (Fin d) (Fin d) ℝ) := by
          ext i j; simp [embedMatrix_def, Matrix.one_apply]
        rw [hemb, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
        simpa [hop1] using hA_le
      · simpa [hop1, her1] using hprob
    by_cases hd16 : d ≤ 16
    · obtain ⟨A, hA_psd, hA_le, _, hprob⟩ :=
        minimax_lounici_small_rank hN hd_pos (le_refl d) hdN hd16 Matrix.PosDef.one.posSemidef
          (by linarith) (by rw [her1]; linarith [(show (0 : ℝ) ≤ d by exact_mod_cast hd_pos.le)])
          (fun _ ↦ by rw [her1]) htr1 φ hφ
      exact hsub A hA_psd hA_le hprob
    · obtain ⟨A, hA_psd, hA_le, _, hprob⟩ :=
        minimax_lounici_high_rank hN (by omega) (le_refl d) hdN Matrix.PosDef.one.posSemidef
          (by linarith) (by rw [her1]; linarith [(show (0 : ℝ) ≤ d by exact_mod_cast hd_pos.le)])
          htr1 φ hφ
      exact hsub A hA_psd hA_le hprob

/-! ### 3. Repaired Whitened Minimax Corollary (`cor:minimax-modified`) -/

/-- Repaired Corollary `cor:minimax-modified` (`main.tex:298-319`): for any invertible
positive semidefinite (`PosDef`) covariance matrix `S` with `d ≤ N` and any measurable estimator
`φ`, there exists a centred Gaussian distribution `μ ∈ covClassLe S` (with
`TauCeti.covMatrix μ ⪯ S`) such that
`‖S^{-1/2} φ(Y₁, ..., Y_N, δ) S^{-1/2} - S^{-1/2} Σ_Y S^{-1/2}‖_{2→2} ≥ louniciKappa * √(d / N)`
with probability at least `louniciBeta`. (When the whitened target is fixed at `I_d`, the constant
estimator `φ _ _ := S` achieves zero error identically.) -/
theorem minimax_covariance_whitened {d N : ℕ} (hN : 1 ≤ N) (hdN : d ≤ N)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    {δ : ℝ} (hφ : Measurable fun x ↦ φ x δ) :
    ∃ μ ∈ covClassLe S,
      louniciBeta ≤ (Measure.pi fun _ : Fin N ↦ μ).real
        {y | louniciKappa * Real.sqrt ((d : ℝ) / (N : ℝ)) ≤
          opNorm ((CFC.sqrt S)⁻¹ * φ y δ * (CFC.sqrt S)⁻¹ -
            (CFC.sqrt S)⁻¹ * TauCeti.covMatrix μ * (CFC.sqrt S)⁻¹)} := by
  set A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt S
  have hA_psd : A.PosSemidef := cfc_sqrt_posSemidef S
  have hA_sq : A * A = S := cfc_sqrt_mul_self hS.posSemidef
  have hA_herm : A.IsHermitian := hA_psd.isHermitian
  have hA_tr : Aᵀ = A := by
    ext i j
    have h := congrFun (congrFun hA_herm i) j
    simpa [Matrix.conjTranspose] using h
  have hA_pos : A.PosDef := posDef_cfc_sqrt hS
  have hA_unit : IsUnit A.det := hA_pos.det_pos.ne'.isUnit
  have hA_cont : Continuous A.toEuclideanLin :=
    LinearMap.continuous_of_finiteDimensional A.toEuclideanLin
  let φA : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun z t ↦ A⁻¹ * φ (fun i ↦ A.toEuclideanLin (z i)) t * A⁻¹
  have hφA_meas : Measurable fun z ↦ φA z δ := by
    have hmap_meas : Measurable (fun z : Fin N → EuclideanSpace ℝ (Fin d) ↦
        fun i ↦ A.toEuclideanLin (z i)) :=
      Measurable.of_eval fun i ↦ hA_cont.measurable.comp (measurable_pi_apply i)
    have hmul_cont : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ A⁻¹ * M * A⁻¹ := by fun_prop
    exact hmul_cont.measurable.comp (hφ.comp hmap_meas)
  obtain ⟨ν, hν_mem, hν_prob⟩ :=
    minimax_lounici_identity_covClassLe hN hdN φA hφA_meas
  rcases hν_mem with ⟨_, hν_mem2, hν_mean, hν_le⟩
  set μ : Measure (EuclideanSpace ℝ (Fin d)) := ν.map A.toEuclideanLin
  have hcov_μ : TauCeti.covMatrix μ = A * TauCeti.covMatrix ν * Aᵀ :=
    covMatrix_map_toEuclideanLin hν_mem2 hν_mean A
  have hwhite_cov : A⁻¹ * TauCeti.covMatrix μ * A⁻¹ = TauCeti.covMatrix ν := by
    rw [hcov_μ, hA_tr]
    have hinv_l : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_unit
    have hinv_r : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_unit
    calc A⁻¹ * (A * TauCeti.covMatrix ν * A) * A⁻¹
        = (A⁻¹ * A) * TauCeti.covMatrix ν * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = TauCeti.covMatrix ν := by rw [hinv_l, hinv_r, Matrix.one_mul, Matrix.mul_one]
  have hpi_eq : (Measure.pi fun _ : Fin N ↦ μ) =
      (Measure.pi fun _ : Fin N ↦ ν).map (fun z i ↦ A.toEuclideanLin (z i)) :=
    pi_map_toEuclideanLin A ν
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hA_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  refine ⟨μ, ?_, ?_⟩
  · refine ⟨hμ_prob, ?_, ?_, ?_⟩
    · have hclm : MemLp (Matrix.toEuclideanCLM (𝕜 := ℝ) A) 2 ν :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp_memLp' hν_mem2
      exact (memLp_map_measure_iff aestronglyMeasurable_id
        hA_cont.measurable.aemeasurable).mpr hclm
    · have hint : ∫ x, x ∂μ = ∫ x, (Matrix.toEuclideanCLM (𝕜 := ℝ) A) x ∂ν :=
        integral_map hA_cont.measurable.aemeasurable aestronglyMeasurable_id
      rw [hint, ContinuousLinearMap.integral_comp_id_comm (hν_mem2.integrable one_le_two),
        hν_mean, map_zero]
    · rw [hcov_μ]
      have hsub : S - A * TauCeti.covMatrix ν * Aᵀ =
          A * (1 - TauCeti.covMatrix ν) * Aᵀ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hA_tr, hA_sq]
      rw [hsub]
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hν_le.mul_mul_conjTranspose_same A
  · have hmeas_pi : Measurable (fun z : Fin N → EuclideanSpace ℝ (Fin d) ↦
        fun i ↦ A.toEuclideanLin (z i)) :=
      Measurable.of_eval fun i ↦ hA_cont.measurable.comp (measurable_pi_apply i)
    have hset_meas : MeasurableSet
        {y : Fin N → EuclideanSpace ℝ (Fin d) |
          louniciKappa * Real.sqrt ((d : ℝ) / (N : ℝ)) ≤
            opNorm (A⁻¹ * φ y δ * A⁻¹ - A⁻¹ * TauCeti.covMatrix μ * A⁻¹)} := by
      have hcont : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦
          opNorm (A⁻¹ * M * A⁻¹ - A⁻¹ * TauCeti.covMatrix μ * A⁻¹) :=
        continuous_opNorm'.comp (by fun_prop)
      exact measurableSet_le measurable_const (hcont.measurable.comp hφ)
    have hpre : ((fun z : Fin N → EuclideanSpace ℝ (Fin d) ↦ fun i ↦ A.toEuclideanLin (z i)) ⁻¹'
        {y | louniciKappa * Real.sqrt ((d : ℝ) / (N : ℝ)) ≤
          opNorm (A⁻¹ * φ y δ * A⁻¹ - A⁻¹ * TauCeti.covMatrix μ * A⁻¹)}) =
        {z | louniciKappa * Real.sqrt ((d : ℝ) / (N : ℝ)) ≤
          opNorm (φA z δ - TauCeti.covMatrix ν)} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, φA, hwhite_cov]
    rw [hpi_eq, measureReal_def, Measure.map_apply hmeas_pi hset_meas, ← measureReal_def, hpre]
    exact hν_prob

/-! ### 4. Repaired Strong-Term Lower Bound (`prop_lowerbound_strongterm`) -/

/-- Absolute constant `c₁(γ) = max 1 (max 0 γ)` in the first branch of
`prop_lowerbound_strongterm` (`main.tex:339`). -/
def strongTermConst (γ : ℝ) : ℝ := max 1 (max 0 γ)

/-- Index multiplier `κ₀(γ) = ((strongTermConst γ + max 0 γ) / louniciKappa)^2 + 1` in the second
branch of `prop_lowerbound_strongterm` (`main.tex:339,400,412`), correcting the missing
square in `main.tex:400,412`. -/
noncomputable def strongTermIdxConst (γ : ℝ) : ℝ :=
  ((strongTermConst γ + max 0 γ) / louniciKappa) ^ 2 + 1

lemma strongTermConst_def (γ : ℝ) : strongTermConst γ = max 1 (max 0 γ) := rfl

lemma strongTermIdxConst_def (γ : ℝ) :
    strongTermIdxConst γ = ((strongTermConst γ + max 0 γ) / louniciKappa) ^ 2 + 1 := rfl

lemma strongTermConst_pos (γ : ℝ) : 0 < strongTermConst γ := by
  rw [strongTermConst_def]
  exact lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

lemma strongTermIdxConst_pos (γ : ℝ) : 0 < strongTermIdxConst γ := by
  rw [strongTermIdxConst_def]
  positivity

private lemma fin_downward_mem_iff_lt_card {d : ℕ} (F : Finset (Fin d))
    (hdown : ∀ i j : Fin d, i ∈ F → j.1 ≤ i.1 → j ∈ F) (i : Fin d) :
    i ∈ F ↔ i.1 < F.card := by
  have hcard_lt : ∀ m : ℕ, m ≤ d → (Finset.univ.filter (fun j : Fin d ↦ j.1 < m)).card = m := by
    intro m hm
    have hbij : (Finset.univ.filter (fun j : Fin d ↦ j.1 < m)).card = (Finset.range m).card :=
      Finset.card_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hm⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    simpa using hbij
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1 + 1) ⊆ F :=
      fun j hj ↦ hdown i j hi (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2)
    have hc := Finset.card_le_card hsub
    rw [hcard_lt (i.1 + 1) i.2] at hc
    omega
  · intro hilt
    by_contra hnot
    have hsub : F ⊆ Finset.univ.filter (fun j : Fin d ↦ j.1 < i.1) := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      exact hnot (hdown j i hj (not_lt.mp hge))
    have hc := Finset.card_le_card hsub
    rw [hcard_lt i.1 i.2.le] at hc
    omega

private lemma lower_bound_strong_term_large_tail {d N : ℕ} (hN : 1 ≤ N)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hφ_est : IsCovEstimator φ) {γ s δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ_beta : δ < louniciBeta) (hlog_ge1 : 1 ≤ Real.log (1 / δ))
    (hφ_meas : Measurable fun x ↦ φ x δ) (hs : 0 < s)
    (hrank_idx : Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)) ≤ N)
    (hr_eff : effectiveRank S ≤ (N : ℝ))
    (h_est : ∀ μ ∈ covClassSpec S, (Measure.pi fun _ : Fin N ↦ μ).real
      {x | ∃ u ∈ unitSphere d, γ * marginalVar μ u *
        Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s ≤
        |quadForm (φ x δ - TauCeti.covMatrix μ) u|} ≤ δ)
    {ℓ : ℕ} (hℓ_succ_le : ℓ + 1 ≤ Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)))
    (hlam1_pos : 0 < orderedEigenvalue S 1) (hlam_next_pos : 0 < orderedEigenvalue S (ℓ + 1))
    (htail_gt : (N : ℝ) * orderedEigenvalue S (ℓ + 1) < tailEigenSum S (ℓ + 1)) :
    (louniciKappa / 2) * Real.sqrt (orderedEigenvalue S
        (Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)))) *
      Real.sqrt (tailEigenSum S
        (Nat.floor (strongTermIdxConst γ * Real.log (1 / δ))) / (N : ℝ)) ≤ s := by
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsqrt_pos : 0 < Real.sqrt (Real.log (1 / δ) / (N : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos hlog_pos hN_pos)
  have hκ_pos : 0 < louniciKappa := by rw [louniciKappa_def]; norm_num
  have htail_pos : 0 < tailEigenSum S (ℓ + 1) :=
    lt_trans (mul_pos hN_pos hlam_next_pos) htail_gt
  have htail_le_tr : tailEigenSum S (ℓ + 1) ≤ S.trace :=
    (tailEigenSum_antitone hS (by omega)).trans_eq (tailEigenSum_one hS.isHermitian)
  have htr_pos : 0 < S.trace := lt_of_lt_of_le htail_pos htail_le_tr
  have htail_le_d : tailEigenSum S (ℓ + 1) ≤ (d : ℝ) * orderedEigenvalue S (ℓ + 1) := by
    rw [tailEigenSum_def]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    split_ifs with hi
    · exact orderedEigenvalue_antitone hS (by omega) hi
    · exact hlam_next_pos.le
  have hNd_le : N ≤ d := Nat.le_of_lt (Nat.cast_lt.mp
    (lt_of_mul_lt_mul_right (htail_gt.trans_le htail_le_d) hlam_next_pos.le))
  have hd_pos : 0 < d := lt_of_lt_of_le hN hNd_le
  set α : ℝ := S.trace / (N : ℝ)
  have hα_pos : 0 < α := div_pos htr_pos hN_pos
  have hα_le_lam1 : α ≤ orderedEigenvalue S 1 := by
    rw [effectiveRank_def, div_le_iff₀ hlam1_pos] at hr_eff
    rw [div_le_iff₀ hN_pos]; linarith
  have hα_le_op : α ≤ opNorm S :=
    hα_le_lam1.trans_eq (orderedEigenvalue_one_eq_opNorm hd_pos hS)
  set k₀ : ℕ := Nat.floor (strongTermIdxConst γ * Real.log (1 / δ))
  have hlam_k₀_le : orderedEigenvalue S k₀ ≤ α :=
    (orderedEigenvalue_antitone hS (by omega) hℓ_succ_le).trans
      ((le_div_iff₀ hN_pos).mpr (by linarith))
  have htail_k₀_le : tailEigenSum S k₀ / (N : ℝ) ≤ α := div_le_div_of_nonneg_right
    ((tailEigenSum_antitone hS (by omega)).trans_eq (tailEigenSum_one hS.isHermitian)) hN_pos.le
  have hprod_le_α : Real.sqrt (orderedEigenvalue S k₀) *
      Real.sqrt (tailEigenSum S k₀ / (N : ℝ)) ≤ α :=
    (mul_le_mul (Real.sqrt_le_sqrt hlam_k₀_le) (Real.sqrt_le_sqrt htail_k₀_le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hα_pos.le)
  let D_N : Matrix (Fin N) (Fin N) ℝ := α • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hDN_psd : D_N.PosSemidef := Matrix.PosSemidef.one.smul hα_pos.le
  have hDN_op : opNorm D_N = α := by
    rw [opNorm_smul, opNorm_one_eq_one hN, abs_of_pos hα_pos, mul_one]
  have hDN_tr : D_N.trace = S.trace := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
    exact mul_div_cancel₀ _ hN_pos.ne'
  have hDN_erank : effectiveRank D_N = (N : ℝ) := by
    rw [effectiveRank_def, orderedEigenvalue_one_eq_opNorm hN hDN_psd, hDN_op, hDN_tr]
    exact div_div_cancel₀ htr_pos.ne'
  let L_N : Matrix (Fin d) (Fin N) ℝ := eigenOrthMatrix hS * embedMatrix hNd_le
  have h0_N_le_d : 0 + N ≤ d := by simpa using hNd_le
  have hemb_eq : embedMatrix hNd_le = offsetEmbedMatrix 0 h0_N_le_d := by
    ext i j; simp [embedMatrix_def, offsetEmbedMatrix_apply, Matrix.one_apply, Fin.ext_iff]
  let φ_N : (Fin N → EuclideanSpace ℝ (Fin N)) → ℝ → Matrix (Fin N) (Fin N) ℝ :=
    fun z t ↦ L_Nᵀ * φ (fun i ↦ L_N.toEuclideanLin (z i)) t * L_N
  have hLN_cont : Continuous L_N.toEuclideanLin :=
    LinearMap.continuous_of_finiteDimensional L_N.toEuclideanLin
  have hφN_meas : Measurable fun z ↦ φ_N z δ :=
    (by fun_prop : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦
      L_Nᵀ * M * L_N).measurable.comp (hφ_meas.comp
      (Measurable.of_eval fun i ↦ hLN_cont.measurable.comp (measurable_pi_apply i)))
  obtain ⟨ν_N, hνN_mem, hνN_prob⟩ :=
    minimax_lounici_covariance hN hDN_psd hDN_erank.le φ_N hφN_meas
  rcases hνN_mem with ⟨_, hνN_mem2, hνN_mean, hνN_op, hνN_tr⟩
  set μ_N : Measure (EuclideanSpace ℝ (Fin d)) := ν_N.map L_N.toEuclideanLin
  have hcov_μN : TauCeti.covMatrix μ_N = L_N * TauCeti.covMatrix ν_N * L_Nᵀ :=
    covMatrix_map_toEuclideanLin hνN_mem2 hνN_mean L_N
  have hμN_prob : IsProbabilityMeasure μ_N := ⟨by
    rw [Measure.map_apply hLN_cont.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμN_spec : μ_N ∈ covClassSpec S := by
    refine ⟨hμN_prob, (memLp_map_measure_iff aestronglyMeasurable_id
      hLN_cont.measurable.aemeasurable).mpr
      ((LinearMap.toContinuousLinearMap L_N.toEuclideanLin).comp_memLp' hνN_mem2), ?_, ?_, ?_⟩
    · have hint : ∫ x, x ∂μ_N =
          ∫ x, (LinearMap.toContinuousLinearMap L_N.toEuclideanLin) x ∂ν_N :=
        integral_map hLN_cont.measurable.aemeasurable aestronglyMeasurable_id
      rw [hint, ContinuousLinearMap.integral_comp_id_comm (hνN_mem2.integrable one_le_two),
        hνN_mean, map_zero]
    · rw [hcov_μN]; dsimp only [L_N]; rw [hemb_eq, opNorm_orthOffset_conj hS 0 h0_N_le_d]
      exact (hνN_op.trans_eq hDN_op).trans hα_le_op
    · rw [hcov_μN]; dsimp only [L_N]; rw [hemb_eq, trace_orthOffset_conj hS 0 h0_N_le_d]
      exact hνN_tr.trans_eq hDN_tr
  let E₁N : Set (Fin N → EuclideanSpace ℝ (Fin N)) :=
    {z | louniciKappa * opNorm D_N * Real.sqrt (effectiveRank D_N / (N : ℝ)) ≤
      opNorm (φ_N z δ - TauCeti.covMatrix ν_N)}
  let E₂N : Set (Fin N → EuclideanSpace ℝ (Fin N)) :=
    {z | ∃ u ∈ unitSphere d, γ * marginalVar μ_N u *
      Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s ≤
      |quadForm (φ (fun i ↦ L_N.toEuclideanLin (z i)) δ - TauCeti.covMatrix μ_N) u|}
  have hE₂N_le : (Measure.pi fun _ : Fin N ↦ ν_N).real E₂N ≤ δ := by
    have hf_meas : Measurable (fun z : Fin N → EuclideanSpace ℝ (Fin N) ↦
        fun i ↦ L_N.toEuclideanLin (z i)) :=
      Measurable.of_eval fun i ↦ hLN_cont.measurable.comp (measurable_pi_apply i)
    have hle_enn := Measure.le_map_apply (μ := Measure.pi fun _ : Fin N ↦ ν_N)
      hf_meas.aemeasurable
      {x | ∃ u ∈ unitSphere d, γ * marginalVar μ_N u *
        Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s ≤
        |quadForm (φ x δ - TauCeti.covMatrix μ_N) u|}
    rw [← pi_map_toEuclideanLin L_N ν_N] at hle_enn
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hle_enn).trans (h_est μ_N hμN_spec)
  have hexN : ∃ z : Fin N → EuclideanSpace ℝ (Fin N), z ∈ E₁N ∧ z ∉ E₂N := by
    by_contra hall; push Not at hall
    linarith [hνN_prob, hE₂N_le, hδ_beta,
      measureReal_mono (fun z hz ↦ hall z hz) (μ := Measure.pi fun _ : Fin N ↦ ν_N)]
  obtain ⟨z, hz1, hz2⟩ := hexN
  simp only [E₁N, Set.mem_ofPred_eq] at hz1
  simp only [E₂N, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hz2
  have hLN_orth : L_Nᵀ * L_N = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (eigenOrthMatrix hS)ᵀ,
      eigenOrthMatrix_transpose_mul_self hS, Matrix.one_mul, embedMatrix_transpose_mul_self hNd_le]
  have hMN_herm : (φ_N z δ - TauCeti.covMatrix ν_N).IsHermitian := by
    have hφN_psd : (φ_N z δ).PosSemidef := by
      have : φ_N z δ = L_Nᴴ * φ (fun i ↦ L_N.toEuclideanLin (z i)) δ * L_N := by
        simp [φ_N, Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [this]
      exact (hφ_est _ δ hδ0 hδ1).conjTranspose_mul_mul_same L_N
    exact hφN_psd.isHermitian.sub (TauCeti.posSemidef_covMatrix ν_N hνN_mem2).isHermitian
  have hMN_op : opNorm (φ_N z δ - TauCeti.covMatrix ν_N) ≤
      max 0 γ * α * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s := by
    refine opNorm_le_of_forall_quadForm hMN_herm (by positivity) fun v hv ↦ ?_
    rw [mem_unitSphere_iff] at hv
    set u : EuclideanSpace ℝ (Fin d) := L_N.toEuclideanLin v
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u, L_N]
      rw [hemb_eq, norm_orthOffset_toEuclideanLin hS 0 h0_N_le_d, hv]
    have hquad_eq : quadForm (φ_N z δ - TauCeti.covMatrix ν_N) v =
        quadForm (φ (fun i ↦ L_N.toEuclideanLin (z i)) δ - TauCeti.covMatrix μ_N) u := by
      have hcov_proj : L_Nᵀ * TauCeti.covMatrix μ_N * L_N = TauCeti.covMatrix ν_N := by
        calc L_Nᵀ * TauCeti.covMatrix μ_N * L_N
            = (L_Nᵀ * L_N) * TauCeti.covMatrix ν_N * (L_Nᵀ * L_N) := by
              rw [hcov_μN]; simp only [Matrix.mul_assoc]
          _ = TauCeti.covMatrix ν_N := by rw [hLN_orth, Matrix.one_mul, Matrix.mul_one]
      have hsub : φ_N z δ - TauCeti.covMatrix ν_N =
          L_Nᵀ * (φ (fun i ↦ L_N.toEuclideanLin (z i)) δ - TauCeti.covMatrix μ_N) * L_N := by
        simp only [φ_N, Matrix.mul_sub, Matrix.sub_mul, hcov_proj]
      rw [hsub, quadForm_def, quadForm_def, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
      simpa [u, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.inner_toEuclideanLin_toEuclideanLin L_N
          (φ (fun i ↦ L_N.toEuclideanLin (z i)) δ - TauCeti.covMatrix μ_N) v).symm
    have hmvar_le : marginalVar μ_N u ≤ α := by
      rw [marginalVar_eq_quadForm_covMatrix hμN_spec.2.1 hμN_spec.2.2.1 u]
      have hle := abs_inner_toEuclideanLin_le_opNorm (TauCeti.covMatrix μ_N) u u
      rw [← quadForm_def, hu_norm, mul_one, mul_one] at hle
      calc quadForm (TauCeti.covMatrix μ_N) u ≤ opNorm (TauCeti.covMatrix μ_N) :=
            (le_abs_self _).trans hle
        _ = opNorm (TauCeti.covMatrix ν_N) := by
            rw [hcov_μN]; dsimp only [L_N]; rw [hemb_eq, opNorm_orthOffset_conj hS 0 h0_N_le_d]
        _ ≤ α := hνN_op.trans_eq hDN_op
    have hu_err := hz2 u ((mem_unitSphere_iff).mpr hu_norm)
    have hγ_le : γ * marginalVar μ_N u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ≤
        max 0 γ * α * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_max_right 0 γ)
        (marginalVar_nonneg μ_N u)).trans (mul_le_mul_of_nonneg_left hmvar_le
        (le_max_left 0 γ))) hsqrt_pos.le
    rw [hquad_eq]; linarith
  have hγ_sqrt_le : max 0 γ * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ≤ louniciKappa / 2 := by
    have hlt_N1 : strongTermIdxConst γ * Real.log (1 / δ) < (N : ℝ) + 1 := by
      have h1 := Nat.lt_floor_add_one (strongTermIdxConst γ * Real.log (1 / δ))
      have h2 : (k₀ : ℝ) ≤ N := by exact_mod_cast hrank_idx
      linarith
    set c : ℝ := (strongTermConst γ + max 0 γ) / louniciKappa
    have hc_pos : 0 < c :=
      div_pos (by linarith [strongTermConst_pos γ, le_max_left (0 : ℝ) γ]) hκ_pos
    have hlt_N : c ^ 2 * Real.log (1 / δ) < (N : ℝ) := by
      rw [strongTermIdxConst_def, add_mul, one_mul] at hlt_N1
      change c ^ 2 * Real.log (1 / δ) + Real.log (1 / δ) < (N : ℝ) + 1 at hlt_N1
      linarith
    have hsq_lt1 : (c * Real.sqrt (Real.log (1 / δ) / (N : ℝ))) ^ 2 < 1 := by
      rw [mul_pow, Real.sq_sqrt (div_pos hlog_pos hN_pos).le, ← mul_div_assoc, div_lt_one hN_pos]
      exact hlt_N
    have hc_sqrt_lt1 : c * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) < 1 := by
      by_contra hge; push Not at hge
      nlinarith [mul_nonneg hc_pos.le hsqrt_pos.le]
    have h2γ_le_c : 2 * max 0 γ ≤ strongTermConst γ + max 0 γ := by
      have hmax : max 0 γ ≤ strongTermConst γ := by
        rw [strongTermConst_def]; exact le_max_right 1 _
      linarith
    calc max 0 γ * Real.sqrt (Real.log (1 / δ) / (N : ℝ))
        = (louniciKappa / 2) * ((2 * max 0 γ / louniciKappa) *
            Real.sqrt (Real.log (1 / δ) / (N : ℝ))) := by field_simp [hκ_pos.ne']
      _ ≤ (louniciKappa / 2) * (c * Real.sqrt (Real.log (1 / δ) / (N : ℝ))) := by
          gcongr; exact div_le_div_of_nonneg_right h2γ_le_c hκ_pos.le
      _ ≤ louniciKappa / 2 := mul_le_of_le_one_right (by positivity) hc_sqrt_lt1.le
  have hhz1 : louniciKappa * α ≤ opNorm (φ_N z δ - TauCeti.covMatrix ν_N) := by
    rwa [mul_assoc, hDN_op, hDN_erank, div_self hN_pos.ne', Real.sqrt_one, mul_one] at hz1
  have hα_le_s : (louniciKappa / 2) * α ≤ s := by
    have hmul : max 0 γ * α * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ≤ (louniciKappa / 2) * α :=
      (mul_le_mul_of_nonneg_right hγ_sqrt_le hα_pos.le).trans_eq' (by ring)
    linarith
  calc (louniciKappa / 2) * Real.sqrt (orderedEigenvalue S k₀) *
        Real.sqrt (tailEigenSum S k₀ / (N : ℝ))
      = (louniciKappa / 2) * (Real.sqrt (orderedEigenvalue S k₀) *
          Real.sqrt (tailEigenSum S k₀ / (N : ℝ))) := by ring
    _ ≤ (louniciKappa / 2) * α := mul_le_mul_of_nonneg_left hprod_le_α (by positivity)
    _ ≤ s := hα_le_s

/-- Repaired Theorem `prop_lowerbound_strongterm` (`main.tex:330-416`): if `effectiveRank S ≤ N`
(and `⌊κ₀(γ) log(1/δ)⌋ ≤ N`) and an estimator `φ` achieves directional quadratic-form accuracy
`|uᵀ (φ - Σ_X) u| < γ σ²(u) √(log(1/δ)/N) + s` uniformly over `u ∈ S^{d-1}` with probability at
least `1 - δ` for every `X ∈ covClassSpec S`, then either
`s ≥ c₁(γ) λ_1 √(log(1/δ)/N)` or
`s ≥ (κ₁ / 2) √(λ_{⌊κ₀(γ) log(1/δ)⌋}) √(∑_{i ≥ ⌊κ₀(γ) log(1/δ)⌋} λ_i / N)`. -/
theorem lower_bound_strong_term {d N : ℕ} (hN : 1 ≤ N)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (hφ_est : IsCovEstimator φ)
    {γ s δ : ℝ} (hδ0 : 0 < δ) (hδ_beta : δ < louniciBeta) (hδ_exp : δ ≤ Real.exp (-1))
    (hφ_meas : Measurable fun x ↦ φ x δ) (hs : 0 < s)
    (hrank_idx : Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)) ≤ N)
    (hr_eff : effectiveRank S ≤ (N : ℝ))
    (h_est : ∀ μ ∈ covClassSpec S,
      (Measure.pi fun _ : Fin N ↦ μ).real
        {x | ∃ u ∈ unitSphere d,
          γ * marginalVar μ u *
            Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s ≤
          |quadForm (φ x δ - TauCeti.covMatrix μ) u|} ≤ δ) :
    strongTermConst γ * orderedEigenvalue S 1 *
        Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ≤ s ∨
      (louniciKappa / 2) *
        Real.sqrt (orderedEigenvalue S
          (Nat.floor (strongTermIdxConst γ * Real.log (1 / δ)))) *
        Real.sqrt (tailEigenSum S
          (Nat.floor (strongTermIdxConst γ * Real.log (1 / δ))) / (N : ℝ)) ≤ s := by
  by_cases hbranch1 : strongTermConst γ * orderedEigenvalue S 1 *
      Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ≤ s
  · exact Or.inl hbranch1
  · right
    push Not at hbranch1
    have hδ1 : δ < 1 := lt_trans hδ_beta (by rw [louniciBeta_def]; norm_num)
    have hlog_ge1 : 1 ≤ Real.log (1 / δ) := by
      have h1 : Real.exp 1 ≤ 1 / δ := by
        rw [le_div_iff₀ hδ0]
        calc Real.exp 1 * δ ≤ Real.exp 1 * Real.exp (-1) :=
              mul_le_mul_of_nonneg_left hδ_exp (Real.exp_pos 1).le
          _ = 1 := by rw [← Real.exp_add]; simp
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (1 / δ) := Real.log_le_log (Real.exp_pos 1) h1
    have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le zero_lt_one hlog_ge1
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hsqrt_pos : 0 < Real.sqrt (Real.log (1 / δ) / (N : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos hlog_pos hN_pos)
    have hs_pos : 0 < s := hs
    have hlam1_pos : 0 < orderedEigenvalue S 1 := by
      by_contra h0
      have h0' : orderedEigenvalue S 1 = 0 :=
        le_antisymm (not_lt.mp h0) (orderedEigenvalue_nonneg hS 1)
      rw [h0', mul_zero, zero_mul] at hbranch1
      linarith
    have hd_pos : 1 ≤ d := by
      by_contra hd0
      have hd0' : d = 0 := by omega
      rw [orderedEigenvalue_of_gt S (by omega)] at hlam1_pos
      exact lt_irrefl 0 hlam1_pos
    let pred : Fin d → Prop := fun i ↦
      s ≤ strongTermConst γ * orderedEigenvalue S (i.1 + 1) *
        Real.sqrt (Real.log (1 / δ) / (N : ℝ))
    let F : Finset (Fin d) := Finset.univ.filter pred
    set ℓ : ℕ := F.card
    have h0_mem : (⟨0, hd_pos⟩ : Fin d) ∈ F := by
      simp only [F, pred, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hbranch1.le
    have hℓ_pos : 1 ≤ ℓ := Finset.card_pos.mpr ⟨⟨0, hd_pos⟩, h0_mem⟩
    have hℓ_le_d : ℓ ≤ d := by
      calc ℓ = F.card := rfl
        _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ F
        _ = d := Fintype.card_fin d
    have hF_iff : ∀ i : Fin d, i ∈ F ↔ i.1 < ℓ := by
      refine fin_downward_mem_iff_lt_card F fun i j hi hji ↦ ?_
      simp only [F, pred, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (orderedEigenvalue_antitone hS (by omega) (by omega)) (strongTermConst_pos γ).le)
        hsqrt_pos.le)
    set ℓ₀ : ℕ := min ℓ N
    have hℓ₀_pos : 1 ≤ ℓ₀ := le_min hℓ_pos hN
    have hℓ₀_le_ℓ : ℓ₀ ≤ ℓ := min_le_left ℓ N
    have hℓ₀_le_d : ℓ₀ ≤ d := hℓ₀_le_ℓ.trans hℓ_le_d
    have hℓ₀_le_N : ℓ₀ ≤ N := min_le_right ℓ N
    have h0_ℓ₀_le_d : 0 + ℓ₀ ≤ d := by simpa using hℓ₀_le_d
    let D₀ : Matrix (Fin ℓ₀) (Fin ℓ₀) ℝ :=
      Matrix.diagonal (fun j : Fin ℓ₀ ↦ orderedEigenvalue S (j.1 + 1))
    have hD₀_eig_pos : ∀ j : Fin ℓ₀, 0 < orderedEigenvalue S (j.1 + 1) := by
      intro j
      have hj_lt_d : j.1 < d := lt_of_lt_of_le j.2 hℓ₀_le_d
      have hj_lt_ℓ : j.1 < ℓ := lt_of_lt_of_le j.2 hℓ₀_le_ℓ
      have hmem : (⟨j.1, hj_lt_d⟩ : Fin d) ∈ F :=
        (hF_iff ⟨j.1, hj_lt_d⟩).mpr hj_lt_ℓ
      simp only [F, pred, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      by_contra hle0
      have heq0 : orderedEigenvalue S (j.1 + 1) = 0 :=
        le_antisymm (not_lt.mp hle0) (orderedEigenvalue_nonneg hS _)
      rw [heq0, mul_zero, zero_mul] at hmem
      linarith
    have hD₀_pos : D₀.PosDef := Matrix.PosDef.diagonal hD₀_eig_pos
    let L₀ : Matrix (Fin d) (Fin ℓ₀) ℝ :=
      eigenOrthMatrix hS * offsetEmbedMatrix 0 h0_ℓ₀_le_d
    let φ₀ : (Fin N → EuclideanSpace ℝ (Fin ℓ₀)) → ℝ → Matrix (Fin ℓ₀) (Fin ℓ₀) ℝ :=
      fun z t ↦ L₀ᵀ * φ (fun i ↦ L₀.toEuclideanLin (z i)) t * L₀
    have hL₀_cont : Continuous L₀.toEuclideanLin :=
      LinearMap.continuous_of_finiteDimensional L₀.toEuclideanLin
    have hφ₀_meas : Measurable fun z ↦ φ₀ z δ := by
      have hmap : Measurable (fun z : Fin N → EuclideanSpace ℝ (Fin ℓ₀) ↦
          fun i ↦ L₀.toEuclideanLin (z i)) :=
        Measurable.of_eval fun i ↦ hL₀_cont.measurable.comp (measurable_pi_apply i)
      have hmul : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ L₀ᵀ * M * L₀ := by fun_prop
      exact hmul.measurable.comp (hφ_meas.comp hmap)
    obtain ⟨ν₀, hν₀_mem, hν₀_prob⟩ :=
      minimax_covariance_whitened hN hℓ₀_le_N hD₀_pos φ₀ hφ₀_meas
    rcases hν₀_mem with ⟨_, hν₀_mem2, hν₀_mean, hν₀_le⟩
    set μ₀ : Measure (EuclideanSpace ℝ (Fin d)) := ν₀.map L₀.toEuclideanLin
    have hcov_μ₀ : TauCeti.covMatrix μ₀ = L₀ * TauCeti.covMatrix ν₀ * L₀ᵀ :=
      covMatrix_map_toEuclideanLin hν₀_mem2 hν₀_mean L₀
    have hμ₀_prob : IsProbabilityMeasure μ₀ :=
      ⟨by rw [Measure.map_apply hL₀_cont.measurable MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have hμ₀_le : μ₀ ∈ covClassLe S := by
      refine ⟨hμ₀_prob, ?_, ?_, ?_⟩
      · have hclm : MemLp (LinearMap.toContinuousLinearMap L₀.toEuclideanLin) 2 ν₀ :=
          (LinearMap.toContinuousLinearMap L₀.toEuclideanLin).comp_memLp' hν₀_mem2
        exact (memLp_map_measure_iff aestronglyMeasurable_id
          hL₀_cont.measurable.aemeasurable).mpr hclm
      · have hint : ∫ x, x ∂μ₀ =
            ∫ x, (LinearMap.toContinuousLinearMap L₀.toEuclideanLin) x ∂ν₀ :=
          integral_map hL₀_cont.measurable.aemeasurable aestronglyMeasurable_id
        rw [hint, ContinuousLinearMap.integral_comp_id_comm (hν₀_mem2.integrable one_le_two),
          hν₀_mean, map_zero]
      · rw [hcov_μ₀]
        set U : Matrix (Fin d) (Fin d) ℝ := eigenOrthMatrix hS
        set P : Matrix (Fin d) (Fin ℓ₀) ℝ := offsetEmbedMatrix 0 h0_ℓ₀_le_d
        set D : Matrix (Fin d) (Fin d) ℝ :=
          Matrix.diagonal (fun j : Fin d ↦ orderedEigenvalue S (j.1 + 1))
        have hS_decomp : S = U * D * Uᵀ := (eigenOrthMatrix_conj_eq hS).symm
        have hP_D₀ : P * D₀ * Pᵀ =
            Matrix.diagonal (fun i : Fin d ↦
              if hi : 0 ≤ i.1 ∧ i.1 < 0 + ℓ₀ then orderedEigenvalue S (i.1 + 1) else 0) := by
          simpa [D₀] using offsetEmbedMatrix_conj_diagonal 0 h0_ℓ₀_le_d
            (fun j : Fin ℓ₀ ↦ orderedEigenvalue S (j.1 + 1))
        have hD_sub_psd : (D - P * D₀ * Pᵀ).PosSemidef := by
          rw [hP_D₀]
          have hdiag_sub : (Matrix.diagonal (fun j : Fin d ↦ orderedEigenvalue S (j.1 + 1)) -
              Matrix.diagonal (fun i : Fin d ↦
                if hi : 0 ≤ i.1 ∧ i.1 < 0 + ℓ₀ then orderedEigenvalue S (i.1 + 1) else 0)) =
              Matrix.diagonal (fun i : Fin d ↦ orderedEigenvalue S (i.1 + 1) -
                if hi : 0 ≤ i.1 ∧ i.1 < 0 + ℓ₀ then orderedEigenvalue S (i.1 + 1) else 0) := by
            ext a b; simp [Matrix.diagonal_apply]; split_ifs <;> simp
          rw [hdiag_sub]
          refine Matrix.PosSemidef.diagonal fun i ↦ ?_
          split_ifs
          · simp
          · rw [sub_zero]; exact orderedEigenvalue_nonneg hS (i.1 + 1)
        have hP_diff_psd : (P * (D₀ - TauCeti.covMatrix ν₀) * Pᵀ).PosSemidef := by
          have : P * (D₀ - TauCeti.covMatrix ν₀) * Pᵀ =
              P * (D₀ - TauCeti.covMatrix ν₀) * Pᴴ := by
            simp [Matrix.conjTranspose_eq_transpose_of_trivial]
          rw [this]
          exact hν₀_le.mul_mul_conjTranspose_same P
        have hsum_psd : ((D - P * D₀ * Pᵀ) + P * (D₀ - TauCeti.covMatrix ν₀) * Pᵀ).PosSemidef :=
          hD_sub_psd.add hP_diff_psd
        have hconj_eq : S - L₀ * TauCeti.covMatrix ν₀ * L₀ᵀ =
            U * ((D - P * D₀ * Pᵀ) + P * (D₀ - TauCeti.covMatrix ν₀) * Pᵀ) * Uᴴ := by
          rw [hS_decomp, Matrix.conjTranspose_eq_transpose_of_trivial]
          simp only [L₀, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
            Matrix.add_mul, Matrix.mul_assoc]
          abel
        rw [hconj_eq]
        exact hsum_psd.mul_mul_conjTranspose_same U
    have hμ₀_spec : μ₀ ∈ covClassSpec S := covClassLe_subset_covClassSpec hμ₀_le
    have hL₀_orth : L₀ᵀ * L₀ = 1 := by
      calc L₀ᵀ * L₀ = (offsetEmbedMatrix 0 h0_ℓ₀_le_d)ᵀ *
            ((eigenOrthMatrix hS)ᵀ * eigenOrthMatrix hS) * offsetEmbedMatrix 0 h0_ℓ₀_le_d := by
            simp only [L₀, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by
            rw [eigenOrthMatrix_transpose_mul_self hS, Matrix.mul_one,
              offsetEmbedMatrix_transpose_mul_self 0 h0_ℓ₀_le_d]
    have hL₀_S : L₀ᵀ * S * L₀ = D₀ := by
      simpa [L₀, D₀] using orthOffset_transpose_mul_S hS 0 h0_ℓ₀_le_d
    set A₀ : Matrix (Fin ℓ₀) (Fin ℓ₀) ℝ := CFC.sqrt D₀
    have hA₀_psd : A₀.PosSemidef := cfc_sqrt_posSemidef D₀
    have hA₀_tr : A₀ᵀ = A₀ := by
      ext i j
      have h := congrFun (congrFun hA₀_psd.isHermitian i) j
      simpa [Matrix.conjTranspose] using h
    have hA₀_sq : A₀ * A₀ = D₀ := cfc_sqrt_mul_self hD₀_pos.posSemidef
    have hA₀_pos : A₀.PosDef := posDef_cfc_sqrt hD₀_pos
    have hA₀_unit : IsUnit A₀.det := hA₀_pos.det_pos.ne'.isUnit
    have hA₀_mul_inv : A₀ * A₀⁻¹ = 1 := Matrix.mul_nonsing_inv A₀ hA₀_unit
    have hA₀_inv_tr : A₀⁻¹ᵀ = A₀⁻¹ := by
      calc A₀⁻¹ᵀ = (A₀ᵀ)⁻¹ := Matrix.transpose_nonsing_inv A₀
        _ = A₀⁻¹ := by rw [hA₀_tr]
    have hA₀_inv_herm : A₀⁻¹.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hA₀_inv_tr]
    have hℓ₀_bound : (ℓ₀ : ℝ) ≤
        ((strongTermConst γ + max 0 γ) / louniciKappa) ^ 2 * Real.log (1 / δ) := by
      let E₁ : Set (Fin N → EuclideanSpace ℝ (Fin ℓ₀)) :=
        {z | louniciKappa * Real.sqrt ((ℓ₀ : ℝ) / (N : ℝ)) ≤
          opNorm (A₀⁻¹ * φ₀ z δ * A₀⁻¹ - A₀⁻¹ * TauCeti.covMatrix ν₀ * A₀⁻¹)}
      let E₂ : Set (Fin N → EuclideanSpace ℝ (Fin ℓ₀)) :=
        {z | ∃ u ∈ unitSphere d,
          γ * marginalVar μ₀ u *
            Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s ≤
          |quadForm (φ (fun i ↦ L₀.toEuclideanLin (z i)) δ - TauCeti.covMatrix μ₀) u|}
      have hmap_pi : (Measure.pi fun _ : Fin N ↦ μ₀) =
          (Measure.pi fun _ : Fin N ↦ ν₀).map (fun z i ↦ L₀.toEuclideanLin (z i)) :=
        pi_map_toEuclideanLin L₀ ν₀
      have hE₂_le : (Measure.pi fun _ : Fin N ↦ ν₀).real E₂ ≤ δ := by
        let f : (Fin N → EuclideanSpace ℝ (Fin ℓ₀)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
          fun z i ↦ L₀.toEuclideanLin (z i)
        let Ed : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
          {x | ∃ u ∈ unitSphere d,
            γ * marginalVar μ₀ u *
              Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s ≤
            |quadForm (φ x δ - TauCeti.covMatrix μ₀) u|}
        have hf_meas : Measurable f :=
          Measurable.of_eval fun i ↦ hL₀_cont.measurable.comp (measurable_pi_apply i)
        have hle_enn : (Measure.pi fun _ : Fin N ↦ ν₀) E₂ ≤ (Measure.pi fun _ : Fin N ↦ μ₀) Ed := by
          rw [hmap_pi]
          exact Measure.le_map_apply hf_meas.aemeasurable Ed
        have hfin : (Measure.pi fun _ : Fin N ↦ μ₀) Ed ≠ ⊤ := measure_ne_top _ _
        have hle_real : (Measure.pi fun _ : Fin N ↦ ν₀).real E₂ ≤
            (Measure.pi fun _ : Fin N ↦ μ₀).real Ed :=
          ENNReal.toReal_mono hfin hle_enn
        exact hle_real.trans (h_est μ₀ hμ₀_spec)
      have hex : ∃ z : Fin N → EuclideanSpace ℝ (Fin ℓ₀), z ∈ E₁ ∧ z ∉ E₂ := by
        by_contra hall
        push Not at hall
        have hsub : E₁ ⊆ E₂ := fun z hz ↦ hall z hz
        have hle := measureReal_mono hsub (μ := Measure.pi fun _ : Fin N ↦ ν₀)
        linarith [hν₀_prob, hE₂_le, hδ_beta]
      obtain ⟨z, hz1, hz2⟩ := hex
      simp only [E₁, Set.mem_ofPred_eq] at hz1
      simp only [E₂, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hz2
      set M : Matrix (Fin ℓ₀) (Fin ℓ₀) ℝ :=
        A₀⁻¹ * φ₀ z δ * A₀⁻¹ - A₀⁻¹ * TauCeti.covMatrix ν₀ * A₀⁻¹
      have hM_herm : M.IsHermitian := by
        have hφ₀_psd : (φ₀ z δ).PosSemidef := by
          have : φ₀ z δ = L₀ᴴ * φ (fun i ↦ L₀.toEuclideanLin (z i)) δ * L₀ := by
            simp [φ₀, Matrix.conjTranspose_eq_transpose_of_trivial]
          rw [this]
          exact (hφ_est _ δ hδ0 hδ1).conjTranspose_mul_mul_same L₀
        have h1 : (A₀⁻¹ * φ₀ z δ * A₀⁻¹).IsHermitian := by
          rw [show A₀⁻¹ * φ₀ z δ * A₀⁻¹ = A₀⁻¹ᴴ * φ₀ z δ * A₀⁻¹ by rw [hA₀_inv_herm]]
          exact (hφ₀_psd.conjTranspose_mul_mul_same A₀⁻¹).isHermitian
        have h2 : (A₀⁻¹ * TauCeti.covMatrix ν₀ * A₀⁻¹).IsHermitian := by
          rw [show A₀⁻¹ * TauCeti.covMatrix ν₀ * A₀⁻¹ =
            A₀⁻¹ᴴ * TauCeti.covMatrix ν₀ * A₀⁻¹ by rw [hA₀_inv_herm]]
          exact ((TauCeti.posSemidef_covMatrix ν₀ hν₀_mem2).conjTranspose_mul_mul_same
            A₀⁻¹).isHermitian
        exact h1.sub h2
      have hM_op : opNorm M ≤ (strongTermConst γ + max 0 γ) *
          Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := by
        refine opNorm_le_of_forall_quadForm hM_herm
          (mul_nonneg (by linarith [strongTermConst_pos γ, le_max_left (0 : ℝ) γ]) hsqrt_pos.le)
          fun v hv ↦ ?_
        rw [mem_unitSphere_iff] at hv
        set w : EuclideanSpace ℝ (Fin ℓ₀) := A₀⁻¹.toEuclideanLin v
        have hw_ne : w ≠ 0 := by
          intro hw0
          have hv0 : v = 0 := by
            calc v = (A₀ * A₀⁻¹).toEuclideanLin v := by
                  rw [hA₀_mul_inv, toEuclideanLin_one_apply]
              _ = A₀.toEuclideanLin w := toEuclideanLin_mul_apply A₀ A₀⁻¹ v
              _ = 0 := by rw [hw0, map_zero]
          simp [hv0] at hv
        have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
        set u : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • L₀.toEuclideanLin w
        have hu_norm : ‖u‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, norm_orthOffset_toEuclideanLin hS 0 h0_ℓ₀_le_d,
            inv_mul_cancel₀ hw_pos.ne']
        have hu_mem : u ∈ unitSphere d := (mem_unitSphere_iff).mpr hu_norm
        have hquad_M : quadForm M v = ‖w‖ ^ 2 *
            quadForm (φ (fun i ↦ L₀.toEuclideanLin (z i)) δ - TauCeti.covMatrix μ₀) u := by
          have hcov_proj : L₀ᵀ * TauCeti.covMatrix μ₀ * L₀ = TauCeti.covMatrix ν₀ := by
            calc L₀ᵀ * TauCeti.covMatrix μ₀ * L₀
                = (L₀ᵀ * L₀) * TauCeti.covMatrix ν₀ * (L₀ᵀ * L₀) := by
                  rw [hcov_μ₀]
                  simp only [Matrix.mul_assoc]
              _ = TauCeti.covMatrix ν₀ := by rw [hL₀_orth, Matrix.one_mul, Matrix.mul_one]
          have hM_eq : M = A₀⁻¹ * (L₀ᵀ * (φ (fun i ↦ L₀.toEuclideanLin (z i)) δ -
              TauCeti.covMatrix μ₀) * L₀) * A₀⁻¹ := by
            simp only [M, φ₀, Matrix.mul_sub, Matrix.sub_mul, hcov_proj]
          set B_mid : Matrix (Fin ℓ₀) (Fin ℓ₀) ℝ :=
            L₀ᵀ * (φ (fun i ↦ L₀.toEuclideanLin (z i)) δ - TauCeti.covMatrix μ₀) * L₀
          have h1 : quadForm M v = quadForm B_mid w := by
            rw [hM_eq, quadForm_def, quadForm_def, toEuclideanLin_mul_apply,
              toEuclideanLin_mul_apply]
            exact ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA₀_inv_herm) v
              (B_mid.toEuclideanLin w)).symm
          have h2 : quadForm B_mid w =
              quadForm (φ (fun i ↦ L₀.toEuclideanLin (z i)) δ - TauCeti.covMatrix μ₀)
                (L₀.toEuclideanLin w) := by
            dsimp only [B_mid]
            rw [quadForm_def, quadForm_def]
            have h := Matrix.inner_toEuclideanLin_toEuclideanLin L₀
              (φ (fun i ↦ L₀.toEuclideanLin (z i)) δ - TauCeti.covMatrix μ₀) w
            rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
            exact h.symm
          have h3 : L₀.toEuclideanLin w = ‖w‖ • u := by
            simp only [u, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
          rw [h1, h2, h3, quadForm_smul]
        have hquad_S : quadForm S u * ‖w‖ ^ 2 = 1 := by
          have hSu : quadForm S u = ‖w‖⁻¹ ^ 2 * quadForm S (L₀.toEuclideanLin w) := by
            simpa [u] using quadForm_smul S ‖w‖⁻¹ (L₀.toEuclideanLin w)
          have hSLw : quadForm S (L₀.toEuclideanLin w) = quadForm D₀ w := by
            rw [← hL₀_S, quadForm_def, quadForm_def]
            have h := Matrix.inner_toEuclideanLin_toEuclideanLin L₀ S w
            rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
            exact h
          have hD₀w : quadForm D₀ w = 1 := by
            rw [← hA₀_sq, quadForm_def, toEuclideanLin_mul_apply]
            have hadj : ⟪w, A₀.toEuclideanLin (A₀.toEuclideanLin w)⟫ =
                ⟪A₀.toEuclideanLin w, A₀.toEuclideanLin w⟫ :=
              ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA₀_psd.isHermitian) w
                (A₀.toEuclideanLin w)).symm
            have hAw : A₀.toEuclideanLin w = v := by
              rw [← toEuclideanLin_mul_apply, hA₀_mul_inv, toEuclideanLin_one_apply]
            rw [hadj, hAw, real_inner_self_eq_norm_sq, hv, one_pow]
          rw [hSu, hSLw, hD₀w, mul_one]
          field_simp [hw_pos.ne']
        have hquad_S_ge : orderedEigenvalue S ℓ₀ ≤ quadForm S u := by
          have hSu : quadForm S u = ‖w‖⁻¹ ^ 2 * quadForm D₀ w := by
            have h1 : quadForm S u = ‖w‖⁻¹ ^ 2 * quadForm S (L₀.toEuclideanLin w) := by
              simpa [u] using quadForm_smul S ‖w‖⁻¹ (L₀.toEuclideanLin w)
            have h2 : quadForm S (L₀.toEuclideanLin w) = quadForm D₀ w := by
              rw [← hL₀_S, quadForm_def, quadForm_def]
              have h := Matrix.inner_toEuclideanLin_toEuclideanLin L₀ S w
              rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
              exact h
            rw [h1, h2]
          have hsum_w : (∑ j : Fin ℓ₀, w.ofLp j ^ 2) = ‖w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [Real.norm_eq_abs, sq_abs]
          have hD₀w_ge : orderedEigenvalue S ℓ₀ * ‖w‖ ^ 2 ≤ quadForm D₀ w := by
            rw [quadForm_eq_dotProduct]
            have hdot : w.ofLp ⬝ᵥ D₀ *ᵥ w.ofLp =
                ∑ j : Fin ℓ₀, orderedEigenvalue S (j.1 + 1) * w.ofLp j ^ 2 := by
              simp only [dotProduct, Matrix.mulVec_diagonal, D₀]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hdot, ← hsum_w, Finset.mul_sum]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (orderedEigenvalue_antitone hS (by omega) (by omega)) (sq_nonneg _)
          rw [hSu]
          calc orderedEigenvalue S ℓ₀
              = ‖w‖⁻¹ ^ 2 * (orderedEigenvalue S ℓ₀ * ‖w‖ ^ 2) := by
                field_simp [hw_pos.ne']
            _ ≤ ‖w‖⁻¹ ^ 2 * quadForm D₀ w := by gcongr
        have hs_le_S : s ≤ strongTermConst γ * quadForm S u *
            Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := by
          have hlt_d : ℓ₀ - 1 < d := by dsimp only [ℓ₀] at hℓ₀_le_d ⊢; omega
          have hlt_ℓ : ℓ₀ - 1 < ℓ := by dsimp only [ℓ₀] at hℓ₀_le_ℓ ⊢; omega
          have hmem : (⟨ℓ₀ - 1, hlt_d⟩ : Fin d) ∈ F :=
            (hF_iff ⟨ℓ₀ - 1, hlt_d⟩).mpr hlt_ℓ
          simp only [F, pred, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          have hidx : ℓ₀ - 1 + 1 = ℓ₀ := by dsimp only [ℓ₀] at hℓ₀_pos ⊢; omega
          rw [hidx] at hmem
          calc s ≤ strongTermConst γ * orderedEigenvalue S ℓ₀ *
                Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := hmem
            _ ≤ strongTermConst γ * quadForm S u *
                Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := by
                gcongr
                exact (strongTermConst_pos γ).le
        have hmvar_le : marginalVar μ₀ u ≤ quadForm S u := by
          rw [marginalVar_eq_quadForm_covMatrix hμ₀_le.2.1 hμ₀_le.2.2.1 u]
          have hsub_nn : 0 ≤ quadForm (S - TauCeti.covMatrix μ₀) u :=
            quadForm_nonneg_of_posSemidef hμ₀_le.2.2.2 u
          rw [quadForm_def, map_sub, LinearMap.sub_apply, inner_sub_right] at hsub_nn
          rw [quadForm_def, quadForm_def]
          linarith
        have hu_err := hz2 u hu_mem
        have hγ_le : γ * marginalVar μ₀ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ≤
            max 0 γ * quadForm S u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := by
          have h1 : γ * marginalVar μ₀ u ≤ max 0 γ * quadForm S u :=
            calc γ * marginalVar μ₀ u ≤ max 0 γ * marginalVar μ₀ u :=
                  mul_le_mul_of_nonneg_right (le_max_right 0 γ) (marginalVar_nonneg μ₀ u)
              _ ≤ max 0 γ * quadForm S u :=
                  mul_le_mul_of_nonneg_left hmvar_le (le_max_left 0 γ)
          exact mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
        rw [hquad_M, abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc ‖w‖ ^ 2 * |quadForm (φ (fun i ↦ L₀.toEuclideanLin (z i)) δ -
                TauCeti.covMatrix μ₀) u|
            ≤ ‖w‖ ^ 2 * (max 0 γ * quadForm S u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
                s) := by gcongr; linarith
          _ ≤ ‖w‖ ^ 2 * (max 0 γ * quadForm S u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
                strongTermConst γ * quadForm S u *
                  Real.sqrt (Real.log (1 / δ) / (N : ℝ))) := by gcongr
          _ = (quadForm S u * ‖w‖ ^ 2) * ((strongTermConst γ + max 0 γ) *
                Real.sqrt (Real.log (1 / δ) / (N : ℝ))) := by ring
          _ = (strongTermConst γ + max 0 γ) * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := by
                rw [hquad_S, one_mul]
      have hrate : louniciKappa * Real.sqrt ((ℓ₀ : ℝ) / (N : ℝ)) ≤
          (strongTermConst γ + max 0 γ) * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) :=
        hz1.trans hM_op
      have hκ_pos : 0 < louniciKappa := by rw [louniciKappa_def]; norm_num
      have hdiv : Real.sqrt ((ℓ₀ : ℝ) / (N : ℝ)) ≤
          ((strongTermConst γ + max 0 γ) / louniciKappa) *
            Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ_pos]
        linarith
      have hrhs_nn : 0 ≤ ((strongTermConst γ + max 0 γ) / louniciKappa) *
          Real.sqrt (Real.log (1 / δ) / (N : ℝ)) :=
        mul_nonneg (div_nonneg (add_nonneg (strongTermConst_pos γ).le (le_max_left 0 γ)) hκ_pos.le)
          (Real.sqrt_nonneg _)
      have hsq : (ℓ₀ : ℝ) / (N : ℝ) ≤
          (((strongTermConst γ + max 0 γ) / louniciKappa) *
            Real.sqrt (Real.log (1 / δ) / (N : ℝ))) ^ 2 := by
        calc (ℓ₀ : ℝ) / (N : ℝ)
            = Real.sqrt ((ℓ₀ : ℝ) / (N : ℝ)) ^ 2 :=
              (Real.sq_sqrt (div_nonneg (Nat.cast_nonneg ℓ₀) hN_pos.le)).symm
          _ ≤ (((strongTermConst γ + max 0 γ) / louniciKappa) *
                Real.sqrt (Real.log (1 / δ) / (N : ℝ))) ^ 2 :=
              sq_le_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _),
                abs_of_nonneg hrhs_nn]; exact hdiv)
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hN_pos.le),
        ← mul_div_assoc, div_le_div_iff_of_pos_right hN_pos] at hsq
      exact hsq
    set k₀ : ℕ := Nat.floor (strongTermIdxConst γ * Real.log (1 / δ))
    have hℓ₀_lt_k₀ : (ℓ₀ : ℝ) + 1 ≤ strongTermIdxConst γ * Real.log (1 / δ) := by
      have h1 : (1 : ℝ) ≤ Real.log (1 / δ) := hlog_ge1
      rw [strongTermIdxConst_def, add_mul, one_mul]
      linarith
    have hℓ₀_succ_le : ℓ₀ + 1 ≤ k₀ :=
      Nat.le_floor (by exact_mod_cast hℓ₀_lt_k₀)
    have hℓ_eq : ℓ₀ = ℓ := by
      have hlt_N : ℓ₀ < N := by omega
      have hmin : min ℓ N = ℓ := min_eq_left (by omega)
      simpa [ℓ₀] using hmin
    have hℓ_succ_le : ℓ + 1 ≤ k₀ := by omega
    by_cases hℓd : ℓ = d
    · have hk₀_gt : d < k₀ := by omega
      rw [orderedEigenvalue_of_gt S hk₀_gt]
      simp [hs_pos.le]
    · by_cases hlam_next_zero : orderedEigenvalue S (ℓ + 1) = 0
      · have hk₀_zero : orderedEigenvalue S k₀ = 0 :=
          le_antisymm (hlam_next_zero ▸ orderedEigenvalue_antitone hS (by omega) hℓ_succ_le)
            (orderedEigenvalue_nonneg hS k₀)
        rw [hk₀_zero]
        simp [hs_pos.le]
      · have hlam_next_pos : 0 < orderedEigenvalue S (ℓ + 1) :=
          lt_of_le_of_ne (orderedEigenvalue_nonneg hS (ℓ + 1)) (Ne.symm hlam_next_zero)
        by_cases htail_le : tailEigenSum S (ℓ + 1) ≤ (N : ℝ) * orderedEigenvalue S (ℓ + 1)
        swap
        · exact lower_bound_strong_term_large_tail hN hS φ hφ_est hδ0 hδ1 hδ_beta hlog_ge1
            hφ_meas hs hrank_idx hr_eff h_est hℓ_succ_le hlam1_pos hlam_next_pos
            (lt_of_not_ge htail_le)
        set m : ℕ := d - ℓ
        have hm_pos : 1 ≤ m := by omega
        have hℓ_m_le : ℓ + m ≤ d := by dsimp only [m]; omega
        let D₁ : Matrix (Fin m) (Fin m) ℝ :=
          Matrix.diagonal (fun j : Fin m ↦ orderedEigenvalue S (ℓ + j.1 + 1))
        obtain ⟨hD₁_psd, hD₁_op, hD₁_tr⟩ := tailDiagMatrix_props hS hℓ_le_d
        have hD₁_erank : effectiveRank D₁ ≤ (N : ℝ) := by
          rw [effectiveRank_def, orderedEigenvalue_one_eq_opNorm hm_pos hD₁_psd, hD₁_op, hD₁_tr,
            div_le_iff₀ hlam_next_pos]
          exact htail_le
        let L₁ : Matrix (Fin d) (Fin m) ℝ :=
          eigenOrthMatrix hS * offsetEmbedMatrix ℓ hℓ_m_le
        let φ₁ : (Fin N → EuclideanSpace ℝ (Fin m)) → ℝ → Matrix (Fin m) (Fin m) ℝ :=
          fun z t ↦ L₁ᵀ * φ (fun i ↦ L₁.toEuclideanLin (z i)) t * L₁
        have hL₁_cont : Continuous L₁.toEuclideanLin :=
          LinearMap.continuous_of_finiteDimensional L₁.toEuclideanLin
        have hφ₁_meas : Measurable fun z ↦ φ₁ z δ := by
          have hmap : Measurable (fun z : Fin N → EuclideanSpace ℝ (Fin m) ↦
              fun i ↦ L₁.toEuclideanLin (z i)) :=
            Measurable.of_eval fun i ↦ hL₁_cont.measurable.comp (measurable_pi_apply i)
          have hmul : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦ L₁ᵀ * M * L₁ := by fun_prop
          exact hmul.measurable.comp (hφ_meas.comp hmap)
        obtain ⟨ν₁, hν₁_mem, hν₁_prob⟩ :=
          minimax_lounici_covariance hN hD₁_psd hD₁_erank φ₁ hφ₁_meas
        rcases hν₁_mem with ⟨_, hν₁_mem2, hν₁_mean, hν₁_op, hν₁_tr⟩
        set μ₁ : Measure (EuclideanSpace ℝ (Fin d)) := ν₁.map L₁.toEuclideanLin
        have hcov_μ₁ : TauCeti.covMatrix μ₁ = L₁ * TauCeti.covMatrix ν₁ * L₁ᵀ :=
          covMatrix_map_toEuclideanLin hν₁_mem2 hν₁_mean L₁
        have hμ₁_prob : IsProbabilityMeasure μ₁ :=
          ⟨by rw [Measure.map_apply hL₁_cont.measurable MeasurableSet.univ, Set.preimage_univ,
            measure_univ]⟩
        have hμ₁_spec : μ₁ ∈ covClassSpec S := by
          refine ⟨hμ₁_prob, ?_, ?_, ?_, ?_⟩
          · have hclm : MemLp (LinearMap.toContinuousLinearMap L₁.toEuclideanLin) 2 ν₁ :=
              (LinearMap.toContinuousLinearMap L₁.toEuclideanLin).comp_memLp' hν₁_mem2
            exact (memLp_map_measure_iff aestronglyMeasurable_id
              hL₁_cont.measurable.aemeasurable).mpr hclm
          · have hint : ∫ x, x ∂μ₁ =
                ∫ x, (LinearMap.toContinuousLinearMap L₁.toEuclideanLin) x ∂ν₁ :=
              integral_map hL₁_cont.measurable.aemeasurable aestronglyMeasurable_id
            rw [hint, ContinuousLinearMap.integral_comp_id_comm (hν₁_mem2.integrable one_le_two),
              hν₁_mean, map_zero]
          · rw [hcov_μ₁, opNorm_orthOffset_conj hS ℓ hℓ_m_le]
            calc opNorm (TauCeti.covMatrix ν₁) ≤ opNorm D₁ := hν₁_op
              _ = orderedEigenvalue S (ℓ + 1) := hD₁_op
              _ ≤ orderedEigenvalue S 1 := orderedEigenvalue_antitone hS (by omega) (by omega)
              _ = opNorm S := orderedEigenvalue_one_eq_opNorm hd_pos hS
          · rw [hcov_μ₁, trace_orthOffset_conj hS ℓ hℓ_m_le]
            calc (TauCeti.covMatrix ν₁).trace ≤ D₁.trace := hν₁_tr
              _ = tailEigenSum S (ℓ + 1) := hD₁_tr
              _ ≤ tailEigenSum S 1 := tailEigenSum_antitone hS (by omega)
              _ = S.trace := tailEigenSum_one hS.isHermitian
        let E₁' : Set (Fin N → EuclideanSpace ℝ (Fin m)) :=
          {z | louniciKappa * opNorm D₁ * Real.sqrt (effectiveRank D₁ / (N : ℝ)) ≤
            opNorm (φ₁ z δ - TauCeti.covMatrix ν₁)}
        let E₂' : Set (Fin N → EuclideanSpace ℝ (Fin m)) :=
          {z | ∃ u ∈ unitSphere d,
            γ * marginalVar μ₁ u *
              Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s ≤
            |quadForm (φ (fun i ↦ L₁.toEuclideanLin (z i)) δ - TauCeti.covMatrix μ₁) u|}
        have hmap_pi1 : (Measure.pi fun _ : Fin N ↦ μ₁) =
            (Measure.pi fun _ : Fin N ↦ ν₁).map (fun z i ↦ L₁.toEuclideanLin (z i)) :=
          pi_map_toEuclideanLin L₁ ν₁
        have hE₂'_le : (Measure.pi fun _ : Fin N ↦ ν₁).real E₂' ≤ δ := by
          let f : (Fin N → EuclideanSpace ℝ (Fin m)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
            fun z i ↦ L₁.toEuclideanLin (z i)
          let Ed : Set (Fin N → EuclideanSpace ℝ (Fin d)) :=
            {x | ∃ u ∈ unitSphere d,
              γ * marginalVar μ₁ u *
                Real.sqrt (Real.log (1 / δ) / (N : ℝ)) + s ≤
              |quadForm (φ x δ - TauCeti.covMatrix μ₁) u|}
          have hf_meas : Measurable f :=
            Measurable.of_eval fun i ↦ hL₁_cont.measurable.comp (measurable_pi_apply i)
          have hle_enn : (Measure.pi fun _ : Fin N ↦ ν₁) E₂' ≤
              (Measure.pi fun _ : Fin N ↦ μ₁) Ed := by
            rw [hmap_pi1]
            exact Measure.le_map_apply hf_meas.aemeasurable Ed
          have hfin : (Measure.pi fun _ : Fin N ↦ μ₁) Ed ≠ ⊤ := measure_ne_top _ _
          exact (ENNReal.toReal_mono hfin hle_enn).trans (h_est μ₁ hμ₁_spec)
        have hex1 : ∃ z : Fin N → EuclideanSpace ℝ (Fin m), z ∈ E₁' ∧ z ∉ E₂' := by
          by_contra hall
          push Not at hall
          have hle := measureReal_mono (fun z hz ↦ hall z hz) (μ := Measure.pi fun _ : Fin N ↦ ν₁)
          linarith [hν₁_prob, hE₂'_le, hδ_beta]
        obtain ⟨z, hz1, hz2⟩ := hex1
        simp only [E₁', Set.mem_ofPred_eq] at hz1
        simp only [E₂', Set.mem_ofPred_eq, not_exists, not_and, not_le] at hz2
        have hs_tail_gt : strongTermConst γ * orderedEigenvalue S (ℓ + 1) *
            Real.sqrt (Real.log (1 / δ) / (N : ℝ)) < s := by
          by_contra hle
          push Not at hle
          have hℓ_lt_d : ℓ < d := lt_of_le_of_ne hℓ_le_d hℓd
          have hmem : (⟨ℓ, hℓ_lt_d⟩ : Fin d) ∈ F :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
          have hlt := (hF_iff ⟨ℓ, hℓ_lt_d⟩).mp hmem
          exact lt_irrefl ℓ hlt
        have hL₁_orth : L₁ᵀ * L₁ = 1 := by
          calc L₁ᵀ * L₁ = (offsetEmbedMatrix ℓ hℓ_m_le)ᵀ *
                ((eigenOrthMatrix hS)ᵀ * eigenOrthMatrix hS) * offsetEmbedMatrix ℓ hℓ_m_le := by
                simp only [L₁, Matrix.transpose_mul, Matrix.mul_assoc]
            _ = 1 := by
                rw [eigenOrthMatrix_transpose_mul_self hS, Matrix.mul_one,
                  offsetEmbedMatrix_transpose_mul_self ℓ hℓ_m_le]
        have hL₁_S : L₁ᵀ * S * L₁ = D₁ := orthOffset_transpose_mul_S hS ℓ hℓ_m_le
        have hM₁_herm : (φ₁ z δ - TauCeti.covMatrix ν₁).IsHermitian := by
          have hφ_psd : (φ (fun i ↦ L₁.toEuclideanLin (z i)) δ).PosSemidef :=
            hφ_est _ δ hδ0 hδ1
          have hφ₁_psd : (φ₁ z δ).PosSemidef := by
            have : φ₁ z δ = L₁ᵀ * φ (fun i ↦ L₁.toEuclideanLin (z i)) δ * L₁ := rfl
            rw [this, show L₁ᵀ * φ (fun i ↦ L₁.toEuclideanLin (z i)) δ * L₁ =
              L₁ᴴ * φ (fun i ↦ L₁.toEuclideanLin (z i)) δ * L₁ by
              simp [Matrix.conjTranspose_eq_transpose_of_trivial]]
            exact hφ_psd.conjTranspose_mul_mul_same L₁
          exact hφ₁_psd.isHermitian.sub (TauCeti.posSemidef_covMatrix ν₁ hν₁_mem2).isHermitian
        have hM₁_op : opNorm (φ₁ z δ - TauCeti.covMatrix ν₁) ≤ 2 * s := by
          refine opNorm_le_of_forall_quadForm hM₁_herm (by linarith) fun v hv ↦ ?_
          rw [mem_unitSphere_iff] at hv
          set u : EuclideanSpace ℝ (Fin d) := L₁.toEuclideanLin v
          have hu_norm : ‖u‖ = 1 := by
            rw [norm_orthOffset_toEuclideanLin hS ℓ (by omega), hv]
          have hu_mem : u ∈ unitSphere d := (mem_unitSphere_iff).mpr hu_norm
          have hquad_eq : quadForm (φ₁ z δ - TauCeti.covMatrix ν₁) v =
              quadForm (φ (fun i ↦ L₁.toEuclideanLin (z i)) δ - TauCeti.covMatrix μ₁) u := by
            have hcov_proj1 : L₁ᵀ * TauCeti.covMatrix μ₁ * L₁ = TauCeti.covMatrix ν₁ := by
              calc L₁ᵀ * TauCeti.covMatrix μ₁ * L₁
                  = (L₁ᵀ * L₁) * TauCeti.covMatrix ν₁ * (L₁ᵀ * L₁) := by
                    rw [hcov_μ₁]
                    simp only [Matrix.mul_assoc]
                _ = TauCeti.covMatrix ν₁ := by rw [hL₁_orth, Matrix.one_mul, Matrix.mul_one]
            have hsub : φ₁ z δ - TauCeti.covMatrix ν₁ =
                L₁ᵀ * (φ (fun i ↦ L₁.toEuclideanLin (z i)) δ - TauCeti.covMatrix μ₁) * L₁ := by
              simp only [φ₁, Matrix.mul_sub, Matrix.sub_mul, hcov_proj1]
            rw [hsub, quadForm_def, quadForm_def, toEuclideanLin_mul_apply,
              toEuclideanLin_mul_apply]
            have h := Matrix.inner_toEuclideanLin_toEuclideanLin L₁
              (φ (fun i ↦ L₁.toEuclideanLin (z i)) δ - TauCeti.covMatrix μ₁) v
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.symm
          have hmvar_le : marginalVar μ₁ u ≤ orderedEigenvalue S (ℓ + 1) := by
            rw [marginalVar_eq_quadForm_covMatrix hμ₁_spec.2.1 hμ₁_spec.2.2.1 u]
            have hle_op : quadForm (TauCeti.covMatrix μ₁) u ≤ opNorm (TauCeti.covMatrix μ₁) := by
              have hu_norm : ‖u‖ = 1 := mem_unitSphere_iff.mp hu_mem
              have h1 := abs_inner_toEuclideanLin_le_opNorm (TauCeti.covMatrix μ₁) u u
              rw [← quadForm_def, hu_norm, mul_one, mul_one] at h1
              exact (le_abs_self _).trans h1
            calc quadForm (TauCeti.covMatrix μ₁) u ≤ opNorm (TauCeti.covMatrix μ₁) := hle_op
              _ = opNorm (TauCeti.covMatrix ν₁) := by
                  rw [hcov_μ₁, opNorm_orthOffset_conj hS ℓ hℓ_m_le]
              _ ≤ opNorm D₁ := hν₁_op
              _ = orderedEigenvalue S (ℓ + 1) := hD₁_op
          have hu_err := hz2 u hu_mem
          have hγ_le : γ * marginalVar μ₁ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) ≤
              strongTermConst γ * orderedEigenvalue S (ℓ + 1) *
                Real.sqrt (Real.log (1 / δ) / (N : ℝ)) := by
            have hst_nn : 0 ≤ strongTermConst γ := (strongTermConst_pos γ).le
            have h1 : γ * marginalVar μ₁ u ≤ strongTermConst γ * orderedEigenvalue S (ℓ + 1) :=
              calc γ * marginalVar μ₁ u ≤ max 0 γ * marginalVar μ₁ u :=
                    mul_le_mul_of_nonneg_right (le_max_right 0 γ) (marginalVar_nonneg μ₁ u)
                _ ≤ strongTermConst γ * marginalVar μ₁ u :=
                    mul_le_mul_of_nonneg_right
                      (by rw [strongTermConst_def]; exact le_max_right 1 _)
                      (marginalVar_nonneg μ₁ u)
                _ ≤ strongTermConst γ * orderedEigenvalue S (ℓ + 1) :=
                    mul_le_mul_of_nonneg_left hmvar_le hst_nn
            exact mul_le_mul_of_nonneg_right h1 hsqrt_pos.le
          rw [hquad_eq]
          linarith
        have hrate1 : louniciKappa * opNorm D₁ * Real.sqrt (effectiveRank D₁ / (N : ℝ)) ≤ 2 * s :=
          hz1.trans hM₁_op
        have hrhs_eq : opNorm D₁ * Real.sqrt (effectiveRank D₁ / (N : ℝ)) =
            Real.sqrt (orderedEigenvalue S (ℓ + 1)) *
              Real.sqrt (tailEigenSum S (ℓ + 1) / (N : ℝ)) := by
          rw [effectiveRank_def, orderedEigenvalue_one_eq_opNorm hm_pos hD₁_psd, hD₁_op, hD₁_tr,
            div_div, Real.sqrt_div (tailEigenSum_nonneg hS (ℓ + 1)),
            Real.sqrt_mul hlam_next_pos.le (N : ℝ)]
          have hsq : Real.sqrt (orderedEigenvalue S (ℓ + 1)) ^ 2 =
              orderedEigenvalue S (ℓ + 1) := Real.sq_sqrt hlam_next_pos.le
          have hne : Real.sqrt (orderedEigenvalue S (ℓ + 1)) ≠ 0 :=
            (Real.sqrt_pos.mpr hlam_next_pos).ne'
          calc orderedEigenvalue S (ℓ + 1) *
                (Real.sqrt (tailEigenSum S (ℓ + 1)) /
                  (Real.sqrt (orderedEigenvalue S (ℓ + 1)) * Real.sqrt (N : ℝ)))
              = (Real.sqrt (orderedEigenvalue S (ℓ + 1)) ^ 2 *
                  Real.sqrt (tailEigenSum S (ℓ + 1))) /
                  (Real.sqrt (orderedEigenvalue S (ℓ + 1)) * Real.sqrt (N : ℝ)) := by
                rw [hsq]; ring
            _ = Real.sqrt (orderedEigenvalue S (ℓ + 1)) *
                  (Real.sqrt (tailEigenSum S (ℓ + 1)) / Real.sqrt (N : ℝ)) := by
                field_simp [hne]
            _ = Real.sqrt (orderedEigenvalue S (ℓ + 1)) *
                  Real.sqrt (tailEigenSum S (ℓ + 1) / (N : ℝ)) := by
                rw [← Real.sqrt_div (tailEigenSum_nonneg hS (ℓ + 1))]
        rw [mul_assoc, hrhs_eq] at hrate1
        have hanti_prod : Real.sqrt (orderedEigenvalue S k₀) *
            Real.sqrt (tailEigenSum S k₀ / (N : ℝ)) ≤
            Real.sqrt (orderedEigenvalue S (ℓ + 1)) *
              Real.sqrt (tailEigenSum S (ℓ + 1) / (N : ℝ)) := by
          refine mul_le_mul
            (Real.sqrt_le_sqrt (orderedEigenvalue_antitone hS (by omega) hℓ_succ_le))
            (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
              (tailEigenSum_antitone hS hℓ_succ_le) (Nat.cast_nonneg N)))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hκ_pos : 0 < louniciKappa := by rw [louniciKappa_def]; norm_num
        have hfinal : louniciKappa *
            (Real.sqrt (orderedEigenvalue S k₀) *
              Real.sqrt (tailEigenSum S k₀ / (N : ℝ))) ≤ 2 * s :=
          (mul_le_mul_of_nonneg_left hanti_prod hκ_pos.le).trans hrate1
        have hgoal_eq : (louniciKappa / 2) *
            Real.sqrt (orderedEigenvalue S k₀) *
            Real.sqrt (tailEigenSum S k₀ / (N : ℝ)) =
            (1 / 2) * (louniciKappa *
              (Real.sqrt (orderedEigenvalue S k₀) *
                Real.sqrt (tailEigenSum S k₀ / (N : ℝ)))) := by ring
        have hhalf : (1 / 2) * (louniciKappa *
            (Real.sqrt (orderedEigenvalue S k₀) *
              Real.sqrt (tailEigenSum S k₀ / (N : ℝ)))) ≤ s := by
          calc (1 / 2) * (louniciKappa *
                (Real.sqrt (orderedEigenvalue S k₀) *
                  Real.sqrt (tailEigenSum S k₀ / (N : ℝ))))
              ≤ (1 / 2) * (2 * s) := mul_le_mul_of_nonneg_left hfinal (by norm_num)
            _ = s := by ring
        exact hgoal_eq.le.trans hhalf

end Papers.arxiv_2402_08288
