module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Zhao, Aaron J. Molstad, Adam J.
   Rothman, "Subspace decompositions for association structure learning in multivariate
   categorical response regression", arXiv:2410.04356 (v1), https://arxiv.org/abs/2410.04356.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04356.BregmanCurvature
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import PaperLib.Probability.EmpiricalProcess.VectorContraction
public import PaperLib.Statistics.HighDimensional.GroupLassoOracle
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Empirical Process Concentration for Truncated-Quadratic Bregman Envelopes

Rademacher complexity and McDiarmid/sub-Gaussian-net uniform concentration bounds for the
localized truncated-quadratic process `rscTruncQuadClass` under `HasPredictorScaling` and
second/fourth moment assumptions (`arXiv:2410.04356v1`, Lemma 3 / Lemma S4) under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2410_04356

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators ENNReal NNReal Pointwise

private lemma bernoulliHalf_singleton (b : Bool) :
    bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩ {b} =
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by decide) rfl,
      ENNReal.coe_inj]; ext; simp [p, unitInterval.symm]; norm_num
  · rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by decide),
      ENNReal.coe_inj]; ext; simp [p]

private lemma expect_rademacher_eq_integral_rademacherProductMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → ℤˣ) → ℝ) :
    (𝔼 ξ : ι → ℤˣ, f ξ) =
      ∫ ω : ι → Bool, f (fun i ↦ if ω i then 1 else -1) ∂rademacherProductMeasure ι := by
  let e1 : Bool ≃ ℤˣ :=
    { toFun := fun b ↦ if b then 1 else -1, invFun := fun u ↦ decide (u = 1)
      left_inv := fun b ↦ by cases b <;> decide
      right_inv := fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide }
  have heq : (𝔼 ω : ι → Bool, f (fun i ↦ if ω i then 1 else -1)) = 𝔼 ξ : ι → ℤˣ, f ξ :=
    Fintype.expect_equiv (Equiv.piCongrRight fun _ ↦ e1) _ _ fun _ ↦ rfl
  have hsingle : ∀ ω : ι → Bool,
      (rademacherProductMeasure ι).real {ω} = (Fintype.card (ι → Bool) : ℝ)⁻¹ := fun ω ↦ by
    rw [Measure.real, rademacherProductMeasure_def, Measure.pi_singleton]
    simp_rw [bernoulliHalf_singleton, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow,
      ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_ofNat, Fintype.card_fun, Fintype.card_bool,
      inv_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [← heq, Fintype.expect_eq_sum_div_card, integral_fintype (.of_finite)]
  simp only [hsingle, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]

private lemma inner_leftMul_eq_transpose_mul {L M N : Type*} [Fintype L] [Fintype M] [Fintype N]
    (H : Matrix L M ℝ) (G : Matrix L N ℝ) (Δ : Matrix M N ℝ) :
    ⟪G, H * Δ⟫_ℝ = ⟪Hᵀ * G, Δ⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left multiplication by an orthonormal-column matrix preserves the Frobenius norm. -/
theorem frobenius_norm_mul_left_eq_of_isOrthonormalCols {m r c : Type*}
    [Fintype m] [Fintype r] [DecidableEq r] [Fintype c]
    {H : Matrix m r ℝ} (hH : H.IsOrthonormalCols) (M : Matrix r c ℝ) : ‖H * M‖ = ‖M‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp_rw [← real_inner_self_eq_norm_sq, inner_leftMul_eq_transpose_mul, ← Matrix.mul_assoc,
      Matrix.isOrthonormalCols_iff.mp hH, Matrix.one_mul]

private lemma norm_toLp_mulVec_le {K P : ℕ} (M : Matrix (Fin K) (Fin P) ℝ) (z : Fin P → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ z)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
  refine (Finset.sum_le_sum fun k _ ↦ by
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M k) z).trans_eq ?_
  rw [← Finset.sum_mul]; congr 1; simp_rw [sq]

private noncomputable def rscFlatBlock {q d t : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (pBlk : Fin t → ℕ)
    (g : {S // S ∈ assocSpace q d} × Fin t)
    (M : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) :
    EuclideanSpace ℝ (Fin (interactionParamCount J g.1.1 * pBlk g.2)) :=
  WithLp.toLp 2 fun idx ↦
    let p := finProdFinEquiv.symm idx
    ((interactionBasis J U g.1.1)ᵀ * colBlock pBlk M g.2) p.1 p.2

private lemma norm_rscFlatBlock {q d t : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (pBlk : Fin t → ℕ)
    (g : {S // S ∈ assocSpace q d} × Fin t)
    (M : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) :
    ‖rscFlatBlock J U pBlk g M‖ = ‖(interactionBasis J U g.1.1)ᵀ * colBlock pBlk M g.2‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
      simp only [rscFlatBlock, Real.norm_eq_abs, sq_abs, Equiv.symm_apply_apply]; ring

private lemma reparamGroupLassoPenalty_eq_groupLassoNorm {q t : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (d : ℕ) (pBlk : Fin t → ℕ)
    (w : Finset (Fin q) → Fin t → ℝ) (M : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) :
    reparamGroupLassoPenalty J U d pBlk w M =
      Optimization.groupLassoNorm (fun g : {S // S ∈ assocSpace q d} × Fin t ↦ w g.1.1 g.2)
        (fun g ↦ rscFlatBlock J U pBlk g M) := by
  simp only [reparamGroupLassoPenalty_eq_sum, Optimization.groupLassoNorm_def,
    Fintype.sum_prod_type, norm_rscFlatBlock]

private lemma sum_rademacher_mulVec_eq_sum_inner {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) {pBlk : Fin t → ℕ}
    (x : Fin n → Fin (∑ j, pBlk j) → ℝ) (ξ : Fin n × Fin (∏ k, J k) → ℤˣ)
    {M : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ} (hM : M ∈ modelSubspace J U d) :
    let R : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ :=
      Matrix.of fun k col ↦ ∑ i : Fin n, ((ξ (i, k) : ℤ) : ℝ) * x i col
    (∑ p : Fin n × Fin (∏ k, J k), ((ξ p : ℤ) : ℝ) * (M *ᵥ x p.1) p.2) =
      ∑ g : {S // S ∈ assocSpace q d} × Fin t,
        inner ℝ (rscFlatBlock J U pBlk g R) (rscFlatBlock J U pBlk g M) := by
  intro R
  have h1 : (∑ p : Fin n × Fin (∏ k, J k), ((ξ p : ℤ) : ℝ) * (M *ᵥ x p.1) p.2) = ⟪R, M⟫_ℝ := by
    rw [Fintype.sum_prod_type, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [R, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      ring
  have hproj : stackedBasis J U d * ((stackedBasis J U d)ᵀ * M) = M := by
    obtain ⟨B, rfl⟩ := mem_modelSubspace.mp hM
    rw [← Matrix.mul_assoc (stackedBasis J U d)ᵀ,
      Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_stackedBasis hU d), Matrix.one_mul]
  rw [h1]; generalize (R : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) = R'
  conv_lhs => rw [← hproj]
  rw [inner_leftMul_eq_transpose_mul, ← stackBeta_betaSlice ((stackedBasis J U d)ᵀ * R'),
    ← stackBeta_betaSlice ((stackedBasis J U d)ᵀ * M), frobenius_inner_stackBeta]
  simp_rw [betaSlice_transpose_stackedBasis_mul, frobenius_inner_eq_sum_colBlock]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colBlock_mul (A := (interactionBasis J U S.1)ᵀ) (B := R'),
    colBlock_mul (A := (interactionBasis J U S.1)ᵀ) (B := M), PiLp.inner_apply,
    Matrix.frobenius_real_inner_eq_sum_mul, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [rscFlatBlock, RCLike.inner_apply, conj_trivial, Equiv.symm_apply_apply]
  exact mul_comm _ _

/-- Expected dual group-lasso norm of the Rademacher-symmetrized design matrix is bounded by
`3 * C * √(n * (m + log |G|))` under Assumption 1 (`HasPredictorScaling`). -/
theorem expect_rademacher_dualNorm_le {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (hn : 0 < n) (ht : 0 < t)
    {pBlk : Fin t → ℕ} {w : Finset (Fin q) → Fin t → ℝ}
    (hw : ∀ S ∈ assocSpace q d, ∀ j, 0 < w S j) {C : ℝ} (hC : 0 ≤ C)
    {x : Fin n → Fin (∑ j, pBlk j) → ℝ} (hx : HasPredictorScaling (d := d) pBlk w C x) :
    let G := {S // S ∈ assocSpace q d} × Fin t
    let m : ℕ := Finset.univ.sup fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2
    let w' : G → ℝ := fun g ↦ w g.1.1 g.2
    let R : (Fin n × Fin (∏ k, J k) → ℤˣ) →
        Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ := fun ξ ↦
      Matrix.of fun k col ↦ ∑ i : Fin n, ((ξ (i, k) : ℤ) : ℝ) * x i col
    let _ : Nonempty G := ⟨⟨⟨∅, mem_assocSpace.mpr (by simp)⟩, ⟨0, ht⟩⟩⟩
    (𝔼 ξ : Fin n × Fin (∏ k, J k) → ℤˣ,
        Optimization.groupLassoDualNorm w'
          (fun g ↦ (interactionBasis J U g.1.1)ᵀ * colBlock pBlk (R ξ) g.2)) ≤
      3 * C * Real.sqrt ((n : ℝ) * ((m : ℝ) + Real.log (Fintype.card G : ℝ))) := by
  intro G m w' R hG
  simp_rw [show ∀ ξ, Optimization.groupLassoDualNorm w'
      (fun g ↦ (interactionBasis J U g.1.1)ᵀ * colBlock pBlk (R ξ) g.2) =
      Optimization.groupLassoDualNorm w' (fun g ↦ rscFlatBlock J U pBlk g (R ξ)) from
    fun _ ↦ by simp only [Optimization.groupLassoDualNorm_def, norm_rscFlatBlock]]
  rw [expect_rademacher_eq_integral_rademacherProductMeasure]
  let μ := rademacherProductMeasure (Fin n × Fin (∏ k, J k))
  let Z : (g : G) → (Fin n × Fin (∏ k, J k) → Bool) →
      EuclideanSpace ℝ (Fin (interactionParamCount J g.1.1 * pBlk g.2)) := fun g ω ↦
    (w' g)⁻¹ • rscFlatBlock J U pBlk g (R fun p ↦ if ω p then 1 else -1)
  choose N hNne hNsub hNcov hNcard using fun g : G ↦
    exists_finset_isCover_closedBall_card_le (interactionParamCount J g.1.1 * pBlk g.2)
      (ε := (1 / 3 : ℝ≥0)) (by norm_num)
  let S : Finset (Σ g : G, EuclideanSpace ℝ (Fin (interactionParamCount J g.1.1 * pBlk g.2))) :=
    Finset.univ.sigma N
  have hSne : S.Nonempty := let g₀ := Classical.arbitrary G
    ⟨⟨g₀, (hNne g₀).choose⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ g₀, (hNne g₀).choose_spec⟩⟩
  let c₀ : ℝ≥0 := ⟨(n : ℝ) * C ^ 2, by positivity⟩
  have hsubg : ∀ p ∈ S, HasSubgaussianMGF (fun ω ↦ inner ℝ p.2 (Z p.1 ω)) c₀ μ := by
    rintro ⟨g, u⟩ hp
    let A_u : Matrix (Fin (interactionParamCount J g.1.1)) (Fin (pBlk g.2)) ℝ :=
      Matrix.of fun r c ↦ u.ofLp (finProdFinEquiv (r, c))
    have hA_norm : ‖A_u‖ = ‖u‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
        EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp [A_u, Real.norm_eq_abs, sq]
    let M_u := interactionBasis J U g.1.1 * A_u
    have hM_norm : ‖M_u‖ ≤ 1 := (frobenius_norm_mul_left_eq_of_isOrthonormalCols
      (isOrthonormalCols_interactionBasis hU _) A_u).trans_le (hA_norm.trans_le
      (by simpa [Metric.mem_closedBall, dist_zero_right] using
        hNsub g (Finset.mem_sigma.mp hp).2))
    let v : EuclideanSpace ℝ (Fin n × Fin (∏ k, J k)) := WithLp.toLp 2 fun p ↦
      (w' g)⁻¹ * (M_u *ᵥ predSubvec pBlk (x p.1) g.2) p.2
    have hv_inner : (fun ω ↦ inner ℝ u (Z g ω)) =
        fun ω ↦ inner ℝ v (rademacherEuclideanVec (Fin n × Fin (∏ k, J k)) ω) := by
      ext ω
      have hflat : inner ℝ u (Z g ω) = (w' g)⁻¹ * ⟪A_u, (interactionBasis J U g.1.1)ᵀ *
          colBlock pBlk (R fun p ↦ if ω p then 1 else -1) g.2⟫_ℝ := by
        rw [real_inner_smul_right, PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul,
          ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]; congr 1
        simp only [A_u, rscFlatBlock, RCLike.inner_apply, conj_trivial, Matrix.of_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [Equiv.symm_apply_apply]; ring
      rw [hflat, real_inner_comm, ← inner_leftMul_eq_transpose_mul, real_inner_comm]
      change (w' g)⁻¹ * ⟪M_u, colBlock pBlk (R fun p ↦ if ω p then 1 else -1) g.2⟫_ℝ = _
      rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply, Fintype.sum_prod_type]
      simp only [M_u, colBlock_apply, R, Matrix.of_apply, predSubvec_apply, Finset.mul_sum,
        rademacherEuclideanVec_apply, RCLike.inner_apply, conj_trivial, v, Matrix.mulVec,
        dotProduct]
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by cases ω (i, k) <;> norm_num
    have hv_norm : ‖v‖₊ ^ 2 * 1 ≤ c₀ := by
      rw [mul_one, ← NNReal.coe_le_coe]; push_cast
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hwpos : 0 < w' g := hw g.1.1 g.1.2 g.2
      have hterm : ∀ i : Fin n, ∑ k : Fin (∏ k, J k),
          ((w' g)⁻¹ * (M_u *ᵥ predSubvec pBlk (x i) g.2) k) ^ 2 ≤ C ^ 2 := fun i ↦ by
        have hle1 := (norm_toLp_mulVec_le M_u (predSubvec pBlk (x i) g.2)).trans
          ((mul_le_mul hM_norm (hasPredictorScaling_iff.mp hx i g.2 g.1.1 g.1.2)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity)
          ((mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hwpos.le)).trans_eq
            (inv_mul_cancel_left₀ hwpos.ne' C)) 2)
        rw [mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Real.norm_eq_abs, sq_abs]; ring
      simp only [v, Real.norm_eq_abs, sq_abs]
      exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
        (by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; rfl)
    rw [hv_inner]
    exact ((isSubgaussianVec_rademacherEuclideanVec _).hasSubgaussianMGF_inner v).mono hv_norm
  have hpt : ∀ ω, Optimization.groupLassoDualNorm w'
      (fun g ↦ rscFlatBlock J U pBlk g (R fun p ↦ if ω p then 1 else -1)) ≤
      (3 / 2 : ℝ) * S.sup' hSne fun p ↦ inner ℝ p.2 (Z p.1 ω) := fun ω ↦ by
    rw [Optimization.groupLassoDualNorm_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun g _ ↦ ?_
    have hZeq : ‖rscFlatBlock J U pBlk g (R fun p ↦ if ω p then 1 else -1)‖ / w' g = ‖Z g ω‖ := by
      rw [div_eq_inv_mul, ← Real.norm_of_nonneg (inv_nonneg.mpr (hw g.1.1 g.1.2 g.2).le),
        ← norm_smul]
    have hcov_g :=
      norm_le_div_sup'_inner_of_isCover_closedBall (hNne g) (by norm_num) (hNcov g) (Z g ω)
    rw [show (1 - ((1 / 3 : ℝ≥0) : ℝ)) = 2 / 3 by norm_num] at hcov_g
    have hsup_le : (N g).sup' (hNne g) (fun u ↦ inner ℝ u (Z g ω)) ≤
        S.sup' hSne fun p ↦ inner ℝ p.2 (Z p.1 ω) := Finset.sup'_le (hNne g) _ fun u hu ↦
      Finset.le_sup' (f := fun p : Σ g : G,
        EuclideanSpace ℝ (Fin (interactionParamCount J g.1.1 * pBlk g.2)) ↦
          inner ℝ p.2 (Z p.1 ω)) (b := ⟨g, u⟩) (Finset.mem_sigma.mpr ⟨Finset.mem_univ g, hu⟩)
    linarith [mul_le_mul_of_nonneg_left hsup_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hint_mono : ∫ ω, Optimization.groupLassoDualNorm w'
      (fun g ↦ rscFlatBlock J U pBlk g (R fun p ↦ if ω p then 1 else -1)) ∂μ ≤
      (3 / 2 : ℝ) * ∫ ω, S.sup' hSne (fun p ↦ inner ℝ p.2 (Z p.1 ω)) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (.of_finite) ((integrable_sup'_of_hasSubgaussianMGF hSne hsubg).const_mul
      _) hpt
  have hScard_le : (S.card : ℝ) ≤ (Fintype.card G : ℝ) * 7 ^ m := by
    rw [Finset.card_sigma]; push_cast
    refine (Finset.sum_le_sum fun g _ ↦ (by convert hNcard g using 2; norm_num :
      ((N g).card : ℝ) ≤ 7 ^ (interactionParamCount J g.1.1 * pBlk g.2)).trans
      (pow_le_pow_right₀ (by norm_num) (Finset.le_sup (f := fun g : G ↦
        interactionParamCount J g.1.1 * pBlk g.2) (Finset.mem_univ g)))).trans_eq (by simp [m])
  have hlog7 : Real.log 7 ≤ 2 := (Real.log_lt_log (by norm_num) (by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith)).le.trans_eq (Real.log_exp 2)
  have hlogS : Real.log (S.card : ℝ) ≤ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)) := by
    have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
    have hGnn := Real.log_nonneg (by exact_mod_cast Fintype.card_pos : (1 : ℝ) ≤ Fintype.card G)
    calc Real.log (S.card : ℝ) ≤ Real.log ((Fintype.card G : ℝ) * 7 ^ m) :=
          Real.log_le_log (Nat.cast_pos.mpr hSne.card_pos) hScard_le
      _ = Real.log (Fintype.card G : ℝ) + (m : ℝ) * Real.log 7 := by
          rw [Real.log_mul hGpos.ne' (by positivity), Real.log_pow]
      _ ≤ 2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ)) := by
          nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m, hlog7]
  have hsq : Real.sqrt (2 * (c₀ : ℝ) * Real.log (S.card : ℝ)) ≤
      2 * C * Real.sqrt ((n : ℝ) * ((m : ℝ) + Real.log (Fintype.card G : ℝ))) := by
    refine (Real.sqrt_le_sqrt <| (mul_le_mul_of_nonneg_left hlogS (by positivity)).trans_eq
      (by change 2 * ((n : ℝ) * C ^ 2) * (2 * ((m : ℝ) + Real.log (Fintype.card G : ℝ))) =
        (2 * C) ^ 2 * ((n : ℝ) * ((m : ℝ) + Real.log (Fintype.card G : ℝ))); ring)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  exact hint_mono.trans ((mul_le_mul_of_nonneg_left
    (integral_sup'_le_sqrt_of_hasSubgaussianMGF hSne hsubg) (by norm_num)).trans (by linarith))

/-- Localized truncated-quadratic empirical process class `𝒢_ball`. -/
noncomputable def rscTruncQuadClass {q t : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (d : ℕ) (pBlk : Fin t → ℕ)
    (w : Finset (Fin q) → Fin t → ℝ)
    (P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ) (T₀ b : ℝ) :
    Set ((Fin (∑ j, pBlk j) → ℝ) → ℝ) :=
  (fun u (z : Fin (∑ j, pBlk j) → ℝ) ↦ truncQuad T₀ ‖WithLp.toLp 2 ((P_V * u) *ᵥ z)‖) ''
    {u | u ∈ modelSubspace J U d ∧ ‖P_V * u‖ ≤ 1 ∧
      reparamGroupLassoPenalty J U d pBlk w (P_V * u) ≤ b}
theorem rscTruncQuadClass_def {q t : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (d : ℕ) (pBlk : Fin t → ℕ)
    (w : Finset (Fin q) → Fin t → ℝ) (P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ)
    (T₀ b : ℝ) : rscTruncQuadClass J U d pBlk w P_V T₀ b =
      (fun u (z : Fin (∑ j, pBlk j) → ℝ) ↦ truncQuad T₀ ‖WithLp.toLp 2 ((P_V * u) *ᵥ z)‖) ''
        {u | u ∈ modelSubspace J U d ∧ ‖P_V * u‖ ≤ 1 ∧
          reparamGroupLassoPenalty J U d pBlk w (P_V * u) ≤ b} := by rfl
@[simp, grind =] theorem mem_rscTruncQuadClass {q t : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} {d : ℕ} {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} {P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ}
    {T₀ b : ℝ} {f : (Fin (∑ j, pBlk j) → ℝ) → ℝ} :
    f ∈ rscTruncQuadClass J U d pBlk w P_V T₀ b ↔
      ∃ u ∈ modelSubspace J U d, ‖P_V * u‖ ≤ 1 ∧
        reparamGroupLassoPenalty J U d pBlk w (P_V * u) ≤ b ∧
        (fun z ↦ truncQuad T₀ ‖WithLp.toLp 2 ((P_V * u) *ᵥ z)‖) = f := by
  simp [rscTruncQuadClass_def, and_assoc]

private lemma continuous_mulVec_const {K P : ℕ} (M : Matrix (Fin K) (Fin P) ℝ) :
    Continuous fun z : Fin P → ℝ ↦ M *ᵥ z :=
  continuous_pi fun _k ↦ continuous_multiset_sum (Finset.univ : Finset (Fin P)).val
    fun c _ ↦ continuous_const.mul (continuous_apply c)

private lemma hasCountablePointwiseDense_rscTruncQuadClass {q t : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (d : ℕ) (pBlk : Fin t → ℕ)
    (w : Finset (Fin q) → Fin t → ℝ) (P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ)
    (T₀ b : ℝ) :
    HasCountablePointwiseDense (rscTruncQuadClass J U d pBlk w P_V T₀ b) := by
  let S : Set (Fin (∏ k, J k) → Fin (∑ j, pBlk j) → ℝ) :=
    {A | Matrix.of A ∈ modelSubspace J U d ∧ ‖P_V * Matrix.of A‖ ≤ 1 ∧
      reparamGroupLassoPenalty J U d pBlk w (P_V * Matrix.of A) ≤ b}
  let Φ : (Fin (∏ k, J k) → Fin (∑ j, pBlk j) → ℝ) → (Fin (∑ j, pBlk j) → ℝ) → ℝ :=
    fun A z ↦ truncQuad T₀ ‖WithLp.toLp 2 ((P_V * Matrix.of A) *ᵥ z)‖
  have hcont : ∀ z, Continuous (fun A ↦ Φ A z) := fun z ↦ by
    have hmul : Continuous fun A : Fin (∏ k, J k) → Fin (∑ j, pBlk j) → ℝ ↦
        (P_V * Matrix.of A) *ᵥ z := continuous_pi fun _k ↦ continuous_multiset_sum
      (Finset.univ : Finset (Fin (∑ j, pBlk j))).val fun c _ ↦ (continuous_multiset_sum
        (Finset.univ : Finset (Fin (∏ k, J k))).val fun j _ ↦
          continuous_const.mul ((continuous_apply c).comp (continuous_apply j))).mul
          continuous_const
    have hnorm := ((PiLp.continuous_toLp 2 fun _ ↦ ℝ).comp hmul).norm
    dsimp only [Φ]; simp_rw [truncQuad_apply]
    exact (hnorm.min (continuous_const.max (continuous_const.sub hnorm))).pow 2
  have himg : Φ '' S = rscTruncQuadClass J U d pBlk w P_V T₀ b := by
    ext f; simp only [Set.mem_image, Set.mem_ofPred_eq, Φ, S, mem_rscTruncQuadClass]
    exact ⟨fun ⟨A, hA, hf⟩ ↦ ⟨Matrix.of A, hA.1, hA.2.1, hA.2.2, hf⟩,
      fun ⟨u, hu1, hu2, hu3, hf⟩ ↦ ⟨u, ⟨hu1, hu2, hu3⟩, hf⟩⟩
  exact himg ▸ hasCountablePointwiseDense_image_of_continuous S Φ hcont

private lemma measurable_mem_rscTruncQuadClass {q t : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} {d : ℕ} {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} {P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ}
    {T₀ b : ℝ} {g : (Fin (∑ j, pBlk j) → ℝ) → ℝ}
    (hg : g ∈ rscTruncQuadClass J U d pBlk w P_V T₀ b) : Measurable g := by
  obtain ⟨u, _, _, _, rfl⟩ := mem_rscTruncQuadClass.mp hg
  have hnorm := ((PiLp.continuous_toLp 2 fun _ ↦ ℝ).comp (continuous_mulVec_const (P_V * u))).norm
  simp_rw [truncQuad_apply]
  exact ((hnorm.min (continuous_const.max (continuous_const.sub hnorm))).pow 2).measurable

/-- Left multiplication by `1` or `identifiabilityProj` preserves `modelSubspace J U d`. -/
theorem proj_mul_mem_modelSubspace {q d P : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} (hU : ∀ k, IsContrastBasis (U k))
    {P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ}
    (hPV : P_V = 1 ∨ P_V = identifiabilityProj (∏ k, J k))
    {Δθ : Matrix (Fin (∏ k, J k)) (Fin P) ℝ} (hΔ : Δθ ∈ modelSubspace J U d) :
    P_V * Δθ ∈ modelSubspace J U d := by
  rcases hPV with rfl | rfl
  · simpa using hΔ
  · obtain ⟨B, rfl⟩ := mem_modelSubspace.mp hΔ
    refine mem_modelSubspace.mpr ⟨Matrix.of fun sc j ↦ if sc.1.1 = ∅ then 0 else B sc j, ?_⟩
    rw [← Matrix.mul_assoc, identifiabilityProj_mul_stackedBasis hU d]; ext r j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun sc _ ↦ by split_ifs <;> ring

/-- Idempotence of `P_V` when `P_V = 1` or `P_V = identifiabilityProj (∏ k, J k)`. -/
theorem proj_mul_self {q : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} (hU : ∀ k, IsContrastBasis (U k))
    {P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ}
    (hPV : P_V = 1 ∨ P_V = identifiabilityProj (∏ k, J k)) : P_V * P_V = P_V := by
  rcases hPV with rfl | rfl
  exacts [Matrix.one_mul 1, identifiabilityProj_mul_self (Finset.prod_pos fun k _ ↦ (hU k).pos)]

/-- Orthogonal projection contraction `‖P_V * Δθ‖ ≤ ‖Δθ‖` for `1` and `identifiabilityProj`. -/
theorem norm_proj_mul_le {q P : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} (hU : ∀ k, IsContrastBasis (U k))
    {P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ}
    (hPV : P_V = 1 ∨ P_V = identifiabilityProj (∏ k, J k))
    (Δθ : Matrix (Fin (∏ k, J k)) (Fin P) ℝ) : ‖P_V * Δθ‖ ≤ ‖Δθ‖ := by
  rcases hPV with rfl | rfl
  · rw [Matrix.one_mul]
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hid := identifiabilityProj_mul_self (K := ∏ k, J k)
      (Finset.prod_pos (s := Finset.univ) fun k _ ↦ (hU k).pos)
    have htr := identifiabilityProj_transpose (∏ k, J k)
    have hnn : 0 ≤ ‖Δθ - identifiabilityProj (∏ k, J k) * Δθ‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, inner_leftMul_eq_transpose_mul, htr,
      show ⟪identifiabilityProj (∏ k, J k) * Δθ, Δθ⟫_ℝ =
        ‖identifiabilityProj (∏ k, J k) * Δθ‖ ^ 2 by
        rw [← real_inner_self_eq_norm_sq, inner_leftMul_eq_transpose_mul, htr,
          ← Matrix.mul_assoc, hid]] at hnn; linarith

/-- Empirical Rademacher complexity bound for `rscTruncQuadClass` via Maurer's vector contraction
and the dual group-lasso Rademacher expectation bound. -/
theorem absEmpiricalRademacherComplexity_truncQuad_le {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (hn : 0 < n) (ht : 0 < t) {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} (hw : ∀ S ∈ assocSpace q d, ∀ j, 0 < w S j)
    {P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ}
    (hPV : P_V = 1 ∨ P_V = identifiabilityProj (∏ k, J k))
    {T₀ b C : ℝ} (hT₀ : 0 ≤ T₀) (hb : 0 ≤ b) (hC : 0 ≤ C)
    {x : Fin n → Fin (∑ j, pBlk j) → ℝ} (hx : HasPredictorScaling (d := d) pBlk w C x) :
    let G := {S // S ∈ assocSpace q d} × Fin t
    let m : ℕ := Finset.univ.sup fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2
    absEmpiricalRademacherComplexity (rscTruncQuadClass J U d pBlk w P_V T₀ b) x ≤
      12 * T₀ * C * b *
        Real.sqrt ((m : ℝ) / (n : ℝ) + Real.log (Fintype.card G : ℝ) / (n : ℝ)) := by
  intro G m; let _ : Nonempty G := ⟨⟨⟨∅, mem_assocSpace.mpr (by simp)⟩, ⟨0, ht⟩⟩⟩
  let B := {u : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ |
    u ∈ modelSubspace J U d ∧ ‖P_V * u‖ ≤ 1 ∧ reparamGroupLassoPenalty J U d pBlk w (P_V * u) ≤ b}
  let ℱ : Set ((Fin (∑ j, pBlk j) → ℝ) → Fin (∏ k, J k) → ℝ) :=
    (fun u z ↦ (P_V * u) *ᵥ z) '' B
  let φ : (Fin (∑ j, pBlk j) → ℝ) → (Fin (∏ k, J k) → ℝ) → ℝ :=
    fun _ v ↦ truncQuad T₀ ‖WithLp.toLp 2 v‖
  have heq : rscTruncQuadClass J U d pBlk w P_V T₀ b = (fun f a ↦ φ a (f a)) '' ℱ := by
    ext f; simp [ℱ, B, φ, rscTruncQuadClass_def]
  have hbdd : ∃ C₀, ∀ f ∈ ℱ, ∀ i : Fin n, ∀ k : Fin (∏ l, J l), |f (x i) k| ≤ C₀ :=
    ⟨Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i ↦ ‖WithLp.toLp 2 (x i)‖,
      fun f ⟨u, hu, hfu⟩ i k ↦ by
        rw [← hfu]
        have hk : |((P_V * u) *ᵥ x i) k| ≤ ‖WithLp.toLp 2 ((P_V * u) *ᵥ x i)‖ :=
          PiLp.norm_apply_le (WithLp.toLp 2 ((P_V * u) *ᵥ x i)) k
        exact hk.trans ((norm_toLp_mulVec_le (P_V * u) (x i)).trans
          (((mul_le_mul_of_nonneg_right hu.2.1 (norm_nonneg _)).trans_eq (one_mul _)).trans
            (Finset.le_sup' (fun i' ↦ ‖WithLp.toLp 2 (x i')‖) (Finset.mem_univ i))))⟩
  have hvc := absEmpiricalRademacherComplexity_vec_comp_lipschitz_le (ℱ := ℱ) (x := x) hbdd hT₀ φ
    (fun _ a b ↦ (truncQuad_lipschitz hT₀ (WithLp.toLp 2 a) (WithLp.toLp 2 b)).trans_eq (by
      have hsub : WithLp.toLp 2 a - WithLp.toLp 2 b = WithLp.toLp 2 (a - b) := by ext k; simp
      rw [hsub]))
    (fun _ ↦ by simp [φ])
  rw [← heq] at hvc
  let w' : G → ℝ := fun g ↦ w g.1.1 g.2
  let R : (Fin n × Fin (∏ k, J k) → ℤˣ) → Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ :=
    fun ξ ↦ Matrix.of fun k col ↦ ∑ i : Fin n, ((ξ (i, k) : ℤ) : ℝ) * x i col
  have h0B : (0 : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) ∈ B :=
    ⟨mem_modelSubspace.mpr ⟨0, Matrix.mul_zero _⟩, by simp,
      by simpa [reparamGroupLassoPenalty_eq_sum] using hb⟩
  have hsup_le : ∀ ξ : Fin n × Fin (∏ k, J k) → ℤˣ,
      sSup ((fun f : (Fin (∑ j, pBlk j) → ℝ) → Fin (∏ k, J k) → ℝ ↦
          |∑ p : Fin n × Fin (∏ k, J k), ((ξ p : ℤ) : ℝ) * f (x p.1) p.2|) '' ℱ) ≤
        Optimization.groupLassoDualNorm w'
          (fun g ↦ (interactionBasis J U g.1.1)ᵀ * colBlock pBlk (R ξ) g.2) * b := fun ξ ↦ by
    refine csSup_le (Set.Nonempty.image _ ⟨_, ⟨0, h0B, rfl⟩⟩) ?_
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    change |∑ p : Fin n × Fin (∏ k, J k), ((ξ p : ℤ) : ℝ) * ((P_V * u) *ᵥ x p.1) p.2| ≤ _
    rw [sum_rademacher_mulVec_eq_sum_inner hU x ξ (proj_mul_mem_modelSubspace hU hPV hu.1)]
    have hcs := Optimization.abs_sum_inner_le_groupLassoDualNorm_mul
      (fun g : G ↦ hw g.1.1 g.1.2 g.2) (fun g ↦ rscFlatBlock J U pBlk g (R ξ))
      (fun g ↦ rscFlatBlock J U pBlk g (P_V * u))
    have hnn := Optimization.groupLassoDualNorm_nonneg (fun g : G ↦ (hw g.1.1 g.1.2 g.2).le)
      (fun g ↦ rscFlatBlock J U pBlk g (R ξ))
    rw [← reparamGroupLassoPenalty_eq_groupLassoNorm] at hcs
    simp only [Optimization.groupLassoDualNorm_def, norm_rscFlatBlock] at hcs hnn ⊢
    exact hcs.trans (mul_le_mul_of_nonneg_left hu.2.2 hnn)
  have hK_pos : 0 < ∏ k, J k := Finset.prod_pos fun k _ ↦ (hU k).pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : (0 : ℝ) < Fintype.card (Fin n × Fin (∏ k, J k)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; positivity
  have hrad_eq : (Fintype.card (Fin (∏ k, J k)) : ℝ) *
      absEmpiricalRademacherComplexity (Function.uncurry '' ℱ) (Prod.map x id) =
      (n : ℝ)⁻¹ * 𝔼 ξ : Fin n × Fin (∏ k, J k) → ℤˣ,
        sSup ((fun f : (Fin (∑ j, pBlk j) → ℝ) → Fin (∏ k, J k) → ℝ ↦
          |∑ p : Fin n × Fin (∏ k, J k), ((ξ p : ℤ) : ℝ) * f (x p.1) p.2|) '' ℱ) := by
    rw [absEmpiricalRademacherComplexity_def]
    have hcard_inv : (Fintype.card (Fin (∏ k, J k)) : ℝ) *
        (Fintype.card (Fin n × Fin (∏ k, J k)) : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
      field_simp [hn_pos.ne', (Nat.cast_pos.mpr hK_pos).ne']
    rw [← hcard_inv, mul_assoc]; congr 1
    rw [Finset.mul_expect]
    refine Finset.expect_congr (by congr 1; exact Subsingleton.elim _ _) fun ξ _ ↦ ?_
    have himg : (fun g : (Fin (∑ j, pBlk j) → ℝ) × Fin (∏ k, J k) → ℝ ↦
          |(Fintype.card (Fin n × Fin (∏ k, J k)) : ℝ)⁻¹ *
            ∑ p, ((ξ p : ℤ) : ℝ) * g (Prod.map x id p)|) '' (Function.uncurry '' ℱ) =
        (Fintype.card (Fin n × Fin (∏ k, J k)) : ℝ)⁻¹ •
          ((fun f : (Fin (∑ j, pBlk j) → ℝ) → Fin (∏ k, J k) → ℝ ↦
            |∑ p : Fin n × Fin (∏ k, J k), ((ξ p : ℤ) : ℝ) * f (x p.1) p.2|) '' ℱ) := by
      ext r; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
      constructor
      · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
        exact ⟨_, ⟨f, hf, rfl⟩, by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hc_pos.le)]; rfl⟩
      · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
        exact ⟨Function.uncurry f, ⟨f, hf, rfl⟩, by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hc_pos.le)]; rfl⟩
    rw [himg]
    exact (Real.sSup_smul_of_nonneg (inv_nonneg.mpr hc_pos.le) _).trans (smul_eq_mul _ _)
  have hexp_sup : (𝔼 ξ : Fin n × Fin (∏ k, J k) → ℤˣ,
        sSup ((fun f : (Fin (∑ j, pBlk j) → ℝ) → Fin (∏ k, J k) → ℝ ↦
            |∑ p : Fin n × Fin (∏ k, J k), ((ξ p : ℤ) : ℝ) * f (x p.1) p.2|) '' ℱ)) ≤
      (3 * C * Real.sqrt ((n : ℝ) * ((m : ℝ) + Real.log (Fintype.card G : ℝ)))) * b := by
    have h1 := Finset.expect_le_expect (s := Finset.univ) fun ξ _ ↦ hsup_le ξ
    rw [← Finset.expect_mul] at h1
    exact h1.trans
      (mul_le_mul_of_nonneg_right (expect_rademacher_dualNorm_le hU hn ht hw hC hx) hb)
  have hsqrt_div : (n : ℝ)⁻¹ * Real.sqrt ((n : ℝ) * ((m : ℝ) + Real.log (Fintype.card G : ℝ))) =
      Real.sqrt ((m : ℝ) / (n : ℝ) + Real.log (Fintype.card G : ℝ) / (n : ℝ)) := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr hn_pos.le), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp
  have htwo_sqrt2_le : 2 * Real.sqrt 2 ≤ 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hbound : 2 * Real.sqrt 2 * T₀ * ((n : ℝ)⁻¹ *
      (3 * C * Real.sqrt ((n : ℝ) * ((m : ℝ) + Real.log (Fintype.card G : ℝ))) * b)) ≤
      12 * T₀ * C * b *
        Real.sqrt ((m : ℝ) / (n : ℝ) + Real.log (Fintype.card G : ℝ) / (n : ℝ)) := by
    have hle := mul_le_mul_of_nonneg_right htwo_sqrt2_le (by positivity :
      0 ≤ T₀ * ((n : ℝ)⁻¹ * (3 * C * Real.sqrt ((n : ℝ) * ((m : ℝ) +
        Real.log (Fintype.card G : ℝ))) * b)))
    refine (by linarith only [hle] : 2 * Real.sqrt 2 * T₀ * ((n : ℝ)⁻¹ *
      (3 * C * Real.sqrt ((n : ℝ) * ((m : ℝ) + Real.log (Fintype.card G : ℝ))) * b)) ≤
      4 * T₀ * ((n : ℝ)⁻¹ * (3 * C * Real.sqrt ((n : ℝ) * ((m : ℝ) +
        Real.log (Fintype.card G : ℝ))) * b))).trans_eq ?_
    rw [show 4 * T₀ * ((n : ℝ)⁻¹ * (3 * C * Real.sqrt ((n : ℝ) * ((m : ℝ) +
        Real.log (Fintype.card G : ℝ))) * b)) =
      12 * T₀ * C * b * ((n : ℝ)⁻¹ * Real.sqrt ((n : ℝ) * ((m : ℝ) +
        Real.log (Fintype.card G : ℝ)))) by ring, hsqrt_div]
  rw [mul_assoc (2 * Real.sqrt 2 * T₀), hrad_eq] at hvc
  exact hvc.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_sup
    (inv_nonneg.mpr hn_pos.le)) (by positivity)).trans hbound)

/-- Uniform high-probability lower bound on empirical truncated-quadratic averages over the
localized unit sphere under i.i.d. predictor scaling and second/fourth moment conditions. -/
theorem rscTruncQuad_concentration_of_moments {q d t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (hn : 0 < n) (ht : 0 < t) {pBlk : Fin t → ℕ}
    (hp : ∀ j, 0 < pBlk j) {w : Finset (Fin q) → Fin t → ℝ}
    (hw : ∀ S ∈ assocSpace q d, ∀ j, 0 < w S j)
    {P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ}
    (hPV : P_V = 1 ∨ P_V = identifiabilityProj (∏ k, J k))
    {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hC : 0 < C)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ_X : Measure (Fin (∑ j, pBlk j) → ℝ)} (X : Fin n → Ω → Fin (∑ j, pBlk j) → ℝ)
    (hindep : iIndepFun X P) (hident : ∀ i, HasLaw (X i) μ_X P)
    (hscale : ∀ ω, HasPredictorScaling (d := d) pBlk w C (fun i ↦ X i ω))
    (hmom : ∀ Δθ ∈ modelSubspace J U d, ‖Δθ‖ = 1 →
      α ≤ ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 2 ∂μ_X ∧
        ∫ x, ‖WithLp.toLp 2 (Δθ *ᵥ x)‖ ^ 4 ∂μ_X ≤ β) :
    let G := {S // S ∈ assocSpace q d} × Fin t
    let m : ℕ := Finset.univ.sup fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2
    let A : ℝ := (147456 / 2) * β / α ^ 2
    let T₀ : ℝ := Real.sqrt (8 * β / α)
    let bMax : ℝ := Real.sqrt ((α / 8) /
      (A * C ^ 2 * ((m : ℝ) / (n : ℝ) + Real.log (Fintype.card G : ℝ) / (n : ℝ))))
    let c₂ : ℝ := α ^ 4 / (512 * β ^ 2)
    ∃ E_bad : Set Ω, MeasurableSet E_bad ∧ P.real E_bad ≤ Real.exp (-c₂ * (n : ℝ)) ∧
      ∀ ω ∉ E_bad, ∀ u ∈ modelSubspace J U d, P_V * u = u → ‖u‖ = 1 →
        reparamGroupLassoPenalty J U d pBlk w u ≤ bMax →
        α / 4 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, truncQuad T₀ ‖WithLp.toLp 2 (u *ᵥ X i ω)‖ := by
  intro G m A T₀ bMax c₂; have _ : Nonempty G := ⟨⟨⟨∅, mem_assocSpace.mpr (by simp)⟩, ⟨0, ht⟩⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : 0 < m := lt_of_lt_of_le (by simpa [interactionParamCount_empty] using hp ⟨0, ht⟩)
    (Finset.le_sup (f := fun g : G ↦ interactionParamCount J g.1.1 * pBlk g.2)
      (Finset.mem_univ ⟨⟨∅, mem_assocSpace.mpr (by simp)⟩, ⟨0, ht⟩⟩))
  have hmn_pos : 0 < (m : ℝ) / (n : ℝ) + Real.log (Fintype.card G : ℝ) / (n : ℝ) := by
    have hlog_nn := Real.log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos (α := G))); positivity
  have hT₀_pos : 0 < T₀ := Real.sqrt_pos.mpr (by positivity)
  have hbMax_pos : 0 < bMax := Real.sqrt_pos.mpr (by positivity)
  have _ : IsProbabilityMeasure μ_X := (hident ⟨0, hn⟩).isProbabilityMeasure_iff.mp ‹_›
  let 𝒢 := rscTruncQuadClass J U d pBlk w P_V T₀ bMax
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ :=
    hasCountablePointwiseDense_rscTruncQuadClass J U d pBlk w P_V T₀ bMax
  have hmeas : ∀ g ∈ 𝒢, Measurable g := fun _ hg ↦ measurable_mem_rscTruncQuadClass hg
  let C_bd : ℝ := (T₀ / 2) ^ 2
  have hC_bd_pos : 0 < C_bd := sq_pos_of_pos (div_pos hT₀_pos two_pos)
  have hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ C_bd := fun _ hg z ↦ by
    obtain ⟨u, _, _, _, rfl⟩ := mem_rscTruncQuadClass.mp hg
    rw [abs_of_nonneg (truncQuad_nonneg _ _)]; exact truncQuad_le_half_sq hT₀_pos.le (norm_nonneg _)
  let πμ : Measure (Fin n → Fin (∑ j, pBlk j) → ℝ) := Measure.pi fun _ ↦ μ_X
  have hlaw_pi : HasLaw (fun ω i ↦ X i ω) πμ P := iIndepFun.hasLaw_pi hident hindep
  have hS_sc_meas : MeasurableSet
      {x : Fin n → Fin (∑ j, pBlk j) → ℝ | HasPredictorScaling (d := d) pBlk w C x} := by
    rw [show {x : Fin n → Fin (∑ j, pBlk j) → ℝ | HasPredictorScaling (d := d) pBlk w C x} =
        ⋂ (i : Fin n) (j : Fin t) (S : {S // S ∈ assocSpace q d}),
          {x | ‖WithLp.toLp 2 (predSubvec pBlk (x i) j)‖ ≤ w S.1 j * C} by ext x; simp]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_le ?_ measurable_const
    simp_rw [predSubvec_def]
    exact ((PiLp.continuous_toLp 2 fun _ ↦ ℝ).comp
      (continuous_pi fun _ ↦ (continuous_apply _).comp (continuous_apply i))).norm.measurable
  have hae_pi : ∀ᵐ x ∂πμ, HasPredictorScaling (d := d) pBlk w C x := by
    rw [ae_iff, ← hlaw_pi.map_eq, show {x | ¬HasPredictorScaling (d := d) pBlk w C x} =
      {x | HasPredictorScaling (d := d) pBlk w C x}ᶜ from rfl,
      Measure.map_apply_of_aemeasurable hlaw_pi.aemeasurable hS_sc_meas.compl,
      show (fun ω i ↦ X i ω) ⁻¹' {x | HasPredictorScaling (d := d) pBlk w C x}ᶜ = ∅ by
        ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not,
          Set.mem_empty_iff_false, iff_false]; exact hscale ω, measure_empty]
  have hae_rad : ∀ᵐ x ∂πμ, absEmpiricalRademacherComplexity 𝒢₀ x ≤ 12 * T₀ * C * bMax *
      Real.sqrt ((m : ℝ) / (n : ℝ) + Real.log (Fintype.card G : ℝ) / (n : ℝ)) := by
    filter_upwards [hae_pi] with x hx
    rw [← absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]
    exact absEmpiricalRademacherComplexity_truncQuad_le
      hU hn ht hw hPV hT₀_pos.le hbMax_pos.le hC.le hx
  have hpop_le : absPopulationRademacherComplexity (Fin n) μ_X 𝒢 ≤ 12 * T₀ * C * bMax *
      Real.sqrt ((m : ℝ) / (n : ℝ) + Real.log (Fintype.card G : ℝ) / (n : ℝ)) := by
    rw [absPopulationRademacherComplexity_eq_of_pointwiseDense μ_X (Fin n) hsub hbdd hlim,
      absPopulationRademacherComplexity_def]
    exact (integral_mono_ae (integrable_absEmpiricalRademacherComplexity_of_bdd μ_X hcnt
      (fun g hg ↦ hmeas g (hsub hg)) hC_bd_pos.le (fun g hg ↦ hbdd g (hsub hg)))
      (integrable_const _) hae_rad).trans_eq (by simp)
  have htwo_rad : 2 * absPopulationRademacherComplexity (Fin n) μ_X 𝒢 ≤ α / 8 := by
    have hsq : (24 * T₀ * C * bMax * Real.sqrt
        ((m : ℝ) / (n : ℝ) + Real.log (Fintype.card G : ℝ) / (n : ℝ))) ^ 2 ≤ (α / 8) ^ 2 := by
      have hsimp : 24 ^ 2 * T₀ ^ 2 * C ^ 2 * bMax ^ 2 *
          ((m : ℝ) / (n : ℝ) + Real.log (Fintype.card G : ℝ) / (n : ℝ)) = α ^ 2 / 128 := by
        dsimp [T₀, bMax, A]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp; norm_num
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hmn_pos.le, hsimp]
      nlinarith [sq_pos_of_pos hα]
    linarith [(sq_le_sq₀ (by positivity) (by positivity)).mp hsq]
  have htail := measureReal_empiricalSupDiscrepancy_ge_two_mul_absRad_add_le μ_X hn
    (⟨𝒢₀, hsub, hcnt, hlim⟩ : HasCountablePointwiseDense 𝒢) hmeas hC_bd_pos hbdd (t := α / 8)
    (by positivity)
  have htail_exp :
      Real.exp (-(n : ℝ) * (α / 8) ^ 2 / (2 * C_bd ^ 2)) = Real.exp (-c₂ * (n : ℝ)) := by
    rw [show C_bd = 2 * β / α by
      dsimp [C_bd]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp; norm_num]
    congr 1; dsimp [c₂]; field_simp; ring
  let E_pi : Set (Fin n → Fin (∑ j, pBlk j) → ℝ) :=
    {x | 2 * absPopulationRademacherComplexity (Fin n) μ_X 𝒢₀ + (α / 8) ≤
      empiricalSupDiscrepancy μ_X 𝒢₀ x}
  have hE_pi_eq : E_pi = {x | 2 * absPopulationRademacherComplexity (Fin n) μ_X 𝒢 + (α / 8) ≤
      empiricalSupDiscrepancy μ_X 𝒢 x} := by
    ext x; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      absPopulationRademacherComplexity_eq_of_pointwiseDense μ_X (Fin n) hsub hbdd hlim,
      empiricalSupDiscrepancy_eq_of_pointwiseDense μ_X hsub hmeas hbdd hlim]
  have hE_pi_meas : MeasurableSet E_pi := measurableSet_le measurable_const
    (measurable_empiricalSupDiscrepancy μ_X hcnt fun g hg ↦ hmeas g (hsub hg))
  let g_X := hlaw_pi.aemeasurable.mk (fun ω i ↦ X i ω)
  have hg_meas : Measurable g_X := hlaw_pi.aemeasurable.measurable_mk
  have hg_ae : (fun ω i ↦ X i ω) =ᵐ[P] g_X := hlaw_pi.aemeasurable.ae_eq_mk
  obtain ⟨N_null, hN_sub, hN_meas, hN_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hg_ae)
  refine ⟨g_X ⁻¹' E_pi ∪ N_null, (hE_pi_meas.preimage hg_meas).union hN_meas, ?_, ?_⟩
  · have hmap_eq : P.map g_X = πμ := by rw [← Measure.map_congr hg_ae, hlaw_pi.map_eq]
    refine (measureReal_union_le _ _).trans ?_
    rw [show P.real (g_X ⁻¹' E_pi) = πμ.real E_pi by
        rw [Measure.real, Measure.real, ← hmap_eq, Measure.map_apply hg_meas hE_pi_meas],
      show P.real N_null = 0 by simp [Measure.real, hN_zero], add_zero, hE_pi_eq]
    exact htail.trans_eq htail_exp
  · intro ω hω u hu hPu hu_norm hpen
    have hdisc_lt : empiricalSupDiscrepancy μ_X 𝒢 (fun i ↦ X i ω) <
        2 * absPopulationRademacherComplexity (Fin n) μ_X 𝒢 + (α / 8) := by
      have hω_eq : (fun i ↦ X i ω) = g_X ω := by by_contra hne; exact hω (Or.inr (hN_sub hne))
      by_contra hge; push Not at hge; apply hω; left
      rw [Set.mem_preimage, ← hω_eq, hE_pi_eq]; exact hge
    let g_u : (Fin (∑ j, pBlk j) → ℝ) → ℝ :=
      fun z ↦ truncQuad T₀ ‖WithLp.toLp 2 ((P_V * u) *ᵥ z)‖
    have hg_u_mem : g_u ∈ 𝒢 :=
      mem_rscTruncQuadClass.mpr ⟨u, hu, by rw [hPu, hu_norm], by rw [hPu]; exact hpen, rfl⟩
    have hg_u_eq : g_u = fun z ↦ truncQuad T₀ ‖WithLp.toLp 2 (u *ᵥ z)‖ := by
      ext z; simp [g_u, hPu]
    let B_X := Real.sqrt (∑ j : Fin t, (w ∅ j * C) ^ 2)
    have hae_norm_X : ∀ᵐ z ∂μ_X, ‖WithLp.toLp 2 z‖ ≤ B_X := by
      let hm : MeasurableSet {z : Fin (∑ j, pBlk j) → ℝ | ‖WithLp.toLp 2 z‖ ≤ B_X} :=
        measurableSet_le
          (PiLp.continuous_toLp 2 fun _ : Fin (∑ j, pBlk j) ↦ ℝ).norm.measurable
          measurable_const
      rw [ae_iff, ← (hident ⟨0, hn⟩).map_eq, show {z | ¬‖WithLp.toLp 2 z‖ ≤ B_X} =
          {z | ‖WithLp.toLp 2 z‖ ≤ B_X}ᶜ from rfl,
        Measure.map_apply_of_aemeasurable (hident ⟨0, hn⟩).aemeasurable hm.compl,
        show X ⟨0, hn⟩ ⁻¹' {z | ‖WithLp.toLp 2 z‖ ≤ B_X}ᶜ = ∅ by
          ext ω₀; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not,
            Set.mem_empty_iff_false, iff_false]
          refine (Real.sqrt_le_sqrt (by
            rw [EuclideanSpace.norm_sq_eq, ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
            exact Finset.sum_le_sum fun j _ ↦ by
              simpa [EuclideanSpace.norm_sq_eq, predSubvec_apply] using pow_le_pow_left₀
                (norm_nonneg _) (hasPredictorScaling_iff.mp (hscale ω₀) ⟨0, hn⟩ j ∅
                  (mem_assocSpace.mpr (by simp))) 2)).trans'
            (le_of_eq (Real.sqrt_sq (norm_nonneg _)).symm),
        measure_empty]
    have hint_f : ∀ p : ℕ, Integrable (fun z ↦ ‖WithLp.toLp 2 (u *ᵥ z)‖ ^ p) μ_X := fun p ↦ by
      refine Integrable.of_bound
        (((PiLp.continuous_toLp 2 fun _ ↦ ℝ).comp (continuous_mulVec_const u)).norm.pow
          p).aestronglyMeasurable ((1 * B_X) ^ p) ?_
      filter_upwards [hae_norm_X] with z hz
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_toLp_mulVec_le u z).trans
        (mul_le_mul (le_of_eq hu_norm) hz (norm_nonneg _) zero_le_one)) p
    have hint_g : Integrable g_u μ_X := Integrable.of_bound
      (hmeas g_u hg_u_mem).aestronglyMeasurable C_bd
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hbdd g_u hg_u_mem z)
    have hint_diff : ∫ z, ‖WithLp.toLp 2 (u *ᵥ z)‖ ^ 2 ∂μ_X - ∫ z, g_u z ∂μ_X ≤
        (4 / T₀ ^ 2) * ∫ z, ‖WithLp.toLp 2 (u *ᵥ z)‖ ^ 4 ∂μ_X := by
      rw [← integral_sub (hint_f 2) hint_g, ← integral_const_mul]
      exact integral_mono ((hint_f 2).sub hint_g) ((hint_f 4).const_mul _) fun z ↦ by
        rw [hg_u_eq]; exact sq_sub_truncQuad_le hT₀_pos (norm_nonneg _)
    have hfour_bd : (4 / T₀ ^ 2) * ∫ z, ‖WithLp.toLp 2 (u *ᵥ z)‖ ^ 4 ∂μ_X ≤ α / 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hmom u hu hu_norm).2 (by positivity)).trans_eq
        (by field_simp; ring)
    have hpop_g : α / 2 ≤ ∫ z, g_u z ∂μ_X := by linarith [(hmom u hu hu_norm).1]
    have hbdd_disc :
        BddAbove ((fun f ↦ |empiricalExpectation (fun i ↦ X i ω) f - ∫ z, f z ∂μ_X|) '' 𝒢) :=
      ⟨2 * C_bd, by
        rintro _ ⟨f, hf, rfl⟩
        have h1 : |empiricalExpectation (fun i ↦ X i ω) f| ≤ C_bd := by
          rw [empiricalExpectation_def, Fintype.card_fin, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
          exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun _ _ ↦ hbdd f hf _).trans_eq (by simp)))
            (by positivity)).trans_eq (inv_mul_cancel_left₀ hn_pos.ne' C_bd)
        have h2 : |∫ z, f z ∂μ_X| ≤ C_bd := by
          have hi := integral_mono (Integrable.of_bound (μ := μ_X)
            (hmeas f hf).aestronglyMeasurable C_bd
            (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hbdd f hf z)).abs
            (integrable_const C_bd) fun z ↦ hbdd f hf z
          simp only [integral_const, probReal_univ, one_smul] at hi
          exact le_trans (by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f) hi
        linarith [abs_sub (empiricalExpectation (fun i ↦ X i ω) f) (∫ z, f z ∂μ_X)]⟩
    have hdev : |empiricalExpectation (fun i ↦ X i ω) g_u - ∫ z, g_u z ∂μ_X| ≤ α / 4 :=
      (abs_sub_le_empiricalSupDiscrepancy hbdd_disc hg_u_mem).trans (by linarith)
    rw [empiricalExpectation_def, Fintype.card_fin] at hdev
    simp only [hg_u_eq] at hdev hpop_g
    linarith [(abs_le.mp hdev).1]

end Papers.arxiv_2410_04356
