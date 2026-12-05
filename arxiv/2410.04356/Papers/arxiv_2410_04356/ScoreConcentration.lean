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

public import Papers.arxiv_2410_04356.Defs
public import PaperLib.Statistics.HighDimensional.GroupLassoOracle
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

import TauCeti.Probability.Moments.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Score Dual-Norm Concentration for Multinomial and Poisson Association Models

High-probability score dual-norm bounds (`\Omega^*(score) \le \lambda/2`) for Theorem 2
(`thm:main_1`) in `arXiv:2410.04356v1`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_04356

open MeasureTheory Optimization ProbabilityTheory Real
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators ENNReal NNReal

/-! ### 1. Score Block Carriers, Matrix–Euclidean Isometry, and Dual Norm Bridge -/

section ScoreCarrier

/-- Nonemptiness witness for the group index set `assocSpace q d × Fin t` when `0 < t`. -/
theorem nonempty_assocGroup {q d t : ℕ} (ht : 0 < t) :
    Nonempty ({S // S ∈ assocSpace q d} × Fin t) :=
  ⟨⟨⟨∅, mem_assocSpace.mpr (by simp)⟩, ⟨0, ht⟩⟩⟩

/-- Linear isometric equivalence between `Matrix (Fin a) (Fin b) ℝ` (Frobenius norm) and
`EuclideanSpace ℝ (Fin (a * b))` via `finProdFinEquiv`. -/
noncomputable def matrixToEuclidean (a b : ℕ) :
    Matrix (Fin a) (Fin b) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (a * b)) where
  toFun A := WithLp.toLp 2 fun k ↦ A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v := Matrix.of fun r c ↦ v (finProdFinEquiv (r, c))
  left_inv A := by ext r c; simp
  right_inv v := by ext k; simp only [Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  map_add' A B := by ext k; simp
  map_smul' c A := by ext k; simp
  norm_map' A := by
    change ‖WithLp.toLp 2
      (fun k ↦ A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)‖ = ‖A‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      ← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, sq]

theorem matrixToEuclidean_def (a b : ℕ) (A : Matrix (Fin a) (Fin b) ℝ) :
    matrixToEuclidean a b A = WithLp.toLp 2
      fun k ↦ A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl
@[simp, grind =] theorem matrixToEuclidean_apply (a b : ℕ) (A : Matrix (Fin a) (Fin b) ℝ)
    (k : Fin (a * b)) :
    matrixToEuclidean a b A k = A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl
@[simp, grind =] theorem matrixToEuclidean_symm_apply (a b : ℕ)
    (v : EuclideanSpace ℝ (Fin (a * b))) (r : Fin a) (c : Fin b) :
    (matrixToEuclidean a b).symm v r c = v (finProdFinEquiv (r, c)) := by rfl

/-- Rank-one single-observation score residual matrix `(mean - y) ⊗ x`. -/
def singleObsResid {K P : ℕ} (mean y : Fin K → ℝ) (x : Fin P → ℝ) : Matrix (Fin K) (Fin P) ℝ :=
  Matrix.vecMulVec (mean - y) x
theorem singleObsResid_def {K P : ℕ} (mean y : Fin K → ℝ) (x : Fin P → ℝ) :
    singleObsResid mean y x = Matrix.vecMulVec (mean - y) x := by rfl
@[simp, grind =] theorem singleObsResid_apply {K P : ℕ} (mean y : Fin K → ℝ) (x : Fin P → ℝ)
    (k : Fin K) (p : Fin P) : singleObsResid mean y x k p = (mean k - y k) * x p := by rfl

section ScoreBlock
variable {q d t n : ℕ} (J : Fin q → ℕ) (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ)
  (pBlk : Fin t → ℕ) (x : Fin n → Fin (∑ j, pBlk j) → ℝ) (mean y : Fin n → Fin (∏ k, J k) → ℝ)

/-- Score matrix block `(S, j)` for residuals `mean i - y i` and predictors `x i`. -/
noncomputable def scoreBlockMatrix (g : {S // S ∈ assocSpace q d} × Fin t) :
    Matrix (Fin (interactionParamCount J g.1.1)) (Fin (pBlk g.2)) ℝ :=
  (n : ℝ)⁻¹ • ∑ i : Fin n,
    colBlock pBlk ((interactionBasis J U g.1.1)ᵀ * singleObsResid (mean i) (y i) (x i)) g.2
theorem scoreBlockMatrix_def (g : {S // S ∈ assocSpace q d} × Fin t) :
    scoreBlockMatrix J U pBlk x mean y g = (n : ℝ)⁻¹ • ∑ i : Fin n, colBlock pBlk
      ((interactionBasis J U g.1.1)ᵀ * singleObsResid (mean i) (y i) (x i)) g.2 := by rfl
@[simp, grind =] theorem scoreBlockMatrix_apply (g : {S // S ∈ assocSpace q d} × Fin t)
    (r : Fin (interactionParamCount J g.1.1)) (c : Fin (pBlk g.2)) :
    scoreBlockMatrix J U pBlk x mean y g r c = (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((interactionBasis J U g.1.1)ᵀ *ᵥ (mean i - y i)) r * predSubvec pBlk (x i) g.2 c := by
  simp only [scoreBlockMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    colBlock_apply, Matrix.mul_apply, singleObsResid_apply, Matrix.mulVec, dotProduct,
    predSubvec_apply, Pi.sub_apply, Finset.sum_mul, mul_assoc]

/-- `scoreBlockMatrix` equals the `(S, j)` column block of `(interactionBasis J U S.1)ᵀ * G`. -/
theorem scoreBlockMatrix_eq_colBlock_grad (S : {S // S ∈ assocSpace q d}) (j : Fin t) :
    scoreBlockMatrix J U pBlk x mean y (S, j) = colBlock pBlk ((interactionBasis J U S.1)ᵀ *
      ((n : ℝ)⁻¹ • ∑ i : Fin n, singleObsResid (mean i) (y i) (x i))) j := by
  ext r c; simp only [scoreBlockMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    colBlock_apply, Matrix.mul_apply, singleObsResid_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [mul_left_comm]

/-- `scoreBlockMatrix` equals the `(S, j)` block extracted from `(stackedBasis J U d)ᵀ * G`. -/
theorem scoreBlockMatrix_eq_colBlock_betaSlice (S : {S // S ∈ assocSpace q d}) (j : Fin t) :
    scoreBlockMatrix J U pBlk x mean y (S, j) = colBlock pBlk (betaSlice ((stackedBasis J U d)ᵀ *
      ((n : ℝ)⁻¹ • ∑ i : Fin n, singleObsResid (mean i) (y i) (x i))) S) j := by
  rw [betaSlice_transpose_stackedBasis_mul, scoreBlockMatrix_eq_colBlock_grad]

/-- Flattened Euclidean score vector for group `g = (S, j)`. -/
noncomputable def scoreBlockVec (g : {S // S ∈ assocSpace q d} × Fin t) :
    EuclideanSpace ℝ (Fin (interactionParamCount J g.1.1 * pBlk g.2)) :=
  matrixToEuclidean (interactionParamCount J g.1.1) (pBlk g.2)
    (scoreBlockMatrix J U pBlk x mean y g)
theorem scoreBlockVec_def (g : {S // S ∈ assocSpace q d} × Fin t) :
    scoreBlockVec J U pBlk x mean y g = matrixToEuclidean (interactionParamCount J g.1.1)
      (pBlk g.2) (scoreBlockMatrix J U pBlk x mean y g) := by rfl
@[simp, grind =] theorem scoreBlockVec_apply (g : {S // S ∈ assocSpace q d} × Fin t)
    (k : Fin (interactionParamCount J g.1.1 * pBlk g.2)) :
    scoreBlockVec J U pBlk x mean y g k = scoreBlockMatrix J U pBlk x mean y g
      (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

end ScoreBlock

/-- Equivalence of `groupLassoDualNorm` on `Matrix` blocks and `matrixToEuclidean` flattenings. -/
theorem groupLassoDualNorm_matrix_eq_euclidean {G : Type*} [Fintype G] [Nonempty G]
    {a b : G → ℕ} (w : G → ℝ) (M : ∀ g, Matrix (Fin (a g)) (Fin (b g)) ℝ) :
    groupLassoDualNorm w M =
      groupLassoDualNorm w (fun g ↦ matrixToEuclidean (a g) (b g) (M g)) := by
  simp only [groupLassoDualNorm_def]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun g _ ↦
    congrArg (· / w g) ((matrixToEuclidean (a g) (b g)).norm_map (M g)).symm

/-- Exact equality of `groupLassoDualNorm` on `scoreBlockMatrix` and on `scoreBlockVec`. -/
theorem groupLassoDualNorm_scoreBlock_eq {q d t n : ℕ}
    [Nonempty ({S // S ∈ assocSpace q d} × Fin t)] (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (pBlk : Fin t → ℕ)
    (x : Fin n → Fin (∑ j, pBlk j) → ℝ) (mean y : Fin n → Fin (∏ k, J k) → ℝ)
    (w : Finset (Fin q) → Fin t → ℝ) :
    groupLassoDualNorm (G := {S // S ∈ assocSpace q d} × Fin t)
        (fun g ↦ w g.1.1 g.2) (scoreBlockMatrix J U pBlk x mean y) =
      groupLassoDualNorm (G := {S // S ∈ assocSpace q d} × Fin t)
        (fun g ↦ w g.1.1 g.2) (scoreBlockVec J U pBlk x mean y) :=
  groupLassoDualNorm_matrix_eq_euclidean (G := {S // S ∈ assocSpace q d} × Fin t) _ _

private lemma norm_toLp_mulVec_of_isOrthonormalCols {m r : ℕ} {H : Matrix (Fin m) (Fin r) ℝ}
    (hH : H.IsOrthonormalCols) (z : Fin r → ℝ) :
    ‖WithLp.toLp 2 (H *ᵥ z)‖ = ‖WithLp.toLp 2 z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.real_norm_sq_eq]
  simpa only [dotProduct, sq] using show (H *ᵥ z) ⬝ᵥ (H *ᵥ z) = z ⬝ᵥ z by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      Matrix.isOrthonormalCols_iff.mp hH, Matrix.one_mulVec]

private lemma norm_toLp_mulVec_le {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (z : Fin b → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ z)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 z‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg M) (norm_nonneg _))
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  rw [← Finset.sum_mul]; exact congrArg (· * ∑ j : Fin b, z j ^ 2)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma norm_toLp_interactionBasis_mulVec {q d t : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} {pBlk : Fin t → ℕ}
    {g : {S // S ∈ assocSpace q d} × Fin t}
    (hH : (interactionBasis J U g.1.1).IsOrthonormalCols)
    {u : EuclideanSpace ℝ (Fin (interactionParamCount J g.1.1 * pBlk g.2))} (hu : ‖u‖ ≤ 1)
    {z : Fin (pBlk g.2) → ℝ} {b : ℝ} (hz : ‖WithLp.toLp 2 z‖ ≤ b) :
    ‖WithLp.toLp 2 (interactionBasis J U g.1.1 *ᵥ
      ((matrixToEuclidean (interactionParamCount J g.1.1) (pBlk g.2)).symm u *ᵥ z))‖ ≤ b :=
  ((norm_toLp_mulVec_of_isOrthonormalCols hH _).trans_le (norm_toLp_mulVec_le _ _)).trans
    ((mul_le_mul (((matrixToEuclidean _ _).symm.norm_map u).trans_le hu) hz (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _))

private lemma inner_scoreBlockVec {q d t n : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (pBlk : Fin t → ℕ)
    (x : Fin n → Fin (∑ j, pBlk j) → ℝ) (mean y : Fin n → Fin (∏ k, J k) → ℝ)
    (g : {S // S ∈ assocSpace q d} × Fin t)
    (u : EuclideanSpace ℝ (Fin (interactionParamCount J g.1.1 * pBlk g.2))) :
    inner ℝ u (scoreBlockVec J U pBlk x mean y g) = (n : ℝ)⁻¹ * ∑ i : Fin n,
      (interactionBasis J U g.1.1 *ᵥ
        (((matrixToEuclidean (interactionParamCount J g.1.1) (pBlk g.2)).symm u) *ᵥ
          predSubvec pBlk (x i) g.2)) ⬝ᵥ (mean i - y i) := by
  let M := (matrixToEuclidean (interactionParamCount J g.1.1) (pBlk g.2)).symm u
  have hrow : ∀ r, ∑ c, M r c * scoreBlockMatrix J U pBlk x mean y g r c = (n : ℝ)⁻¹ * ∑ i,
      ((interactionBasis J U g.1.1)ᵀ *ᵥ (mean i - y i)) r *
        (M *ᵥ predSubvec pBlk (x i) g.2) r := fun r ↦ by
    simp only [scoreBlockMatrix_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [PiLp.inner_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [show ∀ r c, inner ℝ (u (finProdFinEquiv (r, c)))
      (scoreBlockVec J U pBlk x mean y g (finProdFinEquiv (r, c))) =
      M r c * scoreBlockMatrix J U pBlk x mean y g r c from fun r c ↦ by
    simp [M, matrixToEuclidean_symm_apply, scoreBlockVec_apply, mul_comm],
    hrow, ← Finset.mul_sum]; rw [Finset.sum_comm]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by
    change ((interactionBasis J U g.1.1)ᵀ *ᵥ (mean i - y i)) ⬝ᵥ _ = _
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose])

end ScoreCarrier

/-! ### 2. Multinomial Single-Trial Score Concentration -/

section MultinomialScore

/-- Softmax probability simplex element `multinomialSimplex hK η` in `Convexity.StdSimplex`. -/
noncomputable def multinomialSimplex {K : ℕ} (hK : 0 < K) (η : Fin K → ℝ) :
    Convexity.StdSimplex NNReal (Fin K) where
  weights := Finsupp.equivFunOnFinite.symm fun k ↦
    NNReal.mk (softmaxProb η k) (softmaxProb_nonneg η k)
  nonneg _ := NNReal.coe_nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), ← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, NNReal.coe_mk, sum_softmaxProb hK η]
theorem multinomialSimplex_def {K : ℕ} (hK : 0 < K) (η : Fin K → ℝ) :
    (multinomialSimplex hK η).weights = Finsupp.equivFunOnFinite.symm
      fun k ↦ NNReal.mk (softmaxProb η k) (softmaxProb_nonneg η k) := by rfl
@[simp, grind =] theorem multinomialSimplex_weights_apply {K : ℕ} (hK : 0 < K)
    (η : Fin K → ℝ) (k : Fin K) :
    ((multinomialSimplex hK η).weights k : ℝ) = softmaxProb η k := by
  simp only [multinomialSimplex_def, Finsupp.equivFunOnFinite_symm_apply_apply, NNReal.coe_mk]

section MultinomialVec
variable {q d t n : ℕ} {Ω : Type*} (J : Fin q → ℕ)
  (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (pBlk : Fin t → ℕ)
  (x : Fin n → Fin (∑ j, pBlk j) → ℝ) (θDag : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
  (Y : Fin n → Ω → Fin (∏ k, J k) → ℕ) (ω : Ω) (g : {S // S ∈ assocSpace q d} × Fin t)

/-- Score block vector for the single-trial multinomial categorical response model. -/
noncomputable def multinomialScoreVec :
    EuclideanSpace ℝ (Fin (interactionParamCount J g.1.1 * pBlk g.2)) :=
  scoreBlockVec J U pBlk x (fun i ↦ softmaxProb (θDag *ᵥ x i)) (fun i k ↦ (Y i ω k : ℝ)) g
theorem multinomialScoreVec_def :
    multinomialScoreVec J U pBlk x θDag Y ω g = scoreBlockVec J U pBlk x
      (fun i ↦ softmaxProb (θDag *ᵥ x i)) (fun i k ↦ (Y i ω k : ℝ)) g := by rfl
@[simp, grind =] theorem multinomialScoreVec_apply
    (k : Fin (interactionParamCount J g.1.1 * pBlk g.2)) :
    multinomialScoreVec J U pBlk x θDag Y ω g k = scoreBlockMatrix J U pBlk x
      (fun i ↦ softmaxProb (θDag *ᵥ x i)) (fun i k' ↦ (Y i ω k' : ℝ)) g
      (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl
end MultinomialVec

private lemma piAntidiag_univ_one {K : ℕ} [DecidableEq (Fin K)] :
    Finset.piAntidiag (Finset.univ : Finset (Fin K)) 1 =
      (Finset.univ : Finset (Fin K)).image (fun k ↦ Pi.single k (1 : ℕ)) := by
  ext f; simp only [Finset.mem_piAntidiag, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨hsum, _⟩ ↦ ?_, fun ⟨k₀, hk₀⟩ ↦ ⟨by simp [← hk₀], fun _ _ ↦ trivial⟩⟩
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin K, f k ≠ 0 := by by_contra h0; push Not at h0; simp [h0] at hsum
  refine ⟨k₀, funext fun k ↦ ?_⟩
  by_cases hk : k = k₀
  · subst hk; have := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    simp only [Pi.single_eq_same]; omega
  · have := hsum ▸ Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ k) (Finset.mem_univ k₀) hk; simp [hk]; omega

private lemma sum_piAntidiag_one {K : ℕ} {E : Type*} [AddCommMonoid E] (g : (Fin K → ℕ) → E) :
    (∑ k ∈ @Finset.piAntidiag (Fin K) ℕ (Classical.decEq _) _ _ _ Finset.univ 1, g k) =
      ∑ k : Fin K, g (Pi.single k (1 : ℕ)) := by
  rw [@piAntidiag_univ_one K (Classical.decEq _), Finset.sum_image fun a _ b _ h ↦ by
    have := congr_fun h a; by_contra hne; simp [hne] at this]
  exact Finset.sum_congr rfl fun _ _ ↦ by convert rfl

private lemma multinomial_single_one {K : ℕ} (k : Fin K) :
    Nat.multinomial Finset.univ (Pi.single k (1 : ℕ)) = 1 := by
  have h := Nat.multinomial_spec Finset.univ (Pi.single k (1 : ℕ))
  rwa [Finset.prod_eq_one (fun j _ ↦ by by_cases hj : j = k <;> simp [hj]),
    show ∑ j : Fin K, Pi.single k (1 : ℕ) j = 1 by simp, one_mul, Nat.factorial_one] at h

/-- Hoeffding sub-Gaussian bound for linear projections of a single-trial multinomial vector:
if `W` has law `multinomialMeasure 1 p`, then `v ⬝ᵥ (p - W)` has sub-Gaussian MGF with parameter
`‖WithLp.toLp 2 v‖₊ ^ 2 / 2`. -/
theorem hasSubgaussianMGF_multinomial_unit_dot {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : ℕ} {p : Convexity.StdSimplex NNReal (Fin K)} {W : Ω → Fin K → ℕ}
    (hW : HasLaw W (TauCeti.Probability.multinomialMeasure 1 p) P) (v : Fin K → ℝ) :
    HasSubgaussianMGF
      (fun ω ↦ v ⬝ᵥ ((fun k ↦ (p.weights k : ℝ)) - fun k ↦ (W ω k : ℝ)))
      (‖WithLp.toLp 2 v‖₊ ^ 2 / 2 : ℝ≥0) P := by
  have := TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 p
  have := hW.isProbabilityMeasure; have := p.nonempty
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty
  let f : (Fin K → ℕ) → ℝ := fun y ↦ v ⬝ᵥ fun k ↦ (y k : ℝ)
  have hf_meas : Measurable f := Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul (measurable_from_nat.comp (measurable_pi_apply k))
  have hEX : ∫ ω, (f ∘ W) ω ∂P = v ⬝ᵥ fun k ↦ (p.weights k : ℝ) := by
    rw [hW.integral_comp hf_meas.aestronglyMeasurable,
      TauCeti.Probability.integral_multinomialMeasure f 1 p, sum_piAntidiag_one]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [smul_eq_mul, TauCeti.Probability.multinomialWeightReal_def, multinomial_single_one,
        Nat.cast_one, one_mul, Finset.prod_eq_single k (by simp +contextual) (by simp),
        Pi.single_eq_same, pow_one, mul_comm,
        show f (Pi.single k 1) = v k by simp [f, dotProduct, Pi.single_apply]]
  have hIcc : ∀ᵐ ω ∂P,
      (f ∘ W) ω ∈ Set.Icc (Finset.univ.inf' hne v) (Finset.univ.sup' hne v) :=
    (show ∀ᵐ ω ∂P, ∑ k : Fin K, W ω k = 1 by
      rw [hW.ae_iff (.of_discrete : Measurable fun y : Fin K → ℕ ↦ ∑ k, y k = 1), ae_iff,
        show {y : Fin K → ℕ | ¬ ∑ k, y k = 1} = {y : Fin K → ℕ | ∑ k, y k = 1}ᶜ from rfl,
        measure_compl .of_discrete (measure_ne_top _ _),
        TauCeti.Probability.multinomialMeasure_sum_eq 1 p, measure_univ, tsub_self]).mono
      fun ω hω ↦ by
        obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp (piAntidiag_univ_one ▸
          Finset.mem_piAntidiag.mpr ⟨hω, fun _ _ ↦ Finset.mem_univ _⟩)
        rw [show (f ∘ W) ω = v k₀ by simp [f, dotProduct, ← hk₀, Pi.single_apply]]
        exact ⟨Finset.inf'_le v (Finset.mem_univ k₀), Finset.le_sup' v (Finset.mem_univ k₀)⟩
  have hsubG := (hasSubgaussianMGF_of_mem_Icc
    (hf_meas.aemeasurable.comp_aemeasurable hW.aemeasurable) hIcc).neg
  rw [show (-fun ω ↦ (f ∘ W) ω - ∫ ω', (f ∘ W) ω' ∂P) =
      fun ω ↦ v ⬝ᵥ ((fun k ↦ (p.weights k : ℝ)) - fun k ↦ (W ω k : ℝ)) from
        funext fun ω ↦ by simp only [Pi.neg_apply, hEX, dotProduct_sub]; dsimp [f]; ring] at hsubG
  refine hsubG.mono (NNReal.coe_le_coe.mp ?_)
  obtain ⟨k₁, _, hk₁⟩ := Finset.exists_mem_eq_sup' hne v
  obtain ⟨k₂, _, hk₂⟩ := Finset.exists_mem_eq_inf' hne v
  simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, div_pow, coe_nnNorm,
    Real.norm_eq_abs, sq_abs, hk₁, hk₂, EuclideanSpace.real_norm_sq_eq]
  by_cases hk : k₁ = k₂
  · subst hk; rw [sub_self, zero_pow two_ne_zero, zero_div]; positivity
  · nlinarith only [Finset.add_le_sum (fun k _ ↦ sq_nonneg (v k))
      (Finset.mem_univ k₁) (Finset.mem_univ k₂) hk, sq_nonneg (v k₁ + v k₂)]

section MultinomialMain
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q d t m n : ℕ} {J : Fin q → ℕ}
  {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} {pBlk : Fin t → ℕ}
  {x : Fin n → Fin (∑ j, pBlk j) → ℝ} {θDag : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ}
  {Y : Fin n → Ω → Fin (∏ k, J k) → ℕ} {w : Finset (Fin q) → Fin t → ℝ} {C B B' xi : ℝ}

/-- Every group block `multinomialScoreVec ... g` is sub-Gaussian with variance proxy
`(w g.1.1 g.2 * C) ^ 2 / n`. -/
theorem isSubgaussianVec_multinomialScore (hK : 0 < ∏ k, J k)
    (hH_orth : ∀ S ∈ assocSpace q d, (interactionBasis J U S).IsOrthonormalCols)
    (hx : ∀ i : Fin n, ∀ S ∈ assocSpace q d, ∀ j : Fin t,
      ‖WithLp.toLp 2 (predSubvec pBlk (x i) j)‖ ≤ w S j * C)
    (hindep : iIndepFun Y P) (hlaw : ∀ i : Fin n, HasLaw (Y i)
      (TauCeti.Probability.multinomialMeasure 1 (multinomialSimplex hK (θDag *ᵥ x i))) P)
    (g : {S // S ∈ assocSpace q d} × Fin t) :
    IsSubgaussianVec (fun ω ↦ multinomialScoreVec J U pBlk x θDag Y ω g)
      ⟨(w g.1.1 g.2 * C) ^ 2 / (n : ℝ), by positivity⟩ P := by
  have := hindep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show (fun ω ↦ multinomialScoreVec J U pBlk x θDag Y ω g) = 0 by ext ω k; simp,
      show (⟨(w g.1.1 g.2 * C) ^ 2 / ((0 : ℕ) : ℝ), by positivity⟩ : ℝ≥0) = 0 by ext; simp]
    exact IsSubgaussianVec.zero
  refine isSubgaussianVec_iff_forall_norm_le_one.mpr fun u hu ↦ ?_
  let v : Fin n → Fin (∏ k, J k) → ℝ := fun i ↦ interactionBasis J U g.1.1 *ᵥ
    ((matrixToEuclidean (interactionParamCount J g.1.1) (pBlk g.2)).symm u *ᵥ
      predSubvec pBlk (x i) g.2)
  let Z : Fin n → Ω → ℝ := fun i ω ↦
    (n : ℝ)⁻¹ * (v i ⬝ᵥ (softmaxProb (θDag *ᵥ x i) - fun k ↦ (Y i ω k : ℝ)))
  let c₀ : ℝ≥0 := NNReal.mk ((w g.1.1 g.2 * C) ^ 2 / (n : ℝ) ^ 2) (by positivity)
  have hZ_indep : iIndepFun Z P := hindep.comp (fun i y ↦
    (n : ℝ)⁻¹ * (v i ⬝ᵥ (softmaxProb (θDag *ᵥ x i) - fun k ↦ (y k : ℝ)))) (fun _ ↦ .of_discrete)
  have hZ_sub : ∀ i ∈ Finset.univ, HasSubgaussianMGF (Z i) c₀ P := fun i _ ↦ by
    have hdot : (fun ω ↦ v i ⬝ᵥ (softmaxProb (θDag *ᵥ x i) - fun k ↦ (Y i ω k : ℝ))) = fun ω ↦
        v i ⬝ᵥ ((fun k ↦ ((multinomialSimplex hK (θDag *ᵥ x i)).weights k : ℝ)) -
          fun k ↦ (Y i ω k : ℝ)) := by simp only [multinomialSimplex_weights_apply]
    refine ((hdot ▸ hasSubgaussianMGF_multinomial_unit_dot (hlaw i) (v i)).const_mul
      (n : ℝ)⁻¹).mono (NNReal.coe_le_coe.mp ?_)
    have hv_sq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_toLp_interactionBasis_mulVec (hH_orth g.1.1 g.1.2) hu (hx i g.1.1 g.1.2 g.2)) 2
    change (n : ℝ)⁻¹ ^ 2 * (‖WithLp.toLp 2 (v i)‖ ^ 2 / 2) ≤ (w g.1.1 g.2 * C) ^ 2 / (n : ℝ) ^ 2
    rw [inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (by linarith only [hv_sq, sq_nonneg ‖WithLp.toLp 2 (v i)‖]) (sq_nonneg _)
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hZ_indep hZ_sub
  rwa [show (fun ω ↦ ∑ i : Fin n, Z i ω) =
      fun ω ↦ inner ℝ u (multinomialScoreVec J U pBlk x θDag Y ω g) from
        funext fun ω ↦ by rw [multinomialScoreVec_def, inner_scoreBlockVec, Finset.mul_sum],
    show (∑ _i : Fin n, c₀) = ⟨(w g.1.1 g.2 * C) ^ 2 / (n : ℝ), by positivity⟩ from
      NNReal.coe_inj.mp (by
        rw [NNReal.coe_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        change (n : ℝ) * ((w g.1.1 g.2 * C) ^ 2 / (n : ℝ) ^ 2) = (w g.1.1 g.2 * C) ^ 2 / (n : ℝ)
        field_simp [Nat.cast_ne_zero.mpr hn.ne'])] at hsum

section MultinomialDualNorm
variable [Nonempty ({S // S ∈ assocSpace q d} × Fin t)]
  (hm : ∀ g : {S // S ∈ assocSpace q d} × Fin t, interactionParamCount J g.1.1 * pBlk g.2 ≤ m)
  (hn : 0 < n) (hK : 0 < ∏ k, J k) (hC : 0 < C) (hw : ∀ S ∈ assocSpace q d, ∀ j, 0 < w S j)
  (hB : 6 ≤ B) (hB' : B' ≤ 2) (hxi : 1 ≤ xi)
  (hH_orth : ∀ S ∈ assocSpace q d, (interactionBasis J U S).IsOrthonormalCols)
  (hx : ∀ i : Fin n, ∀ S ∈ assocSpace q d, ∀ j : Fin t,
    ‖WithLp.toLp 2 (predSubvec pBlk (x i) j)‖ ≤ w S j * C)
  (hindep : iIndepFun Y P) (hlaw : ∀ i : Fin n, HasLaw (Y i)
    (TauCeti.Probability.multinomialMeasure 1 (multinomialSimplex hK (θDag *ᵥ x i))) P)
include hm hn hK hC hw hB hB' hxi hH_orth hx hindep hlaw

/-- High-probability dual-norm score control for single-trial multinomial logistic regression
(`ScoreConcentration` for `thm:main_1(ii)`). -/
theorem probReal_multinomialScore_dualNorm_le :
    let GCard := Fintype.card ({S // S ∈ assocSpace q d} × Fin t)
    let lam := xi * B * C * (Real.sqrt ((m : ℝ) / n) + Real.sqrt (Real.log GCard / n))
    1 - Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log GCard)) ≤ P.real {ω |
      groupLassoDualNorm (G := {S // S ∈ assocSpace q d} × Fin t) (fun g ↦ w g.1.1 g.2)
        (multinomialScoreVec J U pBlk x θDag Y ω) ≤ lam / 2} :=
  have := hindep.isProbabilityMeasure
  probReal_groupLassoDualNorm_le_ge_of_isSubgaussianVec hm hn
    (fun g ↦ hw g.1.1 g.1.2 g.2) hC hB hB' hxi
    (fun g ω ↦ multinomialScoreVec J U pBlk x θDag Y ω g)
    (isSubgaussianVec_multinomialScore hK hH_orth hx hindep hlaw)

/-- Matrix-block version of `probReal_multinomialScore_dualNorm_le`. -/
theorem probReal_multinomialScore_matrix_dualNorm_le :
    let GCard := Fintype.card ({S // S ∈ assocSpace q d} × Fin t)
    let lam := xi * B * C * (Real.sqrt ((m : ℝ) / n) + Real.sqrt (Real.log GCard / n))
    1 - Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log GCard)) ≤ P.real {ω |
      groupLassoDualNorm (G := {S // S ∈ assocSpace q d} × Fin t) (fun g ↦ w g.1.1 g.2)
        (scoreBlockMatrix J U pBlk x (fun i ↦ softmaxProb (θDag *ᵥ x i)) fun i k ↦ Y i ω k) ≤
          lam / 2} := by
  have h := probReal_multinomialScore_dualNorm_le hm hn hK hC hw hB hB' hxi hH_orth hx hindep hlaw
  dsimp only at h ⊢
  refine h.trans_eq (congrArg P.real (Set.ext fun ω ↦ by
    simp only [Set.mem_ofPred_eq]
    rw [show multinomialScoreVec J U pBlk x θDag Y ω = scoreBlockVec J U pBlk x
        (fun i ↦ softmaxProb (θDag *ᵥ x i)) (fun i k ↦ (Y i ω k : ℝ)) from
          funext fun g ↦ multinomialScoreVec_def _ _ _ _ _ _ ω g,
      groupLassoDualNorm_scoreBlock_eq]))

end MultinomialDualNorm
end MultinomialMain
end MultinomialScore

/-! ### 3. Poisson Score Concentration (Bernstein MGF and `(1/3)`-Net) -/

section PoissonScore

section PoissonVec
variable {q d t n : ℕ} {Ω : Type*} (J : Fin q → ℕ)
  (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (pBlk : Fin t → ℕ)
  (x : Fin n → Fin (∑ j, pBlk j) → ℝ) (θDag : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
  (Y : Fin n → Ω → Fin (∏ k, J k) → ℕ) (ω : Ω) (g : {S // S ∈ assocSpace q d} × Fin t)

/-- Score block vector for the Poisson categorical response model. -/
noncomputable def poissonScoreVec :
    EuclideanSpace ℝ (Fin (interactionParamCount J g.1.1 * pBlk g.2)) :=
  scoreBlockVec J U pBlk x (fun i ↦ poissonMean (θDag *ᵥ x i)) (fun i k ↦ (Y i ω k : ℝ)) g
theorem poissonScoreVec_def :
    poissonScoreVec J U pBlk x θDag Y ω g = scoreBlockVec J U pBlk x
      (fun i ↦ poissonMean (θDag *ᵥ x i)) (fun i k ↦ (Y i ω k : ℝ)) g := by rfl
@[simp, grind =] theorem poissonScoreVec_apply
    (k : Fin (interactionParamCount J g.1.1 * pBlk g.2)) :
    poissonScoreVec J U pBlk x θDag Y ω g k = scoreBlockMatrix J U pBlk x
      (fun i ↦ poissonMean (θDag *ᵥ x i)) (fun i k' ↦ (Y i ω k' : ℝ)) g
      (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl
end PoissonVec

/-- Elementary quadratic Bernstein bound `exp a - 1 - a ≤ a ^ 2` for `|a| ≤ 1`. -/
theorem exp_sub_one_sub_le_sq {a : ℝ} (ha : |a| ≤ 1) : Real.exp a - 1 - a ≤ a ^ 2 :=
  (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le ha)

/-- Centered Poisson exponential-moment bound: if `W` has law `poissonMeasure r` with
`(r : ℝ) ≤ Λ` and `|a| ≤ 1`, then `∫ ω, exp (a * (r - W ω)) ∂P ≤ exp (Λ * a ^ 2)`. -/
theorem mgf_poisson_centered_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → ℕ} {r : ℝ≥0} {Λ a : ℝ}
    (hW : HasLaw W (poissonMeasure r) P) (hr : (r : ℝ) ≤ Λ) (ha : |a| ≤ 1) :
    Integrable (fun ω ↦ Real.exp (a * ((r : ℝ) - (W ω : ℝ)))) P ∧
      ∫ ω, Real.exp (a * ((r : ℝ) - (W ω : ℝ))) ∂P ≤ Real.exp (Λ * a ^ 2) := by
  have hcast : HasLaw (fun ω ↦ (W ω : ℝ)) Po(ℝ, r) P :=
    (hasLaw_map measurable_from_nat.aemeasurable).fun_comp hW
  have hexp : (fun ω ↦ Real.exp (a * ((r : ℝ) - (W ω : ℝ)))) =
      fun ω ↦ Real.exp (a * (r : ℝ)) * Real.exp ((-a) * (W ω : ℝ)) :=
    funext fun ω ↦ by rw [← Real.exp_add]; congr 1; ring
  refine ⟨hexp ▸ (hcast.integrable_comp
    (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r (-a))).const_mul _, ?_⟩
  rw [hexp, integral_const_mul, show ∫ ω, Real.exp ((-a) * (W ω : ℝ)) ∂P =
      Real.exp ((r : ℝ) * (Real.exp (-a) - 1)) by
    change mgf (fun ω ↦ (W ω : ℝ)) P (-a) = _
    rw [← mgf_id_map hcast.aemeasurable, hcast.map_eq, show (id : ℝ → ℝ) = fun x ↦ x from rfl,
      TauCeti.Probability.mgf_id_map_cast_poissonMeasure r], ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [exp_sub_one_sub_le_sq (abs_neg a ▸ ha), hr, r.coe_nonneg, sq_nonneg a]

section PoissonMain
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q d t m n : ℕ} {J : Fin q → ℕ}
  {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} {pBlk : Fin t → ℕ}
  {x : Fin n → Fin (∑ j, pBlk j) → ℝ} {θDag : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ}
  {Y : Fin n → Ω → Fin (∏ k, J k) → ℕ} {w : Finset (Fin q) → Fin t → ℝ} {C Λ B B' xi : ℝ}

/-- Product Bernstein MGF bound for `inner ℝ u (poissonScoreVec ... g)` whenever `‖u‖ ≤ 1` and
`|s| ≤ n / (w g * C)`. -/
theorem poissonScoreVec_inner_mgf_le
    (hn : 0 < n) (hC : 0 < C) (hΛ : 0 < Λ) (hw : ∀ S ∈ assocSpace q d, ∀ j, 0 < w S j)
    (hH_orth : ∀ S ∈ assocSpace q d, (interactionBasis J U S).IsOrthonormalCols)
    (hx : ∀ i : Fin n, ∀ S ∈ assocSpace q d, ∀ j : Fin t,
      ‖WithLp.toLp 2 (predSubvec pBlk (x i) j)‖ ≤ w S j * C)
    (hpois_bd : ∀ i : Fin n, ∀ k : Fin (∏ l, J l), poissonMean (θDag *ᵥ x i) k ≤ Λ)
    (hindep : iIndepFun (fun ik : Fin n × Fin (∏ l, J l) ↦ fun ω ↦ Y ik.1 ω ik.2) P)
    (hlaw : ∀ i : Fin n, ∀ k : Fin (∏ l, J l), HasLaw (fun ω ↦ Y i ω k)
      (poissonMeasure ⟨poissonMean (θDag *ᵥ x i) k, (poissonMean_pos _ _).le⟩) P)
    (g : {S // S ∈ assocSpace q d} × Fin t)
    {u : EuclideanSpace ℝ (Fin (interactionParamCount J g.1.1 * pBlk g.2))} (hu : ‖u‖ ≤ 1)
    {s : ℝ} (hs : |s| ≤ (n : ℝ) / (w g.1.1 g.2 * C)) :
    Integrable (fun ω ↦ Real.exp (s * inner ℝ u (poissonScoreVec J U pBlk x θDag Y ω g))) P ∧
      ∫ ω, Real.exp (s * inner ℝ u (poissonScoreVec J U pBlk x θDag Y ω g)) ∂P ≤
        Real.exp (s ^ 2 * Λ * (w g.1.1 g.2 * C) ^ 2 / (n : ℝ)) := by
  have := hindep.isProbabilityMeasure
  let a : Fin n × Fin (∏ l, J l) → ℝ := fun ik ↦ (s / (n : ℝ)) * (interactionBasis J U g.1.1 *ᵥ
    ((matrixToEuclidean (interactionParamCount J g.1.1) (pBlk g.2)).symm u *ᵥ
      predSubvec pBlk (x ik.1) g.2)) ik.2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hwg_pos : 0 < w g.1.1 g.2 * C := mul_pos (hw g.1.1 g.1.2 g.2) hC
  have ha_sq_row (i : Fin n) :
      ∑ k : Fin (∏ l, J l), a (i, k) ^ 2 ≤ (s / (n : ℝ)) ^ 2 * (w g.1.1 g.2 * C) ^ 2 := by
    simp only [a, mul_pow, ← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simpa only [EuclideanSpace.real_norm_sq_eq, ← mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
      (norm_toLp_interactionBasis_mulVec (hH_orth g.1.1 g.1.2) hu (hx i g.1.1 g.1.2 g.2)) 2
  have ha_abs : ∀ ik : Fin n × Fin (∏ l, J l), |a ik| ≤ 1 := fun ⟨i, k⟩ ↦ by
    have h1 := (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
      (ha_sq_row i)
    refine (sq_le_one_iff₀ (abs_nonneg _)).mp (sq_abs (a (i, k)) ▸ h1.trans (by
      rw [div_pow, ← mul_div_right_comm, div_le_one (sq_pos_of_pos hn_pos),
        show s ^ 2 * (w g.1.1 g.2 * C) ^ 2 = (|s| * (w g.1.1 g.2 * C)) ^ 2 by simp [mul_pow]]
      exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ hwg_pos).mp hs) 2))
  let X : Fin n × Fin (∏ l, J l) → Ω → ℝ := fun ik ω ↦
    a ik * (poissonMean (θDag *ᵥ x ik.1) ik.2 - (Y ik.1 ω ik.2 : ℝ))
  have hX_indep : iIndepFun X P := hindep.comp (fun ik y ↦
    a ik * (poissonMean (θDag *ᵥ x ik.1) ik.2 - (y : ℝ))) (fun _ ↦ .of_discrete)
  have hX_meas : ∀ ik ∈ (Finset.univ : Finset (Fin n × Fin (∏ l, J l))), AEMeasurable (X ik) P :=
    fun ik _ ↦ ((measurable_const.sub measurable_from_nat).const_mul _).comp_aemeasurable
      (hlaw ik.1 ik.2).aemeasurable
  have hX_mgf : ∀ ik : Fin n × Fin (∏ l, J l), Integrable (fun ω ↦ Real.exp (1 * X ik ω)) P ∧
      ∫ ω, Real.exp (1 * X ik ω) ∂P ≤ Real.exp (Λ * a ik ^ 2) := fun ⟨i, k⟩ ↦ by
    simp only [X, one_mul]; exact mgf_poisson_centered_mul_le (hlaw i k) (hpois_bd i k) (ha_abs _)
  have hexp_eq : (fun ω ↦ Real.exp (s * inner ℝ u (poissonScoreVec J U pBlk x θDag Y ω g))) =
      fun ω ↦ Real.exp (∑ ik : Fin n × Fin (∏ l, J l), X ik ω) := funext fun ω ↦ congrArg Real.exp
    (by rw [poissonScoreVec_def, inner_scoreBlockVec, Fintype.sum_prod_type, Finset.mul_sum]
        simp only [mul_left_comm s (n : ℝ)⁻¹, Finset.mul_sum, dotProduct, Pi.sub_apply, X, a]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring)
  refine ⟨hexp_eq ▸ by simpa only [one_mul] using
    hX_indep.integrable_exp_mul_sum_of_aemeasurable hX_meas fun ik _ ↦ (hX_mgf ik).1, ?_⟩
  rw [hexp_eq]
  calc ∫ ω, Real.exp (∑ ik, X ik ω) ∂P = mgf (fun ω ↦ ∑ ik, X ik ω) P 1 := by simp [mgf]
    _ = ∏ ik, mgf (X ik) P 1 := hX_indep.mgf_sum_of_aemeasurable hX_meas
    _ ≤ ∏ ik, Real.exp (Λ * a ik ^ 2) := Finset.prod_le_prod₀ (fun _ _ ↦ mgf_nonneg)
        fun ik _ ↦ by simpa only [mgf, one_mul] using (hX_mgf ik).2
    _ = Real.exp (∑ ik, Λ * a ik ^ 2) := (Real.exp_sum Finset.univ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr <| by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ha_sq_row i)
          hΛ.le).trans_eq (by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn_pos.ne'])

private lemma log_seven_le_two : Real.log 7 ≤ 2 :=
  Real.log_exp 2 ▸ Real.log_le_log (by norm_num) (by
    have h : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    nlinarith only [h,
      show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num])

/-- `(1/3)`-net Bernstein tail bound for each Poisson score block `‖poissonScoreVec ... ω g‖`. -/
theorem measureReal_poissonScore_norm_ge_le
    (hn : 0 < n) (hC : 0 < C) (hΛ : 0 < Λ) (hw : ∀ S ∈ assocSpace q d, ∀ j, 0 < w S j)
    (hH_orth : ∀ S ∈ assocSpace q d, (interactionBasis J U S).IsOrthonormalCols)
    (hx : ∀ i : Fin n, ∀ S ∈ assocSpace q d, ∀ j : Fin t,
      ‖WithLp.toLp 2 (predSubvec pBlk (x i) j)‖ ≤ w S j * C)
    (hpois_bd : ∀ i : Fin n, ∀ k : Fin (∏ l, J l), poissonMean (θDag *ᵥ x i) k ≤ Λ)
    (hindep : iIndepFun (fun ik : Fin n × Fin (∏ l, J l) ↦ fun ω ↦ Y ik.1 ω ik.2) P)
    (hlaw : ∀ i : Fin n, ∀ k : Fin (∏ l, J l), HasLaw (fun ω ↦ Y i ω k)
      (poissonMeasure ⟨poissonMean (θDag *ᵥ x i) k, (poissonMean_pos _ _).le⟩) P)
    (g : {S // S ∈ assocSpace q d} × Fin t) {thres : ℝ} (ht0 : 0 ≤ thres)
    (hthres : thres ≤ 3 * Λ * (w g.1.1 g.2 * C)) :
    P.real {ω | thres ≤ ‖poissonScoreVec J U pBlk x θDag Y ω g‖} ≤
      7 ^ (interactionParamCount J g.1.1 * pBlk g.2) *
        Real.exp (-(1 / 9 : ℝ) * (n : ℝ) * thres ^ 2 / (Λ * (w g.1.1 g.2 * C) ^ 2)) := by
  have := hindep.isProbabilityMeasure
  obtain ⟨N, hNne, hNsub, hcover, hcard⟩ := exists_finset_isCover_closedBall_card_le
    (interactionParamCount J g.1.1 * pBlk g.2) (ε := (1 / 3 : ℝ≥0)) (by norm_num)
  rw [show (1 + 2 / ((1 / 3 : ℝ≥0) : ℝ)) = 7 by norm_num] at hcard
  have hsub_ev : {ω | thres ≤ ‖poissonScoreVec J U pBlk x θDag Y ω g‖} ⊆ ⋃ u ∈ N,
      {ω | (2 / 3 : ℝ) * thres ≤ inner ℝ u (poissonScoreVec J U pBlk x θDag Y ω g)} :=
    fun ω hω ↦ by
      let sv := poissonScoreVec J U pBlk x θDag Y ω g
      have hnet := one_sub_mul_norm_le_sup'_inner_of_isCover_closedBall hNne hcover sv
      rw [show (1 - ((1 / 3 : ℝ≥0) : ℝ)) = 2 / 3 by norm_num] at hnet
      obtain ⟨u, huN, hu_eq⟩ := Finset.exists_mem_eq_sup' hNne (fun u ↦ inner ℝ u sv)
      exact Set.mem_iUnion₂.mpr
        ⟨u, huN, ((mul_le_mul_of_nonneg_left hω (by norm_num)).trans hnet).trans_eq hu_eq⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hwg_pos : 0 < w g.1.1 g.2 * C := mul_pos (hw g.1.1 g.1.2 g.2) hC
  let s₀ : ℝ := thres * (n : ℝ) / (3 * Λ * (w g.1.1 g.2 * C) ^ 2)
  have hs₀_nn : 0 ≤ s₀ := div_nonneg (mul_nonneg ht0 hn_pos.le) (by positivity)
  have hs₀_bd : |s₀| ≤ (n : ℝ) / (w g.1.1 g.2 * C) := by
    rw [abs_of_nonneg hs₀_nn, div_le_div_iff₀ (by positivity) hwg_pos, mul_assoc thres]
    exact (mul_le_mul_of_nonneg_right hthres (by positivity)).trans_eq (by ring)
  refine (measureReal_mono hsub_ev (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le N
    _).trans ((Finset.sum_le_sum fun u hu ↦ show P.real
        {ω | (2 / 3 : ℝ) * thres ≤ inner ℝ u (poissonScoreVec J U pBlk x θDag Y ω g)} ≤
        Real.exp (-(1 / 9 : ℝ) * (n : ℝ) * thres ^ 2 / (Λ * (w g.1.1 g.2 * C) ^ 2)) from by
      obtain ⟨hint, hmgf⟩ := poissonScoreVec_inner_mgf_le hn hC hΛ hw hH_orth hx hpois_bd hindep
        hlaw g (mem_closedBall_zero_iff.mp (hNsub (Finset.mem_coe.mpr hu))) hs₀_bd
      refine (measure_ge_le_exp_mul_mgf ((2 / 3 : ℝ) * thres) hs₀_nn hint).trans
        ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans_eq ?_)
      rw [← Real.exp_add]; congr 1; dsimp [s₀]
      field_simp [hn_pos.ne', hΛ.ne', hwg_pos.ne']; ring).trans (by
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by positivity))))

private lemma aemeasurable_norm_poissonScoreVec
    (hY : ∀ i : Fin n, ∀ k : Fin (∏ l, J l), AEMeasurable (fun ω ↦ Y i ω k) P)
    (g : {S // S ∈ assocSpace q d} × Fin t) :
    AEMeasurable (fun ω ↦ ‖poissonScoreVec J U pBlk x θDag Y ω g‖) P :=
  (show (fun ω ↦ ‖poissonScoreVec J U pBlk x θDag Y ω g‖) =
      fun ω ↦ Real.sqrt (∑ idx, (poissonScoreVec J U pBlk x θDag Y ω g idx) ^ 2) from
    funext fun ω ↦ by
      rw [EuclideanSpace.norm_eq]; congr 1
      exact Finset.sum_congr rfl fun idx _ ↦ by rw [Real.norm_eq_abs, sq_abs]) ▸
    continuous_sqrt.measurable.comp_aemeasurable (Finset.aemeasurable_fun_sum Finset.univ
      fun idx _ ↦ AEMeasurable.pow_const (by
        simp only [poissonScoreVec_apply, scoreBlockMatrix_apply, Matrix.mulVec, dotProduct]
        exact .const_mul (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ .const_mul (.const_sub
            (measurable_from_nat.comp_aemeasurable (hY i k)) _) _).mul_const _) _) 2)

private lemma exp_sub_le_inv_card_mul_exp {m GCard dg : ℕ} {B' xi rad : ℝ}
    (hG_pos : (0 : ℝ) < GCard) (hB' : B' ≤ 2) (hxi : 1 ≤ xi) (hlog_nn : 0 ≤ Real.log GCard)
    (hrad : (m : ℝ) + Real.log GCard ≤ rad ^ 2) (hdg : dg ≤ m) :
    (7 : ℝ) ^ dg * Real.exp (-(16 * xi ^ 2) * rad ^ 2) ≤
      (GCard : ℝ)⁻¹ * Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log GCard)) := by
  have h7 : (7 : ℝ) ^ dg ≤ Real.exp (2 * m) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 7 ^ dg), Real.log_pow]
    exact Real.exp_le_exp.mpr
      (by nlinarith only [log_seven_le_two, (Nat.cast_le.mpr hdg : (dg : ℝ) ≤ m)])
  have hsum_nn : 0 ≤ (m : ℝ) + Real.log (GCard : ℝ) := by positivity
  refine ((mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm).trans ((Real.exp_le_exp.mpr (show 2 * (m : ℝ) +
      -(16 * xi ^ 2) * rad ^ 2 ≤ -Real.log GCard + -B' * (xi - 1) ^ 2 * ((m : ℝ) +
        Real.log GCard) from by
    linarith only [mul_le_mul_of_nonneg_right (by nlinarith only [hB', hxi] :
        2 + B' * (xi - 1) ^ 2 ≤ 16 * xi ^ 2) hsum_nn,
      mul_le_mul_of_nonneg_left hrad (show 0 ≤ 16 * xi ^ 2 by positivity),
      hlog_nn])).trans_eq (by rw [Real.exp_add, Real.exp_neg, Real.exp_log hG_pos]))

section PoissonDualNorm
variable [Nonempty ({S // S ∈ assocSpace q d} × Fin t)]
  (hm : ∀ g : {S // S ∈ assocSpace q d} × Fin t, interactionParamCount J g.1.1 * pBlk g.2 ≤ m)
  (hn : 0 < n) (hC : 0 < C) (hΛ : 0 < Λ) (hw : ∀ S ∈ assocSpace q d, ∀ j, 0 < w S j)
  (hB : 24 ≤ B) (hB' : B' ≤ 2) (hxi : 1 ≤ xi)
  (hH_orth : ∀ S ∈ assocSpace q d, (interactionBasis J U S).IsOrthonormalCols) (hx : ∀ i : Fin n,
    ∀ S ∈ assocSpace q d, ∀ j : Fin t, ‖WithLp.toLp 2 (predSubvec pBlk (x i) j)‖ ≤ w S j * C)
  (hpois_bd : ∀ i : Fin n, ∀ k : Fin (∏ l, J l), poissonMean (θDag *ᵥ x i) k ≤ Λ)
  (hindep : iIndepFun (fun ik : Fin n × Fin (∏ l, J l) ↦ fun ω ↦ Y ik.1 ω ik.2) P)
  (hlaw : ∀ i : Fin n, ∀ k : Fin (∏ l, J l), HasLaw (fun ω ↦ Y i ω k)
    (poissonMeasure ⟨poissonMean (θDag *ᵥ x i) k, (poissonMean_pos _ _).le⟩) P)
  (hreg1 : (xi - 1) * (Real.sqrt ((m : ℝ) / n) + Real.sqrt (Real.log (Fintype.card
    ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / n)) ≤ (1 / 8 : ℝ) * Real.sqrt Λ)
  (hreg2 : (m : ℝ) / n +
    Real.log (Fintype.card ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / n ≤ (1 / 128 : ℝ) * Λ)
include hm hn hC hΛ hw hB hB' hxi hH_orth hx hpois_bd hindep hlaw hreg1 hreg2

/-- High-probability dual-norm score control for the Poisson categorical response model
(`ScoreConcentration` for `thm:main_1(i)`), for `B ≥ 24` and `B' ≤ 2` under `√Λ`-scaled
regularity `(ξ - 1)(√(m/n) + √(log|G|/n)) ≤ √Λ/8` and `m/n + log|G|/n ≤ Λ/128`. -/
theorem probReal_poissonScore_dualNorm_le :
    let GCard := Fintype.card ({S // S ∈ assocSpace q d} × Fin t)
    let lam := xi * B * C * (Real.sqrt (Λ * m / n) + Real.sqrt (Λ * Real.log GCard / n))
    1 - Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log GCard)) ≤ P.real {ω |
      groupLassoDualNorm (G := {S // S ∈ assocSpace q d} × Fin t) (fun g ↦ w g.1.1 g.2)
        (poissonScoreVec J U pBlk x θDag Y ω) ≤ lam / 2} := by
  intro GCard lam; have := hindep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hG_pos : (0 : ℝ) < GCard := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_nn : 0 ≤ Real.log (GCard : ℝ) := Real.log_nonneg (by exact_mod_cast hG_pos)
  let u : ℝ := Real.sqrt ((m : ℝ) / n) + Real.sqrt (Real.log (GCard : ℝ) / n)
  let rad : ℝ := Real.sqrt (m : ℝ) + Real.sqrt (Real.log (GCard : ℝ))
  let lam24 : ℝ := xi * 24 * C * (Real.sqrt Λ * u)
  have hlam24_le : lam24 ≤ lam := by
    dsimp [lam24, lam]
    rw [show Real.sqrt (Λ * m / n) + Real.sqrt (Λ * Real.log GCard / n) = Real.sqrt Λ * u by
      simp only [u, mul_div_assoc, Real.sqrt_mul hΛ.le, mul_add]]; gcongr
  have hu_le : u ≤ (1 / 8 : ℝ) * Real.sqrt Λ := le_of_sq_le_sq (by
    dsimp [u]; rw [mul_pow, Real.sq_sqrt hΛ.le]
    nlinarith only [sq_nonneg (Real.sqrt ((m : ℝ) / n) - Real.sqrt (Real.log (GCard : ℝ) / n)),
      Real.sq_sqrt (div_nonneg (Nat.cast_nonneg m) hn_pos.le),
      Real.sq_sqrt (div_nonneg hlog_nn hn_pos.le), hreg2]) (by positivity)
  have hsq_lb : (m : ℝ) + Real.log (GCard : ℝ) ≤ rad ^ 2 := by
    dsimp [rad]; rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hlog_nn]
    linarith [show 0 ≤ 2 * Real.sqrt (m : ℝ) * Real.sqrt (Real.log (GCard : ℝ)) by positivity]
  let E_tail : Set Ω := ⋃ g : {S // S ∈ assocSpace q d} × Fin t,
    {ω | (lam24 / 2) * w g.1.1 g.2 ≤ ‖poissonScoreVec J U pBlk x θDag Y ω g‖}
  have htail : P.real E_tail ≤ Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log GCard)) := by
    refine (measureReal_iUnion_fintype_le (μ := P) _).trans
      ((Finset.sum_le_sum fun g _ ↦ show P.real
          {ω | (lam24 / 2) * w g.1.1 g.2 ≤ ‖poissonScoreVec J U pBlk x θDag Y ω g‖} ≤
          (GCard : ℝ)⁻¹ * Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log GCard)) from by
        have hwg_pos : 0 < w g.1.1 g.2 := hw g.1.1 g.1.2 g.2
        have h12 : 12 * (xi * u) ≤ 3 * Real.sqrt Λ := by dsimp [u] at hreg1 ⊢; linarith
        have hthres_bd : (lam24 / 2) * w g.1.1 g.2 ≤ 3 * Λ * (w g.1.1 g.2 * C) := by
          rw [show (lam24 / 2) * w g.1.1 g.2 =
            (12 * (xi * u)) * (Real.sqrt Λ * (w g.1.1 g.2 * C)) by dsimp [lam24]; ring]
          exact (mul_le_mul_of_nonneg_right h12 (by positivity)).trans_eq (by
            rw [mul_assoc 3, ← mul_assoc (Real.sqrt Λ), Real.mul_self_sqrt hΛ.le, ← mul_assoc])
        refine (measureReal_poissonScore_norm_ge_le hn hC hΛ hw hH_orth hx hpois_bd hindep hlaw g
          (by dsimp [lam24]; positivity) hthres_bd).trans ?_
        rw [show -(1 / 9 : ℝ) * n * ((lam24 / 2) * w g.1.1 g.2) ^ 2 /
            (Λ * (w g.1.1 g.2 * C) ^ 2) = -(16 * xi ^ 2) * rad ^ 2 by
          dsimp [lam24, u, rad]; rw [Real.sqrt_div (Nat.cast_nonneg m), Real.sqrt_div hlog_nn]
          field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hΛ.ne', hwg_pos.ne', hC.ne']
          rw [Real.sq_sqrt hΛ.le, Real.sq_sqrt hn_pos.le]; ring]
        exact exp_sub_le_inv_card_mul_exp hG_pos hB' hxi hlog_nn hsq_lb (hm g)).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hG_pos.ne', one_mul]))
  let E_strict : Set Ω := ⋃ g : {S // S ∈ assocSpace q d} × Fin t,
    {ω | (lam / 2) * w g.1.1 g.2 < ‖poissonScoreVec J U pBlk x θDag Y ω g‖}
  have hE_nm : NullMeasurableSet E_strict P := NullMeasurableSet.iUnion fun g ↦
    (aemeasurable_norm_poissonScoreVec (fun i k ↦ (hlaw i k).aemeasurable) g).nullMeasurable
      measurableSet_Ioi
  rw [show {ω | groupLassoDualNorm (G := {S // S ∈ assocSpace q d} × Fin t)
        (fun g ↦ w g.1.1 g.2) (poissonScoreVec J U pBlk x θDag Y ω) ≤ lam / 2} = E_strictᶜ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, E_strict, Set.mem_iUnion,
        groupLassoDualNorm_le_iff (G := {S // S ∈ assocSpace q d} × Fin t)
          (fun g ↦ hw g.1.1 g.1.2 g.2), not_exists, not_lt], probReal_compl_eq_one_sub₀ hE_nm]
  have hmono : P.real E_strict ≤ P.real E_tail := measureReal_mono (Set.iUnion_mono fun g ω hg ↦
    ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlam24_le zero_le_two)
      (hw g.1.1 g.1.2 g.2).le).trans_lt hg).le) (measure_ne_top P _)
  linarith only [htail, hmono]

/-- Matrix-block version of `probReal_poissonScore_dualNorm_le`. -/
theorem probReal_poissonScore_matrix_dualNorm_le :
    let GCard := Fintype.card ({S // S ∈ assocSpace q d} × Fin t)
    let lam := xi * B * C * (Real.sqrt (Λ * m / n) + Real.sqrt (Λ * Real.log GCard / n))
    1 - Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log GCard)) ≤ P.real {ω |
      groupLassoDualNorm (G := {S // S ∈ assocSpace q d} × Fin t) (fun g ↦ w g.1.1 g.2)
        (scoreBlockMatrix J U pBlk x (fun i ↦ poissonMean (θDag *ᵥ x i)) fun i k ↦ Y i ω k) ≤
          lam / 2} :=
  (probReal_poissonScore_dualNorm_le hm hn hC hΛ hw hB hB' hxi hH_orth hx hpois_bd
    hindep hlaw hreg1 hreg2).trans_eq <| congrArg P.real <| Set.ext fun ω ↦ by
      dsimp only [Set.mem_ofPred_eq]
      rw [show poissonScoreVec J U pBlk x θDag Y ω = scoreBlockVec J U pBlk x
          (fun i ↦ poissonMean (θDag *ᵥ x i)) (fun i k ↦ (Y i ω k : ℝ)) from
            funext fun g ↦ poissonScoreVec_def _ _ _ _ _ _ ω g, groupLassoDualNorm_scoreBlock_eq]

end PoissonDualNorm

section PoissonOneLeRate
variable [Nonempty ({S // S ∈ assocSpace q d} × Fin t)]
  (hm : ∀ g : {S // S ∈ assocSpace q d} × Fin t, interactionParamCount J g.1.1 * pBlk g.2 ≤ m)
  (hn : 0 < n) (hC : 0 < C) (hΛ : 1 ≤ Λ) (hw : ∀ S ∈ assocSpace q d, ∀ j, 0 < w S j)
  (hB : 24 ≤ B) (hB' : B' ≤ 2) (hxi : 1 ≤ xi)
  (hH_orth : ∀ S ∈ assocSpace q d, (interactionBasis J U S).IsOrthonormalCols) (hx : ∀ i : Fin n,
    ∀ S ∈ assocSpace q d, ∀ j : Fin t, ‖WithLp.toLp 2 (predSubvec pBlk (x i) j)‖ ≤ w S j * C)
  (hpois_bd : ∀ i : Fin n, ∀ k : Fin (∏ l, J l), poissonMean (θDag *ᵥ x i) k ≤ Λ)
  (hindep : iIndepFun (fun ik : Fin n × Fin (∏ l, J l) ↦ fun ω ↦ Y ik.1 ω ik.2) P)
  (hlaw : ∀ i : Fin n, ∀ k : Fin (∏ l, J l), HasLaw (fun ω ↦ Y i ω k)
    (poissonMeasure ⟨poissonMean (θDag *ᵥ x i) k, (poissonMean_pos _ _).le⟩) P)
  (hreg1 : (xi - 1) * (Real.sqrt ((m : ℝ) / n) + Real.sqrt (Real.log (Fintype.card
    ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / n)) ≤ 1 / 8)
  (hreg2 : (m : ℝ) / n +
    Real.log (Fintype.card ({S // S ∈ assocSpace q d} × Fin t) : ℝ) / n ≤ 1 / 128)
include hm hn hC hΛ hw hB hB' hxi hH_orth hx hpois_bd hindep hlaw hreg1 hreg2

/-- Specialization of `probReal_poissonScore_dualNorm_le` when `1 ≤ Λ`. -/
theorem probReal_poissonScore_dualNorm_le_of_one_le_rate :
    let GCard := Fintype.card ({S // S ∈ assocSpace q d} × Fin t)
    let lam := xi * B * C * (Real.sqrt (Λ * m / n) + Real.sqrt (Λ * Real.log GCard / n))
    1 - Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log GCard)) ≤ P.real {ω |
      groupLassoDualNorm (G := {S // S ∈ assocSpace q d} × Fin t) (fun g ↦ w g.1.1 g.2)
        (poissonScoreVec J U pBlk x θDag Y ω) ≤ lam / 2} :=
  probReal_poissonScore_dualNorm_le hm hn hC (zero_lt_one.trans_le hΛ) hw hB hB' hxi hH_orth hx
    hpois_bd hindep hlaw (hreg1.trans (by nlinarith only [Real.sqrt_le_sqrt hΛ, Real.sqrt_one]))
    (hreg2.trans (by linarith only [hΛ]))

/-- Matrix-block version of `probReal_poissonScore_dualNorm_le_of_one_le_rate`. -/
theorem probReal_poissonScore_matrix_dualNorm_le_of_one_le_rate :
    let GCard := Fintype.card ({S // S ∈ assocSpace q d} × Fin t)
    let lam := xi * B * C * (Real.sqrt (Λ * m / n) + Real.sqrt (Λ * Real.log GCard / n))
    1 - Real.exp (-B' * (xi - 1) ^ 2 * ((m : ℝ) + Real.log GCard)) ≤ P.real {ω |
      groupLassoDualNorm (G := {S // S ∈ assocSpace q d} × Fin t) (fun g ↦ w g.1.1 g.2)
        (scoreBlockMatrix J U pBlk x (fun i ↦ poissonMean (θDag *ᵥ x i)) fun i k ↦ Y i ω k) ≤
          lam / 2} :=
  probReal_poissonScore_matrix_dualNorm_le hm hn hC (zero_lt_one.trans_le hΛ) hw hB hB' hxi
    hH_orth hx hpois_bd hindep hlaw
    (hreg1.trans (by nlinarith only [Real.sqrt_le_sqrt hΛ, Real.sqrt_one]))
    (hreg2.trans (by linarith only [hΛ]))

end PoissonOneLeRate
end PoissonMain
end PoissonScore

end Papers.arxiv_2410_04356
