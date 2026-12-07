module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2402_08288.Defs

import PaperLib.InformationTheory.Coding.CoveringRate
import PaperLib.InformationTheory.Coding.SpherePacking
import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Statistics.HighDimensional.MinimaxRisk
import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2402_08288.Spectral
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Auxiliary Constructions for Minimax Covariance Lower Bounds

Coordinate-padding embeddings, lifted multivariate Gaussian laws, rank-2 covariance perturbations,
Gilbert–Varshamov binary packing codes, two-hypothesis operator-norm Bretagnolle–Huber
reductions, and linear-pushforward covariance identities supporting
`Papers.arxiv_2402_08288.LowerBoundMinimax`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

namespace Papers.arxiv_2402_08288

/-! ### 1. Coordinate Embedding and Lifted Gaussian Measures -/

/-- Rectangular `d × m` zero-padding embedding matrix for `m ≤ d`. -/
@[expose]
noncomputable def embedMatrix {m d : ℕ} (hm : m ≤ d) : Matrix (Fin d) (Fin m) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (Fin.castLE hm)

lemma embedMatrix_def {m d : ℕ} (hm : m ≤ d) :
    embedMatrix hm = (1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (Fin.castLE hm) := rfl

lemma embedMatrix_transpose_mul_self {m d : ℕ} (hm : m ≤ d) :
    (embedMatrix hm)ᵀ * embedMatrix hm = (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, embedMatrix_def, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  have hsum : ∑ k : Fin d, (if k = Fin.castLE hm i then (1 : ℝ) else 0) *
      (if k = Fin.castLE hm j then (1 : ℝ) else 0) =
      if (Fin.castLE hm i : Fin d) = Fin.castLE hm j then 1 else 0 := by
    rw [Finset.sum_eq_single (Fin.castLE hm i)]
    · simp
    · intro k _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (Fin.castLE hm i : Fin d) ≠ Fin.castLE hm j :=
      fun h ↦ hij (Fin.castLE_injective hm h)
    simp [hij, hne]

lemma embedMatrix_toEuclideanLin {m d : ℕ} (hm : m ≤ d) (w : EuclideanSpace ℝ (Fin m)) :
    (embedMatrix hm).toEuclideanLin w =
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hm) w := by
  ext j
  rw [embedMatrix_def, LinearIsometry.piLpExtendByZero_castLEEmb_apply]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
    · simp [Fin.castLE]
    · intro i _ hne
      have hne' : j ≠ Fin.castLE hm i := by
        intro h
        apply hne
        ext
        simpa using congrArg Fin.val h.symm
      simp [hne']
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne' : j ≠ Fin.castLE hm i := by
      intro h
      have hi := i.2
      have hv : j.1 = i.1 := congrArg Fin.val h
      omega
    simp [hne']

lemma opNorm_embedMatrix_mul_transpose {m d : ℕ} (hm : m ≤ d)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    opNorm (embedMatrix hm * A * (embedMatrix hm)ᵀ) = opNorm A := by
  have hherm : (embedMatrix hm * A * (embedMatrix hm)ᵀ).IsHermitian := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_mul_conjTranspose (embedMatrix hm) hA
  refine le_antisymm ?_ ?_
  · refine opNorm_le_of_forall_quadForm hherm (opNorm_nonneg A) fun u hu ↦ ?_
    rw [mem_unitSphere_iff] at hu
    set v : EuclideanSpace ℝ (Fin m) := (embedMatrix hm)ᵀ.toEuclideanLin u
    have hq : quadForm (embedMatrix hm * A * (embedMatrix hm)ᵀ) u = quadForm A v := by
      rw [quadForm_def, quadForm_def]
      have h := Matrix.inner_toEuclideanLin_toEuclideanLin (embedMatrix hm)ᵀ A u
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, v] using h.symm
    have hv_norm : ‖v‖ ≤ 1 := by
      have hsq : ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, embedMatrix_def, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
        have hterm : ∀ i : Fin m,
            (∑ j : Fin d, (if j = Fin.castLE hm i then (1 : ℝ) else 0) * u.ofLp j) *
              (∑ j : Fin d, (if j = Fin.castLE hm i then (1 : ℝ) else 0) * u.ofLp j) =
              u.ofLp (Fin.castLE hm i) * u.ofLp (Fin.castLE hm i) := by
          intro i
          rw [Finset.sum_eq_single (Fin.castLE hm i)]
          · simp
          · intro j _ hne; simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
        calc ∑ i : Fin m, u.ofLp (Fin.castLE hm i) * u.ofLp (Fin.castLE hm i)
            = ∑ j ∈ Finset.univ.image (Fin.castLE hm), u.ofLp j * u.ofLp j := by
              rw [Finset.sum_image]
              intro a _ b _ hab
              exact Fin.castLE_injective hm hab
          _ ≤ ∑ j : Fin d, u.ofLp j * u.ofLp j :=
              Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_self_nonneg _
      rw [hu, one_pow] at hsq
      nlinarith [norm_nonneg v]
    rw [hq]
    calc |quadForm A v| ≤ opNorm A * ‖v‖ * ‖v‖ := abs_inner_toEuclideanLin_le_opNorm A v v
      _ ≤ opNorm A * 1 * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_norm (opNorm_nonneg A))
            (norm_nonneg v)
      _ ≤ opNorm A * 1 * 1 :=
          mul_le_mul_of_nonneg_left hv_norm (mul_nonneg (opNorm_nonneg A) zero_le_one)
      _ = opNorm A := by ring
  · refine opNorm_le_of_forall_quadForm hA
      (opNorm_nonneg (embedMatrix hm * A * (embedMatrix hm)ᵀ)) fun w hw ↦ ?_
    rw [mem_unitSphere_iff] at hw
    set u : EuclideanSpace ℝ (Fin d) := (embedMatrix hm).toEuclideanLin w
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [embedMatrix_toEuclideanLin, LinearIsometry.norm_map, hw]
    have hq : quadForm A w = quadForm (embedMatrix hm * A * (embedMatrix hm)ᵀ) u := by
      rw [quadForm_def, quadForm_def]
      have h := Matrix.inner_toEuclideanLin_toEuclideanLin (embedMatrix hm)
        (embedMatrix hm * A * (embedMatrix hm)ᵀ) w
      have hmul : (embedMatrix hm)ᵀ * (embedMatrix hm * A * (embedMatrix hm)ᵀ) *
          (embedMatrix hm) =
          ((embedMatrix hm)ᵀ * embedMatrix hm) * A * ((embedMatrix hm)ᵀ * embedMatrix hm) := by
        simp only [Matrix.mul_assoc]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, hmul, embedMatrix_transpose_mul_self,
        Matrix.one_mul, Matrix.mul_one] at h
      simpa [u] using h.symm
    rw [hq]
    calc |quadForm (embedMatrix hm * A * (embedMatrix hm)ᵀ) u|
        ≤ opNorm (embedMatrix hm * A * (embedMatrix hm)ᵀ) * ‖u‖ * ‖u‖ :=
          abs_inner_toEuclideanLin_le_opNorm _ u u
      _ = opNorm (embedMatrix hm * A * (embedMatrix hm)ᵀ) := by rw [hu_norm]; ring

lemma trace_embedMatrix_mul_transpose {m d : ℕ} (hm : m ≤ d)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    (embedMatrix hm * A * (embedMatrix hm)ᵀ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, embedMatrix_transpose_mul_self, Matrix.one_mul]

lemma posSemidef_sub_embedMatrix_mul_transpose {m d : ℕ} (hm : m ≤ d)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) {c : ℝ} (hc : opNorm A ≤ c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ) - embedMatrix hm * A * (embedMatrix hm)ᵀ).PosSemidef := by
  have hL : (embedMatrix hm * A * (embedMatrix hm)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.mul_mul_conjTranspose_same (embedMatrix hm)
  have hherm : (c • (1 : Matrix (Fin d) (Fin d) ℝ) -
      embedMatrix hm * A * (embedMatrix hm)ᵀ).IsHermitian := by
    ext i j
    have hLij := congrFun (congrFun hL.isHermitian i) j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, star_trivial, eq_comm] at hLij ⊢
    linarith
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hherm, fun v ↦ ?_⟩
  set x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have h1 : star v ⬝ᵥ (c • (1 : Matrix (Fin d) (Fin d) ℝ) -
      embedMatrix hm * A * (embedMatrix hm)ᵀ) *ᵥ v =
      c * ‖x‖ ^ 2 - quadForm (embedMatrix hm * A * (embedMatrix hm)ᵀ) x := by
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, ← quadForm_eq_dotProduct,
      ← quadForm_eq_dotProduct, quadForm_eq_dotProduct (c • (1 : Matrix (Fin d) (Fin d) ℝ)),
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.norm_sq_eq]
    simp [x, dotProduct, sq]
  rw [h1]
  have hq : quadForm (embedMatrix hm * A * (embedMatrix hm)ᵀ) x ≤ c * ‖x‖ ^ 2 := by
    calc quadForm (embedMatrix hm * A * (embedMatrix hm)ᵀ) x
        ≤ |quadForm (embedMatrix hm * A * (embedMatrix hm)ᵀ) x| := le_abs_self _
      _ ≤ opNorm (embedMatrix hm * A * (embedMatrix hm)ᵀ) * ‖x‖ * ‖x‖ :=
          abs_inner_toEuclideanLin_le_opNorm _ x x
      _ = opNorm A * ‖x‖ ^ 2 := by
          rw [opNorm_embedMatrix_mul_transpose hm hA.isHermitian]; ring
      _ ≤ c * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  linarith

/-- Centered multivariate Gaussian on `ℝ^m` lifted to `ℝ^d` via `embedMatrix hm` (`m ≤ d`). -/
@[expose]
noncomputable def liftedGaussianMeasure {m d : ℕ} (hm : m ≤ d)
    (A : Matrix (Fin m) (Fin m) ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (multivariateGaussian 0 A).map (embedMatrix hm).toEuclideanLin

lemma liftedGaussianMeasure_def {m d : ℕ} (hm : m ≤ d) (A : Matrix (Fin m) (Fin m) ℝ) :
    liftedGaussianMeasure hm A =
      (multivariateGaussian 0 A).map (embedMatrix hm).toEuclideanLin := rfl

lemma liftedGaussianMeasure_eq_multivariateGaussian {m d : ℕ} (hm : m ≤ d)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) :
    liftedGaussianMeasure hm A =
      multivariateGaussian 0 (embedMatrix hm * A * (embedMatrix hm)ᵀ) := by
  have hmap : (embedMatrix hm).toEuclideanLin =
      fun x : EuclideanSpace ℝ (Fin m) ↦ (embedMatrix hm).toEuclideanLin x + 0 := by
    ext x; simp
  rw [liftedGaussianMeasure_def, hmap,
    TauCeti.Probability.map_affine_multivariateGaussian 0 hA (embedMatrix hm) 0]
  simp

lemma isProbabilityMeasure_liftedGaussianMeasure {m d : ℕ} (hm : m ≤ d)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) :
    IsProbabilityMeasure (liftedGaussianMeasure hm A) := by
  rw [liftedGaussianMeasure_eq_multivariateGaussian hm hA]
  infer_instance

lemma memLp_two_liftedGaussianMeasure {m d : ℕ} (hm : m ≤ d)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) :
    MemLp id 2 (liftedGaussianMeasure hm A) := by
  rw [liftedGaussianMeasure_eq_multivariateGaussian hm hA]
  exact IsGaussian.memLp_two_id

lemma integral_id_liftedGaussianMeasure {m d : ℕ} (hm : m ≤ d)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) :
    ∫ x, x ∂(liftedGaussianMeasure hm A) = 0 := by
  rw [liftedGaussianMeasure_eq_multivariateGaussian hm hA]
  exact integral_id_multivariateGaussian

lemma covMatrix_liftedGaussianMeasure {m d : ℕ} (hm : m ≤ d)
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) :
    TauCeti.covMatrix (liftedGaussianMeasure hm A) =
      embedMatrix hm * A * (embedMatrix hm)ᵀ := by
  rw [liftedGaussianMeasure_eq_multivariateGaussian hm hA]
  have hL : (embedMatrix hm * A * (embedMatrix hm)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.mul_mul_conjTranspose_same (embedMatrix hm)
  exact TauCeti.Probability.covMatrix_multivariateGaussian 0 hL

lemma klDiv_pi_liftedGaussianMeasure_ne_top {m d N : ℕ} (hm : m ≤ d)
    {A₁ A₀ : Matrix (Fin m) (Fin m) ℝ} (hA₁ : A₁.PosDef) (hA₀ : A₀.PosDef) :
    klDiv (Measure.pi fun _ : Fin N ↦ liftedGaussianMeasure hm A₁)
      (Measure.pi fun _ : Fin N ↦ liftedGaussianMeasure hm A₀) ≠ ∞ := by
  have := isProbabilityMeasure_liftedGaussianMeasure hm hA₁.posSemidef
  have := isProbabilityMeasure_liftedGaussianMeasure hm hA₀.posSemidef
  rw [klDiv_pi_const]
  refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_
  have hmeas : Measurable (embedMatrix hm).toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional (embedMatrix hm).toEuclideanLin).measurable
  have hdp := klDiv_map_le (μ := multivariateGaussian 0 A₁) (ν := multivariateGaussian 0 A₀) hmeas
  exact ne_top_of_le_ne_top (klDiv_multivariateGaussian_ne_top hA₁ hA₀) hdp

lemma toReal_klDiv_pi_liftedGaussianMeasure_le {m d N : ℕ} (hm : m ≤ d)
    {A₁ A₀ : Matrix (Fin m) (Fin m) ℝ} (hA₁ : A₁.PosDef) (hA₀ : A₀.PosDef) :
    (klDiv (Measure.pi fun _ : Fin N ↦ liftedGaussianMeasure hm A₁)
      (Measure.pi fun _ : Fin N ↦ liftedGaussianMeasure hm A₀)).toReal ≤
      (N : ℝ) * (klDiv (multivariateGaussian 0 A₁) (multivariateGaussian 0 A₀)).toReal := by
  have := isProbabilityMeasure_liftedGaussianMeasure hm hA₁.posSemidef
  have := isProbabilityMeasure_liftedGaussianMeasure hm hA₀.posSemidef
  rw [klDiv_pi_const, ENNReal.toReal_mul, ENNReal.toReal_natCast, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
  have hmeas : Measurable (embedMatrix hm).toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional (embedMatrix hm).toEuclideanLin).measurable
  have hdp := klDiv_map_le (μ := multivariateGaussian 0 A₁) (ν := multivariateGaussian 0 A₀) hmeas
  exact ENNReal.toReal_mono (klDiv_multivariateGaussian_ne_top hA₁ hA₀) hdp

/-! ### 2. Two-Hypotheses Operator-Norm Bretagnolle–Huber Reduction -/

/-- Two-point Bretagnolle–Huber minimax lower bound for operator-norm covariance risk. -/
theorem two_hypotheses_opNorm_bretagnolleHuber_le {d N : ℕ}
    (P₀ P₁ : Measure (Fin N → EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {S₀ S₁ : Matrix (Fin d) (Fin d) ℝ} {s : ℝ}
    (hsep : 2 * s ≤ opNorm (S₀ - S₁)) (hfin : klDiv P₁ P₀ ≠ ∞)
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (δ : ℝ) (hmeas : MeasurableSet {x | s ≤ opNorm (φ x δ - S₀)}) :
    (1 - Real.sqrt (1 - Real.exp (-(klDiv P₁ P₀).toReal))) / 2 ≤
      max (P₀.real {x | s ≤ opNorm (φ x δ - S₀)})
        (P₁.real {x | s ≤ opNorm (φ x δ - S₁)}) := by
  set A₀ := {x : Fin N → EuclideanSpace ℝ (Fin d) | s ≤ opNorm (φ x δ - S₀)}
  set A₁ := {x : Fin N → EuclideanSpace ℝ (Fin d) | s ≤ opNorm (φ x δ - S₁)}
  have hsub : A₀ᶜ ⊆ A₁ := by
    intro x hx
    simp only [A₀, A₁, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
    have htri : opNorm (S₀ - S₁) ≤ opNorm (φ x δ - S₀) + opNorm (φ x δ - S₁) := by
      have heq : S₀ - S₁ = (S₀ - φ x δ) + (φ x δ - S₁) := by abel
      rw [heq]
      exact (opNorm_add_le _ _).trans_eq (by rw [opNorm_sub_comm S₀ (φ x δ)])
    linarith
  have hbh := one_sub_sqrt_one_sub_exp_le_measureReal_compl_add (μ := P₁) (ν := P₀) hfin hmeas
  have hmono : P₁.real A₀ᶜ ≤ P₁.real A₁ := measureReal_mono hsub
  linarith [le_max_left (P₀.real A₀) (P₁.real A₁), le_max_right (P₀.real A₀) (P₁.real A₁)]

/-! ### 3. Rank-2 Spike Perturbation Matrices -/

/-- Rank-2 perturbation `I_{k+1} + α (e₀ wᵀ + w e₀ᵀ)` on `ℝ^{k+1}` used for high-dimensional
minimax covariance packing. -/
@[expose]
noncomputable def rank2PerturbMatrix {k : ℕ} (α : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  1 + α • Matrix.of fun i j : Fin (k + 1) ↦
    Fin.cases
      (Fin.cases 0 (fun b ↦ w.ofLp b) j)
      (fun a ↦ Fin.cases (w.ofLp a) (fun _ ↦ 0) j)
      i

lemma rank2PerturbMatrix_def {k : ℕ} (α : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    rank2PerturbMatrix α w =
      1 + α • Matrix.of fun i j : Fin (k + 1) ↦
        Fin.cases
          (Fin.cases 0 (fun b ↦ w.ofLp b) j)
          (fun a ↦ Fin.cases (w.ofLp a) (fun _ ↦ 0) j)
          i := rfl

lemma isHermitian_rank2PerturbMatrix {k : ℕ} (α : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    (rank2PerturbMatrix α w).IsHermitian := by
  ext i j
  rw [rank2PerturbMatrix_def]
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, star_trivial]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [eq_comm]

lemma quadForm_rank2PerturbMatrix {k : ℕ} (α : ℝ) (w : EuclideanSpace ℝ (Fin k))
    (u : EuclideanSpace ℝ (Fin (k + 1))) :
    quadForm (rank2PerturbMatrix α w) u =
      ‖u‖ ^ 2 + 2 * α * u.ofLp 0 *
        ⟪w, (WithLp.toLp 2 (fun a : Fin k ↦ u.ofLp a.succ) : EuclideanSpace ℝ (Fin k))⟫ := by
  rw [quadForm_eq_dotProduct, rank2PerturbMatrix_def, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_succ]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_succ,
    Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, add_zero, Finset.sum_const_zero]
  have h1 : u.ofLp 0 * u.ofLp 0 + ∑ x : Fin k, u.ofLp x.succ * u.ofLp x.succ =
      u.ofLp 0 ^ 2 + ∑ x : Fin k, u.ofLp x.succ ^ 2 := by
    simp only [sq]
  have h2 : ∑ x : Fin k, u.ofLp x.succ * (w.ofLp x * u.ofLp 0) =
      u.ofLp 0 * ∑ x : Fin k, u.ofLp x.succ * w.ofLp x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have h3 : ∑ x : Fin k, w.ofLp x * u.ofLp x.succ =
      ∑ x : Fin k, u.ofLp x.succ * w.ofLp x :=
    Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  rw [h1, h2, h3]
  ring

lemma posDef_rank2PerturbMatrix {k : ℕ} {α : ℝ} (hα : |α| < 1)
    {w : EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ ≤ 1) :
    (rank2PerturbMatrix α w).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_rank2PerturbMatrix α w, fun v hv ↦ ?_⟩
  set u : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 v
  have hu : u ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hdot : star v ⬝ᵥ rank2PerturbMatrix α w *ᵥ v = quadForm (rank2PerturbMatrix α w) u := by
    rw [star_trivial, ← quadForm_eq_dotProduct]
  rw [hdot, quadForm_rank2PerturbMatrix]
  set ut : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun a : Fin k ↦ u.ofLp a.succ)
  have hnorm_split : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + ‖ut‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
    simp [ut, sq]
  have hcs : |⟪w, ut⟫| ≤ ‖ut‖ := by
    calc |⟪w, ut⟫| ≤ ‖w‖ * ‖ut‖ := abs_real_inner_le_norm w ut
      _ ≤ 1 * ‖ut‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg ut)
      _ = ‖ut‖ := one_mul _
  have habs : |2 * α * u.ofLp 0 * ⟪w, ut⟫| ≤ |α| * ‖u‖ ^ 2 := by
    calc |2 * α * u.ofLp 0 * ⟪w, ut⟫|
        = 2 * |α| * |u.ofLp 0| * |⟪w, ut⟫| := by
          simp only [abs_mul, Nat.abs_ofNat]
      _ ≤ 2 * |α| * |u.ofLp 0| * ‖ut‖ := by gcongr
      _ = |α| * (2 * |u.ofLp 0| * ‖ut‖) := by ring
      _ ≤ |α| * (u.ofLp 0 ^ 2 + ‖ut‖ ^ 2) := by
          gcongr
          nlinarith [sq_abs (u.ofLp 0), sq_nonneg (|u.ofLp 0| - ‖ut‖)]
      _ = |α| * ‖u‖ ^ 2 := by rw [hnorm_split]
  have hneg : -(|α| * ‖u‖ ^ 2) ≤ 2 * α * u.ofLp 0 * ⟪w, ut⟫ := (abs_le.mp habs).1
  nlinarith

lemma opNorm_rank2PerturbMatrix_le {k : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {w : EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ ≤ 1) :
    opNorm (rank2PerturbMatrix α w) ≤ 1 + α := by
  refine opNorm_le_of_forall_quadForm (isHermitian_rank2PerturbMatrix α w) (by linarith)
    fun u hu ↦ ?_
  rw [mem_unitSphere_iff] at hu
  rw [quadForm_rank2PerturbMatrix]
  set ut : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun a : Fin k ↦ u.ofLp a.succ)
  have hnorm_split : u.ofLp 0 ^ 2 + ‖ut‖ ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + ‖ut‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, EuclideanSpace.norm_sq_eq]
      simp [ut, sq]
    rw [hu, one_pow] at h1
    exact h1.symm
  have hcs : |⟪w, ut⟫| ≤ ‖ut‖ := by
    calc |⟪w, ut⟫| ≤ ‖w‖ * ‖ut‖ := abs_real_inner_le_norm w ut
      _ ≤ 1 * ‖ut‖ := mul_le_mul_of_nonneg_right hw (norm_nonneg ut)
      _ = ‖ut‖ := one_mul _
  have habs : |2 * α * u.ofLp 0 * ⟪w, ut⟫| ≤ α := by
    calc |2 * α * u.ofLp 0 * ⟪w, ut⟫|
        = 2 * α * |u.ofLp 0| * |⟪w, ut⟫| := by
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hα]
      _ ≤ 2 * α * |u.ofLp 0| * ‖ut‖ := by gcongr
      _ = α * (2 * |u.ofLp 0| * ‖ut‖) := by ring
      _ ≤ α * (u.ofLp 0 ^ 2 + ‖ut‖ ^ 2) := by
          gcongr
          nlinarith [sq_abs (u.ofLp 0), sq_nonneg (|u.ofLp 0| - ‖ut‖)]
      _ = α := by rw [hnorm_split, mul_one]
  calc |‖u‖ ^ 2 + 2 * α * u.ofLp 0 * ⟪w, ut⟫|
      ≤ |‖u‖ ^ 2| + |2 * α * u.ofLp 0 * ⟪w, ut⟫| := abs_add_le _ _
    _ ≤ 1 + α := by rw [hu, one_pow, abs_one]; linarith

lemma trace_rank2PerturbMatrix {k : ℕ} (α : ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    (rank2PerturbMatrix α w).trace = (k + 1 : ℝ) := by
  rw [rank2PerturbMatrix_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i j : Fin (k + 1) ↦
      Fin.cases
        (Fin.cases 0 (fun b ↦ w.ofLp b) j)
        (fun a ↦ Fin.cases (w.ofLp a) (fun _ ↦ 0) j)
        i
  have htr : M.trace = 0 := by
    rw [Matrix.trace, Fin.sum_univ_succ]
    simp [M]
  change (k : ℝ) + 1 + α • M.trace = (k : ℝ) + 1
  rw [htr, smul_zero, add_zero]

lemma det_rank2PerturbMatrix {k : ℕ} (α : ℝ) {w : EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ = 1) :
    (rank2PerturbMatrix α w).det = 1 - α ^ 2 := by
  let B : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ b ↦ α * w.ofLp b
  let C : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun a _ ↦ α * w.ofLp a
  let e : Fin 1 ⊕ Fin k ≃ Fin (k + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 k))
  have he0 : ∀ i1 : Fin 1, e (Sum.inl i1) = 0 := by
    intro i1; fin_cases i1; ext; simp [e, finSumFinEquiv]
  have her : ∀ ik : Fin k, e (Sum.inr ik) = ik.succ := by
    intro ik; ext; simp [e, finSumFinEquiv]
  have hblk : (rank2PerturbMatrix α w).submatrix e e =
      Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) B C (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    rcases i with i1 | ik <;> rcases j with j1 | jk
    · fin_cases i1; fin_cases j1
      simp [rank2PerturbMatrix_def, he0]
    · fin_cases i1
      simp [rank2PerturbMatrix_def, he0, her, B, (Fin.succ_ne_zero jk).symm]
    · fin_cases j1
      simp [rank2PerturbMatrix_def, he0, her, C]
    · simp [rank2PerturbMatrix_def, her, Matrix.one_apply]
  have hdet_eq : (rank2PerturbMatrix α w).det =
      ((rank2PerturbMatrix α w).submatrix e e).det :=
    (Matrix.det_submatrix_equiv_self e (rank2PerturbMatrix α w)).symm
  rw [hdet_eq, hblk, Matrix.det_fromBlocks_one₂₂]
  simp only [Matrix.det_fin_one, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply,
    B, C, Matrix.of_apply]
  have hsum : ∑ b : Fin k, (α * w.ofLp b) * (α * w.ofLp b) = α ^ 2 * ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  rw [hsum, hw, one_pow, mul_one]

lemma toReal_klDiv_rank2PerturbMatrix_le {k : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    {w : EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ = 1) :
    (klDiv (multivariateGaussian 0 (rank2PerturbMatrix α w))
      (multivariateGaussian 0 (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ))).toReal ≤ α ^ 2 := by
  have hpos : (rank2PerturbMatrix α w).PosDef :=
    posDef_rank2PerturbMatrix (by rw [abs_of_nonneg hα0]; linarith) hw.le
  rw [toReal_klDiv_multivariateGaussian_same_mean 0 hpos Matrix.PosDef.one,
    Matrix.det_one, det_rank2PerturbMatrix α hw, inv_one, one_mul,
    trace_rank2PerturbMatrix, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have h1m : 0 < 1 - α ^ 2 := by nlinarith
  have hlog_div : Real.log (1 / (1 - α ^ 2)) = -Real.log (1 - α ^ 2) := by
    rw [one_div, Real.log_inv]
  have hlog_bound : 1 - (1 - α ^ 2)⁻¹ ≤ Real.log (1 - α ^ 2) :=
    Real.one_sub_inv_le_log_of_pos h1m
  have hinv_bound : α ^ 2 / (1 - α ^ 2) ≤ 2 * α ^ 2 := by
    have hden : 3 / 4 ≤ 1 - α ^ 2 := by nlinarith
    rw [div_le_iff₀ h1m]
    nlinarith [sq_nonneg α]
  have hdiff : 1 - (1 - α ^ 2)⁻¹ = -(α ^ 2 / (1 - α ^ 2)) := by
    field_simp [h1m.ne']
    ring
  rw [hlog_div]
  linarith

lemma opNorm_rank2PerturbMatrix_sub_ge {k : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (w₁ w₂ : EuclideanSpace ℝ (Fin k)) :
    (α / 2) * ‖w₁ - w₂‖ ≤ opNorm (rank2PerturbMatrix α w₁ - rank2PerturbMatrix α w₂) := by
  by_cases hw : w₁ = w₂
  · subst hw; simp
  have hdiff_pos : 0 < ‖w₁ - w₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  set z : EuclideanSpace ℝ (Fin k) := ‖w₁ - w₂‖⁻¹ • (w₁ - w₂)
  have hz_norm : ‖z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdiff_pos.ne']
  set s2 : ℝ := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set u : EuclideanSpace ℝ (Fin (k + 1)) :=
    WithLp.toLp 2 (Fin.cases (1 / s2) (fun a ↦ z.ofLp a / s2))
  have hu_sphere : u ∈ unitSphere (k + 1) := by
    rw [mem_unitSphere_iff]
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp only [u, Fin.cases_zero, Fin.cases_succ, Real.norm_eq_abs, sq_abs]
      have hsum : ∑ i : Fin k, (z.ofLp i / s2) ^ 2 = ‖z‖ ^ 2 / s2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Real.norm_eq_abs, sq_abs]
        ring
      rw [hsum, hz_norm, one_pow, hs2_sq]
      field_simp [hs2_pos.ne']
      rw [hs2_sq]
      ring
    nlinarith [norm_nonneg u]
  have hq : quadForm (rank2PerturbMatrix α w₁ - rank2PerturbMatrix α w₂) u = α * ‖w₁ - w₂‖ := by
    rw [quadForm_eq_dotProduct, Matrix.sub_mulVec, dotProduct_sub,
      ← quadForm_eq_dotProduct, ← quadForm_eq_dotProduct,
      quadForm_rank2PerturbMatrix, quadForm_rank2PerturbMatrix]
    have hut : (WithLp.toLp 2 (fun a : Fin k ↦ u.ofLp a.succ) : EuclideanSpace ℝ (Fin k)) =
        s2⁻¹ • z := by
      ext a
      simp [u, div_eq_inv_mul]
    have hu0 : u.ofLp 0 = 1 / s2 := rfl
    rw [hut, hu0]
    have h1 : ⟪w₁, s2⁻¹ • z⟫ - ⟪w₂, s2⁻¹ • z⟫ = s2⁻¹ * ⟪w₁ - w₂, z⟫ :=
      calc ⟪w₁, s2⁻¹ • z⟫ - ⟪w₂, s2⁻¹ • z⟫
          = ⟪w₁ - w₂, s2⁻¹ • z⟫ := (inner_sub_left _ _ _).symm
        _ = s2⁻¹ * ⟪w₁ - w₂, z⟫ := inner_smul_right _ _ _
    have hinner_z : ⟪w₁ - w₂, z⟫ = ‖w₁ - w₂‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hdiff_pos.ne']
    calc ‖u‖ ^ 2 + 2 * α * (1 / s2) * ⟪w₁, s2⁻¹ • z⟫ -
          (‖u‖ ^ 2 + 2 * α * (1 / s2) * ⟪w₂, s2⁻¹ • z⟫)
        = 2 * α * (1 / s2) * (⟪w₁, s2⁻¹ • z⟫ - ⟪w₂, s2⁻¹ • z⟫) := by ring
      _ = 2 * α * (1 / s2 ^ 2) * ⟪w₁ - w₂, z⟫ := by rw [h1]; ring
      _ = α * ‖w₁ - w₂‖ := by rw [hs2_sq, hinner_z]; ring
  calc (α / 2) * ‖w₁ - w₂‖ ≤ α * ‖w₁ - w₂‖ := by nlinarith
    _ = quadForm (rank2PerturbMatrix α w₁ - rank2PerturbMatrix α w₂) u := hq.symm
    _ ≤ |quadForm (rank2PerturbMatrix α w₁ - rank2PerturbMatrix α w₂) u| := le_abs_self _
    _ ≤ opNorm (rank2PerturbMatrix α w₁ - rank2PerturbMatrix α w₂) * ‖u‖ * ‖u‖ :=
        abs_inner_toEuclideanLin_le_opNorm _ u u
    _ = opNorm (rank2PerturbMatrix α w₁ - rank2PerturbMatrix α w₂) := by
        rw [mem_unitSphere_iff.mp hu_sphere]; ring

/-! ### 4. Gilbert–Varshamov Binary Packing Code -/

private lemma qaryEntropyBase_two_quarter_le : Real.qaryEntropyBase 2 (1 / 4) ≤ 7 / 8 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.qaryEntropyBase_eq_logb]
  simp only [Real.logb, Nat.cast_ofNat]
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
  rw [h1, h34, Real.log_one, zero_div, mul_zero, zero_sub,
    Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
    Real.log_div (by norm_num) (by norm_num),
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
  have h89 : (2 : ℝ) ^ (3 : ℕ) ≤ (3 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlog89 : 3 * Real.log 2 ≤ 2 * Real.log 3 := by
    have h := Real.log_le_log (by positivity) h89
    rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
  have hsimp : -(1 / 2 ^ 2 * (-(2 * Real.log 2) / Real.log 2)) -
      3 / 2 ^ 2 * ((Real.log 3 - 2 * Real.log 2) / Real.log 2) =
      (2 * Real.log 2 - 3 / 4 * Real.log 3) / Real.log 2 := by
    field_simp [hlog2_pos.ne']
    ring
  rw [hsimp, div_le_iff₀ hlog2_pos]
  linarith

/-- Gilbert–Varshamov packing of `{0, 1}^k` (`1 ≤ k`) at Hamming distance `≥ (k + 3) / 4` with
log-cardinality at least `(k * log 2) / 8`. -/
theorem exists_binary_packing_code {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : Finset (Fin k → Bool),
      2 ≤ C.card ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → (k + 3) / 4 ≤ hammingDist x y) ∧
      (k : ℝ) * Real.log 2 / 8 ≤ Real.log (C.card : ℝ) := by
  classical
  set d : ℕ := (k + 3) / 4
  have hd : 1 ≤ d := by omega
  obtain ⟨Cset, _, hsep, _, hvol⟩ :=
    TauCeti.exists_code_gilbert_bound (ι := Fin k) (α := Bool) hd
  let C : Finset (Fin k → Bool) := Cset.toFinset
  have hC_card : Nat.card Cset = C.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  have hC_pos : 0 < C.card := by
    by_contra h0
    have h0' : C.card = 0 := by omega
    rw [hC_card, h0', zero_mul] at hvol
    simp at hvol
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hr_le : ((d - 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 / 4 := by
    have hdm1 : (d - 1) * 4 ≤ k := by omega
    have hdm1' : ((d - 1 : ℕ) : ℝ) * 4 ≤ (k : ℝ) := by exact_mod_cast hdm1
    rw [div_le_div_iff₀ hk_pos (by norm_num)]
    linarith
  have hball := TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase (q := 2) (n := k) (r := d - 1)
    (le_refl 2) hk (by linarith)
  have hent_mono : Real.qaryEntropyBase 2 (((d - 1 : ℕ) : ℝ) / (k : ℝ)) ≤
      Real.qaryEntropyBase 2 (1 / 4) := by
    by_cases heq : ((d - 1 : ℕ) : ℝ) / (k : ℝ) = 1 / 4
    · rw [heq]
    · exact (Real.qaryEntropyBase_strictMonoOn (le_refl 2)
        ⟨by positivity, by linarith⟩ ⟨by norm_num, by norm_num⟩
        (lt_of_le_of_ne hr_le heq)).le
  have hent_le : Real.qaryEntropyBase 2 (((d - 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 7 / 8 :=
    hent_mono.trans qaryEntropyBase_two_quarter_le
  have hvol_real : (2 : ℝ) ^ k ≤ (C.card : ℝ) * (2 : ℝ) ^ ((k : ℝ) * (7 / 8)) := by
    have h1 : ((2 : ℕ) ^ k : ℝ) ≤ (C.card : ℝ) * (hammingBallVolume 2 k (d - 1) : ℝ) := by
      rw [hC_card] at hvol
      have hnat : (2 : ℕ) ^ k ≤ C.card * hammingBallVolume 2 k (d - 1) := by
        simpa [Fintype.card_fin, Fintype.card_bool] using hvol
      exact_mod_cast hnat
    calc (2 : ℝ) ^ k = ((2 : ℕ) ^ k : ℝ) := by norm_cast
      _ ≤ (C.card : ℝ) * (hammingBallVolume 2 k (d - 1) : ℝ) := h1
      _ ≤ (C.card : ℝ) * (2 : ℝ) ^ ((k : ℝ) * Real.qaryEntropyBase 2 (((d - 1 : ℕ) : ℝ) / k)) :=
          mul_le_mul_of_nonneg_left (by simpa using hball) (Nat.cast_nonneg _)
      _ ≤ (C.card : ℝ) * (2 : ℝ) ^ ((k : ℝ) * (7 / 8)) := by
          gcongr
          norm_num
  have hlog_card : (k : ℝ) * Real.log 2 / 8 ≤ Real.log (C.card : ℝ) := by
    have hC_real_pos : (0 : ℝ) < C.card := by exact_mod_cast hC_pos
    have hlog := Real.log_le_log (by positivity) hvol_real
    rw [Real.log_pow, Real.log_mul hC_real_pos.ne' (by positivity),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    linarith
  have hcard_ge2 : 2 ≤ C.card := by
    by_contra hlt
    have h1 : C.card = 1 := by omega
    rw [h1, Nat.cast_one, Real.log_one] at hlog_card
    have hpos : 0 < (k : ℝ) * Real.log 2 / 8 := by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    linarith
  exact ⟨C, hcard_ge2, fun x hx y hy hxy ↦
    hsep x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy) hxy, hlog_card⟩

/-! ### 5. Covariance Matrix under Linear Pushforward -/

/-- Covariance matrix of the linear image `ν.map A.toEuclideanLin` of a centered square-integrable
probability measure `ν`. -/
lemma covMatrix_map_toEuclideanLin {m d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin m))} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (hmean : ∫ x, x ∂ν = 0)
    (A : Matrix (Fin d) (Fin m) ℝ) :
    TauCeti.covMatrix (ν.map A.toEuclideanLin) = A * TauCeti.covMatrix ν * Aᵀ := by
  have hcont : Continuous A.toEuclideanLin :=
    LinearMap.continuous_of_finiteDimensional A.toEuclideanLin
  have hcoord : ∀ k : Fin m, MemLp (fun x : EuclideanSpace ℝ (Fin m) ↦ x.ofLp k) 2 ν := by
    intro k
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hν.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj k)
  have hmean_coord : ∀ k : Fin m, ∫ x, x.ofLp k ∂ν = 0 := by
    intro k
    have h1 := eval_integral_piLp (q := 2) (fun r ↦ (hcoord r).integrable one_le_two) k
    rw [hmean] at h1
    simpa using h1.symm
  have hcov_entry : ∀ k l : Fin m,
      TauCeti.covMatrix ν k l = ∫ x, x.ofLp k * x.ofLp l ∂ν := by
    intro k l
    rw [TauCeti.covMatrix_apply, covariance, hmean_coord k, hmean_coord l]
    simp
  ext i j
  rw [TauCeti.covMatrix_apply, covariance]
  have hmap_mean : ∀ r : Fin d, ∫ z, z.ofLp r ∂(ν.map A.toEuclideanLin) = 0 := by
    intro r
    rw [integral_map hcont.measurable.aemeasurable (by fun_prop)]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
      dotProduct]
    rw [integral_finsetSum _ fun k _ ↦ ((hcoord k).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_const_mul, hmean_coord k, mul_zero]
  rw [hmap_mean i, hmap_mean j]
  simp only [sub_zero]
  rw [integral_map hcont.measurable.aemeasurable (by fun_prop)]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin m),
      (A.toEuclideanLin x).ofLp i * (A.toEuclideanLin x).ofLp j =
        ∑ k : Fin m, ∑ l : Fin m, A i k * A j l * (x.ofLp k * x.ofLp l) := by
    intro x
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
      dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hint : ∀ k l : Fin m,
      Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ A i k * A j l * (x.ofLp k * x.ofLp l)) ν :=
    fun k l ↦ ((hcoord k).integrable_mul (hcoord l)).const_mul _
  simp_rw [hpt]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint k l]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ hint k l]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, hcov_entry k l]
  ring

/-! ### 6. Orthogonal Eigenbasis Embeddings and Tail Submatrices -/

lemma toEuclideanLin_mul_apply {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

lemma toEuclideanLin_one_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
  ext i
  simp [Matrix.toEuclideanLin]

/-- Orthonormal eigenbasis of a positive semi-definite matrix `S` indexed in non-increasing order
of eigenvalues `orderedEigenvalue S (i.1 + 1)`. -/
noncomputable def eigenBasisSorted {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
  hS.isHermitian.eigenvectorBasis.reindex
    (((finCongr (Fintype.card_fin d).symm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))).symm)

lemma eigenBasisSorted_apply {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (i : Fin d) :
    S.toEuclideanLin (eigenBasisSorted hS i) =
      orderedEigenvalue S (i.1 + 1) • eigenBasisSorted hS i := by
  have hHerm : S.IsHermitian := hS.isHermitian
  simp only [eigenBasisSorted, OrthonormalBasis.reindex_apply, Equiv.symm_symm,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, hHerm.mulVec_eigenvectorBasis]
  have heig : hHerm.eigenvalues
      (((finCongr (Fintype.card_fin d).symm).trans
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))) i) =
      hHerm.eigenvalues₀ ⟨i.1 + 1 - 1, by simp [Fintype.card_fin]⟩ := by
    change hHerm.eigenvalues₀ _ = hHerm.eigenvalues₀ _
    congr 1; ext; simp
  rw [orderedEigenvalue_of_mem hHerm (by omega) (by omega), ← heig]
  ext k
  simp

/-- Orthogonal matrix `U` whose `j`-th column is `eigenBasisSorted hS j`. -/
noncomputable def eigenOrthMatrix {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ (eigenBasisSorted hS j).ofLp i

lemma eigenOrthMatrix_apply {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (i j : Fin d) :
    eigenOrthMatrix hS i j = (eigenBasisSorted hS j).ofLp i := by
  unfold eigenOrthMatrix; rfl

lemma eigenOrthMatrix_transpose_mul_self {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    (eigenOrthMatrix hS)ᵀ * eigenOrthMatrix hS = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, eigenOrthMatrix, Matrix.one_apply]
  have hin : (∑ i : Fin d, (eigenBasisSorted hS j₁).ofLp i * (eigenBasisSorted hS j₂).ofLp i) =
      ⟪eigenBasisSorted hS j₁, eigenBasisSorted hS j₂⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [hin]
  by_cases h : j₁ = j₂
  · subst h
    simp [(eigenBasisSorted hS).orthonormal.1 j₁]
  · simp [h, (eigenBasisSorted hS).orthonormal.2 h]

lemma eigenOrthMatrix_mul_transpose {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    eigenOrthMatrix hS * (eigenOrthMatrix hS)ᵀ = 1 :=
  mul_eq_one_comm.mp (eigenOrthMatrix_transpose_mul_self hS)

lemma eigenOrthMatrix_mulVec_single {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (j : Fin d) :
    (eigenOrthMatrix hS).toEuclideanLin (EuclideanSpace.single j 1) = eigenBasisSorted hS j := by
  ext i
  simp [Matrix.toEuclideanLin, eigenOrthMatrix, EuclideanSpace.single]

lemma eigenOrthMatrix_conj_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) :
    eigenOrthMatrix hS * Matrix.diagonal (fun j : Fin d ↦ orderedEigenvalue S (j.1 + 1)) *
      (eigenOrthMatrix hS)ᵀ = S := by
  apply (Matrix.toEuclideanLin (𝕜 := ℝ)).injective
  apply (eigenBasisSorted hS).toBasis.ext
  intro j
  change (eigenOrthMatrix hS *
      Matrix.diagonal (fun k : Fin d ↦ orderedEigenvalue S (k.1 + 1)) *
      (eigenOrthMatrix hS)ᵀ).toEuclideanLin (eigenBasisSorted hS j) =
    S.toEuclideanLin (eigenBasisSorted hS j)
  have h1 : (eigenOrthMatrix hS)ᵀ.toEuclideanLin (eigenBasisSorted hS j) =
      EuclideanSpace.single j 1 := by
    rw [← eigenOrthMatrix_mulVec_single hS j, ← toEuclideanLin_mul_apply,
      eigenOrthMatrix_transpose_mul_self hS, toEuclideanLin_one_apply]
  have h2 : (Matrix.diagonal (fun k : Fin d ↦ orderedEigenvalue S (k.1 + 1))).toEuclideanLin
      (EuclideanSpace.single j 1) =
      orderedEigenvalue S (j.1 + 1) • EuclideanSpace.single j 1 := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
    rw [Matrix.mulVec_diagonal]
    simp only [PiLp.single_apply]
    split_ifs with hji
    · subst hji; ring
    · simp
  rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, h1, h2, map_smul,
    eigenOrthMatrix_mulVec_single hS j, eigenBasisSorted_apply hS j]

/-- Coordinate embedding matrix sending `j : Fin m` to `offset + j : Fin d`. -/
@[expose]
def offsetEmbedMatrix {d m : ℕ} (offset : ℕ) (_hm : offset + m ≤ d) :
    Matrix (Fin d) (Fin m) ℝ :=
  fun i j ↦ if i.1 = offset + j.1 then 1 else 0

lemma offsetEmbedMatrix_apply {d m : ℕ} (offset : ℕ) (hm : offset + m ≤ d)
    (i : Fin d) (j : Fin m) :
    offsetEmbedMatrix offset hm i j = if i.1 = offset + j.1 then 1 else 0 := rfl

lemma opNorm_one_le (m : ℕ) : opNorm (1 : Matrix (Fin m) (Fin m) ℝ) ≤ 1 := by
  rw [opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖(1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin x‖ ≤ 1 * ‖x‖
  rw [toEuclideanLin_one_apply, one_mul]

lemma opNorm_one_of_pos {m : ℕ} (hm : 0 < m) : opNorm (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  refine le_antisymm (opNorm_one_le m) ?_
  set e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e₀, EuclideanSpace.single, PiLp.single_apply]
    nlinarith [norm_nonneg e₀]
  have h := abs_inner_toEuclideanLin_le_opNorm (1 : Matrix (Fin m) (Fin m) ℝ) e₀ e₀
  rw [toEuclideanLin_one_apply, real_inner_self_eq_norm_sq, he₀] at h
  simpa using h

lemma inv_smul_one {m : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  refine Matrix.inv_eq_right_inv (n := Fin m) (α := ℝ) ?_
  calc (c • (1 : Matrix (Fin m) (Fin m) ℝ)) * (c⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
      = (c * c⁻¹) • ((1 : Matrix (Fin m) (Fin m) ℝ) * 1) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = 1 := by rw [mul_inv_cancel₀ hc, one_smul, Matrix.mul_one]

lemma offsetEmbedMatrix_transpose_mul_self {d m : ℕ} (offset : ℕ) (hm : offset + m ≤ d) :
    (offsetEmbedMatrix offset hm)ᵀ * offsetEmbedMatrix offset hm = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, offsetEmbedMatrix, Matrix.one_apply]
  by_cases h : j₁ = j₂
  · subst h
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single ⟨offset + j₁.1, by omega⟩]
    · simp
    · intro i _ hi
      have hne : i.1 ≠ offset + j₁.1 := fun h1 ↦ hi (Fin.ext h1)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (Fin.ext (by omega)) h
    · simp
    · simp
    · simp

lemma offsetEmbedMatrix_conj_diagonal {d m : ℕ} (offset : ℕ) (hm : offset + m ≤ d)
    (v : Fin m → ℝ) :
    offsetEmbedMatrix offset hm * Matrix.diagonal v * (offsetEmbedMatrix offset hm)ᵀ =
      Matrix.diagonal (fun i : Fin d ↦
        if hi : offset ≤ i.1 ∧ i.1 < offset + m then v ⟨i.1 - offset, by omega⟩ else 0) := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, offsetEmbedMatrix, Matrix.diagonal_apply]
  by_cases h12 : i₁ = i₂
  · subst h12
    simp only [↓reduceIte]
    by_cases hi : offset ≤ i₁.1 ∧ i₁.1 < offset + m
    · simp only [hi]
      have hinner : ∀ j : Fin m,
          (∑ j_1 : Fin m, (if i₁.1 = offset + j_1.1 then (1 : ℝ) else 0) *
            if j_1 = j then v j_1 else 0) =
          if i₁.1 = offset + j.1 then v j else 0 := by
        intro j
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [hinner]
      rw [Finset.sum_eq_single ⟨i₁.1 - offset, by omega⟩]
      · by_cases h1 : i₁.1 = offset + (⟨i₁.1 - offset, by omega⟩ : Fin m).1
        · split_ifs
          · exact mul_one _
          · exact absurd (⟨trivial, trivial⟩ : True ∧ True) ‹_›
        · exfalso; apply h1; dsimp; omega
      · intro j _ hj
        split_ifs with h1
        · exact absurd (Fin.ext (by dsimp; omega)) hj
        · simp
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [hi]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with h1
      · omega
      · simp
  · simp only [h12, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hinner : (∑ j_1 : Fin m, (if i₁.1 = offset + j_1.1 then (1 : ℝ) else 0) *
        if j_1 = j then v j_1 else 0) =
        if i₁.1 = offset + j.1 then v j else 0 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hinner]
    split_ifs with h1 h2
    · exact absurd (Fin.ext (by omega)) h12
    · simp
    · simp
    · simp

private lemma orthOffset_transpose_mul_self {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (offset : ℕ) (hm : offset + m ≤ d) :
    (eigenOrthMatrix hS * offsetEmbedMatrix offset hm)ᵀ *
      (eigenOrthMatrix hS * offsetEmbedMatrix offset hm) = 1 := by
  calc (eigenOrthMatrix hS * offsetEmbedMatrix offset hm)ᵀ *
        (eigenOrthMatrix hS * offsetEmbedMatrix offset hm)
      = (offsetEmbedMatrix offset hm)ᵀ *
          ((eigenOrthMatrix hS)ᵀ * eigenOrthMatrix hS) * offsetEmbedMatrix offset hm := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by
        rw [eigenOrthMatrix_transpose_mul_self hS, Matrix.mul_one,
          offsetEmbedMatrix_transpose_mul_self offset hm]

lemma norm_orthOffset_toEuclideanLin {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (offset : ℕ) (hm : offset + m ≤ d)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖(eigenOrthMatrix hS * offsetEmbedMatrix offset hm).toEuclideanLin v‖ = ‖v‖ := by
  set L : Matrix (Fin d) (Fin m) ℝ := eigenOrthMatrix hS * offsetEmbedMatrix offset hm
  have hLtL : Lᵀ * L = 1 := orthOffset_transpose_mul_self hS offset hm
  have hin : ⟪L.toEuclideanLin v, L.toEuclideanLin v⟫ = ⟪v, v⟫ := by
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin L (1 : Matrix (Fin d) (Fin d) ℝ) v
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hLtL] using h
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hin
  have hnn1 : 0 ≤ ‖L.toEuclideanLin v‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖v‖ := norm_nonneg _
  nlinarith

lemma norm_orthOffset_transpose_toEuclideanLin_le {d m : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (offset : ℕ) (hm : offset + m ≤ d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖(eigenOrthMatrix hS * offsetEmbedMatrix offset hm)ᵀ.toEuclideanLin x‖ ≤ ‖x‖ := by
  set U : Matrix (Fin d) (Fin d) ℝ := eigenOrthMatrix hS
  set P : Matrix (Fin d) (Fin m) ℝ := offsetEmbedMatrix offset hm
  have hUx : ‖Uᵀ.toEuclideanLin x‖ = ‖x‖ := by
    have hin : ⟪Uᵀ.toEuclideanLin x, Uᵀ.toEuclideanLin x⟫ = ⟪x, x⟫ := by
      have h := Matrix.inner_toEuclideanLin_toEuclideanLin Uᵀ (1 : Matrix (Fin d) (Fin d) ℝ) x
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
        Matrix.mul_one, eigenOrthMatrix_mul_transpose hS] at h
      change ⟪Uᵀ.toEuclideanLin x,
        (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (Uᵀ.toEuclideanLin x)⟫ =
        ⟪x, (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x⟫ at h
      rwa [toEuclideanLin_one_apply, toEuclideanLin_one_apply] at h
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hin
    have hnn1 : 0 ≤ ‖Uᵀ.toEuclideanLin x‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith
  have hPy : ∀ y : EuclideanSpace ℝ (Fin d), ‖Pᵀ.toEuclideanLin y‖ ≤ ‖y‖ := by
    intro y
    have hsq : ‖Pᵀ.toEuclideanLin y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hterm : ∀ j : Fin m,
          ‖(Pᵀ.toEuclideanLin y).ofLp j‖ ^ 2 = ‖y.ofLp ⟨offset + j.1, by omega⟩‖ ^ 2 := by
        intro j
        have heval : (Pᵀ.toEuclideanLin y).ofLp j = y.ofLp ⟨offset + j.1, by omega⟩ := by
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
            Matrix.mulVec, Matrix.transpose_apply, dotProduct, P, offsetEmbedMatrix]
          rw [Finset.sum_eq_single ⟨offset + j.1, by omega⟩]
          · simp
          · intro i _ hi
            have hne : i.1 ≠ offset + j.1 := fun h1 ↦ hi (Fin.ext h1)
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [heval]
      simp_rw [hterm]
      let emb : Fin m ↪ Fin d := ⟨fun j ↦ ⟨offset + j.1, by omega⟩,
        fun j₁ j₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      calc (∑ j : Fin m, ‖y.ofLp (emb j)‖ ^ 2)
          = ∑ i ∈ Finset.univ.map emb, ‖y.ofLp i‖ ^ 2 :=
            (Finset.sum_map Finset.univ emb (fun i ↦ ‖y.ofLp i‖ ^ 2)).symm
        _ ≤ ∑ i : Fin d, ‖y.ofLp i‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    have hnn1 : 0 ≤ ‖Pᵀ.toEuclideanLin y‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖y‖ := norm_nonneg _
    nlinarith
  have hdecomp : (U * P)ᵀ.toEuclideanLin x = Pᵀ.toEuclideanLin (Uᵀ.toEuclideanLin x) := by
    rw [Matrix.transpose_mul, toEuclideanLin_mul_apply]
  rw [hdecomp, ← hUx]
  exact hPy _

lemma opNorm_orthOffset_conj {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (offset : ℕ) (hm : offset + m ≤ d)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    opNorm ((eigenOrthMatrix hS * offsetEmbedMatrix offset hm) * A *
      (eigenOrthMatrix hS * offsetEmbedMatrix offset hm)ᵀ) = opNorm A := by
  set L : Matrix (Fin d) (Fin m) ℝ := eigenOrthMatrix hS * offsetEmbedMatrix offset hm
  have hLtL : Lᵀ * L = 1 := orthOffset_transpose_mul_self hS offset hm
  refine le_antisymm ?_ ?_
  · rw [opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (opNorm_nonneg A) fun x ↦ ?_
    change ‖(L * A * Lᵀ).toEuclideanLin x‖ ≤ opNorm A * ‖x‖
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
      norm_orthOffset_toEuclideanLin hS offset hm]
    calc ‖A.toEuclideanLin (Lᵀ.toEuclideanLin x)‖
        ≤ opNorm A * ‖Lᵀ.toEuclideanLin x‖ := norm_toEuclideanLin_le_opNorm A _
      _ ≤ opNorm A * ‖x‖ :=
          mul_le_mul_of_nonneg_left
            (norm_orthOffset_transpose_toEuclideanLin_le hS offset hm x) (opNorm_nonneg A)
  · rw [opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (opNorm_nonneg (L * A * Lᵀ)) fun v ↦ ?_
    change ‖A.toEuclideanLin v‖ ≤ opNorm (L * A * Lᵀ) * ‖v‖
    have hA_eq : A = Lᵀ * (L * A * Lᵀ) * L := by
      calc A = 1 * A * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (Lᵀ * L) * A * (Lᵀ * L) := by rw [hLtL]
        _ = Lᵀ * (L * A * Lᵀ) * L := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hA_eq]
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    calc ‖Lᵀ.toEuclideanLin ((L * A * Lᵀ).toEuclideanLin (L.toEuclideanLin v))‖
        ≤ ‖(L * A * Lᵀ).toEuclideanLin (L.toEuclideanLin v)‖ :=
          norm_orthOffset_transpose_toEuclideanLin_le hS offset hm _
      _ ≤ opNorm (L * A * Lᵀ) * ‖L.toEuclideanLin v‖ := norm_toEuclideanLin_le_opNorm _ _
      _ = opNorm (L * A * Lᵀ) * ‖v‖ := by rw [norm_orthOffset_toEuclideanLin hS offset hm]

lemma trace_orthOffset_conj {d m : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (offset : ℕ) (hm : offset + m ≤ d)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    ((eigenOrthMatrix hS * offsetEmbedMatrix offset hm) * A *
      (eigenOrthMatrix hS * offsetEmbedMatrix offset hm)ᵀ).trace = A.trace := by
  set L : Matrix (Fin d) (Fin m) ℝ := eigenOrthMatrix hS * offsetEmbedMatrix offset hm
  have hLtL : Lᵀ * L = 1 := orthOffset_transpose_mul_self hS offset hm
  calc ((L * A) * Lᵀ).trace = (Lᵀ * (L * A)).trace := Matrix.trace_mul_comm _ _
    _ = ((Lᵀ * L) * A).trace := by rw [← Matrix.mul_assoc]
    _ = A.trace := by rw [hLtL, Matrix.one_mul]

lemma covClassLe_subset_covClassSpec {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ ∈ covClassLe S) :
    μ ∈ covClassSpec S := by
  rcases hμ with ⟨hprob, hmem2, hmean, hle⟩
  refine ⟨hprob, hmem2, hmean, ?_, ?_⟩
  · have hcov_psd : (TauCeti.covMatrix μ).PosSemidef := TauCeti.posSemidef_covMatrix μ hmem2
    refine opNorm_le_of_forall_quadForm hcov_psd.isHermitian (opNorm_nonneg S) fun u hu ↦ ?_
    rw [abs_of_nonneg (quadForm_nonneg_of_posSemidef hcov_psd u)]
    have hq_le : quadForm (TauCeti.covMatrix μ) u ≤ quadForm S u := by
      have hnn := quadForm_nonneg_of_posSemidef hle u
      rw [quadForm_eq_dotProduct, Matrix.sub_mulVec, dotProduct_sub, ← quadForm_eq_dotProduct,
        ← quadForm_eq_dotProduct] at hnn
      linarith
    have hS_le : quadForm S u ≤ opNorm S := by
      rw [mem_unitSphere_iff] at hu
      have h := abs_inner_toEuclideanLin_le_opNorm S u u
      rw [hu, mul_one, mul_one, ← quadForm_def] at h
      exact (le_abs_self _).trans h
    exact hq_le.trans hS_le
  · have htr_nn : 0 ≤ (S - TauCeti.covMatrix μ).trace := hle.trace_nonneg
    rw [Matrix.trace_sub] at htr_nn
    linarith

lemma tailDiagMatrix_props {d ℓ : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hℓ : ℓ ≤ d) :
    let D₁ : Matrix (Fin (d - ℓ)) (Fin (d - ℓ)) ℝ :=
      Matrix.diagonal (fun j : Fin (d - ℓ) ↦ orderedEigenvalue S (ℓ + j.1 + 1))
    D₁.PosSemidef ∧ opNorm D₁ = orderedEigenvalue S (ℓ + 1) ∧
      D₁.trace = tailEigenSum S (ℓ + 1) := by
  intro D₁
  have hD₁_psd : D₁.PosSemidef :=
    Matrix.PosSemidef.diagonal fun j ↦ orderedEigenvalue_nonneg hS (ℓ + j.1 + 1)
  have hop : opNorm D₁ = orderedEigenvalue S (ℓ + 1) := by
    by_cases hℓd : ℓ = d
    · have hop0 : opNorm D₁ = 0 := by
        refine le_antisymm ?_ (opNorm_nonneg D₁)
        refine opNorm_le_of_forall_quadForm hD₁_psd.isHermitian le_rfl fun v hv ↦ ?_
        rw [mem_unitSphere_iff] at hv
        have hv0 : v = 0 := by
          ext j
          exact absurd j.2 (by omega)
        simp [hv0] at hv
      rw [hop0, orderedEigenvalue_of_gt S (by omega)]
    · have hm_pos : 0 < d - ℓ := by omega
      refine le_antisymm ?_ ?_
      · refine opNorm_le_of_forall_quadForm hD₁_psd.isHermitian
            (orderedEigenvalue_nonneg hS (ℓ + 1)) fun v hv ↦ ?_
        rw [abs_of_nonneg (quadForm_nonneg_of_posSemidef hD₁_psd v), quadForm_eq_dotProduct]
        have hsum_sq : (∑ j : Fin (d - ℓ), v.ofLp j ^ 2) = 1 := by
          rw [mem_unitSphere_iff] at hv
          have hn : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
          rw [EuclideanSpace.norm_sq_eq] at hn
          simpa [Real.norm_eq_abs, sq_abs] using hn
        have hdot : v.ofLp ⬝ᵥ D₁ *ᵥ v.ofLp =
            ∑ j : Fin (d - ℓ), orderedEigenvalue S (ℓ + j.1 + 1) * v.ofLp j ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal, D₁]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hdot]
        calc ∑ j : Fin (d - ℓ), orderedEigenvalue S (ℓ + j.1 + 1) * v.ofLp j ^ 2
            ≤ ∑ j : Fin (d - ℓ), orderedEigenvalue S (ℓ + 1) * v.ofLp j ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              exact mul_le_mul_of_nonneg_right
                (orderedEigenvalue_antitone hS (by omega) (by omega)) (sq_nonneg _)
          _ = orderedEigenvalue S (ℓ + 1) * ∑ j : Fin (d - ℓ), v.ofLp j ^ 2 := by
              rw [Finset.mul_sum]
          _ = orderedEigenvalue S (ℓ + 1) := by rw [hsum_sq, mul_one]
      · set v₀ : EuclideanSpace ℝ (Fin (d - ℓ)) := EuclideanSpace.single ⟨0, hm_pos⟩ 1
        have hv₀ : v₀ ∈ unitSphere (d - ℓ) := by
          rw [mem_unitSphere_iff]
          have hsq : ‖v₀‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq]
            simp [v₀, EuclideanSpace.single, PiLp.single_apply]
          nlinarith [norm_nonneg v₀]
        have hq : quadForm D₁ v₀ = orderedEigenvalue S (ℓ + 1) := by
          rw [quadForm_eq_dotProduct]
          simp [D₁, v₀, EuclideanSpace.single]
        have h := abs_inner_toEuclideanLin_le_opNorm D₁ v₀ v₀
        rw [mem_unitSphere_iff.mp hv₀, mul_one, mul_one, ← quadForm_def, hq,
          abs_of_nonneg (orderedEigenvalue_nonneg hS (ℓ + 1))] at h
        exact h
  have htr : D₁.trace = tailEigenSum S (ℓ + 1) := by
    rw [Matrix.trace_diagonal, tailEigenSum_def]
    let f : Fin (d - ℓ) → Fin d := fun j ↦ ⟨ℓ + j.1, by omega⟩
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp only [f] at this; omega)
    have hmap : Finset.univ.filter (fun i : Fin d ↦ ℓ + 1 ≤ i.1 + 1) =
        Finset.univ.image f := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      constructor
      · intro hi
        refine ⟨⟨i.1 - ℓ, by omega⟩, Fin.ext ?_⟩
        dsimp
        omega
      · rintro ⟨j, rfl⟩
        dsimp
        omega
    rw [← Finset.sum_filter, hmap, Finset.sum_image fun _ _ _ _ h ↦ hf_inj h]
  exact ⟨hD₁_psd, hop, htr⟩

end Papers.arxiv_2402_08288
