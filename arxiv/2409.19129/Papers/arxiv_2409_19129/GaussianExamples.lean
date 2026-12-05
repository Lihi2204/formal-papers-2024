module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2409_19129.Asymptotics
public import Papers.arxiv_2409_19129.BSFModel
public import Papers.arxiv_2409_19129.GaussianChernoff
public import Papers.arxiv_2409_19129.Notation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_19129.Consistency
import Papers.arxiv_2409_19129.ConsistencyExp
import Papers.arxiv_2409_19129.LaplacianSpectrum
import Papers.arxiv_2409_19129.PairwiseTails

/-!
# Gaussian Mixture Examples and Erratum 2 (`arXiv:2409.19129`)

Formalizes Section 4.1 (`main_bj.tex` L647–700) and Section S2 (L1741–1811) from Yu Zheng,
Leo L. Duan, and Arkaprava Roy, *"Consistency of Graphical Model-based Clustering: Robust Clustering
using Bayesian Spanning Forest"* (`arXiv:2409.19129`, `CC0 1.0`) under standard Lean axioms.

* `gaussianDensityConst` (`_def`, `_apply`, positivity/log): `(√(2π) σ) ^ (-p)`.
* `symmClusterDet_const`, `symmClusterDet_le_of_le`, `symmClusterDet_le_const`,
  `bsfMisclusterProb_bot_le_of_kernel_le`: cluster determinant bounds and `⊥` dominance.
* `erratum2_literal_counterexample_tendsto_one`, `thm_GMM_consistency_gen_literal_disproof`,
  `thm_GMM_consistency_gen_literal_not_consistent`: Erratum 2 (`L651`, unscaled `ρ_n`) disproofs.
* `clustering_consistency_GMM_repaired`, `isClusteringConsistent_GMM_repaired`: repaired Thm 4.2.
* `exists_params_clustering_consistency_GMM`, `miller_example_clustering_consistency`,
  `miller_example_isClusteringConsistent`, `gaussian_mixture_consistency_witness`: Cor. 4.3, Rem. 8,
  and joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2409_19129

/-! ### 1. Gaussian Density Normalizing Constant -/
section GaussianDensityConst

/-- Normalizing constant `ζ(σ) = (√(2π) * σ) ^ (-p)` of the Euclidean Gaussian-BSF kernel. -/
noncomputable def gaussianDensityConst (p : ℕ) (σ : ℝ) : ℝ :=
  ((Real.sqrt (2 * Real.pi) * σ) ^ p)⁻¹

/-- Definitional equality for `gaussianDensityConst`. -/
theorem gaussianDensityConst_def :
    gaussianDensityConst = fun p σ ↦ ((Real.sqrt (2 * Real.pi) * σ) ^ p)⁻¹ := by rfl

/-- Evaluation of `gaussianDensityConst`. -/
@[simp, grind =] theorem gaussianDensityConst_apply (p : ℕ) (σ : ℝ) :
    gaussianDensityConst p σ = ((Real.sqrt (2 * Real.pi) * σ) ^ p)⁻¹ := by rfl

/-- `gaussianDensityConst p σ` is strictly positive when `0 < σ`. -/
theorem gaussianDensityConst_pos {p : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    0 < gaussianDensityConst p σ := by
  rw [gaussianDensityConst_apply]; have := Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)
  positivity

/-- `gaussianDensityConst p σ` is nonnegative when `0 ≤ σ`. -/
theorem gaussianDensityConst_nonneg {p : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ gaussianDensityConst p σ := by rw [gaussianDensityConst_apply]; positivity

/-- Integer-power identity `gaussianDensityConst p σ = (√(2π) * σ) ^ (-(p : ℤ))`. -/
theorem gaussianDensityConst_eq_zpow (p : ℕ) (σ : ℝ) :
    gaussianDensityConst p σ = (Real.sqrt (2 * Real.pi) * σ) ^ (-(p : ℤ)) := by
  rw [gaussianDensityConst_apply, zpow_neg, zpow_natCast]

/-- Division identity `gaussianDensityConst p σ / (δ * lam) = (δ * lam * (√(2π) * σ)^p)⁻¹`. -/
theorem gaussianDensityConst_div_eq (p : ℕ) (σ δ lam : ℝ) :
    gaussianDensityConst p σ / (δ * lam) = (δ * lam * (Real.sqrt (2 * Real.pi) * σ) ^ p)⁻¹ := by
  rw [gaussianDensityConst_apply, div_eq_mul_inv, ← mul_inv, mul_comm (δ * lam)]

/-- One-dimensional specialization `gaussianDensityConst 1 σ = (√(2π) * σ)⁻¹`. -/
theorem gaussianDensityConst_one (σ : ℝ) :
    gaussianDensityConst 1 σ = (Real.sqrt (2 * Real.pi) * σ)⁻¹ := by
  rw [gaussianDensityConst_apply, pow_one]

/-- Two-dimensional specialization `gaussianDensityConst 2 σ = (2 * π * σ ^ 2)⁻¹`. -/
theorem gaussianDensityConst_two (σ : ℝ) :
    gaussianDensityConst 2 σ = (2 * Real.pi * σ ^ 2)⁻¹ := by
  rw [gaussianDensityConst_apply, mul_pow, Real.sq_sqrt (by positivity)]

/-- Logarithm of `gaussianDensityConst p σ`. -/
theorem log_gaussianDensityConst (p : ℕ) (σ : ℝ) : Real.log (gaussianDensityConst p σ) =
    -(p : ℝ) * Real.log (Real.sqrt (2 * Real.pi) * σ) := by
  rw [gaussianDensityConst_apply, Real.log_inv, Real.log_pow, neg_mul]

end GaussianDensityConst

/-! ### 2. Deterministic Kernel Upper Bound API -/
section DeterministicKernelAPI

private lemma card_parts_bot (n : ℕ) :
    (⊥ : Finpartition (Finset.univ : Finset (Fin n))).parts.card = n := by
  rw [Finpartition.parts_bot, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma eq_bot_of_card_parts_eq {n : ℕ} {P : Finpartition (Finset.univ : Finset (Fin n))}
    (hP : P.parts.card = n) : P = ⊥ := by
  have h1 : ∀ A ∈ P.parts, A.card = 1 := fun A hA ↦ ((Finset.sum_eq_sum_iff_of_le fun B hB ↦
    (P.nonempty_of_mem_parts hB).card_pos).mp (by rw [P.sum_card_parts, Finset.card_univ,
      Fintype.card_fin, Finset.sum_const, smul_eq_mul, mul_one, hP] :
    ∑ _A ∈ P.parts, 1 = ∑ A ∈ P.parts, A.card) A hA).symm
  ext A; simp only [Finpartition.parts_bot, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_univ, true_and]
  refine ⟨fun hA ↦ let ⟨i, hi⟩ := Finset.card_eq_one.mp (h1 A hA); ⟨i, hi.symm⟩, ?_⟩
  rintro ⟨i, rfl⟩
  have hmem : P.part i ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (h1 _ hmem)
  rwa [(by simpa [hj] using P.mem_part (Finset.mem_univ i) : i = j), ← hj]

private lemma two_le_card_parts_of_not_sameCluster {n : ℕ}
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))} {s t : Fin n}
    (h : ¬ sameClusterPartition P₀ s t) : 2 ≤ P₀.parts.card := by
  have h1 : 1 ≤ P₀.parts.card := Finset.card_pos.mpr ⟨_, P₀.part_mem.mpr (Finset.mem_univ s)⟩
  by_contra hlt; obtain ⟨B, hB⟩ := Finset.card_eq_one.mp (by omega : P₀.parts.card = 1)
  exact h (sameClusterPartition_iff.mpr ((Finset.mem_singleton.mp (hB ▸ P₀.part_mem.mpr
    (Finset.mem_univ s))).trans (Finset.mem_singleton.mp (hB ▸ P₀.part_mem.mpr
    (Finset.mem_univ t))).symm))

/-- Exact determinant of `symmClusterDet` for a constant symmetric kernel `fun _ _ ↦ c`. -/
theorem symmClusterDet_const {α : Type*} [DecidableEq α] (c : ℝ) (A : Finset α) :
    symmClusterDet (fun _ _ ↦ c) A = ((A.card : ℝ) * c) ^ (A.card - 1) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rcases eq_or_ne c 0 with rfl | hc
  · rcases Nat.eq_or_lt_of_le hA.card_pos with h1 | h2
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1.symm; simp
    · rw [symmClusterDet_of_nonempty _ hA]
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by rw [Fintype.card_coe]; exact h2)
      rw [Matrix.det_zero_of_row_eq hab (by ext j; simp [show weightLapMatrix
          (fun _ _ : A ↦ (0 : ℝ)) = 0 by ext i k; by_cases hik : i = k <;> simp [hik],
        Matrix.smul_apply, allOnesMatrix_apply]), mul_zero, zero_pow (by omega)]
  · rw [symmClusterDet_of_nonempty _ hA]
    let m : ℝ := A.card; have hm : 0 < m := Nat.cast_pos.mpr hA.card_pos
    let M : Matrix A A ℝ := (m * c) • (1 : Matrix A A ℝ); have hmc : m * c ≠ 0 := by positivity
    have hM_det : M.det = (m * c) ^ A.card := by simp [M, Fintype.card_coe]
    have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr
      (IsUnit.mk0 _ (by rw [hM_det]; exact pow_ne_zero _ hmc))
    have hMinv : M⁻¹ *ᵥ (fun _ : A ↦ m⁻¹ - c) = fun _ : A ↦ (m⁻¹ - c) / (m * c) := by
      rw [← (by ext i; simp only [M, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
          smul_eq_mul]; field_simp [hmc] :
        M *ᵥ (fun _ : A ↦ (m⁻¹ - c) / (m * c)) = fun _ : A ↦ m⁻¹ - c), Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit), Matrix.one_mulVec]
    rw [show weightLapMatrix (fun _ _ : A ↦ c) + (A.card : ℝ)⁻¹ • allOnesMatrix A ℝ =
          M + Matrix.vecMulVec (fun _ : A ↦ m⁻¹ - c) (fun _ : A ↦ (1 : ℝ)) by
        ext i j; by_cases hij : i = j
        · subst hij; simp [M, m, weightLapMatrix_apply_same, allOnesMatrix_apply,
            Matrix.vecMulVec_apply, Nat.cast_sub hA.card_pos]; ring
        · simp [M, m, hij, weightLapMatrix_apply_ne, allOnesMatrix_apply,
            Matrix.vecMulVec_apply]; ring,
      matrix_determinant_lemma hM_unit, hM_det,
      show 1 + (fun _ : A ↦ (1 : ℝ)) ⬝ᵥ (M⁻¹ *ᵥ (fun _ : A ↦ m⁻¹ - c)) = (m * c)⁻¹ by
        rw [hMinv]; simp [dotProduct, m]; field_simp [hm.ne', hc]; ring]
    conv_lhs => rw [← Nat.sub_add_cancel hA.card_pos, pow_succ, mul_assoc, mul_inv_cancel₀ hmc,
      mul_one]

/-- Monotonicity of `symmClusterDet` with respect to symmetric off-diagonal weights. -/
theorem symmClusterDet_le_of_le {α : Type*} [DecidableEq α] {f g : α → α → ℝ} {A : Finset α}
    (hf_symm : ∀ i ∈ A, ∀ j ∈ A, f i j = f j i) (hg_symm : ∀ i ∈ A, ∀ j ∈ A, g i j = g j i)
    (hf_nonneg : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0 ≤ f i j)
    (hfg : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → f i j ≤ g i j) :
    symmClusterDet f A ≤ symmClusterDet g A := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  rw [symmClusterDet_of_nonempty f hA, symmClusterDet_of_nonempty g hA]
  let L (h : α → α → ℝ) := weightLapMatrix (fun i j : A ↦ h i.1 j.1)
  rw [show L g + (A.card : ℝ)⁻¹ • allOnesMatrix A ℝ = (L f + (A.card : ℝ)⁻¹ •
      allOnesMatrix A ℝ) + L (fun i j ↦ g i j - f i j) by
    ext i j; by_cases hij : i = j <;> simp [L, hij, Finset.sum_sub_distrib] <;> ring]
  exact det_le_det_add_of_posSemidef (posSemidef_weightLapMatrix_add_smul_allOnes
      (fun i j ↦ hf_symm i.1 i.2 j.1 j.2) (fun i j hij ↦ hf_nonneg i.1 i.2 j.1 j.2
        (fun h ↦ hij (Subtype.ext h))) (inv_nonneg.mpr (Nat.cast_nonneg _)))
    (posSemidef_weightLapMatrix (fun i j ↦ by
        dsimp only; rw [hg_symm i.1 i.2 j.1 j.2, hf_symm i.1 i.2 j.1 j.2])
      (fun i j hij ↦ sub_nonneg.mpr (hfg i.1 i.2 j.1 j.2 (fun h ↦ hij (Subtype.ext h)))))

/-- Constant upper bound `symmClusterDet f A ≤ (A.card * c) ^ (A.card - 1)`. -/
theorem symmClusterDet_le_const {α : Type*} [DecidableEq α] {f : α → α → ℝ} {A : Finset α}
    {c : ℝ} (hf_symm : ∀ i ∈ A, ∀ j ∈ A, f i j = f j i)
    (hf_nonneg : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0 ≤ f i j)
    (hfc : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → f i j ≤ c) :
    symmClusterDet f A ≤ ((A.card : ℝ) * c) ^ (A.card - 1) :=
  (symmClusterDet_le_of_le hf_symm (fun _ _ _ _ ↦ rfl) hf_nonneg hfc).trans_eq
    (symmClusterDet_const c A)

/-- Deterministic posterior dominance of `⊥` when `0 ≤ f s t ≤ c` and
`(n * c) / (C₁ * δ * lam) ≤ 1`. -/
theorem bsfMisclusterProb_bot_le_of_kernel_le {n : ℕ} [Nonempty (Fin n)]
    {r : Fin n → ℝ} {f : Fin n → Fin n → ℝ} {C₁ C₂ δ lam c : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hδ : 0 < δ) (hlam : 0 < lam) (hc : 0 ≤ c)
    (hr : ∀ i, C₁ * δ ≤ r i ∧ r i ≤ C₂ * δ) (hf_symm : ∀ s t, f s t = f t s)
    (hf_nonneg : ∀ s t, s ≠ t → 0 ≤ f s t) (hfc : ∀ s t, s ≠ t → f s t ≤ c)
    (hsmall : (n : ℝ) * c / (C₁ * δ * lam) ≤ 1) :
    bsfMisclusterProb r f lam (⊥ : Finpartition (Finset.univ : Finset (Fin n))) ≤
      (n : ℝ) * Real.exp (n : ℝ) * (C₂ / C₁) ^ n * ((n : ℝ) * c / (C₁ * δ * lam)) := by
  have hn : 1 ≤ n := Fin.pos_iff_nonempty.mpr inferInstance
  let botP : Finpartition (Finset.univ : Finset (Fin n)) := ⊥
  have hC₁₂ : C₁ ≤ C₂ := by obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›; nlinarith [(hr i₀).1, (hr i₀).2]
  have hw_bot : (C₁ * δ * lam) ^ n ≤ bsfUnnormWeight r f lam botP := by
    rw [bsfUnnormWeight_def, card_parts_bot, Finpartition.parts_bot, Finset.prod_map]
    simp only [Function.Embedding.coeFn_mk, symmClusterWeight_singleton]
    exact (by rw [mul_pow]; ring : (C₁ * δ * lam) ^ n = lam ^ n * (C₁ * δ) ^ n).le.trans
      (mul_le_mul_of_nonneg_left ((by simp : (C₁ * δ) ^ n = ∏ _i : Fin n, C₁ * δ).trans_le
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ (hr i).1)) (by positivity))
  have hw_bot_pos : 0 < bsfUnnormWeight r f lam botP := lt_of_lt_of_le (by positivity) hw_bot
  have hsum_le := bsfMisclusterProb_le_sum_ratio hlam.le
    (fun i ↦ (mul_pos hC₁ hδ).le.trans (hr i).1) hf_symm hf_nonneg hw_bot_pos
  rw [sum_erase_eq_sum_Icc_filter hn botP] at hsum_le
  let q : ℝ := (n : ℝ) * c / (C₁ * δ * lam); let M : ℝ := Real.exp (n : ℝ) * (C₂ / C₁) ^ n * q
  refine hsum_le.trans ((Finset.sum_le_card_nsmul _ _ M fun K hK_mem ↦ ?_).trans_eq
    (by rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel_right]; dsimp only [M, q]; ring))
  obtain ⟨_, hKn⟩ := Finset.mem_Icc.mp hK_mem; by_cases hKeq : K = n
  · subst hKeq; rw [Finset.filter_eq_empty_iff.mpr fun P hP hPK ↦ (Finset.mem_erase.mp hP).1
      (eq_bot_of_card_parts_eq hPK), Finset.sum_empty]; dsimp only [M, q]; positivity
  refine (sum_filter_card_parts_factorial_ratio_mul_le botP K (M := (C₂ / C₁) ^ n * q)
      (by dsimp only [q]; positivity) fun P hP ↦ ?_).trans ?_
  · have hPK : P.parts.card = K := (Finset.mem_filter.mp hP).2
    have hsum_sub : ∑ A ∈ P.parts, (A.card - 1) = n - K := by
      have hadd : ∑ A ∈ P.parts, (A.card - 1) + ∑ _A ∈ P.parts, 1 = n := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun A hA ↦
          Nat.sub_add_cancel (P.nonempty_of_mem_parts hA).card_pos,
          P.sum_card_parts, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_const, smul_eq_mul, mul_one, hPK] at hadd; omega
    have hwP : bsfUnnormWeight r f lam P ≤ (C₂ * δ * lam) ^ K * ((n : ℝ) * c) ^ (n - K) := by
      have hprod := (Finset.prod_le_prod₀ (g := fun A ↦ (C₂ * δ) * ((n : ℝ) * c) ^ (A.card - 1))
        (fun A _ ↦ symmClusterWeight_nonneg (fun i _ ↦ (mul_pos hC₁ hδ).le.trans (hr i).1)
          (symmClusterDet_nonneg hf_symm hf_nonneg A)) fun A hA ↦ by
          have hAne := P.nonempty_of_mem_parts hA; rw [symmClusterWeight_of_nonempty _ _ hAne]
          exact mul_le_mul ((div_le_iff₀ (Nat.cast_pos.mpr hAne.card_pos)).mpr
            ((Finset.sum_le_sum fun i _ ↦ (hr i).2).trans_eq
              (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])))
            ((symmClusterDet_le_const (A := A) (fun i _ j _ ↦ hf_symm i j)
              (fun i _ j _ ↦ hf_nonneg i j) (fun i _ j _ ↦ hfc i j)).trans
              (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
                (by simpa [Finset.card_univ] using Finset.card_le_univ A)) hc) _))
            (symmClusterDet_nonneg hf_symm hf_nonneg A) (by positivity)).trans_eq
        (by rw [Finset.prod_mul_distrib, Finset.prod_const, hPK,
          Finset.prod_pow_eq_pow_sum, hsum_sub])
      rw [bsfUnnormWeight_def, hPK]
      exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by rw [mul_pow]; ring)
    refine (((div_le_div_of_nonneg_right hwP hw_bot_pos.le).trans (div_le_div_of_nonneg_left
        (by positivity) (by positivity) hw_bot)).trans_eq (by
      rw [show (C₁ * δ * lam) ^ n = (C₁ * δ * lam) ^ K * (C₁ * δ * lam) ^ (n - K) by
        rw [← pow_add, Nat.add_sub_cancel' hKn]]
      dsimp only [q]; rw [div_pow, div_pow]; field_simp [hC₁.ne', hδ.ne', hlam.ne']; ring)).trans
      (mul_le_mul (pow_le_pow_right₀ ((one_le_div hC₁).mpr hC₁₂) hKn)
        (pow_le_self_of_le_one (by dsimp only [q]; positivity) hsmall (by omega))
        (by positivity) (by positivity))
  · rw [card_parts_bot]; exact (mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.cast_le.mpr hKn) n) (Nat.cast_nonneg _)).trans
      (pow_div_factorial_le_exp (Nat.cast_nonneg n) n))
      (by dsimp only [q]; positivity)).trans_eq (by dsimp only [M, q]; ring)

private lemma one_sub_bsfMisclusterProb_bot_le_of_ne {n : ℕ} [Nonempty (Fin n)]
    {r : Fin n → ℝ} {f : Fin n → Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) (hr : ∀ i, 0 < r i)
    (hf_symm : ∀ s t, f s t = f t s) (hf_nonneg : ∀ s t, s ≠ t → 0 ≤ f s t)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))}
    (hne : P₀ ≠ (⊥ : Finpartition (Finset.univ : Finset (Fin n)))) :
    1 - bsfMisclusterProb r f lam (⊥ : Finpartition (Finset.univ : Finset (Fin n))) ≤
      bsfMisclusterProb r f lam P₀ := by
  rw [bsfPosterior_compl_eq_one_sub (bsfTotalWeightLabeled_pos hlam hr hf_symm hf_nonneg).ne' P₀]
  have hle : bsfPosterior r f lam P₀ ≤ bsfMisclusterProb r f lam ⊥ := by
    rw [bsfMisclusterProb_def]; exact Finset.single_le_sum (fun P _ ↦ bsfPosterior_nonneg
      hlam.le (fun i ↦ (hr i).le) hf_symm hf_nonneg P)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ P₀⟩)
  linarith

end DeterministicKernelAPI

/-! ### 3. Shared Gaussian & Consistency Helpers -/
section SharedHelpers

private def mod2Z (n : ℕ) (i : Fin n) : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩

private lemma largestEigenvalue_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Matrix.largestEigenvalue (Matrix.isHermitian_one (n := ι) (α := ℝ)) ≤ 1 :=
  largestEigenvalue_le_of_dotProduct_le _ fun x ↦ by
    rw [Matrix.one_mulVec, one_mul, EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

private lemma satisfiesAssump1_one (𝒴 : ℕ → Type*) :
    SatisfiesAssump1 (fun (n : ℕ) (_ : 𝒴 n) ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) :=
  (satisfiesAssump1_iff _ _).mpr ⟨1, zero_lt_one, 1, zero_lt_one,
    Filter.Eventually.of_forall fun _ _ ↦ by norm_num⟩

private lemma oraclePartition_mod2_card_le_two (n : ℕ) :
    (oraclePartition (fun i ↦ i % 2) n).parts.card ≤ 2 := by
  rw [← oracleClusterCount_def, oracleClusterCount_eq_card_image]
  refine (Finset.card_le_card ((Finset.image_subset_iff (t := ({0, 1} : Finset ℕ))).mpr
    fun i _ ↦ ?_)).trans (by decide)
  have := Nat.mod_lt i.1 (by decide : 0 < 2)
  simp only [Finset.mem_insert, Finset.mem_singleton]; omega

private lemma sameCluster_oracle_mod2 (n : ℕ) (s t : Fin n) :
    sameClusterPartition (oraclePartition (fun i ↦ i % 2) n) s t ↔ mod2Z n s = mod2Z n t := by
  rw [sameClusterPartition_oraclePartition_iff]; simp [mod2Z, Fin.ext_iff]

private lemma satisfiesAssump2_of_bounded {K₀ : ℕ → ℕ} (M : ℝ)
    (hM : ∀ᶠ n in Filter.atTop, (K₀ n : ℝ) ≤ M) : SatisfiesAssump2 K₀ := by
  rw [satisfiesAssump2_iff, littleO_iff]
  have hlim : Filter.Tendsto (fun n : ℕ ↦ M / Real.sqrt n) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def] using (tendsto_const_nhds (x := M)).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _)
    (Real.sqrt_nonneg _)) (hM.mono fun _ hn ↦ div_le_div_of_nonneg_right hn (Real.sqrt_nonneg _))
    hlim

private lemma satisfiesAssump2_oracle_mod2 :
    SatisfiesAssump2 (fun n ↦ (oraclePartition (fun i ↦ i % 2) n).parts.card) :=
  satisfiesAssump2_of_bounded 2 (Filter.Eventually.of_forall fun n ↦ by
    exact_mod_cast oraclePartition_mod2_card_le_two n)

private lemma tendsto_const_mul_inv (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ c * (n : ℝ)⁻¹) Filter.atTop (nhds 0) := by
  simpa only [mul_zero, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c

private lemma littleO_ite_zero {f g : ℕ → ℝ} (P : ℕ → Prop) [∀ n, Decidable (P n)]
    (h : LittleO f g) : LittleO (fun n ↦ if P n then f n else 0) g :=
  h.of_eventually_abs_le (Filter.Eventually.of_forall fun _ ↦ by
    split_ifs <;> first | exact le_rfl | (rw [abs_zero]; exact abs_nonneg _))

private lemma dist_zero_basis0 {p : ℕ} (hp : 0 < p) {d : ℝ} (hd : 0 ≤ d) (k ℓ : Fin 2)
    (hne : k ≠ ℓ) : d ≤ ‖(if k = 0 then (0 : EuclideanSpace ℝ (Fin p))
        else WithLp.toLp 2 (fun j : Fin p ↦ if j.1 = 0 then d else 0)) -
      (if ℓ = 0 then 0 else WithLp.toLp 2 (fun j : Fin p ↦ if j.1 = 0 then d else 0))‖ := by
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (fun j : Fin p ↦ if j.1 = 0 then d else 0)
  have hv : ‖v‖ = d := by
    have hsq : ‖v‖ ^ 2 = d ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, ← Finset.add_sum_erase Finset.univ _
        (Finset.mem_univ (⟨0, hp⟩ : Fin p)), Finset.sum_eq_zero fun j hj ↦ by
          simp [v, show j.1 ≠ 0 from fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)]]
      simp [v]
    have := norm_nonneg v; nlinarith
  fin_cases k <;> fin_cases ℓ <;> first
    | exact absurd rfl hne
    | (change d ≤ ‖(0 : EuclideanSpace ℝ (Fin p)) - v‖; rw [zero_sub, norm_neg, hv])
    | (change d ≤ ‖v - (0 : EuclideanSpace ℝ (Fin p))‖; rw [sub_zero, hv])

private lemma mod2_if_eq {α : Type*} {n : ℕ} (a b : α) (i : Fin n) :
    (if mod2Z n i = 0 then a else b) = if i.1 % 2 = 0 then a else b := by
  simp only [mod2Z, Fin.ext_iff, Fin.val_zero]

private lemma littleO_exp_neg_div_inv_sq {f g : ℕ → ℝ} (hg : ∀ᶠ n in Filter.atTop, 0 < g n)
    (hfg : ∀ᶠ n : ℕ in Filter.atTop, 3 * g n * Real.log n ≤ f n) :
    LittleO (fun n ↦ Real.exp (-f n / g n)) (fun n ↦ 1 / (n : ℝ) ^ 2) := by
  rw [littleO_iff]; refine ((squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun _ ↦ (one_div _).symm) :
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.exp (-f n / g n)) atTop (nhds 0))).congr'
    ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ by
      dsimp only; field_simp [(Nat.cast_pos.mpr hn).ne'])
  filter_upwards [Filter.eventually_ge_atTop 1, hg, hfg] with n hn hgn hle
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow3 : Real.exp (-f n / g n) ≤ 1 / (n : ℝ) ^ 3 := (Real.exp_le_exp.mpr
    ((div_le_iff₀ hgn).mpr (by linarith) : -f n / g n ≤ -3 * Real.log (n : ℝ))).trans_eq <| by
      rw [show (-3 : ℝ) * Real.log n = -(((3 : ℕ) : ℝ) * Real.log n) by norm_num,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hnp, one_div]
  exact (mul_le_mul_of_nonneg_left hpow3 (sq_nonneg _)).trans_eq (by field_simp [hnp.ne'])

private lemma littleO_max_log_mul_const (k : ℕ) {c : ℝ} (hc : 0 < c) :
    LittleO (fun n : ℕ ↦ max (k : ℝ) (Real.log n)) (fun n : ℕ ↦ (n : ℝ) * c) := by
  have hk_ev : ∀ᶠ n : ℕ in Filter.atTop, (k : ℝ) ≤ Real.log (n : ℝ) :=
    Filter.eventually_atTop.mpr ⟨Nat.ceil (Real.exp k) + 1, fun n hn ↦ by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _)
        ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp k) ≤ n)))⟩
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (c * Real.sqrt n)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def] using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)
  rw [littleO_iff]; refine squeeze_zero' ((Filter.eventually_ge_atTop 1).mono fun _ _ ↦
      div_nonneg (le_trans (Nat.cast_nonneg k) (le_max_left _ _)) (by positivity)) ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1, hk_ev] with n hn hkn
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnp
  have hlog : Real.log (n : ℝ) ≤ 2 * Real.sqrt n := by
    have h1 := (Real.log_le_sub_one_of_pos hsq).trans (by linarith : Real.sqrt n - 1 ≤ Real.sqrt n)
    have h2 : Real.log n = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt n) := by
      rw [← Real.log_pow, Real.sq_sqrt hnp.le]
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at h2; linarith
  rw [max_eq_right hkn]; exact (div_le_div_of_nonneg_right hlog (by positivity)).trans_eq <| by
    nth_rw 2 [(Real.mul_self_sqrt hnp.le).symm]; field_simp [hc.ne', hsq.ne']

private lemma isClusteringConsistent_gaussianBSF_of_tendsto {𝒴 : ℕ → Type*}
    [∀ n, MeasurableSpace (𝒴 n)] {μ : ∀ n, Measure (Fin n → 𝒴 n)}
    [∀ n, IsProbabilityMeasure (μ n)] {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}
    {r : ∀ n, 𝒴 n → ℝ} {d : ∀ n, 𝒴 n → 𝒴 n → ℝ} {δ lam ζ σ : ℕ → ℝ}
    (hAssump1 : SatisfiesAssump1 r δ) (hr_meas : ∀ n, Measurable (r n))
    (hd_symm : ∀ n x y, d n x y = d n y x) (hd_meas : ∀ n, Measurable (Function.uncurry (d n)))
    (hpos : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < ζ n ∧ 0 < σ n)
    (htend : Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) (d n) (y s) (y t)) (lam n) (P₀ n) ∂(μ n))
      Filter.atTop (nhds 0)) :
    IsClusteringConsistent μ (fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (ζ n) (σ n) (d n) (y s) (y t)) (lam n) (P₀ n)) := by
  obtain ⟨C₁, hC₁, _, _, hr_ev⟩ := (satisfiesAssump1_iff r δ).mp hAssump1
  refine isClusteringConsistent_of_expectation_tendsto_zero μ _ (fun n ↦ bsf_comp_measurable
    (hr_meas n) (measurable_uncurry_gaussianBSFKernel (ζ n) (σ n) (hd_meas n)) (lam n) (P₀ n))
    ?_ htend
  filter_upwards [Filter.eventually_ge_atTop 1, hpos, hr_ev] with n hn ⟨hδ, hlam, hζ, _⟩ hr y
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact bsf_comp_mem_Icc hC₁ hδ hlam (fun x ↦ (hr x).1) (fun x₁ x₂ ↦ gaussianBSFKernel_symm _ _
    (hd_symm n) x₁ x₂) (fun x₁ x₂ ↦ (gaussianBSFKernel_pos hζ _ _ x₁ x₂).le) (P₀ n) y

end SharedHelpers

/-! ### 4. Erratum 2 Disproof (Literal Theorem 4.2) -/
section Erratum2Disproof

private noncomputable def err2P (n : ℕ) : ℕ := 6 * (n + 1)
private def err2P0 (n : ℕ) := oraclePartition (fun i ↦ i % 2) n
private noncomputable def err2Mu (n : ℕ) (k : Fin 2) : EuclideanSpace ℝ (Fin (err2P n)) :=
  if k = 0 then 0 else WithLp.toLp 2 (fun j : Fin (err2P n) ↦ if j.1 = 0 then (n : ℝ) ^ 2 else 0)
private noncomputable def err2Sigma (n : ℕ) : ℝ := (n : ℝ) + 1
private noncomputable def err2Lam (n : ℕ) : ℝ := (4 : ℝ)⁻¹ ^ n * (err2Sigma n)⁻¹ ^ (err2P n)
private noncomputable def err2Meas (n : ℕ) : Measure (Fin n → EuclideanSpace ℝ (Fin (err2P n))) :=
  Measure.pi fun i : Fin n ↦ multivariateGaussian (err2Mu n (mod2Z n i)) 1
private noncomputable def err2Prob (n : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin (err2P n))) : ℝ :=
  bsfMisclusterProb (fun _ ↦ (1 : ℝ)) (fun s t ↦ gaussianBSFKernel
    (gaussianDensityConst (err2P n) (err2Sigma n)) (err2Sigma n) dist (y s) (y t))
    (err2Lam n) (err2P0 n)

private lemma err2_card_parts_eq_two {n : ℕ} (hn : 2 ≤ n) : (err2P0 n).parts.card = 2 := by
  rw [err2P0, ← oracleClusterCount_def, oracleClusterCount_eq_card_image,
    show Finset.univ.image (fun i : Fin n ↦ i.1 % 2) = ({0, 1} : Finset ℕ) by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by have := Nat.mod_lt i.1 (by decide : 0 < 2); omega,
        fun hx ↦ by rcases hx with rfl | rfl; exacts [⟨⟨0, by omega⟩, Nat.zero_mod 2⟩,
          ⟨⟨1, by omega⟩, rfl⟩]⟩]
  decide

private lemma err2_mem_Icc (n : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin (err2P n))) :
    err2Prob n y ∈ Set.Icc 0 1 := by
  have hσ : 0 < err2Sigma n := by dsimp only [err2Sigma]; positivity
  have hlam : 0 < err2Lam n := by dsimp only [err2Lam]; positivity
  cases isEmpty_or_nonempty (Fin n) with
  | inl _ =>
    have hp0 : ∀ P : Finpartition (Finset.univ : Finset (Fin n)), P.parts = ∅ := fun P ↦
      Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦
        let ⟨i, _⟩ := P.nonempty_of_mem_parts hA; isEmptyElim i
    dsimp only [err2Prob]; rw [bsfMisclusterProb_def, Finset.sum_eq_zero fun P hP ↦
      absurd (Finpartition.ext ((hp0 P).trans (hp0 _).symm)) (Finset.mem_erase.mp hP).1]; norm_num
  | inr _ =>
    dsimp only [err2Prob]; exact bsf_comp_mem_Icc (r := fun _ ↦ (1 : ℝ))
      (k := fun x₁ x₂ ↦ gaussianBSFKernel (gaussianDensityConst (err2P n) (err2Sigma n))
        (err2Sigma n) dist x₁ x₂) zero_lt_one zero_lt_one hlam (fun _ ↦ by norm_num)
      (fun _ _ ↦ gaussianBSFKernel_symm _ _ dist_comm _ _)
      (fun _ _ ↦ (gaussianBSFKernel_pos (gaussianDensityConst_pos hσ) _ _ _ _).le) _ y

private lemma err2_tendsto_one_aux :
    Filter.Tendsto (fun n ↦ ∫ y, err2Prob n y ∂(err2Meas n)) Filter.atTop (nhds 1) := by
  let q : ℝ := Real.exp 1 / 54; let U : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2 * q ^ n
  have hq_lt1 : q < 1 := by have := Real.exp_one_lt_d9; dsimp only [q]; linarith
  have hlim : Filter.Tendsto (fun n ↦ 1 - U n) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_pow_mul_geom 2 (by positivity) hq_lt1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn3
    have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hprob : IsProbabilityMeasure (err2Meas n) := by dsimp only [err2Meas]; infer_instance
    have hσ : 0 < err2Sigma n := by dsimp only [err2Sigma]; positivity
    have hlam : 0 < err2Lam n := by dsimp only [err2Lam]; positivity
    have hc_nn := gaussianDensityConst_nonneg (p := err2P n) hσ.le
    have hne_bot : err2P0 n ≠ (⊥ : Finpartition (Finset.univ : Finset (Fin n))) := fun h ↦ by
      have h2 := err2_card_parts_eq_two (by omega : 2 ≤ n); rw [h, card_parts_bot] at h2; omega
    have hc_div : gaussianDensityConst (err2P n) (err2Sigma n) / (1 * 1 * err2Lam n) ≤
        (1 / 54 : ℝ) ^ n := by
      have hpi : (216 : ℝ) ^ n ≤ (2 * Real.pi) ^ (3 * (n + 1)) :=
        (pow_le_pow_right₀ (by norm_num) n.le_succ).trans ((pow_le_pow_left₀ (by norm_num)
          (by have := Real.pi_gt_three
              exact (show (216 : ℝ) = 6 ^ 3 by norm_num).le.trans
                (pow_le_pow_left₀ (by norm_num) (by linarith) 3) :
            (216 : ℝ) ≤ (2 * Real.pi) ^ 3)
          (n + 1)).trans_eq (by rw [← pow_mul, mul_comm 3 (n + 1)]))
      rw [gaussianDensityConst_apply, err2Lam, mul_pow, show (Real.sqrt (2 * Real.pi)) ^ err2P n =
          (2 * Real.pi) ^ (3 * (n + 1)) by rw [show err2P n = 2 * (3 * (n + 1)) by
            dsimp only [err2P]; ring, pow_mul, Real.sq_sqrt (by positivity)],
        one_mul, one_mul, div_eq_mul_inv, mul_inv, mul_inv, inv_pow, inv_pow, inv_inv, inv_inv,
        mul_assoc, mul_left_comm ((err2Sigma n ^ err2P n)⁻¹),
        inv_mul_cancel₀ (pow_pos hσ (err2P n)).ne', mul_one, mul_comm]
      exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpi) (by positivity)).trans_eq
        (by rw [← inv_pow, ← mul_pow]; congr 1; norm_num)
    have hsmall : (n : ℝ) * gaussianDensityConst (err2P n) (err2Sigma n) / (1 * 1 * err2Lam n) ≤
        1 := by
      rw [mul_div_assoc]; refine (mul_le_mul_of_nonneg_left hc_div n.cast_nonneg).trans ?_
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 54)).le
    refine (by rw [integral_const, probReal_univ, one_smul] : 1 - U n =
      ∫ _y, (1 - U n) ∂(err2Meas n)).trans_le (integral_mono (integrable_const _)
      (Integrable.of_bound (bsf_comp_measurable measurable_const
        (measurable_uncurry_gaussianBSFKernel _ _ continuous_dist.measurable) _
        _).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (err2_mem_Icc n y).1]; exact (err2_mem_Icc n y).2))
      fun y ↦ ?_)
    let f : Fin n → Fin n → ℝ := fun s t ↦ gaussianBSFKernel
      (gaussianDensityConst (err2P n) (err2Sigma n)) (err2Sigma n) dist (y s) (y t)
    have hf_s : ∀ s t, f s t = f t s := fun _ _ ↦ gaussianBSFKernel_symm _ _ dist_comm _ _
    have hf_nn : ∀ s t, s ≠ t → 0 ≤ f s t := fun _ _ _ ↦
      (gaussianBSFKernel_pos (gaussianDensityConst_pos (p := err2P n) hσ) _ _ _ _).le
    have hbot := bsfMisclusterProb_bot_le_of_kernel_le (n := n) (r := fun _ ↦ (1 : ℝ)) (f := f)
      zero_lt_one zero_lt_one zero_lt_one hlam hc_nn (fun _ ↦ by norm_num) hf_s hf_nn
      (fun _ _ _ ↦ by dsimp only [f]; rw [gaussianBSFKernel_apply]; exact (mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity))) hc_nn).trans_eq (mul_one _)) hsmall
    have hU_ge : (n : ℝ) * Real.exp (n : ℝ) * (1 / 1 : ℝ) ^ n * ((n : ℝ) *
        gaussianDensityConst (err2P n) (err2Sigma n) / (1 * 1 * err2Lam n)) ≤ U n := by
      rw [div_self one_ne_zero, one_pow, mul_one, mul_div_assoc]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_div n.cast_nonneg)
        (by positivity)).trans_eq ?_
      dsimp only [U, q]
      rw [show Real.exp (n : ℝ) = (Real.exp 1) ^ n by rw [← Real.exp_nat_mul]; simp,
        div_pow, div_pow, one_pow]; ring
    have hsub := one_sub_bsfMisclusterProb_bot_le_of_ne (n := n) (r := fun _ ↦ (1 : ℝ)) (f := f)
      hlam (fun _ ↦ zero_lt_one) hf_s hf_nn hne_bot
    dsimp only [err2Prob]; linarith
  · filter_upwards with n
    have hprob : IsProbabilityMeasure (err2Meas n) := by dsimp only [err2Meas]; infer_instance
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun y ↦ (err2_mem_Icc n y).1)
      (integrable_const _) (Filter.Eventually.of_forall fun y ↦ (err2_mem_Icc n y).2)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])

/-- Concrete counterexample for the unscaled Gaussian-BSF threshold `ρ_lit n = (δ n * lam n *
σ n ^ p n)⁻¹`: on an explicit two-cluster isotropic Gaussian mixture, the expected posterior
misclustering probability converges to `1` (`≠ 0`). -/
theorem erratum2_literal_counterexample_tendsto_one :
    Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun _ ↦ (1 : ℝ))
      (fun s t ↦ gaussianBSFKernel (gaussianDensityConst (6 * (n + 1)) ((n : ℝ) + 1))
        ((n : ℝ) + 1) dist (y s) (y t))
      ((4 : ℝ)⁻¹ ^ n * ((n : ℝ) + 1)⁻¹ ^ (6 * (n + 1))) (oraclePartition (fun i ↦ i % 2) n)
      ∂(Measure.pi fun i : Fin n ↦ multivariateGaussian
        (if i.1 % 2 = 0 then (0 : EuclideanSpace ℝ (Fin (6 * (n + 1)))) else
          WithLp.toLp 2 (fun j : Fin (6 * (n + 1)) ↦ if j.1 = 0 then (n : ℝ) ^ 2 else 0))
        (1 : Matrix (Fin (6 * (n + 1))) (Fin (6 * (n + 1))) ℝ))) Filter.atTop (nhds 1) :=
  err2_tendsto_one_aux.congr fun n ↦ by
    dsimp only [err2Meas, err2Prob, err2Mu]; simp_rw [mod2_if_eq]; rfl

private lemma err2_hypotheses_hold (hp_ne : ∀ n, Nonempty (Fin (err2P n))) :
    (∀ n s t, sameClusterPartition (err2P0 n) s t ↔ mod2Z n s = mod2Z n t) ∧
    (∀ᶠ n in Filter.atTop, (err2P0 n).parts.card = 2) ∧
    (∀ n (_k : Fin 2), (1 : Matrix (Fin (err2P n)) (Fin (err2P n)) ℝ).PosDef) ∧
    (∀ n (_k : Fin 2),
      Matrix.largestEigenvalue (Matrix.isHermitian_one (n := Fin (err2P n)) (α := ℝ)) ≤ 1) ∧
    (∀ᶠ (n : ℕ) in Filter.atTop, 0 < ((n : ℝ) ^ 2)) ∧
    (∀ (n : ℕ) (k ℓ : Fin 2), k ≠ ℓ → (n : ℝ) ^ 2 ≤ ‖err2Mu n k - err2Mu n ℓ‖) ∧
    SatisfiesAssump1 (fun n (_ : EuclideanSpace ℝ (Fin (err2P n))) ↦ (1 : ℝ)) (fun _ ↦ 1) ∧
    SatisfiesAssump2 (fun n ↦ (err2P0 n).parts.card) ∧
    (∀ᶠ n in Filter.atTop, (0 : ℝ) < 1 ∧ 0 < err2Lam n ∧ 0 < err2Sigma n) ∧
    (∃ ι > 0, AsympLe (fun n ↦ (((err2P0 n).parts.card : ℝ) + 1 + ι) ^ n)
      (fun n ↦ (1 * err2Lam n * (err2Sigma n) ^ (err2P n))⁻¹)) ∧
    LittleO (fun n ↦ (err2Sigma n) ^ 2 * Real.log (1 * err2Lam n * (err2Sigma n) ^ (err2P n))⁻¹)
      (fun n ↦ ((n : ℝ) ^ 2) ^ 2) ∧
    LittleO (fun n ↦ (1 : ℝ) * max (err2P n : ℝ) (Real.log n)) (fun n ↦ (err2Sigma n) ^ 2 *
      Real.log (1 * err2Lam n * (err2Sigma n) ^ (err2P n))⁻¹) := by
  have hK_eq : ∀ᶠ n in Filter.atTop, (err2P0 n).parts.card = 2 :=
    (Filter.eventually_ge_atTop 2).mono fun _ hn ↦ err2_card_parts_eq_two hn
  have hρ_eq : ∀ n, (1 * err2Lam n * (err2Sigma n) ^ (err2P n))⁻¹ = (4 : ℝ) ^ n := fun n ↦ by
    have hσ : 0 < err2Sigma n := by dsimp only [err2Sigma]; positivity
    dsimp only [err2Lam]
    rw [one_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ hσ.ne', one_pow, mul_one, inv_pow, inv_inv]
  refine ⟨sameCluster_oracle_mod2, hK_eq, fun _ _ ↦ Matrix.PosDef.one,
    fun _ _ ↦ largestEigenvalue_one_le, (Filter.eventually_ge_atTop 1).mono fun n hn ↦
      pow_pos (Nat.cast_pos.mpr hn) 2,
    fun n ↦ dist_zero_basis0 (by dsimp only [err2P]; omega) (sq_nonneg (n : ℝ)),
    satisfiesAssump1_one _, satisfiesAssump2_oracle_mod2, Filter.Eventually.of_forall fun _ ↦
      ⟨zero_lt_one, by dsimp only [err2Lam, err2Sigma]; positivity,
        by dsimp only [err2Sigma]; positivity⟩,
    ⟨1 / 2, by norm_num, 1, zero_lt_one, hK_eq.mono fun n hc ↦ by
      dsimp only; rw [hρ_eq, hc, one_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) n⟩,
    ?_, ?_⟩
  · rw [littleO_iff]; refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by
      rw [hρ_eq, Real.log_pow]; positivity) ?_ (tendsto_const_mul_inv (4 * Real.log 4))
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [hρ_eq, Real.log_pow]; have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1 : ((n : ℝ) + 1) ^ 2 ≤ (2 * n) ^ 2 := pow_le_pow_left₀ (by positivity)
      (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith) 2
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn1 (by positivity))
      (by positivity)).trans_eq (by field_simp [hnp.ne']; ring)
  · rw [littleO_iff]; refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by
      rw [hρ_eq, Real.log_pow]; have := le_trans (Nat.cast_nonneg (err2P n))
        (le_max_left _ (Real.log n)); have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      positivity) ?_ (tendsto_const_mul_inv (6 / Real.log 4))
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hσ : 0 < err2Sigma n := by dsimp only [err2Sigma]; positivity
    rw [hρ_eq, Real.log_pow, one_mul, max_eq_left ((Real.log_le_sub_one_of_pos hnp).trans
        (by dsimp only [err2P]; push_cast; linarith) : Real.log (n : ℝ) ≤ err2P n),
      show (err2P n : ℝ) = 6 * err2Sigma n by dsimp only [err2P, err2Sigma]; push_cast; ring]
    exact (by field_simp [hσ.ne', hnp.ne', hlog4.ne'] : 6 * err2Sigma n / ((err2Sigma n) ^ 2 *
      ((n : ℝ) * Real.log 4)) = (6 / Real.log 4) * (err2Sigma n)⁻¹ * (n : ℝ)⁻¹).trans_le
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀
        (by dsimp only [err2Sigma]; linarith)) (div_nonneg (by norm_num) hlog4.le))
        (by positivity)).trans_eq (by rw [mul_one]))

/-- Disproof (expectation form) of the unscaled Gaussian-BSF clustering consistency claim using
`ρ_lit n = (δ n * lam n * σ n ^ p n)⁻¹` under all standing and local hypotheses. -/
theorem thm_GMM_consistency_gen_literal_disproof :
    ¬ (∀ (p K : ℕ → ℕ) [∀ n, Nonempty (Fin (p n))]
      (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))) (z : ∀ n, Fin n → Fin (K n)),
      (∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t) →
      (∀ᶠ n in Filter.atTop, (P₀ n).parts.card = K n) →
      ∀ (μ_cl : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin (p n)))
        (S_cl : ∀ n, Fin (K n) → Matrix (Fin (p n)) (Fin (p n)) ℝ), (∀ n k, (S_cl n k).PosDef) →
      ∀ (Λ_max D_min : ℕ → ℝ), (∀ᶠ n in Filter.atTop, 0 < Λ_max n) →
      ∀ (hS : ∀ n k, (S_cl n k).PosSemidef),
      (∀ n k, Matrix.largestEigenvalue (hS n k).isHermitian ≤ Λ_max n) →
      (∀ᶠ n in Filter.atTop, 0 < D_min n) → (∀ n k ℓ, k ≠ ℓ → D_min n ≤ ‖μ_cl n k - μ_cl n ℓ‖) →
      ∀ (r : ∀ n, EuclideanSpace ℝ (Fin (p n)) → ℝ) (δ lam σ : ℕ → ℝ), SatisfiesAssump1 r δ →
      (∀ n, Measurable (r n)) → SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card) →
      (∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < σ n) →
      (∃ ι > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι) ^ n)
        (fun n ↦ (δ n * lam n * (σ n) ^ (p n))⁻¹)) →
      LittleO (fun n ↦ (σ n) ^ 2 * Real.log (δ n * lam n * (σ n) ^ (p n))⁻¹)
        (fun n ↦ (D_min n) ^ 2) →
      LittleO (fun n ↦ Λ_max n * max (p n : ℝ) (Real.log n))
        (fun n ↦ (σ n) ^ 2 * Real.log (δ n * lam n * (σ n) ^ (p n))⁻¹) →
      Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
        (fun s t ↦ gaussianBSFKernel (gaussianDensityConst (p n) (σ n)) (σ n) dist (y s) (y t))
        (lam n) (P₀ n) ∂(Measure.pi fun i : Fin n ↦
          multivariateGaussian (μ_cl n (z n i)) (S_cl n (z n i)))) Filter.atTop (nhds 0)) := by
  intro hlit
  have hp_ne : ∀ n, Nonempty (Fin (err2P n)) := fun n ↦ ⟨⟨0, by dsimp only [err2P]; omega⟩⟩
  obtain ⟨hz, hK, hS, hΛ, hDp, hDb, hA1, hA2, hpos, hii, hiii, hiv⟩ := err2_hypotheses_hold hp_ne
  exact absurd (tendsto_nhds_unique (@hlit err2P (fun _ ↦ 2) hp_ne err2P0 mod2Z hz hK err2Mu
    (fun _ _ ↦ 1) hS (fun _ ↦ 1) (fun n ↦ (n : ℝ) ^ 2) (Filter.Eventually.of_forall fun _ ↦
      zero_lt_one) (fun n k ↦ (hS n k).posSemidef) hΛ hDp hDb (fun _ _ ↦ 1) (fun _ ↦ 1)
    err2Lam err2Sigma hA1 (fun _ ↦ measurable_const) hA2 hpos hii hiii hiv)
    err2_tendsto_one_aux) (by norm_num)

/-- Disproof (`IsClusteringConsistent` form) of the unscaled Gaussian-BSF clustering consistency
claim using `ρ_lit n = (δ n * lam n * σ n ^ p n)⁻¹`. -/
theorem thm_GMM_consistency_gen_literal_not_consistent :
    ¬ (∀ (p K : ℕ → ℕ) [∀ n, Nonempty (Fin (p n))]
      (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))) (z : ∀ n, Fin n → Fin (K n)),
      (∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t) →
      (∀ᶠ n in Filter.atTop, (P₀ n).parts.card = K n) →
      ∀ (μ_cl : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin (p n)))
        (S_cl : ∀ n, Fin (K n) → Matrix (Fin (p n)) (Fin (p n)) ℝ), (∀ n k, (S_cl n k).PosDef) →
      ∀ (Λ_max D_min : ℕ → ℝ), (∀ᶠ n in Filter.atTop, 0 < Λ_max n) →
      ∀ (hS : ∀ n k, (S_cl n k).PosSemidef),
      (∀ n k, Matrix.largestEigenvalue (hS n k).isHermitian ≤ Λ_max n) →
      (∀ᶠ n in Filter.atTop, 0 < D_min n) → (∀ n k ℓ, k ≠ ℓ → D_min n ≤ ‖μ_cl n k - μ_cl n ℓ‖) →
      ∀ (r : ∀ n, EuclideanSpace ℝ (Fin (p n)) → ℝ) (δ lam σ : ℕ → ℝ), SatisfiesAssump1 r δ →
      (∀ n, Measurable (r n)) → SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card) →
      (∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < σ n) →
      (∃ ι > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι) ^ n)
        (fun n ↦ (δ n * lam n * (σ n) ^ (p n))⁻¹)) →
      LittleO (fun n ↦ (σ n) ^ 2 * Real.log (δ n * lam n * (σ n) ^ (p n))⁻¹)
        (fun n ↦ (D_min n) ^ 2) →
      LittleO (fun n ↦ Λ_max n * max (p n : ℝ) (Real.log n))
        (fun n ↦ (σ n) ^ 2 * Real.log (δ n * lam n * (σ n) ^ (p n))⁻¹) →
      IsClusteringConsistent
        (fun n ↦ Measure.pi fun i : Fin n ↦ multivariateGaussian (μ_cl n (z n i)) (S_cl n (z n i)))
        (fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
          (fun s t ↦ gaussianBSFKernel (gaussianDensityConst (p n) (σ n)) (σ n) dist (y s) (y t))
          (lam n) (P₀ n))) := by
  intro hlit
  have hp_ne : ∀ n, Nonempty (Fin (err2P n)) := fun n ↦ ⟨⟨0, by dsimp only [err2P]; omega⟩⟩
  obtain ⟨hz, hK, hS, hΛ, hDp, hDb, hA1, hA2, hpos, hii, hiii, hiv⟩ := err2_hypotheses_hold hp_ne
  exact absurd (tendsto_nhds_unique ((isClusteringConsistent_iff_expectation_tendsto_zero
    (fun n ↦ Measure.pi fun i : Fin n ↦ multivariateGaussian (err2Mu n (mod2Z n i)) 1) err2Prob
    (fun n ↦ bsf_comp_measurable measurable_const (measurable_uncurry_gaussianBSFKernel _ _
      continuous_dist.measurable) _ _) err2_mem_Icc).mp
    (@hlit err2P (fun _ ↦ 2) hp_ne err2P0 mod2Z hz hK err2Mu (fun _ _ ↦ 1) hS (fun _ ↦ 1)
      (fun n ↦ (n : ℝ) ^ 2) (Filter.Eventually.of_forall fun _ ↦ zero_lt_one)
      (fun n k ↦ (hS n k).posSemidef) hΛ hDp hDb (fun _ _ ↦ 1) (fun _ ↦ 1) err2Lam err2Sigma
      hA1 (fun _ ↦ measurable_const) hA2 hpos hii hiii hiv)) err2_tendsto_one_aux) (by norm_num)

end Erratum2Disproof

/-! ### 5. Repaired Theorem 4.2 (`thm:GMM_consistency_gen`) -/
section RepairedTheorem42

private lemma eventually_log_rho_pos {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))}
    {ρ : ℕ → ℝ} (hρ : ∃ ι > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι) ^ n) ρ) :
    ∀ᶠ n in Filter.atTop, 2 ≤ ρ n ∧ 0 < Real.log (ρ n) := by
  obtain ⟨ι, hι, Cρ, hCρ, hρ_ev⟩ := hρ
  have hgeom : ∀ᶠ n : ℕ in Filter.atTop, 2 * Cρ * ((2 + ι)⁻¹) ^ n < 1 := by
    simpa only [pow_zero, one_mul] using eventually_mul_pow_geom_lt 0 (c := 2 * Cρ)
      (q := (2 + ι)⁻¹) (M := 1) (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) zero_lt_one
  filter_upwards [Filter.eventually_ge_atTop 1, hρ_ev, hgeom] with n hn hρn hlt
  have hK₀1 : 1 ≤ (P₀ n).parts.card := Finset.card_pos.mpr ⟨(P₀ n).part ⟨0, by omega⟩,
    (P₀ n).part_mem.mpr (Finset.mem_univ _)⟩
  have h2_le : (2 + ι) ^ n ≤ Cρ * ρ n := (pow_le_pow_left₀ (by positivity)
    (by have : (1 : ℝ) ≤ (P₀ n).parts.card := Nat.one_le_cast.mpr hK₀1; linarith) n).trans hρn
  rw [inv_pow, ← div_eq_mul_inv, div_lt_one (pow_pos (by linarith) n)] at hlt
  have hr2 : 2 ≤ ρ n := by nlinarith
  exact ⟨hr2, lt_of_lt_of_le (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hr2)⟩

/-- Repaired Euclidean Gaussian-BSF clustering consistency theorem (expectation form): with
normalized threshold `ρ n = gaussianDensityConst (p n) (σ n) / (δ n * lam n)` (including
`(√(2π)) ^ p`), conditions `(ii)`, `(iii)` (vacuous when `K₀ = 1`), and `(iv)` imply that the
expected posterior misclustering probability converges to `0`. -/
theorem clustering_consistency_GMM_repaired {p K : ℕ → ℕ} [∀ n, Nonempty (Fin (p n))]
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))} {z : ∀ n, Fin n → Fin (K n)}
    (hz : ∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t)
    {μ_cl : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin (p n))}
    {S_cl : ∀ n, Fin (K n) → Matrix (Fin (p n)) (Fin (p n)) ℝ} (hS : ∀ n k, (S_cl n k).PosSemidef)
    {Λ_max D_min : ℕ → ℝ} (hΛ_pos : ∀ᶠ n in Filter.atTop, 0 < Λ_max n)
    (hΛ_bound : ∀ n k, Matrix.largestEigenvalue (hS n k).isHermitian ≤ Λ_max n)
    (hD_pos : ∀ᶠ n in Filter.atTop, 2 ≤ (P₀ n).parts.card → 0 < D_min n)
    (hD_bound : ∀ n k ℓ, k ≠ ℓ → D_min n ≤ ‖μ_cl n k - μ_cl n ℓ‖)
    {r : ∀ n, EuclideanSpace ℝ (Fin (p n)) → ℝ} {δ lam σ : ℕ → ℝ}
    (hAssump1 : SatisfiesAssump1 r δ) (hr_meas : ∀ n, Measurable (r n))
    (hAssump2 : SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card))
    (hpos : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < σ n)
    (hii : ∃ ι > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι) ^ n)
      (fun n ↦ gaussianDensityConst (p n) (σ n) / (δ n * lam n)))
    (hiii : LittleO (fun n ↦ if 2 ≤ (P₀ n).parts.card then
        (σ n) ^ 2 * Real.log (gaussianDensityConst (p n) (σ n) / (δ n * lam n)) else 0)
      (fun n ↦ (D_min n) ^ 2))
    (hiv : LittleO (fun n ↦ Λ_max n * max (p n : ℝ) (Real.log n))
      (fun n ↦ (σ n) ^ 2 * Real.log (gaussianDensityConst (p n) (σ n) / (δ n * lam n)))) :
    Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
      (fun s t ↦ gaussianBSFKernel (gaussianDensityConst (p n) (σ n)) (σ n) dist (y s) (y t))
      (lam n) (P₀ n) ∂(Measure.pi fun i : Fin n ↦
        multivariateGaussian (μ_cl n (z n i)) (S_cl n (z n i)))) Filter.atTop (nhds 0) := by
  let ζ : ℕ → ℝ := fun n ↦ gaussianDensityConst (p n) (σ n)
  let ρ : ℕ → ℝ := fun n ↦ ζ n / (δ n * lam n)
  let a' : ℕ → ℝ := fun n ↦ 24 * (σ n) ^ 2 * Real.log (ρ n)
  let G : ∀ n, Fin n → Measure (EuclideanSpace ℝ (Fin (p n))) :=
    fun n i ↦ multivariateGaussian (μ_cl n (z n i)) (S_cl n (z n i))
  let μ : ∀ n, Measure (Fin n → EuclideanSpace ℝ (Fin (p n))) := fun n ↦ Measure.pi (G n)
  have hev_prod : ∀ᶠ n in Filter.atTop, 0 < (σ n) ^ 2 * Real.log (ρ n) := by
    filter_upwards [hpos, eventually_log_rho_pos hii] with n ⟨_, _, hσ⟩ ⟨_, hlog⟩
    exact mul_pos (sq_pos_of_pos hσ) hlog
  have hev_iii : ∀ᶠ n in Filter.atTop, 2 ≤ (P₀ n).parts.card →
      (σ n) ^ 2 * Real.log (ρ n) ≤ (1 / 384) * (D_min n) ^ 2 := by
    filter_upwards [(littleO_iff.mp hiii).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 384)), hD_pos] with n h384 hD hK2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hK2 h] at h384
    linarith [(div_lt_iff₀ (sq_pos_of_pos (hD hK2))).mp h384]
  have hp_max : ∀ n, 0 ≤ Λ_max n → (p n : ℝ) * Λ_max n ≤ Λ_max n * max (p n : ℝ) (Real.log n) :=
    fun _ hΛ ↦ (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hΛ)
  have hl_max : ∀ n, 0 ≤ Λ_max n → Λ_max n * Real.log n ≤ Λ_max n * max (p n : ℝ) (Real.log n) :=
    fun _ hΛ ↦ mul_le_mul_of_nonneg_left (le_max_right _ _) hΛ
  have hpBetween : ∃ pB : ℕ → ℝ, (∀ n, 0 ≤ pB n) ∧ LittleO pB (fun n ↦ 1 / (n : ℝ) ^ 2) ∧
      ∀ᶠ n in Filter.atTop, ∀ s t : Fin n, ¬ sameClusterPartition (P₀ n) s t →
        (μ n).real {y | dist (y s) (y t) ^ 2 < a' n} ≤ pB n := by
    have hev_iv := hiv.eventually_le hev_prod (by norm_num : (0 : ℝ) < 1 / 2)
    refine ⟨fun n ↦ if 2 ≤ (P₀ n).parts.card then Real.exp (-(D_min n) ^ 2 / (16 * Λ_max n))
        else 0, fun _ ↦ by dsimp only; split_ifs <;> positivity,
      (littleO_exp_neg_div_inv_sq (f := fun n ↦ if 2 ≤ (P₀ n).parts.card then (D_min n) ^ 2
          else 48 * Λ_max n * max (Real.log n) 0) (g := fun n ↦ 16 * Λ_max n)
        (hΛ_pos.mono fun _ h ↦ by positivity) (by
          filter_upwards [hΛ_pos, hev_iii, hev_iv] with n hΛn h384 h2
          by_cases hK2 : 2 ≤ (P₀ n).parts.card
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hK2 h]
            have := h384 hK2; have := hl_max n hΛn.le; nlinarith
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hK2]
            nlinarith [mul_le_mul_of_nonneg_left (le_max_left (Real.log n) 0) hΛn.le]
          )).of_eventually_abs_le (Filter.Eventually.of_forall fun _ ↦ by
            split_ifs <;> first | exact le_rfl | (rw [abs_zero]; positivity)), ?_⟩
    filter_upwards [hΛ_pos, hD_pos, hev_iii, hev_iv] with n hΛn hDn h384 h2 s t hnot
    have hK2 := two_le_card_parts_of_not_sameCluster hnot
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hK2 h]
    simpa only [dist_eq_norm] using betweenCluster_gaussian_dist_sq_tail_exp (P := μ n) hΛn
      (hS n (z n s)) (hS n (z n t)) (hΛ_bound n (z n s)) (hΛ_bound n (z n t))
      (indepFun_eval_measurePi (G n) fun h ↦ hnot (by subst h; exact sameClusterPartition_refl _ s))
      (hasLaw_eval_measurePi (G n) s) (hasLaw_eval_measurePi (G n) t) (hDn hK2).le
      (hD_bound n (z n s) (z n t) (fun h ↦ hnot ((hz n s t).mpr h)))
      (by dsimp only [a']; linarith [h384 hK2])
      (by have := h384 hK2; have := hp_max n hΛn.le; nlinarith)
  have hpWithin : ∀ η : ℝ, 0 < η → η ≤ 1 / 10 → ∃ pW : ℕ → ℝ, (∀ n, 0 ≤ pW n) ∧
      LittleO pW (fun n ↦ 1 / (n : ℝ) ^ 2) ∧
      ∀ᶠ n in Filter.atTop, ∀ s t : Fin n, sameClusterPartition (P₀ n) s t → s ≠ t →
        (μ n).real {y | 2 * η * (σ n) ^ 2 * Real.log (ζ n / (δ n * lam n)) <
          dist (y s) (y t) ^ 2} ≤ pW n := fun η hη _ ↦ by
    let b' : ℕ → ℝ := fun n ↦ 2 * η * (σ n) ^ 2 * Real.log (ρ n)
    have hev_iv := hiv.eventually_le hev_prod (div_pos hη (by norm_num : (0 : ℝ) < 12))
    refine ⟨fun n ↦ Real.exp (-b' n / (8 * Λ_max n)), fun _ ↦ (Real.exp_pos _).le,
      littleO_exp_neg_div_inv_sq (hΛ_pos.mono fun _ h ↦ by positivity) (by
        filter_upwards [hΛ_pos, hev_iv] with n hΛn h_iv
        have := hl_max n hΛn.le; dsimp only [b']; nlinarith), ?_⟩
    filter_upwards [hΛ_pos, hev_iv] with n hΛn h_iv s t hsc hst
    have hY₂ : HasLaw (fun y : Fin n → EuclideanSpace ℝ (Fin (p n)) ↦ y t)
        (multivariateGaussian (μ_cl n (z n s)) (S_cl n (z n s))) (μ n) := by
      rw [(hz n s t).mp hsc]; exact hasLaw_eval_measurePi (G n) t
    simpa only [dist_eq_norm] using withinCluster_gaussian_dist_sq_tail_exp (P := μ n) hΛn
      (hS n (z n s)) (hΛ_bound n (z n s)) (indepFun_eval_measurePi (G n) hst)
      (hasLaw_eval_measurePi (G n) s) hY₂
      (by have := hp_max n hΛn.le
          have hiv' : Λ_max n * max (p n : ℝ) (Real.log n) ≤
              (η / 12) * ((σ n) ^ 2 * Real.log (ζ n / (δ n * lam n))) := h_iv
          nlinarith)
  exact clustering_consistency_gaussianBSF_exp μ P₀ r (fun _ ↦ dist) δ lam ζ σ
    hAssump1 hAssump2 (hpos.mono fun _ ⟨hδ, hlam, hσ⟩ ↦ ⟨hδ, hlam, gaussianDensityConst_pos hσ, hσ⟩)
    (fun _ x y ↦ dist_comm x y) hr_meas (fun _ ↦ continuous_dist.measurable) hii a'
    (hpos.mono fun n ⟨_, _, hσ⟩ _ ↦ by
      rw [show a' n / (2 * (σ n) ^ 2) = 12 * Real.log (ζ n / (δ n * lam n)) by
        dsimp only [a', ρ]; field_simp [hσ.ne']; ring])
    hpBetween hpWithin

/-- In-probability (`IsClusteringConsistent`) form of repaired Gaussian-BSF consistency. -/
theorem isClusteringConsistent_GMM_repaired {p K : ℕ → ℕ} [∀ n, Nonempty (Fin (p n))]
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))} {z : ∀ n, Fin n → Fin (K n)}
    (hz : ∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t)
    {μ_cl : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin (p n))}
    {S_cl : ∀ n, Fin (K n) → Matrix (Fin (p n)) (Fin (p n)) ℝ} (hS : ∀ n k, (S_cl n k).PosSemidef)
    {Λ_max D_min : ℕ → ℝ} (hΛ_pos : ∀ᶠ n in Filter.atTop, 0 < Λ_max n)
    (hΛ_bound : ∀ n k, Matrix.largestEigenvalue (hS n k).isHermitian ≤ Λ_max n)
    (hD_pos : ∀ᶠ n in Filter.atTop, 2 ≤ (P₀ n).parts.card → 0 < D_min n)
    (hD_bound : ∀ n k ℓ, k ≠ ℓ → D_min n ≤ ‖μ_cl n k - μ_cl n ℓ‖)
    {r : ∀ n, EuclideanSpace ℝ (Fin (p n)) → ℝ} {δ lam σ : ℕ → ℝ}
    (hAssump1 : SatisfiesAssump1 r δ) (hr_meas : ∀ n, Measurable (r n))
    (hAssump2 : SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card))
    (hpos : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < σ n)
    (hii : ∃ ι > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι) ^ n)
      (fun n ↦ gaussianDensityConst (p n) (σ n) / (δ n * lam n)))
    (hiii : LittleO (fun n ↦ if 2 ≤ (P₀ n).parts.card then
        (σ n) ^ 2 * Real.log (gaussianDensityConst (p n) (σ n) / (δ n * lam n)) else 0)
      (fun n ↦ (D_min n) ^ 2))
    (hiv : LittleO (fun n ↦ Λ_max n * max (p n : ℝ) (Real.log n))
      (fun n ↦ (σ n) ^ 2 * Real.log (gaussianDensityConst (p n) (σ n) / (δ n * lam n)))) :
    IsClusteringConsistent
      (fun n ↦ Measure.pi fun i : Fin n ↦ multivariateGaussian (μ_cl n (z n i)) (S_cl n (z n i)))
      (fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
        (fun s t ↦ gaussianBSFKernel (gaussianDensityConst (p n) (σ n)) (σ n) dist (y s) (y t))
        (lam n) (P₀ n)) :=
  isClusteringConsistent_gaussianBSF_of_tendsto hAssump1 hr_meas (fun _ x y ↦ dist_comm x y)
    (fun _ ↦ continuous_dist.measurable)
    (hpos.mono fun _ ⟨hδ, hlam, hσ⟩ ↦ ⟨hδ, hlam, gaussianDensityConst_pos hσ, hσ⟩)
    (clustering_consistency_GMM_repaired hz hS hΛ_pos hΛ_bound hD_pos hD_bound
      hAssump1 hr_meas hAssump2 hpos hii hiii hiv)

end RepairedTheorem42

/-! ### 6. Corollary 4.3 (`cor:GMM_consistency_gen`), Remark 8, and Non-Vacuity Witness -/
section CorollaryAndExamples

/-- Parameter-existence corollary under `SNR / √(p ∨ log n) → ∞`: assuming Assumptions 1–2 and
`0 < δ_n`, there exist positive sequences `(lam_n, σ_n)` achieving both expected and
in-probability clustering consistency under the repaired Gaussian-BSF model. -/
theorem exists_params_clustering_consistency_GMM {p K : ℕ → ℕ} [∀ n, Nonempty (Fin (p n))]
    {P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n))} {z : ∀ n, Fin n → Fin (K n)}
    (hz : ∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t)
    {μ_cl : ∀ n, Fin (K n) → EuclideanSpace ℝ (Fin (p n))}
    {S_cl : ∀ n, Fin (K n) → Matrix (Fin (p n)) (Fin (p n)) ℝ} (hS : ∀ n k, (S_cl n k).PosSemidef)
    {Λ_max D_min : ℕ → ℝ} (hΛ_pos : ∀ᶠ n in Filter.atTop, 0 < Λ_max n)
    (hΛ_bound : ∀ n k, Matrix.largestEigenvalue (hS n k).isHermitian ≤ Λ_max n)
    (hD_bound : ∀ n k ℓ, k ≠ ℓ → D_min n ≤ ‖μ_cl n k - μ_cl n ℓ‖)
    {r : ∀ n, EuclideanSpace ℝ (Fin (p n)) → ℝ} {δ : ℕ → ℝ}
    (hAssump1 : SatisfiesAssump1 r δ) (hr_meas : ∀ n, Measurable (r n))
    (hδ_pos : ∀ᶠ n in Filter.atTop, 0 < δ n)
    (hAssump2 : SatisfiesAssump2 (fun n ↦ (P₀ n).parts.card))
    (hSNR : Filter.Tendsto (fun n ↦
      (D_min n / Real.sqrt (Λ_max n)) / Real.sqrt (max (p n : ℝ) (Real.log n))) atTop atTop) :
    ∃ lam σ : ℕ → ℝ, (∀ᶠ n in Filter.atTop, 0 < lam n ∧ 0 < σ n) ∧
      Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun i ↦ r n (y i))
        (fun s t ↦ gaussianBSFKernel (gaussianDensityConst (p n) (σ n)) (σ n) dist (y s) (y t))
        (lam n) (P₀ n) ∂(Measure.pi fun i : Fin n ↦
          multivariateGaussian (μ_cl n (z n i)) (S_cl n (z n i)))) Filter.atTop (nhds 0) ∧
      IsClusteringConsistent
        (fun n ↦ Measure.pi fun i : Fin n ↦ multivariateGaussian (μ_cl n (z n i)) (S_cl n (z n i)))
        (fun n y ↦ bsfMisclusterProb (fun i ↦ r n (y i))
          (fun s t ↦ gaussianBSFKernel (gaussianDensityConst (p n) (σ n)) (σ n) dist (y s) (y t))
          (lam n) (P₀ n)) := by
  let K₀ : ℕ → ℕ := fun n ↦ (P₀ n).parts.card
  let T : ℕ → ℝ := fun n ↦ (D_min n / Real.sqrt (Λ_max n)) / Real.sqrt (max (p n : ℝ) (Real.log n))
  let W : ℕ → ℝ := fun n ↦ Λ_max n * max (p n : ℝ) (Real.log n)
  let σ : ℕ → ℝ := fun n ↦ Real.sqrt ((T n * W n) / ((n : ℝ) * Real.log ((K₀ n : ℝ) + 2)))
  let lam : ℕ → ℝ := fun n ↦ (δ n)⁻¹ * (((K₀ n : ℝ) + 2) ^ n)⁻¹ * gaussianDensityConst (p n) (σ n)
  have hmax_pos : ∀ n, 0 < max (p n : ℝ) (Real.log n) := fun n ↦ lt_of_lt_of_le zero_lt_one
    ((Nat.one_le_cast.mpr (Fin.pos_iff_nonempty.mpr inferInstance)).trans (le_max_left _ _))
  have hT_pos : ∀ᶠ n in Filter.atTop, 0 < T n := hSNR.eventually_gt_atTop 0
  have hD_pos : ∀ᶠ n in Filter.atTop, 0 < D_min n := by
    filter_upwards [hΛ_pos, hT_pos] with n hΛn hTn
    exact (div_pos_iff_of_pos_right (Real.sqrt_pos.mpr hΛn)).mp
      ((div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (hmax_pos n))).mp hTn)
  have hlogK_pos : ∀ n, 0 < Real.log ((K₀ n : ℝ) + 2) := fun n ↦
    Real.log_pos (by have : (0 : ℝ) ≤ K₀ n := Nat.cast_nonneg _; linarith)
  have hpos_all : ∀ᶠ n in Filter.atTop, 0 < δ n ∧ 0 < lam n ∧ 0 < σ n := by
    filter_upwards [Filter.eventually_ge_atTop 1, hδ_pos, hΛ_pos, hT_pos] with n hn hδn hΛn hTn
    have hσn : 0 < σ n := Real.sqrt_pos.mpr (div_pos (mul_pos hTn (mul_pos hΛn (hmax_pos n)))
      (mul_pos (Nat.cast_pos.mpr hn) (hlogK_pos n)))
    exact ⟨hδn, mul_pos (mul_pos (inv_pos.mpr hδn) (inv_pos.mpr (pow_pos (by positivity) n)))
      (gaussianDensityConst_pos hσn), hσn⟩
  have hρ_eq : ∀ᶠ n in Filter.atTop,
      gaussianDensityConst (p n) (σ n) / (δ n * lam n) = ((K₀ n : ℝ) + 2) ^ n := by
    filter_upwards [hpos_all] with n ⟨hδn, _, hσn⟩
    have hK_ne : ((K₀ n : ℝ) + 2) ^ n ≠ 0 := (pow_pos (by positivity : 0 < (K₀ n : ℝ) + 2) n).ne'
    dsimp only [lam]; field_simp [hδn.ne', (gaussianDensityConst_pos (p := p n) hσn).ne', hK_ne]
  have hii : ∃ ι > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι) ^ n)
      (fun n ↦ gaussianDensityConst (p n) (σ n) / (δ n * lam n)) :=
    ⟨1, zero_lt_one, 1, zero_lt_one, hρ_eq.mono fun n hn ↦ by
      dsimp only; rw [hn, one_mul]; exact le_of_eq (by dsimp only [K₀]; ring)⟩
  have hprod_eq : ∀ᶠ n in Filter.atTop,
      (σ n) ^ 2 * Real.log (gaussianDensityConst (p n) (σ n) / (δ n * lam n)) = T n * W n := by
    filter_upwards [Filter.eventually_ge_atTop 1, hΛ_pos, hT_pos, hρ_eq] with n hn hΛn hTn hρn
    have hden : 0 < (n : ℝ) * Real.log ((K₀ n : ℝ) + 2) :=
      mul_pos (Nat.cast_pos.mpr hn) (hlogK_pos n)
    rw [hρn, Real.log_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hTn.le
      (mul_pos hΛn (hmax_pos n)).le) hden.le)]
    dsimp only [W]; field_simp [hden.ne', (hlogK_pos n).ne']
  have hT_inv : Filter.Tendsto (fun n ↦ (T n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hSNR
  have hiii := littleO_ite_zero (fun n ↦ 2 ≤ (P₀ n).parts.card) (by
    rw [littleO_iff]; refine hT_inv.congr' ?_
    filter_upwards [hΛ_pos, hD_pos, hT_pos, hprod_eq] with n hΛn _ hTn hpeq
    have hW : 0 < W n := mul_pos hΛn (hmax_pos n)
    have hT_sq : (T n) ^ 2 * W n = (D_min n) ^ 2 := by
      dsimp only [T, W]; rw [div_pow, div_pow, Real.sq_sqrt hΛn.le, Real.sq_sqrt (hmax_pos n).le]
      field_simp [hΛn.ne', (hmax_pos n).ne']
    rw [hpeq, ← hT_sq]; field_simp [hTn.ne', hW.ne'] :
    LittleO (fun n ↦ (σ n) ^ 2 * Real.log (gaussianDensityConst (p n) (σ n) / (δ n * lam n)))
      (fun n ↦ (D_min n) ^ 2))
  have hiv : LittleO (fun n ↦ Λ_max n * max (p n : ℝ) (Real.log n))
      (fun n ↦ (σ n) ^ 2 * Real.log (gaussianDensityConst (p n) (σ n) / (δ n * lam n))) := by
    rw [littleO_iff]; refine hT_inv.congr' ?_
    filter_upwards [hΛ_pos, hT_pos, hprod_eq] with n hΛn hTn hpeq
    have hW : 0 < W n := mul_pos hΛn (hmax_pos n)
    rw [hpeq]; change (T n)⁻¹ = W n / (T n * W n); field_simp [hTn.ne', hW.ne']
  exact ⟨lam, σ, hpos_all.mono fun _ hn ↦ ⟨hn.2.1, hn.2.2⟩,
    clustering_consistency_GMM_repaired hz hS hΛ_pos hΛ_bound (hD_pos.mono fun _ hn _ ↦ hn)
      hD_bound hAssump1 hr_meas hAssump2 hpos_all hii hiii hiv,
    isClusteringConsistent_GMM_repaired hz hS hΛ_pos hΛ_bound (hD_pos.mono fun _ hn _ ↦ hn)
      hD_bound hAssump1 hr_meas hAssump2 hpos_all hii hiii hiv⟩

/-- One-dimensional i.i.d. standard Gaussian clustering consistency example (expectation form):
with `r ≡ 1`, `σ_n ≡ 1`, and `lam_n ≍ 3⁻ⁿ`, the expected misclustering probability at `⊤` tends
to `0`. -/
theorem miller_example_clustering_consistency {lam : ℕ → ℝ}
    (hlam : AsympEquiv lam (fun n ↦ (3 : ℝ)⁻¹ ^ n)) :
    Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun _ ↦ (1 : ℝ))
        (fun s t ↦ gaussianBSFKernel (gaussianDensityConst 1 1) 1 dist (y s) (y t))
        (lam n) (⊤ : Finpartition (Finset.univ : Finset (Fin n)))
        ∂(Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1))
      Filter.atTop (nhds 0) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hlam_ev⟩ := asympEquiv_iff.mp hlam
  let P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)) := fun _ ↦ ⊤
  let z : ∀ n, Fin n → Fin 1 := fun _ _ ↦ 0
  have hcard1 : ∀ n, (P₀ n).parts.card ≤ 1 := fun n ↦ by
    simpa using Finset.card_le_card (Finpartition.parts_top_subset (Finset.univ : Finset (Fin n)))
  have hz : ∀ n s t, sameClusterPartition (P₀ n) s t ↔ z n s = z n t := fun n s t ↦ by
    have hs := Finset.mem_singleton.mp
      (Finpartition.parts_top_subset _ ((P₀ n).part_mem.mpr (Finset.mem_univ s)))
    have ht := Finset.mem_singleton.mp
      (Finpartition.parts_top_subset _ ((P₀ n).part_mem.mpr (Finset.mem_univ t)))
    simp [sameClusterPartition_iff, hs, ht, z]
  have hpos : ∀ᶠ n in Filter.atTop, (0 : ℝ) < 1 ∧ 0 < lam n ∧ (0 : ℝ) < 1 := hlam_ev.mono fun n hn ↦
    ⟨zero_lt_one, lt_of_lt_of_le (mul_pos hC₁ (pow_pos (by norm_num) n)) hn.1, zero_lt_one⟩
  have hden_pos : 0 < C₂ * Real.sqrt (2 * Real.pi) :=
    mul_pos hC₂ (Real.sqrt_pos.mpr (by positivity))
  have hρ_lo : ∀ᶠ n in Filter.atTop,
      (C₂ * Real.sqrt (2 * Real.pi))⁻¹ * (3 : ℝ) ^ n ≤ gaussianDensityConst 1 1 / (1 * lam n) := by
    filter_upwards [hlam_ev, hpos] with n hn ⟨_, hlamn, _⟩
    rw [gaussianDensityConst_one, one_mul, mul_one]
    calc (C₂ * Real.sqrt (2 * Real.pi))⁻¹ * (3 : ℝ) ^ n
        = (C₂ * (3 : ℝ)⁻¹ ^ n * Real.sqrt (2 * Real.pi))⁻¹ := by rw [inv_pow]; field_simp [hC₂.ne']
      _ ≤ (lam n * Real.sqrt (2 * Real.pi))⁻¹ := inv_anti₀
          (mul_pos hlamn (Real.sqrt_pos.mpr (by positivity)))
          (mul_le_mul_of_nonneg_right hn.2 (Real.sqrt_nonneg _))
      _ = (Real.sqrt (2 * Real.pi))⁻¹ / lam n := by rw [mul_inv, div_eq_mul_inv, mul_comm]
  have hii : ∃ ι > 0, AsympLe (fun n ↦ (((P₀ n).parts.card : ℝ) + 1 + ι) ^ n)
      (fun n ↦ gaussianDensityConst 1 1 / (1 * lam n)) :=
    ⟨1 / 2, by norm_num, C₂ * Real.sqrt (2 * Real.pi), hden_pos, hρ_lo.mono fun n hlo ↦ by
      have hc : ((P₀ n).parts.card : ℝ) ≤ 1 := by exact_mod_cast hcard1 n
      exact (pow_le_pow_left₀ (by positivity) (by linarith) n).trans <|
        (by field_simp [hden_pos.ne'] : (3 : ℝ) ^ n = (C₂ * Real.sqrt (2 * Real.pi)) *
          ((C₂ * Real.sqrt (2 * Real.pi))⁻¹ * (3 : ℝ) ^ n)).trans_le
          (mul_le_mul_of_nonneg_left hlo hden_pos.le)⟩
  have hiii : LittleO (fun n ↦ if 2 ≤ (P₀ n).parts.card then
        (1 : ℝ) ^ 2 * Real.log (gaussianDensityConst 1 1 / (1 * lam n)) else 0)
      (fun _ ↦ (1 : ℝ) ^ 2) := by
    rw [littleO_iff]; refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    have _ := hcard1 n; simp [show ¬ 2 ≤ (P₀ n).parts.card by omega]
  have hiv : LittleO (fun n ↦ (1 : ℝ) * max ((1 : ℕ) : ℝ) (Real.log n))
      (fun n ↦ (1 : ℝ) ^ 2 * Real.log (gaussianDensityConst 1 1 / (1 * lam n))) := by
    have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hev := eventually_mul_pow_geom_lt 0 (c := C₂ * Real.sqrt (2 * Real.pi))
      (q := 2 / 3) (M := 1) (by norm_num) (by norm_num) zero_lt_one
    have hlog_ev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) * Real.log 2 ≤
        (1 : ℝ) ^ 2 * Real.log (gaussianDensityConst 1 1 / (1 * lam n)) := by
      filter_upwards [hρ_lo, hev] with n hlo hlt; simp only [pow_zero, one_mul] at hlt
      have h1 : C₂ * Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ n ≤ (3 : ℝ) ^ n := by
        rw [← le_div_iff₀ (pow_pos (by norm_num) n)]
        exact (by rw [div_pow]; field_simp : C₂ * Real.sqrt (2 * Real.pi) =
            (C₂ * Real.sqrt (2 * Real.pi) * (2 / 3 : ℝ) ^ n) * ((3 : ℝ) ^ n / (2 : ℝ) ^ n)).trans_le
          ((mul_le_mul_of_nonneg_right hlt.le (by positivity)).trans_eq (one_mul _))
      rw [one_pow, one_mul, ← Real.log_pow]
      exact Real.log_le_log (by positivity)
        (((le_div_iff₀' hden_pos).mpr h1 |>.trans_eq (div_eq_inv_mul _ _)).trans hlo)
    rw [littleO_iff]
    refine squeeze_zero' ?_ ?_ (littleO_iff.mp (littleO_max_log_mul_const 1 hlog2))
    · filter_upwards [Filter.eventually_ge_atTop 1, hlog_ev] with n hn hle
      exact div_nonneg (mul_nonneg zero_le_one (le_trans (Nat.cast_nonneg 1) (le_max_left _ _)))
        ((mul_pos (Nat.cast_pos.mpr hn) hlog2).le.trans hle)
    · filter_upwards [Filter.eventually_ge_atTop 1, hlog_ev] with n hn hle
      rw [one_mul]; exact div_le_div_of_nonneg_left
        (le_trans (Nat.cast_nonneg 1) (le_max_left _ _)) (mul_pos (Nat.cast_pos.mpr hn) hlog2) hle
  exact clustering_consistency_GMM_repaired (p := fun _ ↦ 1) (K := fun _ ↦ 1) (P₀ := P₀) (z := z)
    hz (μ_cl := fun _ _ ↦ 0) (S_cl := fun _ _ ↦ 1) (fun _ _ ↦ Matrix.PosSemidef.one)
    (Λ_max := fun _ ↦ 1) (D_min := fun _ ↦ 1) (Filter.Eventually.of_forall fun _ ↦ zero_lt_one)
    (fun _ _ ↦ largestEigenvalue_one_le) (Filter.Eventually.of_forall fun _ _ ↦ zero_lt_one)
    (fun _ k ℓ hne ↦ absurd (Subsingleton.elim k ℓ) hne) (r := fun _ _ ↦ 1) (δ := fun _ ↦ 1)
    (lam := lam) (σ := fun _ ↦ 1) (satisfiesAssump1_one _) (fun _ ↦ measurable_const)
    (satisfiesAssump2_of_bounded 1 (Filter.Eventually.of_forall fun n ↦ by exact_mod_cast hcard1 n))
    hpos hii hiii hiv

/-- In-probability (`IsClusteringConsistent`) form of the one-dimensional standard Gaussian
clustering consistency example. -/
theorem miller_example_isClusteringConsistent {lam : ℕ → ℝ}
    (hlam : AsympEquiv lam (fun n ↦ (3 : ℝ)⁻¹ ^ n)) :
    IsClusteringConsistent
      (fun n ↦ Measure.pi fun _ : Fin n ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (fun n y ↦ bsfMisclusterProb (fun _ ↦ (1 : ℝ))
        (fun s t ↦ gaussianBSFKernel (gaussianDensityConst 1 1) 1 dist (y s) (y t))
        (lam n) (⊤ : Finpartition (Finset.univ : Finset (Fin n)))) := by
  obtain ⟨C₁, hC₁, _, _, hlam_ev⟩ := asympEquiv_iff.mp hlam
  exact isClusteringConsistent_gaussianBSF_of_tendsto (r := fun _ _ ↦ (1 : ℝ)) (d := fun _ ↦ dist)
    (δ := fun _ ↦ 1) (lam := lam) (ζ := fun _ ↦ gaussianDensityConst 1 1) (σ := fun _ ↦ 1)
    (satisfiesAssump1_one _) (fun _ ↦ measurable_const) (fun _ x y ↦ dist_comm x y)
    (fun _ ↦ continuous_dist.measurable) (hlam_ev.mono fun n hn ↦ ⟨zero_lt_one,
      lt_of_lt_of_le (mul_pos hC₁ (pow_pos (by norm_num) n)) hn.1,
      gaussianDensityConst_pos zero_lt_one, zero_lt_one⟩)
    (miller_example_clustering_consistency hlam)

/-- Concrete joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the repaired Gaussian-BSF
clustering consistency theorem. -/
theorem gaussian_mixture_consistency_witness :
    Filter.Tendsto (fun n ↦ ∫ y, bsfMisclusterProb (fun _ ↦ (1 : ℝ))
        (fun s t ↦ gaussianBSFKernel (gaussianDensityConst 2 1) 1 dist (y s) (y t))
        ((2 * Real.pi)⁻¹ * (4 : ℝ)⁻¹ ^ n) (oraclePartition (fun i ↦ i % 2) n)
        ∂(Measure.pi fun i : Fin n ↦ multivariateGaussian
          (if i.1 % 2 = 0 then (0 : EuclideanSpace ℝ (Fin 2))
            else WithLp.toLp 2 (fun j : Fin 2 ↦ if j.1 = 0 then (n : ℝ) else 0))
          (1 : Matrix (Fin 2) (Fin 2) ℝ))) Filter.atTop (nhds 0) := by
  let μ_cl : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun n k ↦ if k = 0 then 0 else WithLp.toLp 2 (fun j : Fin 2 ↦ if j.1 = 0 then (n : ℝ) else 0)
  let lam : ℕ → ℝ := fun n ↦ (2 * Real.pi)⁻¹ * (4 : ℝ)⁻¹ ^ n
  have hρ_eq : ∀ n, gaussianDensityConst 2 1 / (1 * lam n) = (4 : ℝ) ^ n := fun n ↦ by
    rw [gaussianDensityConst_two, one_pow, mul_one, one_mul]; dsimp only [lam]
    field_simp [(by positivity : 2 * Real.pi ≠ 0)]; rw [← mul_pow]; norm_num
  have hii : ∃ ι > 0, AsympLe (fun n ↦ (((oraclePartition (fun i ↦ i % 2) n).parts.card : ℝ) +
      1 + ι) ^ n) (fun n ↦ gaussianDensityConst 2 1 / (1 * lam n)) :=
    ⟨1, zero_lt_one, 1, zero_lt_one, Filter.Eventually.of_forall fun n ↦ by
      have hc : ((oraclePartition (fun i ↦ i % 2) n).parts.card : ℝ) ≤ 2 :=
        Nat.cast_le.mpr (oraclePartition_mod2_card_le_two n)
      dsimp only; rw [hρ_eq, one_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith) n⟩
  have hbase : LittleO (fun n : ℕ ↦ (n : ℝ) * Real.log 4) (fun n ↦ (n : ℝ) ^ 2) := by
    rw [littleO_iff]; refine (tendsto_const_mul_inv (Real.log 4)).congr'
      ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only; field_simp [(Nat.cast_pos.mpr hn).ne']
  have hiii : LittleO (fun n ↦ if 2 ≤ (oraclePartition (fun i ↦ i % 2) n).parts.card then
        (1 : ℝ) ^ 2 * Real.log (gaussianDensityConst 2 1 / (1 * lam n)) else 0)
      (fun n ↦ (n : ℝ) ^ 2) :=
    (littleO_ite_zero (fun n ↦ 2 ≤ (oraclePartition (fun i ↦ i % 2) n).parts.card)
      hbase).of_eventually_abs_le (Filter.Eventually.of_forall fun n ↦ by
        rw [hρ_eq, Real.log_pow, one_pow, one_mul])
  have hiv : LittleO (fun n ↦ (1 : ℝ) * max ((2 : ℕ) : ℝ) (Real.log n))
      (fun n ↦ (1 : ℝ) ^ 2 * Real.log (gaussianDensityConst 2 1 / (1 * lam n))) := by
    have h1 := littleO_max_log_mul_const 2 (Real.log_pos (by norm_num : (1 : ℝ) < 4))
    rw [littleO_iff] at h1 ⊢; refine h1.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only; rw [one_mul, one_pow, one_mul, hρ_eq, Real.log_pow, Nat.cast_ofNat]
  exact (clustering_consistency_GMM_repaired (p := fun _ ↦ 2) (K := fun _ ↦ 2)
    (P₀ := fun n ↦ oraclePartition (fun i ↦ i % 2) n) (z := mod2Z) sameCluster_oracle_mod2
    (μ_cl := μ_cl) (S_cl := fun _ _ ↦ 1) (fun _ _ ↦ Matrix.PosSemidef.one) (Λ_max := fun _ ↦ 1)
    (D_min := fun n ↦ (n : ℝ)) (Filter.Eventually.of_forall fun _ ↦ zero_lt_one)
    (fun _ _ ↦ largestEigenvalue_one_le) ((Filter.eventually_ge_atTop 1).mono fun n hn _ ↦
      Nat.cast_pos.mpr hn) (fun n ↦ dist_zero_basis0 (by decide) (Nat.cast_nonneg n))
    (r := fun _ _ ↦ 1) (δ := fun _ ↦ 1) (lam := lam) (σ := fun _ ↦ 1) (satisfiesAssump1_one _)
    (fun _ ↦ measurable_const) satisfiesAssump2_oracle_mod2 (Filter.Eventually.of_forall fun n ↦
      ⟨zero_lt_one, by dsimp only [lam]; positivity, zero_lt_one⟩) hii hiii hiv).congr'
    (Filter.Eventually.of_forall fun n ↦ by dsimp only [lam, μ_cl]; simp_rw [mod2_if_eq])

end CorollaryAndExamples

end Papers.arxiv_2409_19129
