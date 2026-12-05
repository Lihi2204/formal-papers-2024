module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Li, Honghao Lin, David P. Woodruff,
   "Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms",
   arXiv:2408.08494, https://arxiv.org/abs/2408.08494. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08494.OSNAPCore
import TauCeti.Analysis.Matrix.FunctionalCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Block-OSNAP Hash Concentration: Bucket Loads and Truncated Variance-Block Chernoff

Establishes the hash-randomness concentration bounds for block-OSNAP projection-cost preservation
(`OSNAPSpectralCond.lean`, `OSNAPPCP.lean`, Lemma 3.5(3)):

1. **Bucket-load Chernoff bound** (`osnap_single_bucketLoad_tail`): for `‖Z‖_op ≤ 1`,
   `‖Z‖_F² / b ≤ μ`, each bucket `(t, r)` has `∑_{h_t(i) = r} ‖Z_i‖² ≥ L` with probability at most
   `exp(-2 L + 8 μ)`.
2. **Truncated variance-block Matrix & Trace Chernoff** (`osnap_varSum_spectral_tail`,
   `osnap_varSum_trace_tail`): both `‖∑_t Ṽ_t(h_t)‖_op` and `tr(∑_t Ṽ_t(h_t))` concentrate via
   `tropp_master_finite_real` and `fin_chernoff_bounded_sum`.

## Main definitions

- `Papers.arxiv_2408_08494.bucketLoad`: total squared row-norm in bucket `r` under hash `h`.
- `Papers.arxiv_2408_08494.bucketRowMat`: `n × d` matrix keeping only rows hashed to bucket `r`.
- `Papers.arxiv_2408_08494.blockVarMat`: single-block variance sum `∑_r bucketVarMat (B_r)`.
- `Papers.arxiv_2408_08494.truncBlockVarMat`: load-truncated block variance matrix.

## Main results

- `Papers.arxiv_2408_08494.osnap_single_bucketLoad_tail`: single-bucket load Chernoff bound.
- `Papers.arxiv_2408_08494.osnap_varSum_spectral_tail`: Matrix Chernoff bound on `∑_t Ṽ_t`.
- `Papers.arxiv_2408_08494.osnap_varSum_trace_tail`: scalar Chernoff bound on `tr(∑_t Ṽ_t)`.
-/

open MeasureTheory ProbabilityTheory Matrix Matrix.OrderedSVD
open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2408_08494

public section

/-! ### Bucket row masks, loads, and block variance matrices -/

/-- Squared Euclidean norm of row `i` of `Z`. -/
@[expose] noncomputable def rowNormSq {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) : ℝ :=
  ∑ c : Fin m, Z i c ^ 2

/-- Sum-of-squares formula for `rowNormSq`. -/
theorem rowNormSq_eq_sum {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) :
    rowNormSq Z i = ∑ c : Fin m, Z i c ^ 2 := rfl

/-- Total squared row-norm hashed into bucket `r` under `h : Fin n → Fin b`. -/
@[expose] noncomputable def bucketLoad {n m b : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (h : Fin n → Fin b) (r : Fin b) : ℝ :=
  ∑ i : Fin n, if h i = r then rowNormSq Z i else 0

/-- Row-masked matrix keeping only rows `i` with `h i = r`. -/
@[expose] noncomputable def bucketRowMat {n m b : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (h : Fin n → Fin b) (r : Fin b) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i c ↦ if h i = r then Z i c else 0

/-- Entrywise formula for `bucketRowMat`. -/
theorem bucketRowMat_apply {n m b : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (h : Fin n → Fin b) (r : Fin b) (i : Fin n) (c : Fin m) :
    bucketRowMat Z h r i c = if h i = r then Z i c else 0 := rfl

/-- Sum of bucket variance matrices in one CountSketch block `h : Fin n → Fin b`. -/
@[expose] noncomputable def blockVarMat {n m b : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (h : Fin n → Fin b) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ r : Fin b, bucketVarMat (bucketRowMat Z h r)

/-- Bucket-sum formula for `blockVarMat`. -/
theorem blockVarMat_eq_sum {n m b : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (h : Fin n → Fin b) :
    blockVarMat Z h = ∑ r : Fin b, bucketVarMat (bucketRowMat Z h r) := rfl

/-- Truncated block variance matrix: equals `blockVarMat Z h` when every bucket load is `≤ L`,
and `0` otherwise. -/
@[expose] noncomputable def truncBlockVarMat {n m b : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (L : ℝ) (h : Fin n → Fin b) : Matrix (Fin m) (Fin m) ℝ :=
  @ite _ (∀ r : Fin b, bucketLoad Z h r ≤ L) (Classical.propDecidable _) (blockVarMat Z h) 0

/-- When every bucket load is at most `L`, `truncBlockVarMat` equals `blockVarMat`. -/
theorem truncBlockVarMat_of_le {n m b : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (L : ℝ) (h : Fin n → Fin b) (hL : ∀ r : Fin b, bucketLoad Z h r ≤ L) :
    truncBlockVarMat Z L h = blockVarMat Z h := by
  simp [truncBlockVarMat, hL]

/-! ### Elementary PSD and Gram properties of `Z` and `bucketRowMat` -/

theorem sum_subtype_eq_sum_ite {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    (∑ x : { a : α // p a }, f x.1) = ∑ a : α, if p a then f a else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp) f).symm

theorem posSemidef_one_sub_gram_of_opNorm_le_one {n m : ℕ}
    {Z : Matrix (Fin n) (Fin m) ℝ} (hZ : spectralOpNorm Z ≤ 1) :
    ((1 : Matrix (Fin m) (Fin m) ℝ) - Zᵀ * Z).PosSemidef := by
  have hG : (Zᵀ * Z).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Z
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one.sub hG.isHermitian,
    fun v ↦ ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, star_trivial]
  have h1 : v ⬝ᵥ (Zᵀ * Z) *ᵥ v = (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) := by
    calc v ⬝ᵥ (Zᵀ * Z) *ᵥ v = v ⬝ᵥ Zᵀ *ᵥ (Z *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = (v ᵥ* Zᵀ) ⬝ᵥ (Z *ᵥ v) := Matrix.dotProduct_mulVec v Zᵀ (Z *ᵥ v)
      _ = (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) := by rw [Matrix.vecMul_transpose]
  rw [h1]
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  have hZv : (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = ‖Matrix.toEuclideanLin Z u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, u, Real.norm_eq_abs, sq]
  have hv : v ⬝ᵥ v = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, u, Real.norm_eq_abs, sq]
  rw [hZv, hv]
  have hle : ‖Matrix.toEuclideanLin Z u‖ ≤ ‖u‖ :=
    (norm_toEuclideanLin_le_spectralOpNorm_mul Z u).trans
      (by nlinarith [norm_nonneg u])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  linarith

theorem rowNormSq_le_one_of_opNorm_le_one {n m : ℕ}
    {Z : Matrix (Fin n) (Fin m) ℝ} (hZ : spectralOpNorm Z ≤ 1) (i : Fin n) :
    rowNormSq Z i ≤ 1 := by
  let ei : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hei : ‖ei‖ = 1 := by
    have hsq : ‖ei‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hj; simp [ei, Pi.single_eq_of_ne hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    nlinarith [norm_nonneg ei]
  have hZt : spectralOpNorm Zᵀ ≤ 1 := by rw [spectralOpNorm_transpose]; exact hZ
  have hle : ‖Matrix.toEuclideanLin Zᵀ ei‖ ≤ 1 := by
    calc ‖Matrix.toEuclideanLin Zᵀ ei‖
        ≤ spectralOpNorm Zᵀ * ‖ei‖ := norm_toEuclideanLin_le_spectralOpNorm_mul Zᵀ ei
      _ ≤ 1 * 1 := by rw [hei]; linarith
      _ = 1 := one_mul 1
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [EuclideanSpace.norm_sq_eq] at hsq
  have hcoord : ∀ c : Fin m, (Matrix.toEuclideanLin Zᵀ ei) c = Z i c := by
    intro c
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, ei]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hcoord, Real.norm_eq_abs, sq_abs] at hsq
  simpa [rowNormSq] using hsq

theorem sum_rowNormSq_eq_trace {n m : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ) :
    ∑ i : Fin n, rowNormSq Z i = (Zᵀ * Z).trace := by
  simp only [rowNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

theorem bucketRowMat_gram_le_gram {n m b : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (h : Fin n → Fin b) (r : Fin b) :
    (Zᵀ * Z - (bucketRowMat Z h r)ᵀ * bucketRowMat Z h r).PosSemidef := by
  have hG : (Zᵀ * Z).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Z
  have hB : ((bucketRowMat Z h r)ᵀ * bucketRowMat Z h r).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (bucketRowMat Z h r)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hG.isHermitian.sub hB.isHermitian, fun v ↦ ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, star_trivial]
  have h1 : v ⬝ᵥ (Zᵀ * Z) *ᵥ v = ∑ i : Fin n, (∑ c : Fin m, Z i c * v c) ^ 2 := by
    have : v ⬝ᵥ (Zᵀ * Z) *ᵥ v = (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) := by
      calc v ⬝ᵥ (Zᵀ * Z) *ᵥ v = v ⬝ᵥ Zᵀ *ᵥ (Z *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = (v ᵥ* Zᵀ) ⬝ᵥ (Z *ᵥ v) := Matrix.dotProduct_mulVec v Zᵀ (Z *ᵥ v)
        _ = (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) := by rw [Matrix.vecMul_transpose]
    rw [this]; simp [dotProduct, Matrix.mulVec, sq]
  have h2 : v ⬝ᵥ ((bucketRowMat Z h r)ᵀ * bucketRowMat Z h r) *ᵥ v =
      ∑ i : Fin n, if h i = r then (∑ c : Fin m, Z i c * v c) ^ 2 else 0 := by
    have : v ⬝ᵥ ((bucketRowMat Z h r)ᵀ * bucketRowMat Z h r) *ᵥ v =
        (bucketRowMat Z h r *ᵥ v) ⬝ᵥ (bucketRowMat Z h r *ᵥ v) := by
      calc v ⬝ᵥ ((bucketRowMat Z h r)ᵀ * bucketRowMat Z h r) *ᵥ v
          = v ⬝ᵥ (bucketRowMat Z h r)ᵀ *ᵥ (bucketRowMat Z h r *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = (v ᵥ* (bucketRowMat Z h r)ᵀ) ⬝ᵥ (bucketRowMat Z h r *ᵥ v) :=
            Matrix.dotProduct_mulVec _ _ _
        _ = (bucketRowMat Z h r *ᵥ v) ⬝ᵥ (bucketRowMat Z h r *ᵥ v) := by
            rw [Matrix.vecMul_transpose]
    rw [this]
    simp only [dotProduct, Matrix.mulVec, bucketRowMat, Matrix.of_apply, sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hir : h i = r <;> simp [hir]
  rw [h1, h2]
  have hle : ∑ i : Fin n, (if h i = r then (∑ c : Fin m, Z i c * v c) ^ 2 else 0) ≤
      ∑ i : Fin n, (∑ c : Fin m, Z i c * v c) ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      split_ifs
      · exact le_rfl
      · positivity
  linarith

theorem bucketRowMat_gram_trace {n m b : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (h : Fin n → Fin b) (r : Fin b) :
    ((bucketRowMat Z h r)ᵀ * bucketRowMat Z h r).trace = bucketLoad Z h r := by
  rw [← sum_rowNormSq_eq_trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hir : h i = r <;> simp [rowNormSq, bucketRowMat, hir]

private lemma sum_bucketRowMat_gram {n m b : ℕ} (Z : Matrix (Fin n) (Fin m) ℝ)
    (h : Fin n → Fin b) :
    ∑ r : Fin b, (bucketRowMat Z h r)ᵀ * bucketRowMat Z h r = Zᵀ * Z := by
  ext c₁ c₂
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, bucketRowMat,
    Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (h i)]
  · simp
  · intro r _ hr; simp [Ne.symm hr]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

theorem posSemidef_sub_trans {d : ℕ} {A B C : Matrix (Fin d) (Fin d) ℝ}
    (hAB : (B - A).PosSemidef) (hBC : (C - B).PosSemidef) : (C - A).PosSemidef := by
  have h := hAB.add hBC
  convert h using 1; abel

theorem posSemidef_sum {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℝ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma posSemidef_smul_sub_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {a b : ℝ} (hab : a ≤ b) : (b • A - a • A).PosSemidef := by
  rw [← sub_smul]
  exact hA.smul (sub_nonneg.mpr hab)

private lemma posSemidef_trace_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) : 0 ≤ A.trace := by
  have hH := hA.isHermitian
  have htr : A.trace = ∑ i : Fin d, hH.eigenvalues i := by
    simpa [cfc_id' ℝ A] using hH.trace_cfc id
  rw [htr]
  exact Finset.sum_nonneg fun i _ ↦ hA.eigenvalues_nonneg i

theorem posSemidef_le_opNorm_smul_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {c : ℝ} (hc : spectralOpNorm A ≤ c) :
    (c • (1 : Matrix (Fin d) (Fin d) ℝ) - A).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all c)).sub hA.isHermitian, fun v ↦ ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, star_trivial]
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hAv : v ⬝ᵥ A *ᵥ v = ⟪u, Matrix.toEuclideanLin A u⟫ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, u, mul_comm]
  have hv : v ⬝ᵥ v = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, u, Real.norm_eq_abs, sq]
  rw [hAv, hv]
  have h1 : ⟪u, Matrix.toEuclideanLin A u⟫ ≤ ‖u‖ * ‖Matrix.toEuclideanLin A u‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have h2 : ‖Matrix.toEuclideanLin A u‖ ≤ spectralOpNorm A * ‖u‖ :=
    norm_toEuclideanLin_le_spectralOpNorm_mul A u
  have h3 : ‖u‖ * ‖Matrix.toEuclideanLin A u‖ ≤ c * ‖u‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h2 (norm_nonneg u)
    have hmul2 := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖u‖)
    nlinarith
  linarith

theorem posSemidef_exp_smul_le_exp_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {a b : ℝ} (hab : a ≤ b) :
    (NormedSpace.exp (b • A) - NormedSpace.exp (a • A)).PosSemidef := by
  have hH := hA.isHermitian
  have hcfc : ∀ t : ℝ, NormedSpace.exp (t • A) = cfc (fun x : ℝ ↦ Real.exp (t * x)) A := by
    intro t
    rw [isHermitian_exp_eq_cfc (hH.smul (IsSelfAdjoint.all t))]
    have hsc : t • A = cfc (fun x : ℝ ↦ t * x) A := by
      rw [cfc_const_mul t (fun x : ℝ ↦ x) A, cfc_id' ℝ A]
    conv_lhs => rw [hsc]
    rw [← cfc_comp Real.exp (fun x : ℝ ↦ t * x) A]; rfl
  rw [hcfc b, hcfc a, ← cfc_sub (f := fun x : ℝ ↦ Real.exp (b * x))
    (g := fun x : ℝ ↦ Real.exp (a * x))]
  refine isHermitian_cfc_posSemidef_of_nonneg hH fun i ↦ ?_
  have hi := hA.eigenvalues_nonneg i
  have hle : Real.exp (a * hH.eigenvalues i) ≤ Real.exp (b * hH.eigenvalues i) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hi)
  linarith

/-! ### Step 1: Hash bucket-load Chernoff bound -/

/-- For a single block `h : Fin n → Fin b` and fixed bucket `r : Fin b`, the probability that
`bucketLoad Z h r ≥ L` is at most `exp(-2 L + 8 μ)` when `‖Z‖_op ≤ 1` and `‖Z‖_F² / b ≤ μ`. -/
theorem osnap_single_bucketLoad_tail {n m b : ℕ} (hb : 1 ≤ b)
    {Z : Matrix (Fin n) (Fin m) ℝ} (hZ_op : spectralOpNorm Z ≤ 1)
    {μ L : ℝ} (hμ : (Zᵀ * Z).trace / (b : ℝ) ≤ μ) (r : Fin b) :
    ((b : ℝ) ^ n)⁻¹ *
        ((@Finset.filter _ (fun h : Fin n → Fin b ↦ L ≤ bucketLoad Z h r)
          (Classical.decPred _) Finset.univ).card : ℝ) ≤
      Real.exp (-2 * L + 8 * μ) := by
  classical
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hch := fin_chernoff_bounded_sum (m := n) (Ω := fun _ ↦ Fin b)
    (p := fun _ _ ↦ (b : ℝ)⁻¹)
    (hp_nn := fun _ _ ↦ by positivity)
    (hp_sum := fun _ ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      exact mul_inv_cancel₀ hb_pos.ne')
    (f := fun i q ↦ if q = r then rowNormSq Z i else 0)
    (hf0 := fun i q ↦ by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · exact le_rfl)
    (hf1 := fun i q ↦ by
      split_ifs
      · exact rowNormSq_le_one_of_opNorm_le_one hZ_op i
      · norm_num)
    (μ := μ) (θ := 2) (t := L)
    (hμ := by
      have hsum : ∑ i : Fin n, ∑ q : Fin b, (b : ℝ)⁻¹ * (if q = r then rowNormSq Z i else 0) =
          (Zᵀ * Z).trace / (b : ℝ) := by
        rw [← sum_rowNormSq_eq_trace, div_eq_inv_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro q _ hq; simp [hq]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      linarith)
    (hθ := two_pos)
  have hlhs : ∑ h ∈ (Finset.univ.filter fun h : Fin n → Fin b ↦
        L ≤ ∑ i : Fin n, if h i = r then rowNormSq Z i else 0),
        (∏ _i : Fin n, (b : ℝ)⁻¹) =
      ((b : ℝ) ^ n)⁻¹ *
        ((Finset.univ.filter fun h : Fin n → Fin b ↦ L ≤ bucketLoad Z h r).card : ℝ) := by
    simp only [bucketLoad, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
      Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm]
    congr 2
  rw [hlhs] at hch
  refine hch.trans (Real.exp_le_exp.mpr ?_)
  have hexp2 : Real.exp 2 - 1 ≤ 8 := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hμ_nn : 0 ≤ μ := by
    have htr_nn : 0 ≤ (Zᵀ * Z).trace := by
      rw [← sum_rowNormSq_eq_trace]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact (div_nonneg htr_nn hb_pos.le).trans hμ
  nlinarith

/-! ### Step 2: Truncated variance-block Matrix & Trace Chernoff -/

private lemma truncBlockVarMat_bounds {n m b : ℕ}
    {Z : Matrix (Fin n) (Fin m) ℝ} (hZ_op : spectralOpNorm Z ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (h : Fin n → Fin b) :
    (truncBlockVarMat Z L h).PosSemidef ∧
      ((L + 1) • (Zᵀ * Z) - truncBlockVarMat Z L h).PosSemidef ∧
      (blockVarMat Z h - truncBlockVarMat Z L h).PosSemidef := by
  classical
  have h1Z := posSemidef_one_sub_gram_of_opNorm_le_one hZ_op
  have hG : (Zᵀ * Z).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Z
  have hV_psd : (blockVarMat Z h).PosSemidef :=
    posSemidef_sum Finset.univ _ fun r _ ↦ bucketVarMat_posSemidef _
  unfold truncBlockVarMat
  split_ifs with hgood
  · refine ⟨hV_psd, ?_, by simp [Matrix.PosSemidef.zero]⟩
    have hsum_le : (∑ r : Fin b, ((L + 1) • ((bucketRowMat Z h r)ᵀ * bucketRowMat Z h r) -
        bucketVarMat (bucketRowMat Z h r))).PosSemidef := by
      refine posSemidef_sum Finset.univ _ fun r _ ↦ ?_
      have hBr_psd : ((bucketRowMat Z h r)ᵀ * bucketRowMat Z h r).PosSemidef := by
        simpa [conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_conjTranspose_mul_self (bucketRowMat Z h r)
      have hBr_le1 : (1 - (bucketRowMat Z h r)ᵀ * bucketRowMat Z h r).PosSemidef :=
        posSemidef_sub_trans (bucketRowMat_gram_le_gram Z h r) h1Z
      have hv_le := bucketVarMat_le (bucketRowMat Z h r) hBr_le1
      rw [bucketRowMat_gram_trace] at hv_le
      have hsc : ((L + 1) • ((bucketRowMat Z h r)ᵀ * bucketRowMat Z h r) -
          (bucketLoad Z h r + 1) • ((bucketRowMat Z h r)ᵀ * bucketRowMat Z h r)).PosSemidef :=
        posSemidef_smul_sub_smul hBr_psd (by linarith [hgood r])
      exact posSemidef_sub_trans hv_le hsc
    have heq : (∑ r : Fin b, ((L + 1) • ((bucketRowMat Z h r)ᵀ * bucketRowMat Z h r) -
        bucketVarMat (bucketRowMat Z h r))) = (L + 1) • (Zᵀ * Z) - blockVarMat Z h := by
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, sum_bucketRowMat_gram]
      rfl
    rwa [heq] at hsum_le
  · refine ⟨Matrix.PosSemidef.zero, ?_, ?_⟩
    · simpa using hG.smul (by linarith)
    · simpa using hV_psd

private lemma expect_blockVarMat_le {n m b : ℕ} (hb : 1 ≤ b)
    {Z : Matrix (Fin n) (Fin m) ℝ} (hZ_op : spectralOpNorm Z ≤ 1)
    {K : ℝ} (hK : (Zᵀ * Z).trace + 1 ≤ K) :
    ((K / (b : ℝ)) • (Zᵀ * Z) -
      ((b : ℝ) ^ n)⁻¹ • ∑ h : Fin n → Fin b, blockVarMat Z h).PosSemidef := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hG : (Zᵀ * Z).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Z
  have h1Z := posSemidef_one_sub_gram_of_opNorm_le_one hZ_op
  have hV_psd : (((b : ℝ) ^ n)⁻¹ • ∑ h : Fin n → Fin b, blockVarMat Z h).PosSemidef :=
    (posSemidef_sum Finset.univ _ fun h _ ↦
      posSemidef_sum Finset.univ _ fun r _ ↦ bucketVarMat_posSemidef _).smul (by positivity)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨(hG.isHermitian.smul (IsSelfAdjoint.all _)).sub hV_psd.isHermitian, fun v ↦ ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_sum, smul_eq_mul, smul_eq_mul,
    star_trivial]
  let a : Fin n → ℝ := fun i ↦ ∑ c : Fin m, Z i c * v c
  have hblock_v : ∀ h : Fin n → Fin b,
      v ⬝ᵥ blockVarMat Z h *ᵥ v =
        ∑ i : Fin n, ∑ j : Fin n,
          if i ≠ j ∧ h i = h j then
            rowNormSq Z j * a i ^ 2 + (∑ c : Fin m, Z i c * Z j c) * a i * a j
          else 0 := by
    intro h
    unfold blockVarMat
    rw [Matrix.sum_mulVec, dotProduct_sum]
    have hr : ∀ r : Fin b,
        v ⬝ᵥ bucketVarMat (bucketRowMat Z h r) *ᵥ v =
          ∑ i : Fin n, ∑ j : Fin n,
            if i ≠ j ∧ h i = r ∧ h j = r then
              rowNormSq Z j * a i ^ 2 + (∑ c : Fin m, Z i c * Z j c) * a i * a j
            else 0 := by
      intro r
      rw [bucketVarMat_quadratic_eq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · by_cases hi : h i = r
        · by_cases hj : h j = r
          · simp [hij, hi, hj, bucketRowMat, rowNormSq, a]
          · simp [hij, hi, hj, bucketRowMat]
        · simp [hij, hi, bucketRowMat]
    simp_rw [hr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · by_cases hEq : h i = h j
      · rw [Finset.sum_eq_single (h i)]
        · simp [hij, hEq]
        · intro r _ hne; simp [Ne.symm hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · simp only [hij, hEq, ne_eq, not_false_eq_true, and_false, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have : ¬ (h i = r ∧ h j = r) := fun ⟨h1, h2⟩ ↦ hEq (h1.trans h2.symm)
        simp [this]
  simp_rw [hblock_v]
  have havg_eq : ((b : ℝ) ^ n)⁻¹ * ∑ h : Fin n → Fin b, ∑ i : Fin n, ∑ j : Fin n,
        (if i ≠ j ∧ h i = h j then
          rowNormSq Z j * a i ^ 2 + (∑ c : Fin m, Z i c * Z j c) * a i * a j
         else 0) =
      (b : ℝ)⁻¹ * (v ⬝ᵥ bucketVarMat Z *ᵥ v) := by
    rw [bucketVarMat_quadratic_eq]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      have hcnt : ((Finset.univ.filter fun h : Fin n → Fin b ↦ h i = h j).card : ℝ) =
          (b : ℝ) ^ n * (b : ℝ)⁻¹ := by
        let e : { h : Fin n → Fin b // h i = h j } ≃ ({ x : Fin n // x ≠ j } → Fin b) :=
          { toFun := fun h x ↦ h.1 x.1
            invFun := fun f ↦ ⟨fun x ↦ if hx : x = j then f ⟨i, hij⟩ else f ⟨x, hx⟩, by
              simp [hij]⟩
            left_inv := fun ⟨h, hh⟩ ↦ by
              apply Subtype.ext; funext x
              by_cases hx : x = j
              · subst hx; simpa using hh
              · simp [hx]
            right_inv := fun f ↦ by
              funext ⟨x, hx⟩; simp [hx] }
        have hcard_eq := Fintype.card_congr e
        rw [Fintype.card_fun, Fintype.card_fin] at hcard_eq
        have hflt : (Finset.univ.filter fun h : Fin n → Fin b ↦ h i = h j).card =
            Fintype.card { h : Fin n → Fin b // h i = h j } := (Fintype.card_subtype _).symm
        have hsub_card : Fintype.card { x : Fin n // x ≠ j } + 1 = n := by
          have h1 : Fintype.card { x : Fin n // x = j } = 1 := Fintype.card_unique
          have h2 : Fintype.card { x : Fin n // x ≠ j } =
              Fintype.card (Fin n) - Fintype.card { x : Fin n // x = j } :=
            Fintype.card_subtype_compl (p := fun x : Fin n ↦ x = j)
          rw [h1, Fintype.card_fin] at h2
          have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 i)
          omega
        have hpow : (b : ℝ) ^ n = (b : ℝ) ^ (Fintype.card { x : Fin n // x ≠ j }) * (b : ℝ) := by
          rw [← pow_succ, hsub_card]
        rw [hflt, hcard_eq, Nat.cast_pow, hpow]
        field_simp [hb_pos.ne']
      have hsum_ite : ∑ h : Fin n → Fin b,
            (if h i = h j then
              rowNormSq Z j * a i ^ 2 + (∑ c : Fin m, Z i c * Z j c) * a i * a j
             else 0) =
          ((Finset.univ.filter fun h : Fin n → Fin b ↦ h i = h j).card : ℝ) *
            (rowNormSq Z j * a i ^ 2 + (∑ c : Fin m, Z i c * Z j c) * a i * a j) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_ite, hcnt]
      have hbn_ne : ((b : ℝ) ^ n) ≠ 0 := pow_ne_zero n hb_pos.ne'
      simp only [rowNormSq, a]
      field_simp [hbn_ne, hb_pos.ne']
  rw [havg_eq]
  have hVZ := (bucketVarMat_le Z h1Z).dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    star_trivial] at hVZ
  have hGv_nn : 0 ≤ v ⬝ᵥ (Zᵀ * Z) *ᵥ v := by simpa using hG.dotProduct_mulVec_nonneg v
  have h1 : (b : ℝ)⁻¹ * (v ⬝ᵥ bucketVarMat Z *ᵥ v) ≤
      (b : ℝ)⁻¹ * (((Zᵀ * Z).trace + 1) * (v ⬝ᵥ (Zᵀ * Z) *ᵥ v)) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hb_pos.le)
  have h2 : (b : ℝ)⁻¹ * (((Zᵀ * Z).trace + 1) * (v ⬝ᵥ (Zᵀ * Z) *ᵥ v)) ≤
      (K / (b : ℝ)) * (v ⬝ᵥ (Zᵀ * Z) *ᵥ v) := by
    rw [div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hGv_nn)
      (inv_nonneg.mpr hb_pos.le)
  linarith

/-- **Matrix Chernoff bound** on the sum of `s` independent truncated variance blocks
`∑ t, truncBlockVarMat Z L (h t)` via `tropp_master_finite_real`. -/
theorem osnap_varSum_spectral_tail {n m s b k : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b)
    {Z : Matrix (Fin n) (Fin m) ℝ} (hZ_op : spectralOpNorm Z ≤ 1)
    (hZ_tr : (Zᵀ * Z).trace ≤ 3 * (k : ℝ))
    {L δ : ℝ} (hL : 0 ≤ L) (hδ0 : 0 < δ) :
    let Vmax := 16 * (s : ℝ) * (k : ℝ) / (b : ℝ) +
      (L + 1) * (Real.log (24 * (k : ℝ) / δ) + 2)
    ((b : ℝ) ^ (s * n))⁻¹ *
        ((@Finset.filter _ (fun h : Fin s → Fin n → Fin b ↦
          Vmax ≤ spectralOpNorm (∑ t : Fin s, truncBlockVarMat Z L (h t)))
          (Classical.decPred _) Finset.univ).card : ℝ) ≤
      δ / 8 := by
  classical
  intro Vmax
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hL1_pos : 0 < L + 1 := by linarith
  have hG : (Zᵀ * Z).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Z
  have h1Z := posSemidef_one_sub_gram_of_opNorm_le_one hZ_op
  let p_h : (Fin n → Fin b) → ℝ := fun _ ↦ ((b : ℝ) ^ n)⁻¹
  have hp_nn : ∀ h : Fin n → Fin b, 0 ≤ p_h h := fun _ ↦ by positivity
  have hp_sum : ∑ h : Fin n → Fin b, p_h h = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero n hb_pos.ne')
  let X : Fin s → (Fin n → Fin b) → Matrix (Fin m) (Fin m) ℝ :=
    fun _ h ↦ (L + 1)⁻¹ • truncBlockVarMat Z L h
  let α : ℝ := 8 * (k : ℝ) / ((b : ℝ) * (L + 1))
  have hα_nn : 0 ≤ α := by positivity
  let A : Fin s → Matrix (Fin m) (Fin m) ℝ := fun _ ↦ α • (Zᵀ * Z)
  have hX_psd : ∀ t h, (X t h).PosSemidef := fun _ h ↦
    (truncBlockVarMat_bounds hZ_op hL h).1.smul (inv_nonneg.mpr hL1_pos.le)
  have hX_le1 : ∀ t h, (1 - X t h).PosSemidef := fun _ h ↦ by
    have h1 := (truncBlockVarMat_bounds hZ_op hL h).2.1.smul (inv_nonneg.mpr hL1_pos.le)
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hL1_pos.ne', one_smul] at h1
    exact posSemidef_sub_trans h1 h1Z
  have hmgf : ∀ t : Fin s,
      (NormedSpace.exp (A t) -
        ∑ h : Fin n → Fin b, p_h h • NormedSpace.exp (X t h)).PosSemidef := by
    intro t
    have hpt : (∑ h : Fin n → Fin b,
        p_h h • ((1 + (Real.exp 1 - 1) • X t h) - NormedSpace.exp (X t h))).PosSemidef :=
      posSemidef_sum Finset.univ _ fun h _ ↦
        (exp_le_one_add_of_posSemidef_le_one (hX_psd t h) (hX_le1 t h)).smul (hp_nn h)
    have hpt_rw : ∑ h : Fin n → Fin b,
        p_h h • ((1 + (Real.exp 1 - 1) • X t h) - NormedSpace.exp (X t h)) =
        (1 + (Real.exp 1 - 1) • ∑ h : Fin n → Fin b, p_h h • X t h) -
          ∑ h : Fin n → Fin b, p_h h • NormedSpace.exp (X t h) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, smul_add, Finset.sum_add_distrib,
        ← Finset.sum_smul, hp_sum, one_smul, smul_comm (p_h _) (Real.exp 1 - 1),
        ← Finset.smul_sum]
    rw [hpt_rw] at hpt
    have hexp_V : ((4 * (k : ℝ) / ((b : ℝ) * (L + 1))) • (Zᵀ * Z) -
        ∑ h : Fin n → Fin b, p_h h • X t h).PosSemidef := by
      have hK : (Zᵀ * Z).trace + 1 ≤ 4 * (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have h1 := (expect_blockVarMat_le hb hZ_op hK).smul (inv_nonneg.mpr hL1_pos.le)
      have htr_le : (∑ h : Fin n → Fin b, p_h h • ((L + 1)⁻¹ • blockVarMat Z h) -
          ∑ h : Fin n → Fin b, p_h h • X t h).PosSemidef := by
        rw [← Finset.sum_sub_distrib]
        refine posSemidef_sum Finset.univ _ fun h _ ↦ ?_
        rw [← smul_sub, ← smul_sub]
        exact ((truncBlockVarMat_bounds hZ_op hL h).2.2.smul (inv_nonneg.mpr hL1_pos.le)).smul
          (hp_nn h)
      have h1_rw : (L + 1)⁻¹ • ((4 * (k : ℝ) / (b : ℝ)) • (Zᵀ * Z) -
            ((b : ℝ) ^ n)⁻¹ • ∑ h : Fin n → Fin b, blockVarMat Z h) =
          (4 * (k : ℝ) / ((b : ℝ) * (L + 1))) • (Zᵀ * Z) -
            ∑ h : Fin n → Fin b, p_h h • ((L + 1)⁻¹ • blockVarMat Z h) := by
        rw [smul_sub, smul_smul, smul_smul, Finset.smul_sum]
        congr 1
        · congr 1; field_simp [hb_pos.ne', hL1_pos.ne']
        · refine Finset.sum_congr rfl fun h _ ↦ ?_; dsimp [p_h]; rw [smul_smul]; ring_nf
      rw [h1_rw] at h1
      exact posSemidef_sub_trans htr_le h1
    have he1_nn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he1_le2 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
    have hstep1 : (((Real.exp 1 - 1) * (4 * (k : ℝ) / ((b : ℝ) * (L + 1)))) • (Zᵀ * Z) -
        (Real.exp 1 - 1) • ∑ h : Fin n → Fin b, p_h h • X t h).PosSemidef := by
      have := hexp_V.smul he1_nn
      rwa [smul_sub, smul_smul] at this
    have hstep2 : (A t - ((Real.exp 1 - 1) * (4 * (k : ℝ) / ((b : ℝ) * (L + 1)))) •
        (Zᵀ * Z)).PosSemidef :=
      posSemidef_smul_sub_smul hG (by
        dsimp [α]
        have hpos : 0 ≤ 4 * (k : ℝ) / ((b : ℝ) * (L + 1)) := by positivity
        have h8 : 8 * (k : ℝ) / ((b : ℝ) * (L + 1)) = 2 * (4 * (k : ℝ) / ((b : ℝ) * (L + 1))) := by
          ring
        nlinarith)
    have hlin : ((1 + A t) -
        (1 + (Real.exp 1 - 1) • ∑ h : Fin n → Fin b, p_h h • X t h)).PosSemidef := by
      have h := posSemidef_sub_trans hstep1 hstep2
      convert h using 1; abel
    have hone := one_add_le_exp_posSemidef (hG.isHermitian.smul (IsSelfAdjoint.all α))
    exact posSemidef_sub_trans hpt (posSemidef_sub_trans hlin hone)
  have htropp := tropp_master_finite_real s (fun _ ↦ Fin n → Fin b)
    (fun _ ↦ p_h) (fun _ ↦ hp_nn) (fun _ ↦ hp_sum)
    X (fun t h ↦ (hX_psd t h).isHermitian)
    A (fun _ ↦ hG.isHermitian.smul (IsSelfAdjoint.all α)) hmgf
  have hprod_sum : ∑ h : Fin s → Fin n → Fin b, (∏ _t : Fin s, p_h (h _t)) = 1 := by
    have := (Fintype.prod_sum (fun (_ : Fin s) (q : Fin n → Fin b) ↦ p_h q)).symm
    simp_rw [hp_sum, Finset.prod_const_one] at this
    exact this
  have hsub_tr : ∑ h : Fin s → Fin n → Fin b, (∏ t : Fin s, p_h (h t)) *
        (NormedSpace.exp (∑ t : Fin s, X t (h t)) - 1).trace ≤
      (NormedSpace.exp (∑ t : Fin s, A t) - 1).trace := by
    simp_rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hprod_sum, one_mul]
    linarith
  let μv : ℝ := (s : ℝ) * α
  have hμv_nn : 0 ≤ μv := by positivity
  have hsumA : ∑ t : Fin s, A t = μv • (Zᵀ * Z) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
  have hsumA_psd : (∑ t : Fin s, A t).PosSemidef := by
    rw [hsumA]; exact hG.smul hμv_nn
  have hsumA_le : (μv • (1 : Matrix (Fin m) (Fin m) ℝ) - ∑ t : Fin s, A t).PosSemidef := by
    rw [hsumA, ← smul_sub]; exact h1Z.smul hμv_nn
  have hrhs_le : (NormedSpace.exp (∑ t : Fin s, A t) - 1).trace ≤
      Real.exp μv * (3 * (k : ℝ) * μv) := by
    have h1 := exp_sub_one_trace_le_of_posSemidef_le hsumA_psd hsumA_le
    have htrA : (∑ t : Fin s, A t).trace ≤ 3 * (k : ℝ) * μv := by
      rw [hsumA, Matrix.trace_smul, smul_eq_mul]
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left htrA (Real.exp_pos _).le)
  let tv : ℝ := 2 * μv + Real.log (24 * (k : ℝ) / δ) + 2
  by_cases hδ8 : 8 ≤ δ
  · have hprob_le1 : ((b : ℝ) ^ (s * n))⁻¹ *
        ((Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦
          Vmax ≤ spectralOpNorm (∑ t : Fin s, truncBlockVarMat Z L (h t))).card : ℝ) ≤ 1 := by
      have hcard_le : (Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦
          Vmax ≤ spectralOpNorm (∑ t : Fin s, truncBlockVarMat Z L (h t))).card ≤
          Fintype.card (Fin s → Fin n → Fin b) := Finset.card_le_univ _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        ← pow_mul, mul_comm n s] at hcard_le
      have hcast : ((Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦
          Vmax ≤ spectralOpNorm (∑ t : Fin s, truncBlockVarMat Z L (h t))).card : ℝ) ≤
          (b : ℝ) ^ (s * n) := by exact_mod_cast hcard_le
      have hbn : (0 : ℝ) < (b : ℝ) ^ (s * n) := by positivity
      calc ((b : ℝ) ^ (s * n))⁻¹ * _ ≤ ((b : ℝ) ^ (s * n))⁻¹ * (b : ℝ) ^ (s * n) :=
            mul_le_mul_of_nonneg_left hcast (inv_nonneg.mpr hbn.le)
        _ = 1 := inv_mul_cancel₀ hbn.ne'
    linarith
  push Not at hδ8
  have h24 : 3 ≤ 24 * (k : ℝ) / δ := by
    rw [le_div_iff₀ hδ0]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hlog_pos : 0 < Real.log (24 * (k : ℝ) / δ) := Real.log_pos (by linarith)
  have htv_ge2 : 2 ≤ tv := by dsimp [tv]; linarith
  have htv_pos : 0 < tv := by linarith
  have hexp_tv_half : Real.exp tv / 2 ≤ Real.exp tv - 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp tv := by linarith [Real.add_one_le_exp tv]
    linarith
  let Bad := Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦
    Vmax ≤ spectralOpNorm (∑ t : Fin s, truncBlockVarMat Z L (h t))
  have hmarkov : (Real.exp tv / 2) * (((b : ℝ) ^ (s * n))⁻¹ * (Bad.card : ℝ)) ≤
      ∑ h : Fin s → Fin n → Fin b, (∏ t : Fin s, p_h (h t)) *
        (NormedSpace.exp (∑ t : Fin s, X t (h t)) - 1).trace := by
    have hprod_eq : ∀ h : Fin s → Fin n → Fin b,
        (∏ t : Fin s, p_h (h t)) = ((b : ℝ) ^ (s * n))⁻¹ := by
      intro h
      simp only [p_h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul,
        mul_comm n s]
    have hsum_bad : (Real.exp tv / 2) * (((b : ℝ) ^ (s * n))⁻¹ * (Bad.card : ℝ)) =
        ∑ h ∈ Bad, (∏ t : Fin s, p_h (h t)) * (Real.exp tv / 2) := by
      simp_rw [hprod_eq, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_bad]
    calc ∑ h ∈ Bad, (∏ t : Fin s, p_h (h t)) * (Real.exp tv / 2)
        ≤ ∑ h ∈ Bad, (∏ t : Fin s, p_h (h t)) *
            (NormedSpace.exp (∑ t : Fin s, X t (h t)) - 1).trace := by
          refine Finset.sum_le_sum fun h hh ↦ mul_le_mul_of_nonneg_left ?_
            (Finset.prod_nonneg fun t _ ↦ hp_nn (h t))
          have hsumX_psd : (∑ t : Fin s, X t (h t)).PosSemidef :=
            posSemidef_sum Finset.univ _ fun t _ ↦ hX_psd t (h t)
          have hge := (exp_sub_one_trace_ge_of_posSemidef_opNorm hsumX_psd zero_le_one).2 htv_pos
          have hop : tv ≤ spectralOpNorm (∑ t : Fin s, X t (h t)) := by
            have hsmul : ∑ t : Fin s, X t (h t) =
                (L + 1)⁻¹ • ∑ t : Fin s, truncBlockVarMat Z L (h t) := by
              simp [X, Finset.smul_sum]
            rw [hsmul, spectralOpNorm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL1_pos.le)]
            have hV_eq : Vmax = (L + 1) * tv := by
              dsimp [Vmax, tv, μv, α]
              field_simp [hb_pos.ne', hL1_pos.ne']
              ring
            have hbad := (Finset.mem_filter.mp hh).2
            rw [hV_eq] at hbad
            have := mul_le_mul_of_nonneg_left hbad (inv_nonneg.mpr hL1_pos.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hL1_pos.ne', one_mul] at this
          have h1 := hge hop
          simp only [one_mul, one_smul] at h1
          exact hexp_tv_half.trans h1
      _ ≤ ∑ h : Fin s → Fin n → Fin b, (∏ t : Fin s, p_h (h t)) *
            (NormedSpace.exp (∑ t : Fin s, X t (h t)) - 1).trace :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ ↦
            mul_nonneg (Finset.prod_nonneg fun t _ ↦ hp_nn (h t)) (by
              have hsumX_psd : (∑ t : Fin s, X t (h t)).PosSemidef :=
                posSemidef_sum Finset.univ _ fun t _ ↦ hX_psd t (h t)
              simpa using (exp_sub_one_trace_ge_of_posSemidef_opNorm hsumX_psd zero_le_one).1)
  have hcomb : (Real.exp tv / 2) * (((b : ℝ) ^ (s * n))⁻¹ * (Bad.card : ℝ)) ≤
      Real.exp μv * (3 * (k : ℝ) * μv) := hmarkov.trans (hsub_tr.trans hrhs_le)
  have hdiv : ((b : ℝ) ^ (s * n))⁻¹ * (Bad.card : ℝ) ≤
      6 * (k : ℝ) * (μv * Real.exp (-μv)) * Real.exp (2 * μv - tv) := by
    have hpos : 0 < Real.exp tv / 2 := by positivity
    have h1 : ((b : ℝ) ^ (s * n))⁻¹ * (Bad.card : ℝ) ≤
        Real.exp μv * (3 * (k : ℝ) * μv) / (Real.exp tv / 2) := (le_div_iff₀' hpos).mpr hcomb
    refine h1.trans_eq ?_
    have hexp_eq : Real.exp μv / Real.exp tv = Real.exp (-μv) * Real.exp (2 * μv - tv) := by
      rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
    calc Real.exp μv * (3 * (k : ℝ) * μv) / (Real.exp tv / 2)
        = 6 * (k : ℝ) * μv * (Real.exp μv / Real.exp tv) := by ring
      _ = 6 * (k : ℝ) * μv * (Real.exp (-μv) * Real.exp (2 * μv - tv)) := by rw [hexp_eq]
      _ = 6 * (k : ℝ) * (μv * Real.exp (-μv)) * Real.exp (2 * μv - tv) := by ring
  have hμe : μv * Real.exp (-μv) ≤ 1 := by
    have h1 := Real.add_one_le_exp μv
    have h2 := mul_le_mul_of_nonneg_right (show μv ≤ Real.exp μv by linarith)
      (Real.exp_pos (-μv)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    exact h2
  have hexp_tail : Real.exp (2 * μv - tv) ≤ δ / (24 * (k : ℝ)) * Real.exp (-2) := by
    have harg : 2 * μv - tv = -Real.log (24 * (k : ℝ) / δ) + (-2) := by dsimp [tv]; ring
    rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have he2 : Real.exp (-2) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
    linarith
  have hfinal : 6 * (k : ℝ) * (μv * Real.exp (-μv)) * Real.exp (2 * μv - tv) ≤ δ / 8 := by
    calc 6 * (k : ℝ) * (μv * Real.exp (-μv)) * Real.exp (2 * μv - tv)
        ≤ 6 * (k : ℝ) * 1 * (δ / (24 * (k : ℝ)) * (1 / 2)) := by
          gcongr
          exact hexp_tail.trans (mul_le_mul_of_nonneg_left he2 (by positivity))
      _ = δ / 8 := by field_simp [hk_pos.ne']; ring
  exact hdiv.trans hfinal

/-- **Trace Chernoff bound** on `tr(∑ t, truncBlockVarMat Z L (h t))` via
`fin_chernoff_bounded_sum`. -/
theorem osnap_varSum_trace_tail {n m s b k : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b)
    {Z : Matrix (Fin n) (Fin m) ℝ} (hZ_op : spectralOpNorm Z ≤ 1)
    (hZ_tr : (Zᵀ * Z).trace ≤ 3 * (k : ℝ))
    {L δ : ℝ} (hL : 0 ≤ L) (hδ0 : 0 < δ) :
    let Vmax := 16 * (s : ℝ) * (k : ℝ) / (b : ℝ) +
      (L + 1) * (Real.log (24 * (k : ℝ) / δ) + 2)
    ((b : ℝ) ^ (s * n))⁻¹ *
        ((@Finset.filter _ (fun h : Fin s → Fin n → Fin b ↦
          3 * (k : ℝ) * Vmax ≤ (∑ t : Fin s, truncBlockVarMat Z L (h t)).trace)
          (Classical.decPred _) Finset.univ).card : ℝ) ≤
      δ / 8 := by
  classical
  intro Vmax
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hL1_pos : 0 < L + 1 := by linarith
  have hD_pos : 0 < 3 * (k : ℝ) * (L + 1) := by positivity
  let p_h : (Fin n → Fin b) → ℝ := fun _ ↦ ((b : ℝ) ^ n)⁻¹
  have hp_nn : ∀ h : Fin n → Fin b, 0 ≤ p_h h := fun _ ↦ by positivity
  have hp_sum : ∑ h : Fin n → Fin b, p_h h = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_pow]
    exact mul_inv_cancel₀ (pow_ne_zero n hb_pos.ne')
  let f : Fin s → (Fin n → Fin b) → ℝ :=
    fun _ h ↦ (truncBlockVarMat Z L h).trace / (3 * (k : ℝ) * (L + 1))
  have hf0 : ∀ t h, 0 ≤ f t h := fun _ h ↦
    div_nonneg (posSemidef_trace_nonneg (truncBlockVarMat_bounds hZ_op hL h).1) hD_pos.le
  have hf1 : ∀ t h, f t h ≤ 1 := fun _ h ↦ by
    rw [div_le_one hD_pos]
    have htr_sub := posSemidef_trace_nonneg (truncBlockVarMat_bounds hZ_op hL h).2.1
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at htr_sub
    nlinarith
  let μtr : ℝ := 4 * (s : ℝ) * (k : ℝ) / ((b : ℝ) * (L + 1))
  have hμ_le : ∑ t : Fin s, ∑ h : Fin n → Fin b, p_h h * f t h ≤ μtr := by
    have h1block : ∑ h : Fin n → Fin b, p_h h * (truncBlockVarMat Z L h).trace ≤
        (4 * (k : ℝ) / (b : ℝ)) * (3 * (k : ℝ)) := by
      have hK : (Zᵀ * Z).trace + 1 ≤ 4 * (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have hE := expect_blockVarMat_le hb hZ_op hK
      have htr_E := posSemidef_trace_nonneg hE
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sum,
        smul_eq_mul, smul_eq_mul] at htr_E
      have htr_trunc : ∑ h : Fin n → Fin b, p_h h * (truncBlockVarMat Z L h).trace ≤
          ((b : ℝ) ^ n)⁻¹ * ∑ h : Fin n → Fin b, (blockVarMat Z h).trace := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := posSemidef_trace_nonneg (truncBlockVarMat_bounds hZ_op hL h).2.2
        rw [Matrix.trace_sub] at this; linarith
      have hmul := mul_le_mul_of_nonneg_left hZ_tr (show 0 ≤ 4 * (k : ℝ) / (b : ℝ) by positivity)
      linarith
    have h1f : ∀ t : Fin s, ∑ h : Fin n → Fin b, p_h h * f t h ≤
        4 * (k : ℝ) / ((b : ℝ) * (L + 1)) := by
      intro t
      have hrw : ∑ h : Fin n → Fin b, p_h h * f t h =
          (∑ h : Fin n → Fin b, p_h h * (truncBlockVarMat Z L h).trace) /
            (3 * (k : ℝ) * (L + 1)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun h _ ↦ by dsimp [f]; ring
      rw [hrw, div_le_iff₀ hD_pos]
      calc ∑ h : Fin n → Fin b, p_h h * (truncBlockVarMat Z L h).trace
          ≤ (4 * (k : ℝ) / (b : ℝ)) * (3 * (k : ℝ)) := h1block
        _ = 4 * (k : ℝ) / ((b : ℝ) * (L + 1)) * (3 * (k : ℝ) * (L + 1)) := by
            field_simp [hb_pos.ne', hL1_pos.ne']
    calc ∑ t : Fin s, ∑ h : Fin n → Fin b, p_h h * f t h
        ≤ ∑ _t : Fin s, 4 * (k : ℝ) / ((b : ℝ) * (L + 1)) := Finset.sum_le_sum fun t _ ↦ h1f t
      _ = μtr := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
          dsimp [μtr]; ring
  let t_tr : ℝ := Vmax / (L + 1)
  have hch := fin_chernoff_bounded_sum (m := s) (Ω := fun _ ↦ Fin n → Fin b)
    (fun _ ↦ p_h) (fun _ ↦ hp_nn) (fun _ ↦ hp_sum) f hf0 hf1 hμ_le one_pos (t := t_tr)
  have hsub_filter : (Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦
        3 * (k : ℝ) * Vmax ≤ (∑ t : Fin s, truncBlockVarMat Z L (h t)).trace) =
      Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦ t_tr ≤ ∑ t : Fin s, f t (h t) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum_f : ∑ t : Fin s, f t (h t) =
        (∑ t : Fin s, truncBlockVarMat Z L (h t)).trace / (3 * (k : ℝ) * (L + 1)) := by
      rw [Matrix.trace_sum, Finset.sum_div]
    rw [hsum_f, le_div_iff₀ hD_pos]
    have ht_eq : t_tr * (3 * (k : ℝ) * (L + 1)) = 3 * (k : ℝ) * Vmax := by
      dsimp [t_tr]; field_simp [hL1_pos.ne']
    rw [ht_eq]
  have hlhs : ∑ h ∈ (Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦
        t_tr ≤ ∑ t : Fin s, f t (h t)), (∏ t : Fin s, p_h (h t)) =
      ((b : ℝ) ^ (s * n))⁻¹ *
        ((Finset.univ.filter fun h : Fin s → Fin n → Fin b ↦
          3 * (k : ℝ) * Vmax ≤ (∑ t : Fin s, truncBlockVarMat Z L (h t)).trace).card : ℝ) := by
    rw [← hsub_filter]
    simp only [p_h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, ← pow_mul,
      mul_comm n s, Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm]
  rw [hlhs] at hch
  refine hch.trans ?_
  have he1 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
  have hμ_nn : 0 ≤ μtr := by positivity
  have ht_eq : t_tr = 4 * μtr + Real.log (24 * (k : ℝ) / δ) + 2 := by
    dsimp [t_tr, Vmax, μtr]
    field_simp [hb_pos.ne', hL1_pos.ne']
    ring
  have hexp_le : -(1 * t_tr) + (Real.exp 1 - 1) * μtr ≤ -Real.log (8 / δ) := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog_le : Real.log (8 / δ) ≤ Real.log (24 * (k : ℝ) / δ) :=
      Real.log_le_log (by positivity) (by
        rw [div_le_div_iff₀ hδ0 hδ0]; nlinarith)
    rw [ht_eq]
    nlinarith
  calc Real.exp (-(1 * t_tr) + (Real.exp 1 - 1) * μtr)
      ≤ Real.exp (-Real.log (8 / δ)) := Real.exp_le_exp.mpr hexp_le
    _ = δ / 8 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

end

end Papers.arxiv_2408_08494
