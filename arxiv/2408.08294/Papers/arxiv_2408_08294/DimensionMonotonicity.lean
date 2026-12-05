module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark K. Transtrum, Gus L. W. Hart, Tyler J.
   Jarvis, Jared P. Whitehead, "eGAD! double descent is explained by Generalized Aliasing
   Decomposition", arXiv:2408.08294, https://arxiv.org/abs/2408.08294. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2408_08294.Decomposition
public import TauCeti.Analysis.Matrix.EuclideanLin

import TauCeti.Analysis.InnerProductSpace.MoorePenrose

/-!
# Dimension Monotonicity of Data Insufficiency, Model Insufficiency, and Unmodeled Blocks

Formalizes the prefix and tail design-matrix slices `M_TM(m)` and `M_TU(m)` (`arXiv:2408.08294`,
Section 2.3), kernel nesting `N(m) ⊆ N(m+1)`, monotonicity of data insufficiency `‖P_{N(m)} θ_M‖`,
stepwise decrease of model insufficiency `‖θ_U‖²` (both finite-dimensional and `ℓ²`), and
nonincreasingness of `‖M_TU(m)‖` (both finite-dimensional `tailMatrix` and infinite-dimensional
`ℓ²` `tailOp`).

## Main declarations

- `Papers.«arxiv-2408.08294».prefixMatrix`, `Papers.«arxiv-2408.08294».tailMatrix`,
  `Papers.«arxiv-2408.08294».embedPrefix`, `Papers.«arxiv-2408.08294».tailShift`,
  `Papers.«arxiv-2408.08294».tailOp`: prefix/tail design matrix slices, zero-padding embedding,
  and infinite-dimensional `ℓ²` right-shift and unmodeled tail operator.
- `Papers.«arxiv-2408.08294».one_sub_pinv_mul_toEuclideanLin_eq_starProjection_ker`,
  `Papers.«arxiv-2408.08294».ker_prefixMatrix_mono`,
  `Papers.«arxiv-2408.08294».norm_dataInsufficiency_prefixMatrix_mono`,
  `Papers.«arxiv-2408.08294».norm_one_sub_pinv_mul_prefixMatrix_mono`: kernel monotonicity and
  nondecreasingness of data insufficiency in `m`.
- `Papers.«arxiv-2408.08294».sq_norm_modelInsufficiency_step`,
  `Papers.«arxiv-2408.08294».tsum_sq_norm_modelInsufficiency_step`: exact stepwise drop
  `‖θ_m‖²` of model insufficiency.
- `Papers.«arxiv-2408.08294».l2_opNorm_tailMatrix_antitone`,
  `Papers.«arxiv-2408.08294».norm_tailOp_antitone`,
  `Papers.«arxiv-2408.08294».norm_tailOp_le`,
  `Papers.«arxiv-2408.08294».dropCol`,
  `Papers.«arxiv-2408.08294».l2_opNorm_dropCol_le`: monotonicity of `‖M_TU‖` under moving columns
  out of the unmodeled block.

## Source correspondence

- Section `\ref{sec:data_insufficiency}` (monotonicity of `P_{N(m)} θ_{M(m)}`):
  `Papers.«arxiv-2408.08294».prefixMatrix`, `Papers.«arxiv-2408.08294».ker_prefixMatrix_mono`,
  `Papers.«arxiv-2408.08294».norm_dataInsufficiency_prefixMatrix_mono`,
  `Papers.«arxiv-2408.08294».norm_one_sub_pinv_mul_prefixMatrix_mono`.
- Section `\ref{sec:model_insufficiency}` (stepwise decrease of `‖θ_U‖²`):
  `Papers.«arxiv-2408.08294».sq_norm_modelInsufficiency_step`,
  `Papers.«arxiv-2408.08294».tsum_sq_norm_modelInsufficiency_step`.
- Theorem `\label{thm:main}` (part 1, `‖M_TU‖` never increases):
  `Papers.«arxiv-2408.08294».tailMatrix`,
  `Papers.«arxiv-2408.08294».l2_opNorm_tailMatrix_antitone`,
  `Papers.«arxiv-2408.08294».tailShift`,
  `Papers.«arxiv-2408.08294».tailOp`,
  `Papers.«arxiv-2408.08294».norm_tailOp_antitone`,
  `Papers.«arxiv-2408.08294».norm_tailOp_le`,
  `Papers.«arxiv-2408.08294».l2_opNorm_dropCol_le`.

## Formalization notes

None.
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2408_08294

/-! ### 1. Prefix/Tail Column Slices and Zero-Padding Embedding -/

section PrefixAndTail

/-- Design matrix `M_TM(m) : Matrix (Fin n) (Fin m) 𝕜` built from the first `m` columns of
`φ : ℕ → Fin n → 𝕜`. -/
def prefixMatrix {𝕜 : Type*} (n : ℕ) (φ : ℕ → Fin n → 𝕜) (m : ℕ) :
    Matrix (Fin n) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ φ j.1 i

theorem prefixMatrix_def {𝕜 : Type*} (n : ℕ) (φ : ℕ → Fin n → 𝕜) (m : ℕ) :
    prefixMatrix n φ m = Matrix.of fun i j ↦ φ j.1 i := rfl

@[simp, grind =]
theorem prefixMatrix_apply {𝕜 : Type*} (n : ℕ) (φ : ℕ → Fin n → 𝕜) (m : ℕ)
    (i : Fin n) (j : Fin m) :
    prefixMatrix n φ m i j = φ j.1 i := rfl

/-- Unmodeled training block `M_TU(m)` formed by columns `m, m + 1, ..., N - 1` of `φ`. -/
def tailMatrix {𝕜 : Type*} (n : ℕ) (φ : ℕ → Fin n → 𝕜) (N m : ℕ) :
    Matrix (Fin n) (Fin (N - m)) 𝕜 :=
  Matrix.of fun i j ↦ φ (m + j.1) i

theorem tailMatrix_def {𝕜 : Type*} (n : ℕ) (φ : ℕ → Fin n → 𝕜) (N m : ℕ) :
    tailMatrix n φ N m = Matrix.of fun i j ↦ φ (m + j.1) i := rfl

@[simp, grind =]
theorem tailMatrix_apply {𝕜 : Type*} (n : ℕ) (φ : ℕ → Fin n → 𝕜) (N m : ℕ)
    (i : Fin n) (j : Fin (N - m)) :
    tailMatrix n φ N m i j = φ (m + j.1) i := rfl

/-- Remove column `k` from a matrix `U : Matrix (Fin n) (Fin (m + 1)) 𝕜`. -/
def dropCol {𝕜 : Type*} {n m : ℕ} (U : Matrix (Fin n) (Fin (m + 1)) 𝕜) (k : Fin (m + 1)) :
    Matrix (Fin n) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ U i (k.succAbove j)

theorem dropCol_def {𝕜 : Type*} {n m : ℕ} (U : Matrix (Fin n) (Fin (m + 1)) 𝕜) (k : Fin (m + 1)) :
    dropCol U k = Matrix.of fun i j ↦ U i (k.succAbove j) := rfl

@[simp, grind =]
theorem dropCol_apply {𝕜 : Type*} {n m : ℕ} (U : Matrix (Fin n) (Fin (m + 1)) 𝕜)
    (k : Fin (m + 1)) (i : Fin n) (j : Fin m) :
    dropCol U k i j = U i (k.succAbove j) := rfl

/-- Zero-padding linear isometry embedding `EuclideanSpace 𝕜 (Fin m)` into
`EuclideanSpace 𝕜 (Fin (m + 1))`. -/
noncomputable def embedPrefix {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) :
    EuclideanSpace 𝕜 (Fin m) →ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin (m + 1)) where
  toFun x := WithLp.toLp 2 (Fin.lastCases (0 : 𝕜) x.ofLp)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext j
    induction j using Fin.lastCases <;> simp
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext j
    induction j using Fin.lastCases <;> simp
  norm_map' x := by
    have hsq : ‖(WithLp.toLp 2 (Fin.lastCases (0 : 𝕜) x.ofLp) :
        EuclideanSpace 𝕜 (Fin (m + 1)))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp]
theorem embedPrefix_apply_castSucc {𝕜 : Type*} [RCLike 𝕜] (m : ℕ)
    (x : EuclideanSpace 𝕜 (Fin m)) (j : Fin m) :
    embedPrefix (𝕜 := 𝕜) m x j.castSucc = x j := by
  change Fin.lastCases (0 : 𝕜) x.ofLp j.castSucc = x j
  simp

@[simp]
theorem embedPrefix_apply_last {𝕜 : Type*} [RCLike 𝕜] (m : ℕ) (x : EuclideanSpace 𝕜 (Fin m)) :
    embedPrefix (𝕜 := 𝕜) m x (Fin.last m) = 0 := by
  dsimp [embedPrefix]
  exact Fin.lastCases_last

end PrefixAndTail

/-! ### 2. Data and Model Insufficiency Monotonicity -/

section InsufficiencyMonotonicity

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Matrix-level data insufficiency `P_N(m) = 1 - M_TM(m)⁺ M_TM(m)` equals the orthogonal
projection onto `ker(M_TM(m))`. -/
theorem one_sub_pinv_mul_toEuclideanLin_eq_starProjection_ker
    {n m : ℕ} (A : Matrix (Fin n) (Fin m) 𝕜) :
    (1 - A.pinv * A).toEuclideanLin =
      (LinearMap.ker A.toEuclideanLin).starProjection.toLinearMap := by
  have hmp : LinearMap.IsMoorePenroseInverse A.toEuclideanLin A.pinv.toEuclideanLin :=
    Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose
      (Matrix.isMoorePenroseInverse_pinv A).1
      (Matrix.isMoorePenroseInverse_pinv A).2.1
      (Matrix.isMoorePenroseInverse_pinv A).2.2.1
      (Matrix.isMoorePenroseInverse_pinv A).2.2.2
  have hsub_apply : ∀ x : EuclideanSpace 𝕜 (Fin m),
      (1 - A.pinv * A).toEuclideanLin x = x - A.pinv.toEuclideanLin (A.toEuclideanLin x) := by
    intro x
    apply WithLp.ofLp_injective 2
    change (1 - A.pinv * A) *ᵥ x.ofLp = x.ofLp - A.pinv *ᵥ (A *ᵥ x.ofLp)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have horth : ∀ x : EuclideanSpace 𝕜 (Fin m),
      x - (1 - A.pinv * A).toEuclideanLin x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    intro x
    rw [hsub_apply x, sub_sub_cancel, Submodule.mem_orthogonal]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    have h2 := hmp.apply_apply_apply' (A.toEuclideanLin x)
    have hsym := hmp.isSymmetric_comp' z (A.pinv.toEuclideanLin (A.toEuclideanLin x))
    simp only [LinearMap.comp_apply] at h2 hsym
    rw [← h2, ← hsym, hz, map_zero, inner_zero_left]
  have hker : ∀ x : EuclideanSpace 𝕜 (Fin m),
      (1 - A.pinv * A).toEuclideanLin x ∈ LinearMap.ker A.toEuclideanLin := by
    intro x
    rw [LinearMap.mem_ker]
    apply WithLp.ofLp_injective 2
    change A *ᵥ ((1 - A.pinv * A) *ᵥ x.ofLp) = 0
    have hzero : A * (1 - A.pinv * A) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        (Matrix.isMoorePenroseInverse_pinv A).isInnerInverse.mul_mul_eq_self, sub_self]
    rw [Matrix.mulVec_mulVec, hzero, Matrix.zero_mulVec]
  refine LinearMap.ext fun x ↦ ?_
  exact (Submodule.eq_starProjection_of_mem_orthogonal (hker x) (horth x)).symm

/-- Kernel inclusion `N(m) ⊆ N(m + 1)` under zero-padding `embedPrefix`. -/
theorem ker_prefixMatrix_mono (n : ℕ) (φ : ℕ → Fin n → 𝕜) (m : ℕ) :
    (LinearMap.ker (prefixMatrix n φ m).toEuclideanLin).map
        (embedPrefix (𝕜 := 𝕜) m).toLinearMap ≤
      LinearMap.ker (prefixMatrix n φ (m + 1)).toEuclideanLin := by
  rintro _ ⟨x, hx, rfl⟩
  change (prefixMatrix n φ m).toEuclideanLin x = 0 at hx
  change (prefixMatrix n φ (m + 1)).toEuclideanLin (embedPrefix (𝕜 := 𝕜) m x) = 0
  apply WithLp.ofLp_injective 2
  ext i
  have h0 : ((prefixMatrix n φ m).toEuclideanLin x) i = 0 := congrArg (fun v ↦ v i) hx
  dsimp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at h0
  change ((prefixMatrix n φ (m + 1)) *ᵥ (embedPrefix (𝕜 := 𝕜) m x).ofLp) i = 0
  dsimp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_castSucc]
  simp only [prefixMatrix_apply, Fin.val_castSucc, Fin.val_last] at h0 ⊢
  have hlast : (embedPrefix (𝕜 := 𝕜) m x).ofLp (Fin.last m) = 0 :=
    embedPrefix_apply_last m x
  have hcast : ∀ j : Fin m, (embedPrefix (𝕜 := 𝕜) m x).ofLp j.castSucc = x.ofLp j :=
    fun j ↦ embedPrefix_apply_castSucc m x j
  simp only [hlast, mul_zero, add_zero]
  simpa only [hcast] using h0

/-- **Monotonicity of data insufficiency in `m`**: for any parameter sequence `θ : ℕ → 𝕜`,
`‖P_{N(m)} θ_{M(m)}‖ ≤ ‖P_{N(m + 1)} θ_{M(m + 1)}‖`. -/
theorem norm_dataInsufficiency_prefixMatrix_mono (n : ℕ) (φ : ℕ → Fin n → 𝕜) (θ : ℕ → 𝕜)
    (m : ℕ) :
    ‖(LinearMap.ker (prefixMatrix n φ m).toEuclideanLin).starProjection
        (WithLp.toLp 2 fun j : Fin m ↦ θ j.1)‖ ≤
      ‖(LinearMap.ker (prefixMatrix n φ (m + 1)).toEuclideanLin).starProjection
        (WithLp.toLp 2 fun j : Fin (m + 1) ↦ θ j.1)‖ := by
  set Km := LinearMap.ker (prefixMatrix n φ m).toEuclideanLin
  set Km1 := LinearMap.ker (prefixMatrix n φ (m + 1)).toEuclideanLin
  set v : EuclideanSpace 𝕜 (Fin m) := WithLp.toLp 2 fun j : Fin m ↦ θ j.1
  set v1 : EuclideanSpace 𝕜 (Fin (m + 1)) := WithLp.toLp 2 fun j : Fin (m + 1) ↦ θ j.1
  set p := Km.starProjection v
  have hp_mem : p ∈ Km := Submodule.starProjection_apply_mem Km v
  have hp1_mem : embedPrefix m p ∈ Km1 :=
    ker_prefixMatrix_mono n φ m (Submodule.mem_map_of_mem hp_mem)
  have hp_norm : ‖embedPrefix m p‖ = ‖p‖ := (embedPrefix m).norm_map p
  have hdiff_inner : ⟪v1 - embedPrefix m p, embedPrefix m p⟫_𝕜 = 0 := by
    have hv1_diff : ⟪v1, embedPrefix m p⟫_𝕜 = ⟪v, p⟫_𝕜 := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
      have hlast : ⟪v1 (Fin.last m), embedPrefix (𝕜 := 𝕜) m p (Fin.last m)⟫_𝕜 = 0 := by
        rw [embedPrefix_apply_last, inner_zero_right]
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [embedPrefix_apply_castSucc]
      rfl
    have hemb : ⟪embedPrefix m p, embedPrefix m p⟫_𝕜 = ⟪p, p⟫_𝕜 :=
      (embedPrefix m).inner_map_map p p
    rw [inner_sub_left, hv1_diff, hemb]
    have hvp : ⟪v - p, p⟫_𝕜 = 0 := Submodule.starProjection_inner_eq_zero v p hp_mem
    rwa [inner_sub_left] at hvp
  have hmin_sq : ‖v1 - Km1.starProjection v1‖ ^ 2 ≤ ‖v1 - embedPrefix m p‖ ^ 2 := by
    have hproj_diff : Km1.starProjection v1 - embedPrefix m p ∈ Km1 :=
      Km1.sub_mem (Submodule.starProjection_apply_mem Km1 v1) hp1_mem
    have horth_min :
        ⟪v1 - Km1.starProjection v1, Km1.starProjection v1 - embedPrefix m p⟫_𝕜 = 0 :=
      Submodule.starProjection_inner_eq_zero v1 _ hproj_diff
    have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (v1 - Km1.starProjection v1) (Km1.starProjection v1 - embedPrefix m p) horth_min
    have hsum_eq : (v1 - Km1.starProjection v1) + (Km1.starProjection v1 - embedPrefix m p) =
        v1 - embedPrefix m p := by abel
    rw [hsum_eq, ← sq, ← sq, ← sq] at hs
    linarith [sq_nonneg ‖Km1.starProjection v1 - embedPrefix m p‖]
  have horth_v1 : ‖v1‖ ^ 2 = ‖v1 - Km1.starProjection v1‖ ^ 2 + ‖Km1.starProjection v1‖ ^ 2 := by
    have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (v1 - Km1.starProjection v1) (Km1.starProjection v1)
      (Submodule.starProjection_inner_eq_zero v1 _ (Submodule.starProjection_apply_mem Km1 v1))
    rw [sub_add_cancel, ← sq, ← sq, ← sq] at hs
    exact hs
  have horth_p : ‖v1‖ ^ 2 = ‖v1 - embedPrefix m p‖ ^ 2 + ‖embedPrefix m p‖ ^ 2 := by
    have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (v1 - embedPrefix m p) (embedPrefix m p) hdiff_inner
    rw [sub_add_cancel, ← sq, ← sq, ← sq] at hs
    exact hs
  have hpyth : ‖embedPrefix m p‖ ^ 2 ≤ ‖Km1.starProjection v1‖ ^ 2 := by linarith
  rw [hp_norm] at hpyth
  exact le_of_sq_le_sq hpyth (norm_nonneg _)

/-- Matrix-product formulation of data insufficiency monotonicity:
`‖(1 - M_TM(m)⁺ M_TM(m)) θ_{M(m)}‖ ≤ ‖(1 - M_TM(m+1)⁺ M_TM(m+1)) θ_{M(m+1)}‖`. -/
theorem norm_one_sub_pinv_mul_prefixMatrix_mono (n : ℕ) (φ : ℕ → Fin n → 𝕜) (θ : ℕ → 𝕜)
    (m : ℕ) :
    ‖(1 - (prefixMatrix n φ m).pinv * prefixMatrix n φ m).toEuclideanLin
        (WithLp.toLp 2 fun j : Fin m ↦ θ j.1)‖ ≤
      ‖(1 - (prefixMatrix n φ (m + 1)).pinv * prefixMatrix n φ (m + 1)).toEuclideanLin
        (WithLp.toLp 2 fun j : Fin (m + 1) ↦ θ j.1)‖ := by
  have hm := congrArg (fun f ↦ f (WithLp.toLp 2 fun j : Fin m ↦ θ j.1))
    (one_sub_pinv_mul_toEuclideanLin_eq_starProjection_ker (prefixMatrix n φ m))
  have hm1 := congrArg (fun f ↦ f (WithLp.toLp 2 fun j : Fin (m + 1) ↦ θ j.1))
    (one_sub_pinv_mul_toEuclideanLin_eq_starProjection_ker (prefixMatrix n φ (m + 1)))
  rw [hm, hm1]
  exact norm_dataInsufficiency_prefixMatrix_mono n φ θ m

/-- Squared model insufficiency error on `Fin N` drops by `‖θ_m‖²` when moving coordinate `m`
from the unmodeled space to the modeled space. -/
theorem sq_norm_modelInsufficiency_step {N : ℕ} (θ : Fin N → 𝕜) {m : ℕ} (hm : m < N) :
    ‖(WithLp.toLp 2 (fun j : Fin (N - m) ↦ θ ⟨m + j.1, by omega⟩) :
        EuclideanSpace 𝕜 (Fin (N - m)))‖ ^ 2 =
      ‖θ ⟨m, hm⟩‖ ^ 2 +
        ‖(WithLp.toLp 2 (fun j : Fin (N - (m + 1)) ↦ θ ⟨m + 1 + j.1, by omega⟩) :
          EuclideanSpace 𝕜 (Fin (N - (m + 1))))‖ ^ 2 := by
  have hsplit : N - m = (N - (m + 1)) + 1 := by omega
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsum :
      (∑ j : Fin (N - m), ‖θ ⟨m + j.1, by omega⟩‖ ^ 2) =
        ‖θ ⟨m, hm⟩‖ ^ 2 + ∑ j : Fin (N - (m + 1)), ‖θ ⟨m + 1 + j.1, by omega⟩‖ ^ 2 := by
    let e : Fin (N - m) ≃ Fin (N - (m + 1) + 1) := finCongr hsplit
    have heq : (∑ j : Fin (N - m), ‖θ ⟨m + j.1, by omega⟩‖ ^ 2) =
        ∑ k : Fin (N - (m + 1) + 1), ‖θ ⟨m + k.1, by omega⟩‖ ^ 2 := by
      refine Equiv.sum_comp e.symm (fun j ↦ ‖θ ⟨m + j.1, by omega⟩‖ ^ 2) |>.symm.trans ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [e]
    rw [heq, Fin.sum_univ_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : (⟨m + j.succ.1, by omega⟩ : Fin N) = ⟨m + 1 + j.1, by omega⟩ :=
      Fin.ext (by simp [Fin.val_succ]; omega)
    congr 2
    rw [hij]
  simpa only [WithLp.ofLp_toLp] using hsum

/-- Infinite-dimensional (`ℓ²`) model insufficiency step: moving coordinate `m` out of `U` reduces
`∑' j, ‖θ (m + j)‖²` by exactly `‖θ m‖²`. -/
theorem tsum_sq_norm_modelInsufficiency_step (θ : ℕ → 𝕜)
    (hs : Summable fun k ↦ ‖θ k‖ ^ 2) (m : ℕ) :
    (∑' j : ℕ, ‖θ (m + j)‖ ^ 2) = ‖θ m‖ ^ 2 + ∑' j : ℕ, ‖θ (m + 1 + j)‖ ^ 2 := by
  have hs_shift : Summable fun j : ℕ ↦ ‖θ (m + j)‖ ^ 2 := by
    simpa only [add_comm m] using (summable_nat_add_iff m).mpr hs
  rw [hs_shift.tsum_eq_zero_add, add_zero]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [add_assoc, add_comm 1 j, ← add_assoc]

end InsufficiencyMonotonicity

/-! ### 3. Monotonicity of Unmodeled Block Norm `‖M_TU‖` (`thm:main` Part 1) -/

section TailMonotonicity

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Moving columns from `M_TU` into `M_TM` never increases `‖M_TU(m)‖`. -/
theorem l2_opNorm_tailMatrix_antitone (n : ℕ) (φ : ℕ → Fin n → 𝕜) (N : ℕ) :
    Antitone fun m ↦ ‖tailMatrix n φ N m‖ := by
  intro m₁ m₂ hm
  dsimp only
  rw [← Matrix.l2_opNorm_conjTranspose (tailMatrix n φ N m₂),
    ← Matrix.l2_opNorm_conjTranspose (tailMatrix n φ N m₁),
    Matrix.l2_opNorm_def ((tailMatrix n φ N m₂)ᴴ),
    Matrix.l2_opNorm_def ((tailMatrix n φ N m₁)ᴴ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := 𝕜)).trans LinearMap.toContinuousLinearMap)
        (tailMatrix n φ N m₂)ᴴ x‖ ^ 2 ≤
      ‖((Matrix.toEuclideanLin (𝕜 := 𝕜)).trans LinearMap.toContinuousLinearMap)
        (tailMatrix n φ N m₁)ᴴ x‖ ^ 2 := by
    change ‖(tailMatrix n φ N m₂)ᴴ.toEuclideanLin x‖ ^ 2 ≤
      ‖(tailMatrix n φ N m₁)ᴴ.toEuclideanLin x‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum_le : ∀ (a b : ℕ), a ≤ b →
        (∑ j : Fin (N - b), ‖((tailMatrix n φ N b)ᴴ.toEuclideanLin x) j‖ ^ 2) ≤
          ∑ j : Fin (N - a), ‖((tailMatrix n φ N a)ᴴ.toEuclideanLin x) j‖ ^ 2 := by
      intro a b hab
      by_cases hb : N ≤ b
      · have heq : (∑ j : Fin (N - b), ‖((tailMatrix n φ N b)ᴴ.toEuclideanLin x) j‖ ^ 2) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ absurd j.2 (by omega)
        rw [heq]
        exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      · let f : Fin (N - b) → Fin (N - a) := fun j ↦ ⟨(b - a) + j.1, by omega⟩
        have hf_inj : Function.Injective f := fun j₁ j₂ hj ↦
          Fin.ext (by have := congrArg Fin.val hj; dsimp [f] at this; omega)
        have hterm : ∀ j : Fin (N - b),
            ‖((tailMatrix n φ N b)ᴴ.toEuclideanLin x) j‖ ^ 2 =
              ‖((tailMatrix n φ N a)ᴴ.toEuclideanLin x) (f j)‖ ^ 2 := by
          intro j
          congr 2
          change ∑ i : Fin n, star (tailMatrix n φ N b i j) * x.ofLp i =
            ∑ i : Fin n, star (tailMatrix n φ N a i (f j)) * x.ofLp i
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [tailMatrix_apply, f]
          congr 3
          omega
        simp_rw [hterm]
        calc ∑ j : Fin (N - b), ‖((tailMatrix n φ N a)ᴴ.toEuclideanLin x) (f j)‖ ^ 2
            = ∑ y ∈ (Finset.univ : Finset (Fin (N - b))).image f,
                ‖((tailMatrix n φ N a)ᴴ.toEuclideanLin x) y‖ ^ 2 :=
              (Finset.sum_image (f := fun y : Fin (N - a) ↦
                ‖((tailMatrix n φ N a)ᴴ.toEuclideanLin x) y‖ ^ 2)
                (fun j₁ _ j₂ _ h ↦ hf_inj h)).symm
          _ ≤ ∑ y : Fin (N - a), ‖((tailMatrix n φ N a)ᴴ.toEuclideanLin x) y‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    exact hsum_le m₁ m₂ hm
  calc ‖((Matrix.toEuclideanLin (𝕜 := 𝕜)).trans LinearMap.toContinuousLinearMap)
          (tailMatrix n φ N m₂)ᴴ x‖
      ≤ ‖((Matrix.toEuclideanLin (𝕜 := 𝕜)).trans LinearMap.toContinuousLinearMap)
          (tailMatrix n φ N m₁)ᴴ x‖ :=
        le_of_sq_le_sq hsq (norm_nonneg _)
    _ ≤ ‖((Matrix.toEuclideanLin (𝕜 := 𝕜)).trans LinearMap.toContinuousLinearMap)
          (tailMatrix n φ N m₁)ᴴ‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ x

/-- Removing any column `k` from a matrix `U` cannot increase its `ℓ²` operator norm:
`‖dropCol U k‖ ≤ ‖U‖`. -/
theorem l2_opNorm_dropCol_le {n m : ℕ} (U : Matrix (Fin n) (Fin (m + 1)) 𝕜) (k : Fin (m + 1)) :
    ‖dropCol U k‖ ≤ ‖U‖ := by
  rw [Matrix.l2_opNorm_def (dropCol U k), Matrix.l2_opNorm_def U]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let x' : EuclideanSpace 𝕜 (Fin (m + 1)) :=
    WithLp.toLp 2 (Fin.insertNth k (0 : 𝕜) x.ofLp)
  have hx'_norm : ‖x'‖ = ‖x‖ := by
    have hsq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k]
      have hk0 : x' k = 0 := by
        change Fin.insertNth (α := fun _ ↦ 𝕜) k (0 : 𝕜) x.ofLp k = 0
        exact Fin.insertNth_apply_same (α := fun _ ↦ 𝕜) k (0 : 𝕜) x.ofLp
      simp only [hk0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : x' (k.succAbove j) = x j := by
        change Fin.insertNth (α := fun _ ↦ 𝕜) k (0 : 𝕜) x.ofLp (k.succAbove j) = x j
        exact Fin.insertNth_apply_succAbove (α := fun _ ↦ 𝕜) k (0 : 𝕜) x.ofLp j
      rw [hj]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have heq : (dropCol U k).toEuclideanLin x = U.toEuclideanLin x' := by
    apply WithLp.ofLp_injective 2
    ext i
    change ((dropCol U k) *ᵥ x.ofLp) i = (U *ᵥ x'.ofLp) i
    dsimp only [Matrix.mulVec, dotProduct]
    rw [Fin.sum_univ_succAbove _ k]
    have hk0 : x'.ofLp k = 0 := by
      change Fin.insertNth (α := fun _ ↦ 𝕜) k (0 : 𝕜) x.ofLp k = 0
      exact Fin.insertNth_apply_same (α := fun _ ↦ 𝕜) k (0 : 𝕜) x.ofLp
    simp only [hk0, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : x'.ofLp (k.succAbove j) = x.ofLp j := by
      change Fin.insertNth (α := fun _ ↦ 𝕜) k (0 : 𝕜) x.ofLp (k.succAbove j) = x.ofLp j
      exact Fin.insertNth_apply_succAbove (α := fun _ ↦ 𝕜) k (0 : 𝕜) x.ofLp j
    rw [dropCol_apply, hj]
  change ‖(dropCol U k).toEuclideanLin x‖ ≤
    ‖((Matrix.toEuclideanLin (𝕜 := 𝕜)).trans LinearMap.toContinuousLinearMap) U‖ * ‖x‖
  rw [heq, ← hx'_norm]
  exact (((Matrix.toEuclideanLin (𝕜 := 𝕜)).trans LinearMap.toContinuousLinearMap) U).le_opNorm x'

/-- Shift a sequence on `ℕ` right by one index (`0` at `0`, `f j` at `j + 1`). -/
def shiftSeq {α : Type*} [Zero α] (f : ℕ → α) : ℕ → α
  | 0 => 0
  | j + 1 => f j

/-- Isometric right-shift by one index `k ↦ k + 1` on `ℓ²(ℕ, 𝕜)`. -/
noncomputable def unitShift :
    lp (fun _ : ℕ ↦ 𝕜) 2 →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2 where
  toFun x := ⟨shiftSeq x, by
    refine memℓp_gen ?_
    rw [← summable_nat_add_iff 1]
    exact (lp.memℓp x).summable (by simp)⟩
  map_add' x y := by
    ext (_ | j)
    · change shiftSeq (x + y) 0 = shiftSeq x 0 + shiftSeq y 0; simp [shiftSeq]
    · rfl
  map_smul' c x := by
    ext (_ | j)
    · change shiftSeq (c • x) 0 = c • shiftSeq x 0; simp [shiftSeq]
    · rfl
  norm_map' x := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    let sx : lp (fun _ : ℕ ↦ 𝕜) 2 := ⟨shiftSeq x, by
      refine memℓp_gen ?_
      rw [← summable_nat_add_iff 1]
      exact (lp.memℓp x).summable hpos⟩
    have h1 := lp.norm_rpow_eq_tsum hpos sx
    have h2 := lp.norm_rpow_eq_tsum hpos x
    have hs : Summable fun j : ℕ ↦ ‖sx j‖ ^ (2 : ℝ≥0∞).toReal := (lp.memℓp sx).summable hpos
    rw [hs.tsum_eq_zero_add] at h1
    change ‖sx‖ ^ (2 : ℝ≥0∞).toReal = ‖(0 : 𝕜)‖ ^ (2 : ℝ≥0∞).toReal +
      ∑' j : ℕ, ‖x j‖ ^ (2 : ℝ≥0∞).toReal at h1
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add] at h1 h2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2.symm)

/-- Isometric right-shift `ℓ²(ℕ, 𝕜) →ₗᵢ[𝕜] ℓ²(ℕ, 𝕜)` embedding unmodeled parameters onto tail
coordinates `{m, m + 1, ...}`. -/
noncomputable def tailShift :
    ℕ → (lp (fun _ : ℕ ↦ 𝕜) 2 →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2)
  | 0 => LinearIsometry.id
  | m + 1 => (tailShift m).comp unitShift

@[simp]
theorem tailShift_zero : (tailShift 0 : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) =
    LinearIsometry.id := rfl

theorem tailShift_succ (m : ℕ) :
    (tailShift (m + 1) : lp (fun _ : ℕ ↦ 𝕜) 2 →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) =
      (tailShift m).comp unitShift := rfl

/-- Infinite-dimensional unmodeled training block `M_TU(m) = M_T ∘ tailShift(m)` of a bounded
training-row operator `M_T : ℓ²(ℕ, 𝕜) →L[𝕜] T` after moving the first `m` columns into `M_TM`. -/
noncomputable def tailOp {T : Type*} [NormedAddCommGroup T] [InnerProductSpace 𝕜 T]
    (M_T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] T) (m : ℕ) : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] T :=
  M_T.comp (tailShift m).toContinuousLinearMap

theorem tailOp_def {T : Type*} [NormedAddCommGroup T] [InnerProductSpace 𝕜 T]
    (M_T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] T) (m : ℕ) :
    tailOp M_T m = M_T.comp (tailShift m).toContinuousLinearMap := rfl

@[simp, grind =]
theorem tailOp_zero {T : Type*} [NormedAddCommGroup T] [InnerProductSpace 𝕜 T]
    (M_T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] T) : tailOp M_T 0 = M_T := by
  ext x; simp [tailOp]

/-- On `ℓ²(ℕ, 𝕜)`, moving one column out of `M_TU(m)` into `M_TM(m)` never increases
`‖M_TU(m)‖`: `m ↦ ‖tailOp M_T m‖` is antitone. -/
theorem norm_tailOp_antitone {T : Type*} [NormedAddCommGroup T] [InnerProductSpace 𝕜 T]
    (M_T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] T) :
    Antitone fun m ↦ ‖tailOp M_T m‖ := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  have hcomp : tailOp M_T (m + 1) = (tailOp M_T m).comp unitShift.toContinuousLinearMap := by
    ext x; rfl
  rw [hcomp]
  calc ‖(tailOp M_T m).comp unitShift.toContinuousLinearMap‖
      ≤ ‖tailOp M_T m‖ * ‖unitShift.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖tailOp M_T m‖ * 1 :=
        mul_le_mul_of_nonneg_left (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _)
    _ = ‖tailOp M_T m‖ := mul_one _

/-- Uniform operator-norm upper bound `‖tailOp M_T m‖ ≤ ‖M_T‖` for all `m : ℕ`. -/
theorem norm_tailOp_le {T : Type*} [NormedAddCommGroup T] [InnerProductSpace 𝕜 T]
    (M_T : lp (fun _ : ℕ ↦ 𝕜) 2 →L[𝕜] T) (m : ℕ) :
    ‖tailOp M_T m‖ ≤ ‖M_T‖ := by
  simpa only [tailOp_zero] using norm_tailOp_antitone M_T (Nat.zero_le m)

end TailMonotonicity

end Papers.arxiv_2408_08294
