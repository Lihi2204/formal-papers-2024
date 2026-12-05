module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Miniguano-Trujillo, John W.
   Pearson, Benjamin D. Goddard, "Efficient nonlocal linear image denoising: Bilevel
   optimization with Nonequispaced Fast Fourier Transform and matrix-free preconditioning",
   arXiv:2407.06834 (v2), https://arxiv.org/abs/2407.06834v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2407_06834.ChangeOfBasis

import Mathlib.GroupTheory.Perm.Fin
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec

/-!
# Prefix Norms, Gram Determinants, and Rank-One Adjugate Identities

This module formalizes under standard Lean axioms the prefix Euclidean norm tools, column Gram
determinant formulas, and rank-one adjugate perturbation theory from Section 4.1 of
Miniguano-Trujillo, Pearson, and Goddard (`arXiv:2407.06834v2`),
uniformly over `[RCLike 𝕜]`:

1. **Prefix Euclidean norms and truncations**:
   `prefixNormSq`, `prefixNorm`, `prefixTrunc`, strict positivity under `v 0 ≠ 0`, and prefix inner
   product identities.
2. **Column Gram determinants and rank-one adjugate perturbation**:
   `gramMatrixPrefix`, `gramSubmatrix`, Weinstein–Aronszajn identity `det_gramSubmatrix`, ratio
   formula `det_gramMatrixPrefix_ratio`, general rank-one perturbation adjugate formula
   `det_add_vecMulVec_adjugate`, and sparse Gram–Schmidt specialization `gsPerturbBase`,
   `det_gsPerturbBase_add_rankOne`.

## Main declarations

* `Papers.arxiv_2407_06834.prefixNormSq`, `Papers.arxiv_2407_06834.prefixNorm`,
  `Papers.arxiv_2407_06834.prefixTrunc`
* `Papers.arxiv_2407_06834.gramMatrixPrefix`, `Papers.arxiv_2407_06834.gramSubmatrix`
* `Papers.arxiv_2407_06834.det_add_vecMulVec_adjugate`,
  `Papers.arxiv_2407_06834.gsPerturbBase`,
  `Papers.arxiv_2407_06834.det_gsPerturbBase_add_rankOne`

## Source correspondence

* `\label{sec:unitary_change}` (`ex_article.tex:742–794`): `prefixNormSq`, `prefixNorm`,
  `gramMatrixPrefix`, `gramSubmatrix`, `det_gramSubmatrix`, `det_gramMatrixPrefix_ratio`.
* `\label{eq:det_Perturbation_1}`, `\label{eq:Determinant_GS_Field}`
  (`ex_article.tex:823–960`): `det_add_vecMulVec_adjugate`, `gsPerturbBase`,
  `det_gsPerturbBase_add_rankOne`.
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2407_06834

private lemma star_dotProduct_self_eq_norm_sq' {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : Fin (m + 1) → 𝕜) :
    star v ⬝ᵥ v = (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) := by
  rw [← RCLike.ofReal_pow, PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_sum,
    RCLike.ofReal_pow]

private lemma norm_sq_cast_ne_zero' {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv : v ≠ 0) :
    (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) ≠ 0 := by
  have hv_lp : WithLp.toLp 2 v ≠ 0 :=
    fun h ↦ hv (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h) i)
  exact pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.mpr hv_lp)

/-- Partial squared Euclidean norm `∑_{i ≤ k} ‖v i‖²` of `v : Fin (m + 1) → 𝕜`. -/
noncomputable def prefixNormSq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : Fin (m + 1) → 𝕜) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), ‖v i‖ ^ 2

theorem prefixNormSq_def {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : Fin (m + 1) → 𝕜) (k : ℕ) :
    prefixNormSq v k = ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), ‖v i‖ ^ 2 := by
  rfl

/-- Partial Euclidean norm `√(prefixNormSq v k)` of `v : Fin (m + 1) → 𝕜`. -/
noncomputable def prefixNorm {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : Fin (m + 1) → 𝕜) (k : ℕ) : ℝ :=
  Real.sqrt (prefixNormSq v k)

theorem prefixNorm_def {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : Fin (m + 1) → 𝕜) (k : ℕ) :
    prefixNorm v k = Real.sqrt (prefixNormSq v k) := by
  rfl

/-- Prefix truncation vector retaining entries `i.1 ≤ k` of `v` and setting remaining entries to
`0`. -/
def prefixTrunc {R : Type*} [Zero R] {m : ℕ} (v : Fin (m + 1) → R) (k : ℕ) : Fin (m + 1) → R :=
  fun i ↦ if i.1 ≤ k then v i else 0

theorem prefixTrunc_def {R : Type*} [Zero R] {m : ℕ} (v : Fin (m + 1) → R) (k : ℕ) :
    prefixTrunc v k = fun i ↦ if i.1 ≤ k then v i else 0 := by
  rfl

@[simp, grind =]
theorem prefixTrunc_apply {R : Type*} [Zero R] {m : ℕ} (v : Fin (m + 1) → R) (k : ℕ)
    (i : Fin (m + 1)) :
    prefixTrunc v k i = if i.1 ≤ k then v i else 0 := by
  rfl

section PrefixNormLemmas

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

@[simp, grind =]
theorem prefixNormSq_zero (v : Fin (m + 1) → 𝕜) :
    prefixNormSq v 0 = ‖v 0‖ ^ 2 := by
  rw [prefixNormSq_def]
  have hfilt : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ 0) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero, Nat.le_zero]
  rw [hfilt, Finset.sum_singleton]

@[simp, grind =]
theorem prefixNorm_zero (v : Fin (m + 1) → 𝕜) :
    prefixNorm v 0 = ‖v 0‖ := by
  rw [prefixNorm_def, prefixNormSq_zero, Real.sqrt_sq (norm_nonneg _)]

theorem prefixNormSq_succ (v : Fin (m + 1) → 𝕜) (j : Fin m) :
    prefixNormSq v (j.1 + 1) = prefixNormSq v j.1 + ‖v j.succ‖ ^ 2 := by
  rw [prefixNormSq_def, prefixNormSq_def]
  have hfilt :
      Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ j.1 + 1) =
        insert j.succ (Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ j.1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
      Fin.val_succ]
    omega
  have hnot_mem : j.succ ∉ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ j.1) := by
    simp [Fin.val_succ]
  rw [hfilt, Finset.sum_insert hnot_mem, add_comm]

theorem prefixNormSq_last (v : Fin (m + 1) → 𝕜) :
    prefixNormSq v m = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [prefixNormSq_def, PiLp.norm_sq_eq_of_L2]
  have hfilt : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ m) = Finset.univ := by
    ext i
    simp [Nat.lt_succ_iff.mp i.2]
  rw [hfilt]

theorem prefixNorm_last (v : Fin (m + 1) → 𝕜) :
    prefixNorm v m = ‖WithLp.toLp 2 v‖ := by
  rw [prefixNorm_def, prefixNormSq_last, Real.sqrt_sq (norm_nonneg _)]

theorem prefixNormSq_nonneg (v : Fin (m + 1) → 𝕜) (k : ℕ) :
    0 ≤ prefixNormSq v k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem prefixNorm_nonneg (v : Fin (m + 1) → 𝕜) (k : ℕ) :
    0 ≤ prefixNorm v k :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem sq_prefixNorm (v : Fin (m + 1) → 𝕜) (k : ℕ) :
    prefixNorm v k ^ 2 = prefixNormSq v k :=
  Real.sq_sqrt (prefixNormSq_nonneg v k)

/-- Whenever `v 0 ≠ 0`, every partial squared Euclidean norm `prefixNormSq v k` is strictly
positive. -/
theorem prefixNormSq_pos {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (k : ℕ) :
    0 < prefixNormSq v k := by
  rw [prefixNormSq_def]
  have hmem : (0 : Fin (m + 1)) ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k) := by simp
  have hle : ‖v 0‖ ^ 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k), ‖v i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin (m + 1) ↦ ‖v i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hmem
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hv₀) 2) hle

/-- Whenever `v 0 ≠ 0`, every partial Euclidean norm `prefixNorm v k` is strictly positive. -/
theorem prefixNorm_pos {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (k : ℕ) :
    0 < prefixNorm v k :=
  Real.sqrt_pos.mpr (prefixNormSq_pos hv₀ k)

theorem star_prefixTrunc_dotProduct_prefixTrunc (v : Fin (m + 1) → 𝕜) {k l : ℕ}
    (hkl : k ≤ l) :
    star (prefixTrunc v k) ⬝ᵥ prefixTrunc v l = (prefixNormSq v k : 𝕜) := by
  rw [prefixNormSq_def, RCLike.ofReal_sum, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hik : i.1 ≤ k
  · have hil : i.1 ≤ l := le_trans hik hkl
    simp [hik, hil, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
  · simp [hik]

theorem star_dotProduct_prefixTrunc (v : Fin (m + 1) → 𝕜) (k : ℕ) :
    star v ⬝ᵥ prefixTrunc v k = (prefixNormSq v k : 𝕜) := by
  rw [prefixNormSq_def, RCLike.ofReal_sum, dotProduct, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hik : i.1 ≤ k <;>
    simp [hik, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]

end PrefixNormLemmas

/-- Column Gram matrix `(Q_{:, 0..r})ᴴ * Q_{:, 0..r}` of the first `r.1 + 1` columns of
`hermitianBasisMatrix v`. -/
def gramMatrixPrefix {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (v : Fin (m + 1) → R) (r : Fin (m + 1)) : Matrix (Fin (r.1 + 1)) (Fin (r.1 + 1)) R :=
  let cols := (hermitianBasisMatrix v).submatrix id (Fin.castLE (Nat.succ_le_of_lt r.2))
  colsᴴ * cols

/-- Leading `(k.1 + 2) × (k.1 + 2)` column Gram matrix `G_{k+2}` (`i ≥ 2` in 1-indexed notation)
of `hermitianBasisMatrix v`. -/
def gramSubmatrix {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (v : Fin (m + 1) → R) (k : Fin m) : Matrix (Fin (k.1 + 2)) (Fin (k.1 + 2)) R :=
  gramMatrixPrefix v k.succ

theorem gramSubmatrix_def {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (v : Fin (m + 1) → R) (k : Fin m) :
    gramSubmatrix v k = gramMatrixPrefix v k.succ := by
  rfl

/-- Base Gram determinant `G₁ = ‖v‖²`. -/
@[simp, grind =]
theorem det_gramMatrixPrefix_zero {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (v : Fin (m + 1) → 𝕜) :
    (gramMatrixPrefix v 0).det = (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) := by
  let e : Fin 1 ≃ Fin ((0 : Fin (m + 1)).1 + 1) := finCongr (by simp)
  rw [← Matrix.det_submatrix_equiv_self e (gramMatrixPrefix v 0), Matrix.det_fin_one,
    Matrix.submatrix_apply, gramMatrixPrefix, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  have hc0 : (Fin.castLE (Nat.succ_le_of_lt (0 : Fin (m + 1)).2) (e 0)) = 0 := by
    apply Fin.ext
    rw [Fin.val_castLE]
    have he0 : e 0 = 0 := Fin.ext (by
      have hlt := (e 0).2
      have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := Fin.val_zero (m + 1)
      omega)
    rw [he0, Fin.val_zero, Fin.val_zero]
  simp only [hc0, hermitianBasisMatrix_col_zero]
  exact star_dotProduct_self_eq_norm_sq' v

/-- Block decomposition of `gramSubmatrix v k` into `diag(‖v‖², v_{2:i} ⊗ v_{2:i}† + v₀² I)`. -/
theorem gramSubmatrix_eq_blockDiagScalar {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv_real : star (v 0) = v 0) (k : Fin m) :
    gramSubmatrix v k =
      blockDiagScalar (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜)
        (Matrix.vecMulVec (fun j : Fin (k.1 + 1) ↦ v ⟨j.1 + 1, by omega⟩)
          (star fun j : Fin (k.1 + 1) ↦ v ⟨j.1 + 1, by omega⟩) +
          (v 0 ^ 2) • 1) := by
  ext a b
  rw [gramSubmatrix_def, gramMatrixPrefix, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
  · have hc0 : (Fin.castLE (Nat.succ_le_of_lt k.succ.2) 0) = 0 := by ext; rfl
    simp only [hc0, hermitianBasisMatrix_col_zero, blockDiagScalar_zero_zero]
    exact star_dotProduct_self_eq_norm_sq' v
  · let jb : Fin m := ⟨b'.1, by omega⟩
    have hc0 : (Fin.castLE (Nat.succ_le_of_lt k.succ.2) 0) = 0 := by ext; rfl
    have hjb : (Fin.castLE (Nat.succ_le_of_lt k.succ.2) b'.succ) = jb.succ := by ext; rfl
    simp only [hc0, hermitianBasisMatrix_col_zero, hjb, blockDiagScalar_zero_succ]
    exact hermitianBasisMatrix_orth_col_succ hv_real jb
  · let ja : Fin m := ⟨a'.1, by omega⟩
    have hc0 : (Fin.castLE (Nat.succ_le_of_lt k.succ.2) 0) = 0 := by ext; rfl
    have hja : (Fin.castLE (Nat.succ_le_of_lt k.succ.2) a'.succ) = ja.succ := by ext; rfl
    have horth := congrArg star (hermitianBasisMatrix_orth_col_succ hv_real ja)
    rw [star_zero] at horth
    simp only [hc0, hermitianBasisMatrix_col_zero, hja, blockDiagScalar_succ_zero]
    simpa [dotProduct, mul_comm] using horth
  · let ja : Fin m := ⟨a'.1, by omega⟩
    let jb : Fin m := ⟨b'.1, by omega⟩
    have hja : (Fin.castLE (Nat.succ_le_of_lt k.succ.2) a'.succ) = ja.succ := by ext; rfl
    have hjb : (Fin.castLE (Nat.succ_le_of_lt k.succ.2) b'.succ) = jb.succ := by ext; rfl
    rw [hja, hjb, Fin.sum_univ_succ]
    simp only [hermitianBasisMatrix_zero_succ, star_star, hermitianBasisMatrix_succ_succ,
      blockDiagScalar_succ_succ, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hsum :
        ∑ x : Fin m, star (if x = ja then -v 0 else 0) * (if x = jb then -v 0 else 0) =
          if a' = b' then v 0 ^ 2 else 0 := by
      rw [Finset.sum_eq_single ja]
      · have heq_iff : ja = jb ↔ a' = b' := by simp [ja, jb, Fin.ext_iff]
        by_cases hab : a' = b'
        · have hjab : ja = jb := heq_iff.mpr hab
          simp [hab, hjab, hv_real, sq]
        · have hjab : ja ≠ jb := fun h ↦ hab (heq_iff.mp h)
          simp [hab, hjab]
      · intro x _ hxja
        simp [hxja]
      · intro hmem
        exact absurd (Finset.mem_univ ja) hmem
    rw [hsum]
    by_cases hab : a' = b' <;> simp [hab, ja, jb]

/-- Weinstein–Aronszajn determinant identity for `gramSubmatrix v k`:
`det(G_{k+2}) = v₀^(2k) * prefixNormSq v (k + 1) * ‖v‖²`. -/
theorem det_gramSubmatrix {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (hv_real : star (v 0) = v 0) (k : Fin m) :
    (gramSubmatrix v k).det =
      v 0 ^ (2 * k.1) * (prefixNormSq v (k.1 + 1) : 𝕜) * (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) := by
  rw [gramSubmatrix_eq_blockDiagScalar hv_real k, det_blockDiagScalar]
  let u : Fin (k.1 + 1) → 𝕜 := fun j ↦ v ⟨j.1 + 1, by omega⟩
  have hv02 : v 0 ^ 2 ≠ 0 := pow_ne_zero 2 hv₀
  have hmat :
      Matrix.vecMulVec u (star u) + (v 0 ^ 2) • (1 : Matrix (Fin (k.1 + 1)) (Fin (k.1 + 1)) 𝕜) =
        (v 0 ^ 2) • (1 - Matrix.vecMulVec u (-(v 0 ^ 2)⁻¹ • star u)) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, mul_one]
      have hcancel : v 0 ^ 2 * (u a * ((v 0 ^ 2)⁻¹ * star (u a))) = u a * star (u a) := by
        calc
          v 0 ^ 2 * (u a * ((v 0 ^ 2)⁻¹ * star (u a)))
              = (v 0 ^ 2 * (v 0 ^ 2)⁻¹) * (u a * star (u a)) := by ring
          _ = u a * star (u a) := by rw [mul_inv_cancel₀ hv02, one_mul]
      calc
        u a * star (u a) + v 0 ^ 2
            = v 0 ^ 2 * (u a * ((v 0 ^ 2)⁻¹ * star (u a))) + v 0 ^ 2 := by rw [hcancel]
        _ = v 0 ^ 2 * (1 - u a * (-(v 0 ^ 2)⁻¹ * (star u) a)) := by
              change v 0 ^ 2 * (u a * ((v 0 ^ 2)⁻¹ * star (u a))) + v 0 ^ 2 =
                v 0 ^ 2 * (1 - u a * (-(v 0 ^ 2)⁻¹ * star (u a)))
              ring
    · simp only [hab, ↓reduceIte, mul_zero, add_zero, zero_sub]
      calc
        u a * (star u) b = (v 0 ^ 2 * (v 0 ^ 2)⁻¹) * (u a * star (u b)) := by
          rw [mul_inv_cancel₀ hv02, one_mul]
          rfl
        _ = v 0 ^ 2 * -(u a * (-(v 0 ^ 2)⁻¹ * (star u) b)) := by
          change (v 0 ^ 2 * (v 0 ^ 2)⁻¹) * (u a * star (u b)) =
            v 0 ^ 2 * -(u a * (-(v 0 ^ 2)⁻¹ * star (u b)))
          ring
  have hdet_sub :
      (Matrix.vecMulVec u (star u) +
          (v 0 ^ 2) • (1 : Matrix (Fin (k.1 + 1)) (Fin (k.1 + 1)) 𝕜)).det =
        v 0 ^ (2 * k.1) * (prefixNormSq v (k.1 + 1) : 𝕜) := by
    rw [hmat, Matrix.det_smul, Fintype.card_fin, TauCeti.det_one_sub_vecMulVec]
    have hdot :
        (-(v 0 ^ 2)⁻¹ • star u) ⬝ᵥ u = -(v 0 ^ 2)⁻¹ * ∑ j : Fin (k.1 + 1), (‖u j‖ ^ 2 : 𝕜) := by
      rw [smul_dotProduct, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
    have hpnsq :
        (prefixNormSq v (k.1 + 1) : 𝕜) =
          v 0 ^ 2 + ∑ j : Fin (k.1 + 1), (‖u j‖ ^ 2 : 𝕜) := by
      rw [prefixNormSq_def, RCLike.ofReal_sum]
      have hv0_sq : v 0 ^ 2 = (‖v 0‖ ^ 2 : 𝕜) := by
        calc
          v 0 ^ 2 = star (v 0) * v 0 := by rw [sq, hv_real]
          _ = (‖v 0‖ ^ 2 : 𝕜) := by rw [RCLike.star_def, RCLike.conj_mul]
      rw [hv0_sq]
      let emb : Fin (k.1 + 1) ↪ Fin (m + 1) :=
        ⟨fun j ↦ ⟨j.1 + 1, by omega⟩, fun a b h ↦ Fin.ext (by
          have h' := congrArg Fin.val h
          exact Nat.succ.inj h')⟩
      have hset :
          Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k.1 + 1) =
            insert 0 (Finset.univ.map emb) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, emb]
        refine ⟨fun hi ↦ ?_, ?_⟩
        · rcases eq_or_ne i 0 with rfl | hne
          · exact Or.inl rfl
          · have hpos : 0 < i.1 := Fin.pos_iff_ne_zero.mpr hne
            exact Or.inr ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by change (i.1 - 1) + 1 = i.1; omega)⟩
        · rintro (rfl | ⟨j, hj⟩)
          · exact Nat.zero_le _
          · rw [← hj]
            exact Nat.add_le_add_right (Nat.le_of_lt_succ j.2) 1
      have hnot0 : (0 : Fin (m + 1)) ∉ Finset.univ.map emb := by
        simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, emb]
        intro j h
        exact absurd (congrArg Fin.val h) (Nat.add_one_ne_zero _)
      rw [hset, Finset.sum_insert hnot0, Finset.sum_map]
      simp [emb, u, RCLike.ofReal_pow]
      rfl
    rw [hdot, hpnsq, ← pow_mul, show 2 * (k.1 + 1) = 2 * k.1 + 2 by ring, pow_add]
    calc
      v 0 ^ (2 * k.1) * v 0 ^ 2 * (1 - -(v 0 ^ 2)⁻¹ * ∑ j : Fin (k.1 + 1), (‖u j‖ ^ 2 : 𝕜))
          = v 0 ^ (2 * k.1) *
              (v 0 ^ 2 * 1 + v 0 ^ 2 * ((v 0 ^ 2)⁻¹ * ∑ j : Fin (k.1 + 1), (‖u j‖ ^ 2 : 𝕜))) := by
            ring
      _ = v 0 ^ (2 * k.1) * (v 0 ^ 2 + ∑ j : Fin (k.1 + 1), (‖u j‖ ^ 2 : 𝕜)) := by
            rw [mul_one, mul_inv_cancel_left₀ hv02]
  rw [hdet_sub]
  ring

/-- Uniform consecutive Gram-determinant ratio `G_{i-1} / G_i = ‖v_{1:i-1}‖² / (v₀² ‖v_{1:i}‖²)`
for all `j : Fin m` (`i = j.1 + 2`). -/
theorem det_gramMatrixPrefix_ratio {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (hv_real : star (v 0) = v 0) (j : Fin m) :
    (gramMatrixPrefix v j.castSucc).det / (gramMatrixPrefix v j.succ).det =
      (prefixNormSq v j.1 : 𝕜) / (v 0 ^ 2 * (prefixNormSq v (j.1 + 1) : 𝕜)) := by
  have hnsq_ne : (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) ≠ 0 :=
    norm_sq_cast_ne_zero' (fun h ↦ hv₀ (by simp [h]))
  have hden : (gramMatrixPrefix v j.succ).det =
      v 0 ^ (2 * j.1) * (prefixNormSq v (j.1 + 1) : 𝕜) * (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) :=
    det_gramSubmatrix hv₀ hv_real j
  rw [hden]
  rcases eq_or_ne j.1 0 with hj0 | hjpos
  · have hj_eq : j.castSucc = 0 := Fin.ext (by simp [hj0])
    have hv0_sq : (prefixNormSq v 0 : 𝕜) = v 0 ^ 2 := by
      rw [prefixNormSq_zero, RCLike.ofReal_pow, ← RCLike.conj_mul, ← RCLike.star_def, hv_real, sq]
    rw [hj_eq, det_gramMatrixPrefix_zero, hj0, pow_zero, one_mul, hv0_sq]
    have hp1_ne : (prefixNormSq v 1 : 𝕜) ≠ 0 := by
      exact_mod_cast (prefixNormSq_pos hv₀ 1).ne'
    have hv02_ne : v 0 ^ 2 ≠ 0 := pow_ne_zero 2 hv₀
    rw [div_eq_div_iff (mul_ne_zero hp1_ne hnsq_ne) (mul_ne_zero hv02_ne hp1_ne)]
    ring
  · let k : Fin m := ⟨j.1 - 1, by omega⟩
    have hjk : j.castSucc = k.succ := Fin.ext (by simp [k]; omega)
    have hnum : (gramMatrixPrefix v j.castSucc).det =
        v 0 ^ (2 * k.1) * (prefixNormSq v (k.1 + 1) : 𝕜) * (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) := by
      rw [hjk]
      exact det_gramSubmatrix hv₀ hv_real k
    have hk1 : k.1 + 1 = j.1 := by dsimp [k]; omega
    have hj_pow : v 0 ^ (2 * j.1) = v 0 ^ (2 * k.1) * v 0 ^ 2 := by
      rw [← pow_add, show 2 * k.1 + 2 = 2 * j.1 by dsimp [k]; omega]
    have hvk_ne : v 0 ^ (2 * k.1) ≠ 0 := pow_ne_zero _ hv₀
    have hv02_ne : v 0 ^ 2 ≠ 0 := pow_ne_zero 2 hv₀
    have hp_ne : (prefixNormSq v (j.1 + 1) : 𝕜) ≠ 0 := by
      exact_mod_cast (prefixNormSq_pos hv₀ (j.1 + 1)).ne'
    rw [hnum, hk1, hj_pow]
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hvk_ne hv02_ne) hp_ne) hnsq_ne)
      (mul_ne_zero hv02_ne hp_ne)]
    ring

/-- **Rank-one perturbation adjugate determinant identity** (`det(C + r sᵀ) = det C + sᵀ adj(C) r`)
over any commutative ring `R` and finite index type `ι`. -/
theorem det_add_vecMulVec_adjugate {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (C : Matrix ι ι R) (r s : ι → R) :
    (C + Matrix.vecMulVec r s).det = C.det + s ⬝ᵥ (C.adjugate *ᵥ r) := by
  suffices hfin : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) R) (u w : Fin n → R),
      (M + Matrix.vecMulVec u w).det = M.det + w ⬝ᵥ (M.adjugate *ᵥ u) by
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hsub :
        (C + Matrix.vecMulVec r s).submatrix e e =
          C.submatrix e e + Matrix.vecMulVec (r ∘ e) (s ∘ e) := by
      ext i j
      simp [Matrix.vecMulVec_apply]
    rw [← Matrix.det_submatrix_equiv_self e (C + Matrix.vecMulVec r s), hsub,
      hfin _ (C.submatrix e e) (r ∘ e) (s ∘ e), Matrix.det_submatrix_equiv_self e C,
      Matrix.adjugate_submatrix_equiv_self e C]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Matrix.submatrix_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    exact e.sum_comp (fun j ↦ C.adjugate (e i) j * r j)
  intro n M u w
  let B₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j ↦
      Fin.cases (Fin.cases 1 (fun j' ↦ -w j') j)
        (fun i' ↦ Fin.cases (u i') (fun j' ↦ M i' j') j) i
  let U₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j ↦
      Fin.cases (Fin.cases 1 (fun j' ↦ w j') j)
        (fun i' ↦ Fin.cases 0 (fun j' ↦ if i' = j' then 1 else 0) j) i
  have hU₀_tri : U₀.IsUpperTriangular := by
    intro i j hij
    have hgt : j.1 < i.1 := hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp at hgt
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rfl
      · have hne : i' ≠ j' := fun h ↦ by
          subst h
          exact absurd hgt (lt_irrefl _)
        simp [U₀, hne]
  have hU₀_det : U₀.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU₀_tri]
    refine Finset.prod_eq_one fun i _ ↦ Fin.cases rfl (fun i' ↦ ?_) i
    simp [U₀]
  have hprod_row : ∀ j : Fin n, (B₀ * U₀) 0 j.succ = 0 := fun j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    rw [Finset.sum_eq_single j]
    · simp [B₀, U₀]
    · intro k _ hkj
      simp [U₀, hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hprod_00 : (B₀ * U₀) 0 0 = 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp [B₀, U₀]
  have hprod_sub : (B₀ * U₀).submatrix Fin.succ Fin.succ = M + Matrix.vecMulVec u w := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ, Finset.sum_eq_single j]
    · simp [B₀, U₀, Matrix.vecMulVec_apply, add_comm]
    · intro k _ hkj
      simp [U₀, hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hB₀_det_lhs : B₀.det = (M + Matrix.vecMulVec u w).det := by
    calc
      B₀.det = (B₀ * U₀).det := by rw [Matrix.det_mul, hU₀_det, mul_one]
      _ = (M + Matrix.vecMulVec u w).det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, hprod_00]
        have hzero :
            ∑ j : Fin n, (-1 : R) ^ (j.succ : ℕ) * (B₀ * U₀) 0 j.succ *
              ((B₀ * U₀).submatrix Fin.succ j.succ.succAbove).det = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [hprod_row j]
        rw [hzero, add_zero, Fin.val_zero, pow_zero, one_mul, one_mul]
        change ((B₀ * U₀).submatrix Fin.succ Fin.succ).det = _
        rw [hprod_sub]
  rw [← hB₀_det_lhs, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h0 :
      (-1 : R) ^ ((0 : Fin (n + 1)) : ℕ) * B₀ 0 0 *
        (B₀.submatrix Fin.succ (0 : Fin (n + 1)).succAbove).det = M.det := by
    have hsub0 : B₀.submatrix Fin.succ (0 : Fin (n + 1)).succAbove = M := by
      ext i j
      simp [B₀]
    rw [Fin.val_zero, pow_zero, one_mul, hsub0]
    simp [B₀]
  rw [h0, ← Matrix.cramer_eq_adjugate_mulVec]
  congr 1
  rw [dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol_perm :
      (B₀.submatrix Fin.succ j.succ.succAbove).submatrix id (Fin.cycleRange j) =
        M.updateCol j u := by
    ext a b
    simp only [Matrix.submatrix_apply, id_eq, Fin.succAbove_cycleRange, Matrix.updateCol_apply]
    by_cases hbj : b = j
    · subst hbj
      simp [B₀]
    · have hne1 : b.succ ≠ 0 := Fin.succ_ne_zero b
      have hne2 : b.succ ≠ j.succ := fun h ↦ hbj (Fin.succ_inj.mp h)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      simp [B₀, hbj]
  have hdet_perm :
      (B₀.submatrix Fin.succ j.succ.succAbove).det =
        (-1 : R) ^ (j : ℕ) * (M.updateCol j u).det := by
    have h1 :
        (M.updateCol j u).det =
          (-1 : R) ^ (j : ℕ) * (B₀.submatrix Fin.succ j.succ.succAbove).det := by
      rw [← hcol_perm, ← Matrix.det_transpose, Matrix.transpose_submatrix,
        Matrix.det_permute (Fin.cycleRange j), Matrix.det_transpose, Fin.sign_cycleRange]
      simp
    calc
      (B₀.submatrix Fin.succ j.succ.succAbove).det
          = ((-1 : R) ^ (j : ℕ) * (-1 : R) ^ (j : ℕ)) *
              (B₀.submatrix Fin.succ j.succ.succAbove).det := by
            rw [← pow_add, Even.neg_one_pow ⟨j, rfl⟩, one_mul]
      _ = (-1 : R) ^ (j : ℕ) * (M.updateCol j u).det := by rw [mul_assoc, ← h1]
  rw [Matrix.cramer_apply, hdet_perm]
  simp only [B₀, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.val_succ, pow_add, pow_one]
  calc
    (-1 : R) ^ (j : ℕ) * (-1) * -w j * ((-1 : R) ^ (j : ℕ) * (M.updateCol j u).det)
        = ((-1 : R) ^ ((j : ℕ) + (j : ℕ)) * ((-1) * (-1))) * (w j * (M.updateCol j u).det) := by
          rw [pow_add]
          ring
    _ = w j * (M.updateCol j u).det := by
          rw [Even.neg_one_pow ⟨j, rfl⟩]
          ring

/-- Sparse base matrix `C` in the Gram–Schmidt formal determinant expansion, with `v₀²` on the
first `k.1` diagonal entries, `0` elsewhere in the first `k.1` rows, and `p` in the last row. -/
def gsPerturbBase {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin (m + 1) → R) (k : Fin m) (p : Fin (k.1 + 1) → R) :
    Matrix (Fin (k.1 + 1)) (Fin (k.1 + 1)) R :=
  Matrix.of fun a b ↦
    if a = Fin.last k.1 then p b
    else if a = b then v 0 ^ 2 else 0

@[simp, grind =]
theorem gsPerturbBase_apply {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin (m + 1) → R) (k : Fin m) (p : Fin (k.1 + 1) → R) (a b : Fin (k.1 + 1)) :
    gsPerturbBase v k p a b =
      if a = Fin.last k.1 then p b else if a = b then v 0 ^ 2 else 0 := by
  rfl

/-- Column perturbation vector `r = [v_{2:i-1}; 0]` in the Gram–Schmidt rank-one update. -/
def gsPerturbVecR {R : Type*} [Zero R] {m : ℕ}
    (v : Fin (m + 1) → R) (k : Fin m) : Fin (k.1 + 1) → R :=
  fun a ↦ if h : a.1 < k.1 then v ⟨a.1 + 1, by omega⟩ else 0

/-- Row perturbation vector `s = conj(v_{2:i})` in the Gram–Schmidt rank-one update. -/
def gsPerturbVecS {R : Type*} [Star R] {m : ℕ}
    (v : Fin (m + 1) → R) (k : Fin m) : Fin (k.1 + 1) → R :=
  fun b ↦ star (v ⟨b.1 + 1, by omega⟩)

/-- Determinant of the sparse base matrix `gsPerturbBase v k p`: `det(C) = p_i * v₀^(2k)`. -/
theorem det_gsPerturbBase {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin (m + 1) → R) (k : Fin m) (p : Fin (k.1 + 1) → R) :
    (gsPerturbBase v k p).det = p (Fin.last k.1) * v 0 ^ (2 * k.1) := by
  have htri : (gsPerturbBase v k p).IsLowerTriangular := by
    intro a b hab
    have ha_ne : a ≠ Fin.last k.1 := ne_of_lt (lt_of_lt_of_le hab (Fin.le_last b))
    have hab_ne : a ≠ b := ne_of_lt hab
    simp [ha_ne, hab_ne]
  rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_castSucc]
  have hprod :
      ∏ a : Fin k.1, gsPerturbBase v k p a.castSucc a.castSucc = v 0 ^ (2 * k.1) := by
    have hterm : ∀ a : Fin k.1, gsPerturbBase v k p a.castSucc a.castSucc = v 0 ^ 2 := fun a ↦ by
      simp [(Fin.castSucc_lt_last a).ne]
    simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [hprod]
  simp [mul_comm]

/-- Explicit adjugate matrix of `gsPerturbBase v k p` when `1 ≤ k.1` (`i ≥ 3` in 1-indexed
notation). -/
def gsPerturbAdjugate {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin (m + 1) → R) (k : Fin m) (p : Fin (k.1 + 1) → R) :
    Matrix (Fin (k.1 + 1)) (Fin (k.1 + 1)) R :=
  v 0 ^ (2 * (k.1 - 1)) •
    Matrix.of fun a b ↦
      if a = Fin.last k.1 then
        if b = Fin.last k.1 then v 0 ^ 2 else -p b
      else
        if a = b then p (Fin.last k.1) else 0

private lemma gsPerturbBase_mul_gsPerturbAdjugate {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin (m + 1) → R) {k : Fin m} (hk : 1 ≤ k.1) (p : Fin (k.1 + 1) → R) :
    gsPerturbBase v k p * gsPerturbAdjugate v k p =
      (p (Fin.last k.1) * v 0 ^ (2 * k.1)) • 1 := by
  have hexp : 2 + 2 * (k.1 - 1) = 2 * k.1 := by omega
  ext i j
  rw [gsPerturbAdjugate, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
  by_cases hi : i = Fin.last k.1
  · subst hi
    rw [Fin.sum_univ_castSucc]
    by_cases hj : j = Fin.last k.1
    · subst hj
      have h0 :
          ∑ x : Fin k.1, gsPerturbBase v k p (Fin.last k.1) x.castSucc *
            (Matrix.of fun a b ↦
              if a = Fin.last k.1 then if b = Fin.last k.1 then v 0 ^ 2 else -p b
              else if a = b then p (Fin.last k.1) else 0) x.castSucc (Fin.last k.1) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [(Fin.castSucc_lt_last x).ne]
      rw [h0, zero_add]
      simp only [gsPerturbBase_apply, Matrix.of_apply, ↓reduceIte]
      rw [mul_left_comm, ← pow_add, show 2 * (k.1 - 1) + 2 = 2 * k.1 by omega, mul_one]
    · obtain ⟨j₀, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
      have hsum :
          ∑ x : Fin k.1, gsPerturbBase v k p (Fin.last k.1) x.castSucc *
            (Matrix.of fun a b ↦
              if a = Fin.last k.1 then if b = Fin.last k.1 then v 0 ^ 2 else -p b
              else if a = b then p (Fin.last k.1) else 0) x.castSucc j₀.castSucc =
            p j₀.castSucc * p (Fin.last k.1) := by
        rw [Finset.sum_eq_single j₀]
        · simp [(Fin.castSucc_lt_last j₀).ne]
        · intro x _ hxj
          simp [(Fin.castSucc_lt_last x).ne, hxj]
        · intro hmem
          exact absurd (Finset.mem_univ j₀) hmem
      rw [hsum]
      simp [(Fin.castSucc_lt_last j₀).ne, (Fin.castSucc_lt_last j₀).ne.symm, mul_comm]
  · rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        simp only [gsPerturbBase_apply, Matrix.of_apply, hi, ↓reduceIte]
        calc
          v 0 ^ (2 * (k.1 - 1)) * (v 0 ^ 2 * p (Fin.last k.1))
              = p (Fin.last k.1) * (v 0 ^ 2 * v 0 ^ (2 * (k.1 - 1))) := by ring
          _ = p (Fin.last k.1) * v 0 ^ (2 * k.1) * 1 := by rw [← pow_add, hexp, mul_one]
      · simp [hi, hij]
    · intro x _ hxi
      simp [hi, Ne.symm hxi]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem

/-- Exact formula `(gsPerturbBase v k p).adjugate = gsPerturbAdjugate v k p` when `v 0 ≠ 0` and
`1 ≤ k.1`. -/
theorem adjugate_gsPerturbBase {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) {k : Fin m} (hk : 1 ≤ k.1)
    (p : Fin (k.1 + 1) → 𝕜) :
    (gsPerturbBase v k p).adjugate = gsPerturbAdjugate v k p := by
  let vP : Fin (m + 1) → Polynomial 𝕜 := fun i ↦ Polynomial.C (v i)
  let pP : Fin (k.1 + 1) → Polynomial 𝕜 :=
    fun b ↦ if b = Fin.last k.1 then Polynomial.X else Polynomial.C (p b)
  have hpP_last : pP (Fin.last k.1) = Polynomial.X := by simp [pP]
  have hmulP := gsPerturbBase_mul_gsPerturbAdjugate vP hk pP
  have hdetP : (gsPerturbBase vP k pP).det = pP (Fin.last k.1) * vP 0 ^ (2 * k.1) :=
    det_gsPerturbBase vP k pP
  have hdetP_ne : (gsPerturbBase vP k pP).det ≠ 0 := by
    rw [hdetP, hpP_last]
    have hc : vP 0 ^ (2 * k.1) = Polynomial.C (v 0 ^ (2 * k.1)) := by
      simp [vP, ← map_pow]
    rw [hc]
    exact mul_ne_zero Polynomial.X_ne_zero
      (Polynomial.C_ne_zero.mpr (pow_ne_zero _ hv₀))
  have hadjP : (gsPerturbBase vP k pP).adjugate = gsPerturbAdjugate vP k pP := by
    have h1 :
        (gsPerturbBase vP k pP).det • (gsPerturbBase vP k pP).adjugate =
          (gsPerturbBase vP k pP).det • gsPerturbAdjugate vP k pP := by
      calc
        (gsPerturbBase vP k pP).det • (gsPerturbBase vP k pP).adjugate
            = (gsPerturbBase vP k pP).adjugate * ((gsPerturbBase vP k pP).det • 1) := by
              rw [Matrix.mul_smul, Matrix.mul_one]
        _ = (gsPerturbBase vP k pP).adjugate *
              (gsPerturbBase vP k pP * gsPerturbAdjugate vP k pP) := by
              rw [hmulP, hdetP]
        _ = ((gsPerturbBase vP k pP).adjugate * gsPerturbBase vP k pP) *
              gsPerturbAdjugate vP k pP := by
              rw [Matrix.mul_assoc]
        _ = (gsPerturbBase vP k pP).det • gsPerturbAdjugate vP k pP := by
              rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
    ext a b n
    have hab :
        (gsPerturbBase vP k pP).det * (gsPerturbBase vP k pP).adjugate a b =
          (gsPerturbBase vP k pP).det * gsPerturbAdjugate vP k pP a b := by
      simpa [Matrix.smul_apply, smul_eq_mul] using congr_fun (congr_fun h1 a) b
    exact congrArg (fun f : Polynomial 𝕜 ↦ f.coeff n) (mul_left_cancel₀ hdetP_ne hab)
  let ev : Polynomial 𝕜 →+* 𝕜 := Polynomial.evalRingHom (p (Fin.last k.1))
  have hmap_base : ev.mapMatrix (gsPerturbBase vP k pP) = gsPerturbBase v k p := by
    ext a b
    change ev (gsPerturbBase vP k pP a b) = gsPerturbBase v k p a b
    by_cases ha : a = Fin.last k.1
    · subst ha
      by_cases hb : b = Fin.last k.1 <;> simp [gsPerturbBase, vP, pP, ev, hb]
    · by_cases hab : a = b
      · subst hab
        simp [gsPerturbBase, vP, pP, ev, ha]
      · simp [gsPerturbBase, vP, pP, ev, ha, hab]
  have hmap_adj : ev.mapMatrix (gsPerturbAdjugate vP k pP) = gsPerturbAdjugate v k p := by
    ext a b
    change ev (gsPerturbAdjugate vP k pP a b) = gsPerturbAdjugate v k p a b
    by_cases ha : a = Fin.last k.1
    · subst ha
      by_cases hb : b = Fin.last k.1 <;> simp [gsPerturbAdjugate, vP, pP, ev, hb]
    · by_cases hab : a = b
      · subst hab
        simp [gsPerturbAdjugate, vP, pP, ev, ha]
      · simp [gsPerturbAdjugate, vP, pP, ev, ha, hab]
  rw [← hmap_base, ← RingHom.map_adjugate, hadjP, hmap_adj]

/-- Explicit determinant of the Gram–Schmidt rank-one perturbation `C + r sᵀ` (`1 ≤ k.1`, i.e.,
`i ≥ 3` in 1-indexed notation):
`det(C + r sᵀ) = v₀^(2(k - 1)) * (prefixNormSq v k * p_i - conj(v_i) * ∑_{j < k} v_{j+1} p_j)`. -/
theorem det_gsPerturbBase_add_rankOne {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (hv_real : star (v 0) = v 0)
    {k : Fin m} (hk : 1 ≤ k.1) (p : Fin (k.1 + 1) → 𝕜) :
    (gsPerturbBase v k p + Matrix.vecMulVec (gsPerturbVecR v k) (gsPerturbVecS v k)).det =
      v 0 ^ (2 * (k.1 - 1)) *
        ((prefixNormSq v k.1 : 𝕜) * p (Fin.last k.1) -
          star (v k.succ) * ∑ a : Fin k.1, v ⟨a.1 + 1, by omega⟩ * p a.castSucc) := by
  rw [det_add_vecMulVec_adjugate, det_gsPerturbBase, adjugate_gsPerturbBase hv₀ hk p]
  have hexp : 2 * k.1 = 2 * (k.1 - 1) + 2 := by omega
  have hmulVec_cast : ∀ a : Fin k.1,
      (gsPerturbAdjugate v k p *ᵥ gsPerturbVecR v k) a.castSucc =
        v 0 ^ (2 * (k.1 - 1)) * (p (Fin.last k.1) * v ⟨a.1 + 1, by omega⟩) := fun a ↦ by
    rw [gsPerturbAdjugate, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a.castSucc]
    · simp [(Fin.castSucc_lt_last a).ne, gsPerturbVecR, a.2]
    · intro b _ hba
      simp [(Fin.castSucc_lt_last a).ne, Ne.symm hba]
    · intro hmem
      exact absurd (Finset.mem_univ a.castSucc) hmem
  have hmulVec_last :
      (gsPerturbAdjugate v k p *ᵥ gsPerturbVecR v k) (Fin.last k.1) =
        v 0 ^ (2 * (k.1 - 1)) * (-∑ a : Fin k.1, v ⟨a.1 + 1, by omega⟩ * p a.castSucc) := by
    rw [gsPerturbAdjugate, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    have hlast0 : gsPerturbVecR v k (Fin.last k.1) = 0 := by simp [gsPerturbVecR]
    simp only [Matrix.of_apply, ↓reduceIte, hlast0, mul_zero, add_zero]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [(Fin.castSucc_lt_last a).ne, gsPerturbVecR, a.2, mul_comm]
  rw [dotProduct, Fin.sum_univ_castSucc, hmulVec_last]
  have hsum_cast :
      ∑ a : Fin k.1, gsPerturbVecS v k a.castSucc *
        (gsPerturbAdjugate v k p *ᵥ gsPerturbVecR v k) a.castSucc =
        v 0 ^ (2 * (k.1 - 1)) * (p (Fin.last k.1) *
          ∑ a : Fin k.1, (‖v ⟨a.1 + 1, by omega⟩‖ ^ 2 : 𝕜)) := by
    simp only [hmulVec_cast, gsPerturbVecS, Fin.val_castSucc]
    calc
      ∑ a : Fin k.1,
          star (v ⟨a.1 + 1, by omega⟩) *
            (v 0 ^ (2 * (k.1 - 1)) * (p (Fin.last k.1) * v ⟨a.1 + 1, by omega⟩))
          = v 0 ^ (2 * (k.1 - 1)) * (p (Fin.last k.1) *
              ∑ a : Fin k.1, star (v ⟨a.1 + 1, by omega⟩) * v ⟨a.1 + 1, by omega⟩) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
      _ = v 0 ^ (2 * (k.1 - 1)) * (p (Fin.last k.1) *
            ∑ a : Fin k.1, (‖v ⟨a.1 + 1, by omega⟩‖ ^ 2 : 𝕜)) := by
            congr 2
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [RCLike.star_def, RCLike.conj_mul]
  have hpnsq :
      (prefixNormSq v k.1 : 𝕜) =
        v 0 ^ 2 + ∑ a : Fin k.1, (‖v ⟨a.1 + 1, by omega⟩‖ ^ 2 : 𝕜) := by
    rw [prefixNormSq_def, RCLike.ofReal_sum]
    have hv0_sq : v 0 ^ 2 = (‖v 0‖ ^ 2 : 𝕜) := by
      calc
        v 0 ^ 2 = star (v 0) * v 0 := by rw [sq, hv_real]
        _ = (‖v 0‖ ^ 2 : 𝕜) := by rw [RCLike.star_def, RCLike.conj_mul]
    rw [hv0_sq]
    let emb : Fin k.1 ↪ Fin (m + 1) :=
      ⟨fun a ↦ ⟨a.1 + 1, by omega⟩, fun a₁ a₂ h ↦ Fin.ext (by
        have h' := congrArg Fin.val h
        exact Nat.succ.inj h')⟩
    have hset :
        Finset.univ.filter (fun i : Fin (m + 1) ↦ i.1 ≤ k.1) = insert 0 (Finset.univ.map emb) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_map, emb]
      refine ⟨fun hi ↦ ?_, ?_⟩
      · rcases eq_or_ne i 0 with rfl | hne
        · exact Or.inl rfl
        · have hpos : 0 < i.1 := Fin.pos_iff_ne_zero.mpr hne
          exact Or.inr ⟨⟨i.1 - 1, by omega⟩, Fin.ext (by change (i.1 - 1) + 1 = i.1; omega)⟩
      · rintro (rfl | ⟨a, ha⟩)
        · exact Nat.zero_le _
        · rw [← ha]
          exact a.2
    have hnot0 : (0 : Fin (m + 1)) ∉ Finset.univ.map emb := by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists, emb]
      intro a h
      exact absurd (congrArg Fin.val h) (Nat.add_one_ne_zero _)
    rw [hset, Finset.sum_insert hnot0, Finset.sum_map]
    simp [emb, RCLike.ofReal_pow]
    rfl
  have hslast : gsPerturbVecS v k (Fin.last k.1) = star (v k.succ) := by
    simp only [gsPerturbVecS, Fin.val_last]
    congr 1
  rw [hsum_cast, hslast, hpnsq, hexp, pow_add]
  ring

end Papers.arxiv_2407_06834
