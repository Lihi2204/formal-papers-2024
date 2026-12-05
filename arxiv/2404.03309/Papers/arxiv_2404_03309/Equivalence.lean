module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naram Mhaisen and George Iosifidis, "Optimistic Online Non-stochastic Control via FTRL",
arXiv:2404.03309 (v2), https://arxiv.org/abs/2404.03309. Original paper copyright (c) 2024
Naram Mhaisen and George Iosifidis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2404_03309/README.md. -/

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Separable OCO-M to OCO-D Equivalence and Frobenius / Geometric Bounds

This module formalizes the reduction from separable Online Convex Optimization with Memory (OCO-M)
to Delayed Online Convex Optimization (OCO-D), together with outer-product Frobenius identities on
`EuclideanSpace ℝ` and finite geometric series bounds used in the gradient and regret analysis.

## Main declarations

* `Papers.arxiv_2404_03309.forwardOcoCost`, `Papers.arxiv_2404_03309.forwardOcoCost_def`,
  `Papers.arxiv_2404_03309.forwardOcoCost_apply`: forward memoryless OCO-D cost function obtained
  by shifting each `i`-th separable component by `i` steps.
* `Papers.arxiv_2404_03309.forwardOcoCost_history_iff`,
  `Papers.arxiv_2404_03309.forwardOcoCost_history_set_eq_Icc`,
  `Papers.arxiv_2404_03309.forwardOcoCost_mem_Icc_history_iff`: delay characterization of the
  history set available for evaluating `Papers.arxiv_2404_03309.forwardOcoCost`.
* `Papers.arxiv_2404_03309.ocom_sum_eq_ocod_sum`,
  `Papers.arxiv_2404_03309.ocom_sum_eq_ocod_sum_nat`,
  `Papers.arxiv_2404_03309.ocom_sum_eq_ocod_sum_const`,
  `Papers.arxiv_2404_03309.ocom_sum_eq_ocod_sum_nat_const`:
  rearrangement of accumulated separable OCO-M costs into OCO-D costs over `Finset.Icc (1 : ℤ) T`
  and `Finset.Icc 1 T`, plus stationary constant-policy corollaries.
* `Papers.arxiv_2404_03309.outerProdMatrix`, `Papers.arxiv_2404_03309.outerProdMatrix_def`,
  `Papers.arxiv_2404_03309.outerProdMatrix_apply`,
  `Papers.arxiv_2404_03309.outerProdMatrix_transpose`,
  `Papers.arxiv_2404_03309.frobenius_inner_outerProdMatrix`,
  `Papers.arxiv_2404_03309.frobenius_norm_outerProdMatrix`,
  `Papers.arxiv_2404_03309.frobenius_norm_transpose`,
  `Papers.arxiv_2404_03309.frobenius_inner_mul_left_transpose`:
  rank-one outer products on `EuclideanSpace ℝ` and Frobenius norm / inner-product identities.
* `Papers.arxiv_2404_03309.sum_one_sub_pow_le`,
  `Papers.arxiv_2404_03309.sum_mul_one_sub_pow_le`,
  `Papers.arxiv_2404_03309.sum_add_two_mul_one_sub_pow_le`: finite geometric and linearly weighted
  geometric series upper bounds for `δ ∈ (0, 1]`.

## Source correspondence

* `arXiv:2404.03309v2`:
  - Forward OCO-D cost and Lemma 2 (Section IV-B): `Papers.arxiv_2404_03309.forwardOcoCost`,
    `Papers.arxiv_2404_03309.forwardOcoCost_history_iff`,
    `Papers.arxiv_2404_03309.forwardOcoCost_history_set_eq_Icc`,
    `Papers.arxiv_2404_03309.ocom_sum_eq_ocod_sum`,
    `Papers.arxiv_2404_03309.ocom_sum_eq_ocod_sum_nat`,
    `Papers.arxiv_2404_03309.ocom_sum_eq_ocod_sum_const`,
    `Papers.arxiv_2404_03309.ocom_sum_eq_ocod_sum_nat_const`.
  - Stage-gradient outer-product Frobenius calculus (Section IV):
    `Papers.arxiv_2404_03309.outerProdMatrix`,
    `Papers.arxiv_2404_03309.frobenius_inner_outerProdMatrix`,
    `Papers.arxiv_2404_03309.frobenius_norm_outerProdMatrix`,
    `Papers.arxiv_2404_03309.frobenius_norm_transpose`,
    `Papers.arxiv_2404_03309.frobenius_inner_mul_left_transpose`.
  - Worst-case prediction-error bound geometric series inequalities (Section IV):
    `Papers.arxiv_2404_03309.sum_one_sub_pow_le`,
    `Papers.arxiv_2404_03309.sum_mul_one_sub_pow_le`,
    `Papers.arxiv_2404_03309.sum_add_two_mul_one_sub_pow_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_03309

/-! ### 1. Separable OCO-M to OCO-D Rearrangement -/

section Equivalence

/-- Forward memoryless OCO-D cost function `∑ i ∈ Finset.range (d + 1), f (t + i) i x` formed
by shifting the `i`-th separable OCO-M component `i` time steps ahead. -/
def forwardOcoCost {E : Type*} (f : ℤ → ℕ → E → ℝ) (d : ℕ) (t : ℤ) (x : E) : ℝ :=
  ∑ i ∈ Finset.range (d + 1), f (t + i) i x

/-- Definitional unfolding of `forwardOcoCost`. -/
lemma forwardOcoCost_def {E : Type*} (f : ℤ → ℕ → E → ℝ) (d : ℕ) (t : ℤ) :
    forwardOcoCost f d t = fun x ↦ ∑ i ∈ Finset.range (d + 1), f (t + i) i x := rfl

/-- Pointwise evaluation of `forwardOcoCost`. -/
@[simp, grind =]
lemma forwardOcoCost_apply {E : Type*} (f : ℤ → ℕ → E → ℝ) (d : ℕ) (t : ℤ) (x : E) :
    forwardOcoCost f d t x = ∑ i ∈ Finset.range (d + 1), f (t + i) i x := rfl

/-- All shifted components `τ + i` (`0 ≤ i ≤ d`) lie at or before `t` if and only if
`τ ≤ t - d`. -/
theorem forwardOcoCost_history_iff (d : ℕ) (τ t : ℤ) :
    (∀ i ∈ Finset.range (d + 1), τ + (i : ℤ) ≤ t) ↔ τ ≤ t - (d : ℤ) := by
  constructor
  · intro h
    have hd : d ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_self d)
    have htd := h d hd
    omega
  · intro hτ i hi
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    omega

/-- The set of time indices `τ ≥ 1` whose entire `d`-step forward cost uses components at or
before `t` equals `Set.Icc (1 : ℤ) (t - d)`. -/
theorem forwardOcoCost_history_set_eq_Icc (d : ℕ) (t : ℤ) :
    {τ : ℤ | 1 ≤ τ ∧ ∀ i ∈ Finset.range (d + 1), τ + (i : ℤ) ≤ t} = Set.Icc (1 : ℤ) (t - d) := by
  ext τ
  rw [Set.mem_ofPred_eq, Set.mem_Icc, forwardOcoCost_history_iff]

/-- Every shifted component `τ + i` (`0 ≤ i ≤ d`) belongs to `Set.Icc (1 : ℤ) t` if and only if
`τ ∈ Set.Icc (1 : ℤ) (t - d)`. -/
theorem forwardOcoCost_mem_Icc_history_iff (d : ℕ) (τ t : ℤ) :
    (∀ i ∈ Finset.range (d + 1), τ + (i : ℤ) ∈ Set.Icc (1 : ℤ) t) ↔
      τ ∈ Set.Icc (1 : ℤ) (t - d) := by
  constructor
  · intro h
    have h0 : 1 ≤ τ := by
      have hmem := h 0 (Finset.mem_range.mpr (Nat.succ_pos d))
      simpa using hmem.1
    have hd : τ ≤ t - (d : ℤ) :=
      (forwardOcoCost_history_iff d τ t).mp fun i hi ↦ (h i hi).2
    exact ⟨h0, hd⟩
  · intro hτ i hi
    have hle : τ + (i : ℤ) ≤ t := ((forwardOcoCost_history_iff d τ t).mpr hτ.2) i hi
    exact ⟨by linarith [hτ.1, Nat.cast_nonneg (α := ℤ) i], hle⟩

private lemma ocom_slice_eq_ocod_slice {E : Type*} (T d : ℕ) (f : ℤ → ℕ → E → ℝ) (M : ℤ → E)
    (h_init : ∀ τ ∈ Finset.Icc (1 : ℤ) T, ∀ i ∈ Finset.range (d + 1),
      τ - (i : ℤ) < 1 → f τ i (M (τ - i)) = 0)
    (h_tail : ∀ τ : ℤ, (T : ℤ) < τ → ∀ i ∈ Finset.range (d + 1), ∀ x, f τ i x = 0)
    {i : ℕ} (hi : i ∈ Finset.range (d + 1)) :
    ∑ t ∈ Finset.Icc (1 : ℤ) T, f t i (M (t - i)) =
      ∑ s ∈ Finset.Icc (1 : ℤ) T, f (s + i) i (M s) := by
  have hlhs_zero :
      ∑ t ∈ (Finset.Icc (1 : ℤ) T).filter (fun t : ℤ ↦ ¬ (1 ≤ t - (i : ℤ))),
        f t i (M (t - i)) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [Finset.mem_filter] at ht
    exact h_init t ht.1 i hi (lt_of_not_ge ht.2)
  have hlhs_set :
      (Finset.Icc (1 : ℤ) T).filter (fun t : ℤ ↦ 1 ≤ t - (i : ℤ)) =
        (Finset.Icc (1 : ℤ) ((T : ℤ) - i)).map ⟨fun s : ℤ ↦ s + i, add_left_injective (i : ℤ)⟩ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨_, htT⟩, hti⟩
      exact ⟨t - i, ⟨hti, by omega⟩, sub_add_cancel t (i : ℤ)⟩
    · rintro ⟨s, ⟨hs1, hsTi⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hlhs :
      ∑ t ∈ Finset.Icc (1 : ℤ) T, f t i (M (t - i)) =
        ∑ s ∈ Finset.Icc (1 : ℤ) ((T : ℤ) - i), f (s + i) i (M s) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℤ) T)
      (fun t : ℤ ↦ 1 ≤ t - (i : ℤ)), hlhs_zero, add_zero, hlhs_set, Finset.sum_map]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp
  have hrhs_zero :
      ∑ s ∈ (Finset.Icc (1 : ℤ) T).filter (fun s : ℤ ↦ ¬ (s ≤ (T : ℤ) - i)),
        f (s + i) i (M s) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Finset.mem_filter] at hs
    exact h_tail (s + i) (by omega) i hi (M s)
  have hrhs_set :
      (Finset.Icc (1 : ℤ) T).filter (fun s : ℤ ↦ s ≤ (T : ℤ) - i) =
        Finset.Icc (1 : ℤ) ((T : ℤ) - i) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  have hrhs :
      ∑ s ∈ Finset.Icc (1 : ℤ) T, f (s + i) i (M s) =
        ∑ s ∈ Finset.Icc (1 : ℤ) ((T : ℤ) - i), f (s + i) i (M s) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (1 : ℤ) T)
      (fun s : ℤ ↦ s ≤ (T : ℤ) - i), hrhs_zero, add_zero, hrhs_set]
  exact hlhs.trans hrhs.symm

/-- Rearrangement of an accumulated separable OCO-M cost into an accumulated forward OCO-D cost
over `Finset.Icc (1 : ℤ) T`, assuming initial terms with `τ - i < 1` and tail terms with
`T < τ` vanish. -/
theorem ocom_sum_eq_ocod_sum {E : Type*} (T d : ℕ) (f : ℤ → ℕ → E → ℝ) (M : ℤ → E)
    (h_init : ∀ τ ∈ Finset.Icc (1 : ℤ) T, ∀ i ∈ Finset.range (d + 1),
      τ - (i : ℤ) < 1 → f τ i (M (τ - i)) = 0)
    (h_tail : ∀ τ : ℤ, (T : ℤ) < τ → ∀ i ∈ Finset.range (d + 1), ∀ x, f τ i x = 0) :
    ∑ t ∈ Finset.Icc (1 : ℤ) T, ∑ i ∈ Finset.range (d + 1), f t i (M (t - i)) =
      ∑ t ∈ Finset.Icc (1 : ℤ) T, forwardOcoCost f d t (M t) := by
  simp_rw [forwardOcoCost_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ hi ↦ ocom_slice_eq_ocod_slice T d f M h_init h_tail hi

private lemma sum_Icc_natCast_eq_Icc_int (T : ℕ) (g : ℤ → ℝ) :
    ∑ t ∈ Finset.Icc 1 T, g t = ∑ t ∈ Finset.Icc (1 : ℤ) T, g t := by
  have hmap : (Finset.Icc 1 T).map Nat.castEmbedding = Finset.Icc (1 : ℤ) T := by
    ext z
    simp only [Finset.mem_map, Finset.mem_Icc, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨n, ⟨hn1, hnT⟩, rfl⟩
      exact ⟨by omega, by omega⟩
    · rintro ⟨hz1, hzT⟩
      refine ⟨z.toNat, ⟨by omega, by omega⟩, by omega⟩
  rw [← hmap, Finset.sum_map]
  rfl

/-- Natural-number `Finset.Icc 1 T` version of `ocom_sum_eq_ocod_sum`. -/
theorem ocom_sum_eq_ocod_sum_nat {E : Type*} (T d : ℕ) (f : ℤ → ℕ → E → ℝ) (M : ℤ → E)
    (h_init : ∀ τ ∈ Finset.Icc 1 T, ∀ i ∈ Finset.range (d + 1),
      τ ≤ i → f τ i (M ((τ : ℤ) - i)) = 0)
    (h_tail : ∀ τ : ℤ, (T : ℤ) < τ → ∀ i ∈ Finset.range (d + 1), ∀ x, f τ i x = 0) :
    ∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range (d + 1), f t i (M ((t : ℤ) - i)) =
      ∑ t ∈ Finset.Icc 1 T, forwardOcoCost f d t (M t) := by
  rw [sum_Icc_natCast_eq_Icc_int T (fun t ↦ ∑ i ∈ Finset.range (d + 1), f t i (M (t - i))),
    sum_Icc_natCast_eq_Icc_int T (fun t ↦ forwardOcoCost f d t (M t))]
  refine ocom_sum_eq_ocod_sum T d f M (fun τ hτ i hi hlt ↦ ?_) h_tail
  rw [Finset.mem_Icc] at hτ
  have hτ_nat : τ.toNat ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle : τ.toNat ≤ i := by omega
  have hcast : (τ.toNat : ℤ) = τ := by omega
  simpa [hcast] using h_init τ.toNat hτ_nat i hi hle

/-- Stationary constant-policy corollary of `ocom_sum_eq_ocod_sum`. -/
theorem ocom_sum_eq_ocod_sum_const {E : Type*} (T d : ℕ) (f : ℤ → ℕ → E → ℝ) (x : E)
    (h_init : ∀ τ ∈ Finset.Icc (1 : ℤ) T, ∀ i ∈ Finset.range (d + 1),
      τ - (i : ℤ) < 1 → f τ i x = 0)
    (h_tail : ∀ τ : ℤ, (T : ℤ) < τ → ∀ i ∈ Finset.range (d + 1), f τ i x = 0) :
    ∑ t ∈ Finset.Icc (1 : ℤ) T, ∑ i ∈ Finset.range (d + 1), f t i x =
      ∑ t ∈ Finset.Icc (1 : ℤ) T, forwardOcoCost f d t x := by
  simpa only [forwardOcoCost_apply] using
    ocom_sum_eq_ocod_sum T d (fun τ i _ ↦ f τ i x) (fun _ ↦ x) h_init
      (fun τ hτ i hi _ ↦ h_tail τ hτ i hi)

/-- Natural-number `Finset.Icc 1 T` stationary constant-policy corollary of
`ocom_sum_eq_ocod_sum`. -/
theorem ocom_sum_eq_ocod_sum_nat_const {E : Type*} (T d : ℕ) (f : ℤ → ℕ → E → ℝ) (x : E)
    (h_init : ∀ τ ∈ Finset.Icc 1 T, ∀ i ∈ Finset.range (d + 1), τ ≤ i → f τ i x = 0)
    (h_tail : ∀ τ : ℤ, (T : ℤ) < τ → ∀ i ∈ Finset.range (d + 1), f τ i x = 0) :
    ∑ t ∈ Finset.Icc 1 T, ∑ i ∈ Finset.range (d + 1), f t i x =
      ∑ t ∈ Finset.Icc 1 T, forwardOcoCost f d t x := by
  simpa only [forwardOcoCost_apply] using
    ocom_sum_eq_ocod_sum_nat T d (fun τ i _ ↦ f τ i x) (fun _ ↦ x) h_init
      (fun τ hτ i hi _ ↦ h_tail τ hτ i hi)

end Equivalence

/-! ### 2. Outer-Product Frobenius Identities -/

section Frobenius

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-- Outer product `u vᵀ` of two Euclidean vectors `u : EuclideanSpace ℝ m` and
`v : EuclideanSpace ℝ n`, viewed as a real `m × n` matrix with `(i, j)`-entry `u i * v j`. -/
def outerProdMatrix {m n : Type*} (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    Matrix m n ℝ :=
  Matrix.of fun i j ↦ u i * v j

/-- Definitional unfolding of `outerProdMatrix`. -/
lemma outerProdMatrix_def {m n : Type*} (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    outerProdMatrix u v = Matrix.of fun i j ↦ u i * v j := rfl

/-- Entrywise evaluation of `outerProdMatrix`. -/
@[simp, grind =]
lemma outerProdMatrix_apply {m n : Type*} (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n)
    (i : m) (j : n) : outerProdMatrix u v i j = u i * v j := rfl

/-- Transposing an outer product swaps its vector factors. -/
@[simp]
lemma outerProdMatrix_transpose {m n : Type*} (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    (outerProdMatrix u v)ᵀ = outerProdMatrix v u := by
  ext i j
  simp [mul_comm]

/-- Frobenius inner product with a rank-one outer product `outerProdMatrix u v` equals the
Euclidean inner product of `u` with `(WithLp.equiv 2 _).symm (M *ᵥ v.ofLp)`. -/
theorem frobenius_inner_outerProdMatrix {m n : Type*} [Fintype m] [Fintype n]
    (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) (M : Matrix m n ℝ) :
    ⟪outerProdMatrix u v, M⟫_ℝ = ⟪u, (WithLp.equiv 2 _).symm (M *ᵥ v.ofLp)⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply', RCLike.conj_to_real, WithLp.equiv_symm_apply, PiLp.toLp_apply]
  simp only [outerProdMatrix_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Frobenius norm of a rank-one outer product `outerProdMatrix u v` equals `‖u‖ * ‖v‖`. -/
theorem frobenius_norm_outerProdMatrix {m n : Type*} [Fintype m] [Fintype n]
    (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    ‖outerProdMatrix u v‖ = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [outerProdMatrix_apply]
  ring

/-- Under `Matrix.Norms.Frobenius`, matrix transposition preserves the Frobenius norm of a real
matrix. -/
theorem frobenius_norm_transpose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖Mᵀ‖ = ‖M‖ :=
  Matrix.frobenius_norm_transpose M

/-- Adjoint identity for left matrix multiplication in the real Frobenius inner product:
`⟪A * M, N⟫_ℝ = ⟪M, Aᵀ * N⟫_ℝ`. -/
theorem frobenius_inner_mul_left_transpose {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (M : Matrix m n ℝ) (N : Matrix l n ℝ) :
    ⟪A * M, N⟫_ℝ = ⟪M, Aᵀ * N⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end Frobenius

/-! ### 3. Finite Geometric Series Upper Bounds -/

section GeometricSeries

private lemma one_sub_mul_sum_range_mul_pow_add (r : ℝ) (n : ℕ) :
    (1 - r) * ∑ i ∈ Finset.range n, (i : ℝ) * r ^ i + (n : ℝ) * r ^ n =
      r * ∑ i ∈ Finset.range n, r ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, pow_succ']
      push_cast
      linarith

/-- Finite geometric series upper bound: `∑ i ∈ Finset.range n, (1 - δ) ^ i ≤ 1 / δ` whenever
`0 < δ` and `δ ≤ 1`. -/
theorem sum_one_sub_pow_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 - δ) ^ i ≤ 1 / δ := by
  have hr₀ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
  have hgeom : (∑ i ∈ Finset.range n, (1 - δ) ^ i) * δ = 1 - (1 - δ) ^ n := by
    simpa [sub_sub_cancel] using geom_sum_mul_neg (1 - δ) n
  have hle : (∑ i ∈ Finset.range n, (1 - δ) ^ i) * δ ≤ 1 := by
    rw [hgeom]
    linarith [pow_nonneg hr₀ n]
  exact (le_div_iff₀ hδ₀).mpr hle

/-- Finite linearly weighted geometric series upper bound:
`∑ i ∈ Finset.range n, (i : ℝ) * (1 - δ) ^ i ≤ (1 - δ) / δ ^ 2` whenever `0 < δ` and `δ ≤ 1`. -/
theorem sum_mul_one_sub_pow_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) * (1 - δ) ^ i ≤ (1 - δ) / δ ^ 2 := by
  have hr₀ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ₁
  have hid := one_sub_mul_sum_range_mul_pow_add (1 - δ) n
  have hid' : δ * ∑ i ∈ Finset.range n, (i : ℝ) * (1 - δ) ^ i ≤
      (1 - δ) * ∑ i ∈ Finset.range n, (1 - δ) ^ i := by
    have htail : 0 ≤ (n : ℝ) * (1 - δ) ^ n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr₀ n)
    linarith [show 1 - (1 - δ) = δ by ring]
  have hmul : δ * ∑ i ∈ Finset.range n, (i : ℝ) * (1 - δ) ^ i ≤ (1 - δ) * (1 / δ) :=
    hid'.trans (mul_le_mul_of_nonneg_left (sum_one_sub_pow_le hδ₀ hδ₁ n) hr₀)
  have hdiv : ∑ i ∈ Finset.range n, (i : ℝ) * (1 - δ) ^ i ≤ ((1 - δ) * (1 / δ)) / δ :=
    (le_div_iff₀ hδ₀).mpr (by simpa [mul_comm] using hmul)
  refine hdiv.trans_eq ?_
  field_simp [hδ₀.ne']

/-- Shifted finite linearly weighted geometric series upper bound:
`∑ i ∈ Finset.range n, ((i : ℝ) + 2) * (1 - δ) ^ i ≤ (1 + δ) / δ ^ 2` whenever `0 < δ` and
`δ ≤ 1`. -/
theorem sum_add_two_mul_one_sub_pow_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 2) * (1 - δ) ^ i ≤ (1 + δ) / δ ^ 2 := by
  have hsplit :
      ∑ i ∈ Finset.range n, ((i : ℝ) + 2) * (1 - δ) ^ i =
        ∑ i ∈ Finset.range n, (i : ℝ) * (1 - δ) ^ i +
          2 * ∑ i ∈ Finset.range n, (1 - δ) ^ i := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit]
  have hle := add_le_add (sum_mul_one_sub_pow_le hδ₀ hδ₁ n)
    (mul_le_mul_of_nonneg_left (sum_one_sub_pow_le hδ₀ hδ₁ n) (zero_le_two (α := ℝ)))
  refine hle.trans_eq ?_
  field_simp [hδ₀.ne']
  ring

end GeometricSeries

end Papers.arxiv_2404_03309
