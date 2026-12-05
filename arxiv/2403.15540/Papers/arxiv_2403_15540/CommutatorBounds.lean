module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Campos, Daniil Rabinovich, Alexey
   Uvarov, "Depth scaling of unstructured search via quantum approximate optimization",
   arXiv:2403.15540, https://arxiv.org/abs/2403.15540, DOI:
   https://doi.org/10.1103/PhysRevA.110.012428. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15540.SymmetricSubspace
public import Papers.arxiv_2403_15540.ProductFormula

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nested Commutator Bounds on the Symmetric Subspace (`arXiv:2403.15540`)

This module formalizes Section III (Eqs. 16–22) of the paper:
- Entrywise max norm `matMaxNorm` and Frobenius norm `matFrobNorm`, with the spectral-to-Frobenius
  and Frobenius-to-max-norm inequalities `l2OpNorm_le_matFrobNorm` (Eq. 20) and
  `matFrobNorm_le_card_mul_matMaxNorm` (Eq. 21).
- Max-norm commutator recurrences on the `(n + 1)`-dimensional Dicke subspace:
  `matMaxNorm_dickeH2_le` (Eq. 16), `matMaxNorm_comm_dickeH1_le` (Eq. 17),
  `matMaxNorm_comm_dickeH2_le` (Eq. 18), and `matMaxNorm_nestedComm_dicke_le` (Eq. 19).
- Exact equality between the full `2^n × 2^n` nested commutator norm sum `δ_q` and the reduced
  `(n + 1) × (n + 1)` Dicke-subspace sum (`nestedCommNormSum_ctqw_eq_dicke`), yielding the final
  bound `δ_q ≤ 2 (n + 1) (2 α (n + 1) + 1)^q` (Eq. 22).

## Main definitions

- `matMaxNorm`: entrywise max norm `‖A‖_max = max_{j, k} |A_{j, k}|`.
- `matFrobNorm`: Frobenius norm `‖A‖_F = (∑_{j, k} |A_{j, k}|^2)^{1/2}`.

## Main results

- `l2OpNorm_le_matFrobNorm`, `matFrobNorm_le_card_mul_matMaxNorm`: Eqs. (20)–(21).
- `matMaxNorm_dickeH2_le`, `matMaxNorm_comm_dickeH1_le`, `matMaxNorm_comm_dickeH2_le`:
  Eqs. (16)–(18).
- `nestedCommNormSum_ctqw_eq_dicke`, `nestedCommNormSum_ctqw_le`: exact Dicke reduction and
  Eq. (22).
-/

public section

namespace Papers.arxiv_2403_15540

open Matrix Finset

/-! ### Entrywise max norm and Frobenius norm (Section III, Eqs. 16, 20–21) -/

/-- Entrywise max norm `‖A‖_max = max_{j, k} |A_{j, k}|` (Section III, line 255). -/
noncomputable def matMaxNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  (((Finset.univ ×ˢ Finset.univ).sup fun p : ι × ι ↦ ‖A p.1 p.2‖₊ : NNReal) : ℝ)

/-- Frobenius norm `‖A‖_F = (∑_{j, k} |A_{j, k}|^2)^{1/2}` (Section III, Eq. 20). -/
noncomputable def matFrobNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2)

/-- `matMaxNorm A ≥ 0`. -/
lemma matMaxNorm_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : 0 ≤ matMaxNorm A :=
  NNReal.coe_nonneg _

/-- Every entry norm is bounded by `matMaxNorm A`. -/
lemma norm_entry_le_matMaxNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (i j : ι) :
    ‖A i j‖ ≤ matMaxNorm A := by
  have hmem : (i, j) ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι) :=
    Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
  exact NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun p : ι × ι ↦ ‖A p.1 p.2‖₊) hmem)

/-- `matMaxNorm A ≤ C` whenever `0 ≤ C` and every entry satisfies `‖A i j‖ ≤ C`. -/
lemma matMaxNorm_le {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j : ι, ‖A i j‖ ≤ C) :
    matMaxNorm A ≤ C := by
  let cNN : NNReal := ⟨C, hC⟩
  have hle : ((Finset.univ ×ˢ Finset.univ).sup fun p : ι × ι ↦ ‖A p.1 p.2‖₊) ≤ cNN := by
    refine Finset.sup_le fun p _ ↦ ?_
    exact NNReal.coe_le_coe.mp (h p.1 p.2)
  exact NNReal.coe_le_coe.mpr hle

/-- `matMaxNorm 0 = 0`. -/
lemma matMaxNorm_zero {ι : Type*} [Fintype ι] : matMaxNorm (0 : Matrix ι ι ℂ) = 0 :=
  le_antisymm (matMaxNorm_le le_rfl fun _ _ ↦ by simp) (matMaxNorm_nonneg _)

/-- `matMaxNorm (-A) = matMaxNorm A`. -/
lemma matMaxNorm_neg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    matMaxNorm (-A) = matMaxNorm A := by
  apply le_antisymm
  · exact matMaxNorm_le (matMaxNorm_nonneg A) fun i j ↦ by
      simp [norm_entry_le_matMaxNorm A i j]
  · exact matMaxNorm_le (matMaxNorm_nonneg (-A)) fun i j ↦ by
      have h := norm_entry_le_matMaxNorm (-A) i j
      simpa using h

/-- Section III, Eq. (20): the spectral norm `‖A‖₂` is bounded above by the Frobenius norm
`‖A‖_F`. -/
theorem l2OpNorm_le_matFrobNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ ≤ matFrobNorm A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A v‖ ^ 2 ≤
      (matFrobNorm A * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, matFrobNorm,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
    have htri : ‖∑ j : ι, A i j * v.ofLp j‖ ≤ ∑ j : ι, ‖A i j‖ * ‖v.ofLp j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
    have hsq1 : ‖∑ j : ι, A i j * v.ofLp j‖ ^ 2 ≤ (∑ j : ι, ‖A i j‖ * ‖v.ofLp j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq1.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j ↦ ‖A i j‖) (fun j ↦ ‖v.ofLp j‖))
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- Section III, Eq. (21): `‖A‖_F ≤ |ι| · ‖A‖_max`. -/
theorem matFrobNorm_le_card_mul_matMaxNorm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    matFrobNorm A ≤ (Fintype.card ι : ℝ) * matMaxNorm A := by
  rw [matFrobNorm]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Nat.cast_nonneg _) (matMaxNorm_nonneg A), ?_⟩
  have hterm : ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 ≤
      ∑ _i : ι, ∑ _j : ι, matMaxNorm A ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_entry_le_matMaxNorm A i j) 2
  calc
    ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2
        ≤ ∑ _i : ι, ∑ _j : ι, matMaxNorm A ^ 2 := hterm
    _ = ((Fintype.card ι : ℝ) * matMaxNorm A) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

/-- Combined spectral-to-max norm bound `‖A‖₂ ≤ |ι| · ‖A‖_max`. -/
theorem l2OpNorm_le_card_mul_matMaxNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ ≤ (Fintype.card ι : ℝ) * matMaxNorm A :=
  (l2OpNorm_le_matFrobNorm A).trans (matFrobNorm_le_card_mul_matMaxNorm A)

/-! ### Dicke-subspace max-norm commutator recurrences (Section III, Eqs. 16–19) -/

/-- Section III, Eq. (16): `‖-i α H_x^{Dicke}‖_max ≤ α (n + 1) / 2` for `α ≥ 0`. -/
theorem matMaxNorm_dickeH2_le (n : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    matMaxNorm ((-Complex.I * (α : ℂ)) • dickeMixerMatrix n) ≤ α * ((n : ℝ) + 1) / 2 := by
  refine matMaxNorm_le (by positivity) fun j l ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα]
  have h := dickeMixerMatrix_entry_le n j l
  have hmul := mul_le_mul_of_nonneg_left h hα
  linarith [show α * (((n : ℝ) + 1) / 2) = α * ((n : ℝ) + 1) / 2 by ring]

/-- Section III, Eq. (17): `‖[-i H_0^{Dicke}, A]‖_max ≤ ‖A‖_max`. -/
theorem matMaxNorm_comm_dickeH1_le (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matMaxNorm (matComm ((-Complex.I) • dickeZeroProjMatrix n) A) ≤ matMaxNorm A := by
  refine matMaxNorm_le (matMaxNorm_nonneg A) fun j l ↦ ?_
  rw [matComm_eq]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    dickeZeroProjMatrix_apply]
  have hL : ∑ m : Fin (n + 1), (-Complex.I * if j = 0 ∧ m = 0 then 1 else 0) * A m l =
      if j = 0 then (-Complex.I) * A 0 l else 0 := by
    rw [Finset.sum_eq_single 0]
    · by_cases hj : j = 0 <;> simp [hj]
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∑ m : Fin (n + 1), A j m * (-Complex.I * if m = 0 ∧ l = 0 then 1 else 0) =
      if l = 0 then (-Complex.I) * A j 0 else 0 := by
    rw [Finset.sum_eq_single 0]
    · by_cases hl : l = 0 <;> simp [hl, mul_comm]
    · intro m _ hm; simp [hm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]
  by_cases hj : j = 0 <;> by_cases hl : l = 0
  · subst hj; subst hl; simp [matMaxNorm_nonneg A]
  · simp only [hj, hl, ↓reduceIte, sub_zero, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact norm_entry_le_matMaxNorm A 0 l
  · simp only [hj, hl, ↓reduceIte, zero_sub, norm_neg, norm_mul, Complex.norm_I, one_mul]
    exact norm_entry_le_matMaxNorm A j 0
  · simp [hj, hl, matMaxNorm_nonneg A]

private lemma sum_dickeMixerMatrix_row_le (n : ℕ) (j : Fin (n + 1)) :
    ∑ m : Fin (n + 1), ‖dickeMixerMatrix n j m‖ ≤ (n : ℝ) + 1 := by
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun m : Fin (n + 1) ↦ j.val = m.val + 1 ∨ m.val = j.val + 1
  have hsub : ∑ m : Fin (n + 1), ‖dickeMixerMatrix n j m‖ =
      ∑ m ∈ S, ‖dickeMixerMatrix n j m‖ := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun m _ hm ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hm
    simp [dickeMixerMatrix_apply, hm.1, hm.2]
  have hcard : S.card ≤ 2 := by
    let p : Fin (n + 1) := ⟨j.val - 1, by omega⟩
    let q : Fin (n + 1) := ⟨min (j.val + 1) n, by omega⟩
    have hsub2 : S ⊆ {p, q} := by
      intro m hm
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hm with h1 | h2
      · left; ext; simp only [p]; omega
      · right; ext; simp only [q]; omega
    exact (Finset.card_le_card hsub2).trans (Finset.card_le_two)
  rw [hsub]
  calc
    ∑ m ∈ S, ‖dickeMixerMatrix n j m‖
        ≤ ∑ _m ∈ S, (((n : ℝ) + 1) / 2) :=
          Finset.sum_le_sum fun m _ ↦ dickeMixerMatrix_entry_le n j m
    _ = (S.card : ℝ) * (((n : ℝ) + 1) / 2) := by simp
    _ ≤ 2 * (((n : ℝ) + 1) / 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (n : ℝ) + 1 := by ring

/-- Section III, Eq. (18): `‖[-i α H_x^{Dicke}, A]‖_max ≤ 2 α (n + 1) ‖A‖_max`. -/
theorem matMaxNorm_comm_dickeH2_le (n : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matMaxNorm (matComm ((-Complex.I * (α : ℂ)) • dickeMixerMatrix n) A) ≤
      (2 * α * ((n : ℝ) + 1)) * matMaxNorm A := by
  refine matMaxNorm_le (mul_nonneg (by positivity) (matMaxNorm_nonneg A)) fun j l ↦ ?_
  rw [matComm_eq]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  have hL : ‖∑ m : Fin (n + 1), (-Complex.I * (α : ℂ) * dickeMixerMatrix n j m) * A m l‖ ≤
      α * ((n : ℝ) + 1) * matMaxNorm A := by
    calc
      ‖∑ m : Fin (n + 1), (-Complex.I * (α : ℂ) * dickeMixerMatrix n j m) * A m l‖
          ≤ ∑ m : Fin (n + 1), ‖(-Complex.I * (α : ℂ) * dickeMixerMatrix n j m) * A m l‖ :=
            norm_sum_le _ _
      _ ≤ ∑ m : Fin (n + 1), (α * ‖dickeMixerMatrix n j m‖) * matMaxNorm A := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα]
            exact mul_le_mul_of_nonneg_left (norm_entry_le_matMaxNorm A m l) (by positivity)
      _ = α * (∑ m : Fin (n + 1), ‖dickeMixerMatrix n j m‖) * matMaxNorm A := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ α * ((n : ℝ) + 1) * matMaxNorm A :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (sum_dickeMixerMatrix_row_le n j) hα)
              (matMaxNorm_nonneg A)
  have hR : ‖∑ m : Fin (n + 1), A j m * (-Complex.I * (α : ℂ) * dickeMixerMatrix n m l)‖ ≤
      α * ((n : ℝ) + 1) * matMaxNorm A := by
    have hsym : ∀ m : Fin (n + 1), ‖dickeMixerMatrix n m l‖ = ‖dickeMixerMatrix n l m‖ := by
      intro m
      have hH := congrFun (congrFun (dickeMixerMatrix_isHermitian n).eq l) m
      rw [Matrix.conjTranspose_apply] at hH
      rw [← hH, Complex.star_def, Complex.norm_conj]
    calc
      ‖∑ m : Fin (n + 1), A j m * (-Complex.I * (α : ℂ) * dickeMixerMatrix n m l)‖
          ≤ ∑ m : Fin (n + 1), ‖A j m * (-Complex.I * (α : ℂ) * dickeMixerMatrix n m l)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ m : Fin (n + 1), matMaxNorm A * (α * ‖dickeMixerMatrix n l m‖) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα, hsym m]
            exact mul_le_mul_of_nonneg_right (norm_entry_le_matMaxNorm A j m) (by positivity)
      _ = α * (∑ m : Fin (n + 1), ‖dickeMixerMatrix n l m‖) * matMaxNorm A := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ α * ((n : ℝ) + 1) * matMaxNorm A :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (sum_dickeMixerMatrix_row_le n l) hα)
              (matMaxNorm_nonneg A)
  calc
    ‖(∑ m : Fin (n + 1), (-Complex.I * (α : ℂ) * dickeMixerMatrix n j m) * A m l) -
        ∑ m : Fin (n + 1), A j m * (-Complex.I * (α : ℂ) * dickeMixerMatrix n m l)‖
        ≤ ‖∑ m : Fin (n + 1), (-Complex.I * (α : ℂ) * dickeMixerMatrix n j m) * A m l‖ +
          ‖∑ m : Fin (n + 1), A j m * (-Complex.I * (α : ℂ) * dickeMixerMatrix n m l)‖ :=
          norm_sub_le _ _
    _ ≤ α * ((n : ℝ) + 1) * matMaxNorm A + α * ((n : ℝ) + 1) * matMaxNorm A :=
          add_le_add hL hR
    _ = (2 * α * ((n : ℝ) + 1)) * matMaxNorm A := by ring

private lemma applyAds_matMaxNorm_dicke_le (n : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (bs : List Bool) (base : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matMaxNorm (applyAds (bs.map fun b ↦
        if b then (-Complex.I * (α : ℂ)) • dickeMixerMatrix n
        else (-Complex.I) • dickeZeroProjMatrix n) base) ≤
      (2 * α * ((n : ℝ) + 1)) ^ (bs.count true) * matMaxNorm base := by
  induction bs with
  | nil => simp [applyAds_nil]
  | cons b bs ih =>
    simp only [List.map_cons, applyAds_cons, List.count_cons]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_beq]
      exact (matMaxNorm_comm_dickeH1_le n _).trans ih
    · simp only [↓reduceIte, beq_self_eq_true, pow_succ]
      refine (matMaxNorm_comm_dickeH2_le n hα _).trans ?_
      have hmul := mul_le_mul_of_nonneg_left ih (show 0 ≤ 2 * α * ((n : ℝ) + 1) by positivity)
      linarith [show 2 * α * ((n : ℝ) + 1) *
          ((2 * α * ((n : ℝ) + 1)) ^ bs.count true * matMaxNorm base) =
          (2 * α * ((n : ℝ) + 1)) ^ bs.count true * (2 * α * ((n : ℝ) + 1)) * matMaxNorm base by
        ring]

private lemma applyAds_zero_mat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (Matrix ι ι ℂ)) :
    applyAds ops (0 : Matrix ι ι ℂ) = 0 := by
  induction ops with
  | nil => simp [applyAds_nil]
  | cons M ops ih => simp [applyAds_cons, ih, matComm_eq]

private lemma applyAds_append {R : Type*} [Ring R] (l₁ l₂ : List R) (X : R) :
    applyAds (l₁ ++ l₂) X = applyAds l₁ (applyAds l₂ X) := by
  induction l₁ with
  | nil => simp [applyAds_nil]
  | cons A l₁ ih => simp [applyAds_cons, ih]

/-- Section III, Eq. (22) on the `(n + 1)`-dimensional Dicke subspace: for `q ≥ 1` and `α ≥ 0`,
`δ_q(-i H_0^{Dicke}, -i α H_x^{Dicke}) ≤ (1/2) (n + 1) (2 α (n + 1) + 1)^q`
(hence `≤ 2 (n + 1) (2 α (n + 1) + 1)^q`). -/
theorem nestedCommNormSum_dicke_le_half (n : ℕ) {q : ℕ} (hq : 1 ≤ q) {α : ℝ} (hα : 0 ≤ α) :
    nestedCommNormSum q ((-Complex.I) • dickeZeroProjMatrix n)
        ((-Complex.I * (α : ℂ)) • dickeMixerMatrix n) ≤
      (1 / 2 : ℝ) * ((n : ℝ) + 1) * (2 * α * ((n : ℝ) + 1) + 1) ^ q := by
  let H₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (-Complex.I) • dickeZeroProjMatrix n
  let H₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (-Complex.I * (α : ℂ)) • dickeMixerMatrix n
  let c : ℝ := 2 * α * ((n : ℝ) + 1)
  have hc_nn : 0 ≤ c := by positivity
  rw [nestedCommNormSum_eq]
  have hterm : ∀ μ : Fin (q + 1) → Bool,
      ‖Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (applyAds ((List.ofFn fun i : Fin q ↦ if μ i.succ then H₂ else H₁).reverse)
          (if μ 0 then H₂ else H₁))‖ ≤
        if μ 0 = μ ⟨1, by omega⟩ then 0
        else ((n : ℝ) + 1) * (α * ((n : ℝ) + 1) / 2) *
          c ^ (Finset.univ.filter fun i : Fin (q - 1) ↦ μ ⟨i.val + 2, by omega⟩ = true).card := by
    intro μ
    -- Split off the last element of `(List.ofFn ...).reverse`, which is `i = 0`, i.e., `μ 1`!
    let tail : List Bool :=
      (List.ofFn fun i : Fin (q - 1) ↦ μ ⟨i.val + 2, by omega⟩).reverse
    have hlist :
        (List.ofFn fun i : Fin q ↦ if μ i.succ then H₂ else H₁).reverse =
          (tail.map fun b ↦ if b then H₂ else H₁) ++ [if μ ⟨1, by omega⟩ then H₂ else H₁] := by
      have hof : (List.ofFn fun i : Fin q ↦ if μ i.succ then H₂ else H₁) =
          (if μ ⟨1, by omega⟩ then H₂ else H₁) ::
            (List.ofFn fun i : Fin (q - 1) ↦ if μ ⟨i.val + 2, by omega⟩ then H₂ else H₁) := by
        apply List.ext_getElem
        · simp; omega
        · intro idx h1 h2
          cases idx with
          | zero => simp
          | succ idx =>
            simp only [List.getElem_ofFn, List.getElem_cons_succ, Fin.succ_mk]
      rw [hof, List.reverse_cons]
      congr 1
      simp only [tail, List.map_reverse, List.map_ofFn]
      rfl
    rw [hlist, applyAds_append]
    simp only [applyAds_cons, applyAds_nil]
    by_cases h01 : μ 0 = μ ⟨1, by omega⟩
    · simp only [h01, ↓reduceIte]
      have hcomm0 : matComm (if μ ⟨1, by omega⟩ then H₂ else H₁)
          (if μ ⟨1, by omega⟩ then H₂ else H₁) = 0 := by
        rw [matComm_eq, sub_self]
      rw [hcomm0, applyAds_zero_mat, map_zero, norm_zero]
    · simp only [h01, ↓reduceIte]
      refine (l2OpNorm_le_card_mul_matMaxNorm _).trans ?_
      rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      have hbase : matMaxNorm (matComm (if μ ⟨1, by omega⟩ then H₂ else H₁)
          (if μ 0 then H₂ else H₁)) ≤ α * ((n : ℝ) + 1) / 2 := by
        cases hμ0 : μ 0 <;> cases hμ1 : μ ⟨1, by omega⟩
        · exact absurd (hμ0.trans hμ1.symm) h01
        · have hneg : matComm H₂ H₁ = -matComm H₁ H₂ := by rw [matComm_eq, matComm_eq]; abel
          simp only [↓reduceIte, Bool.false_eq_true, hneg, matMaxNorm_neg]
          exact (matMaxNorm_comm_dickeH1_le n H₂).trans (matMaxNorm_dickeH2_le n hα)
        · simp only [↓reduceIte, Bool.false_eq_true]
          exact (matMaxNorm_comm_dickeH1_le n H₂).trans (matMaxNorm_dickeH2_le n hα)
        · exact absurd (hμ0.trans hμ1.symm) h01
      have hads := applyAds_matMaxNorm_dicke_le n hα tail
        (matComm (if μ ⟨1, by omega⟩ then H₂ else H₁) (if μ 0 then H₂ else H₁))
      have hcount : tail.count true =
          (Finset.univ.filter fun i : Fin (q - 1) ↦ μ ⟨i.val + 2, by omega⟩ = true).card := by
        simp only [tail, List.count_reverse]
        have hlen : ∀ (m : ℕ) (f : Fin m → Bool),
            (List.ofFn f).count true = (Finset.univ.filter fun i : Fin m ↦ f i = true).card := by
          intro m f
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [List.ofFn_succ, List.count_cons, ihm (fun i ↦ f i.succ)]
            rw [Fin.card_filter_univ_succ]
            cases f 0 <;> simp
        exact hlen (q - 1) (fun i ↦ μ ⟨i.val + 2, by omega⟩)
      rw [hcount] at hads
      have hstep : matMaxNorm (applyAds (tail.map fun b ↦ if b then H₂ else H₁)
            (matComm (if μ ⟨1, by omega⟩ then H₂ else H₁) (if μ 0 then H₂ else H₁))) ≤
          (α * ((n : ℝ) + 1) / 2) *
            c ^ (Finset.univ.filter fun i : Fin (q - 1) ↦ μ ⟨i.val + 2, by omega⟩ = true).card := by
        calc
          _ ≤ c ^ (Finset.univ.filter fun i : Fin (q - 1) ↦ μ ⟨i.val + 2, by omega⟩ = true).card *
              matMaxNorm (matComm (if μ ⟨1, by omega⟩ then H₂ else H₁)
                (if μ 0 then H₂ else H₁)) := hads
          _ ≤ c ^ (Finset.univ.filter fun i : Fin (q - 1) ↦ μ ⟨i.val + 2, by omega⟩ = true).card *
              (α * ((n : ℝ) + 1) / 2) := mul_le_mul_of_nonneg_left hbase (pow_nonneg hc_nn _)
          _ = _ := mul_comm _ _
      calc
        ((n : ℝ) + 1) * matMaxNorm _
            ≤ ((n : ℝ) + 1) * ((α * ((n : ℝ) + 1) / 2) *
                c ^ (Finset.univ.filter fun i : Fin (q - 1) ↦
                  μ ⟨i.val + 2, by omega⟩ = true).card) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = _ := by ring
  refine (Finset.sum_le_sum fun μ _ ↦ hterm μ).trans ?_
  -- Reindex `μ : Fin (q + 1) → Bool` by `(b0, b1, ν) : Bool × Bool × (Fin (q - 1) → Bool)`:
  let e : (Fin (q + 1) → Bool) ≃ (Bool × Bool) × (Fin (q - 1) → Bool) :=
    { toFun := fun μ ↦ ((μ 0, μ ⟨1, by omega⟩), fun i ↦ μ ⟨i.val + 2, by omega⟩)
      invFun := fun p i ↦
        if h0 : i.val = 0 then p.1.1
        else if h1 : i.val = 1 then p.1.2
        else p.2 ⟨i.val - 2, by omega⟩
      left_inv := fun μ ↦ by
        funext i
        by_cases h0 : i.val = 0
        · simp [show i = 0 from Fin.ext h0]
        · by_cases h1 : i.val = 1
          · simp [show i = ⟨1, by omega⟩ from Fin.ext h1]
          · simp only [h0, h1, ↓reduceDIte]
            congr 1; ext; simp; omega
      right_inv := fun p ↦ by
        rcases p with ⟨⟨b0, b1⟩, ν⟩
        ext
        · simp
        · simp
        · simp }
  have hsum_eq :
      ∑ μ : Fin (q + 1) → Bool,
          (if μ 0 = μ ⟨1, by omega⟩ then (0 : ℝ)
          else ((n : ℝ) + 1) * (α * ((n : ℝ) + 1) / 2) *
            c ^ (Finset.univ.filter fun i : Fin (q - 1) ↦ μ ⟨i.val + 2, by omega⟩ = true).card) =
        ∑ p : (Bool × Bool) × (Fin (q - 1) → Bool),
          (if p.1.1 = p.1.2 then (0 : ℝ)
          else ((n : ℝ) + 1) * (α * ((n : ℝ) + 1) / 2) *
            c ^ (Finset.univ.filter fun i : Fin (q - 1) ↦ p.2 i = true).card) := by
    refine Fintype.sum_equiv e _ _ fun μ ↦ rfl
  rw [hsum_eq, Fintype.sum_prod_type]
  have hinner_sum :
      ∑ ν : Fin (q - 1) → Bool,
          c ^ (Finset.univ.filter fun i : Fin (q - 1) ↦ ν i = true).card =
        (c + 1) ^ (q - 1) := by
    have hprod : ∀ ν : Fin (q - 1) → Bool,
        c ^ (Finset.univ.filter fun i : Fin (q - 1) ↦ ν i = true).card =
          ∏ i : Fin (q - 1), if ν i = true then c else 1 := by
      intro ν
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (_ : Fin (q - 1)) (b : Bool) ↦ if b = true then c else 1)]
    have hbool : (∑ b : Bool, if b = true then c else 1) = c + 1 := by
      simp
    simp only [hbool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpair :
      ∑ x : Bool × Bool, ∑ ν : Fin (q - 1) → Bool,
          (if x.1 = x.2 then (0 : ℝ)
          else ((n : ℝ) + 1) * (α * ((n : ℝ) + 1) / 2) *
            c ^ (Finset.univ.filter fun i : Fin (q - 1) ↦ ν i = true).card) =
        2 * (((n : ℝ) + 1) * (α * ((n : ℝ) + 1) / 2) * (c + 1) ^ (q - 1)) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      Finset.sum_const_zero, zero_add, add_zero, ← Finset.mul_sum, hinner_sum]
    ring
  rw [hpair]
  have hc_le : c ≤ c + 1 := by linarith
  have hpow_le : c * (c + 1) ^ (q - 1) ≤ (c + 1) ^ q := by
    have h1 := mul_le_mul_of_nonneg_right hc_le (pow_nonneg (by linarith : 0 ≤ c + 1) (q - 1))
    have hq1 : (q - 1) + 1 = q := by omega
    rw [← pow_succ', hq1] at h1
    exact h1
  have heq : 2 * (((n : ℝ) + 1) * (α * ((n : ℝ) + 1) / 2) * (c + 1) ^ (q - 1)) =
      (1 / 2 : ℝ) * ((n : ℝ) + 1) * (c * (c + 1) ^ (q - 1)) := by
    simp only [c]; ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hpow_le (by positivity)

/-! ### Exact lifting from the Dicke subspace to the full `2^n × 2^n` space -/

private lemma comm_intertwine_and_orth_zero (n : ℕ)
    {A₁ A₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    {B₁ B₂ : Matrix (BitString n) (BitString n) ℂ}
    (h1 : ∀ v, Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₁ (dickeEmbed n v) =
      dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A₁ v))
    (h2 : ∀ v, Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₂ (dickeEmbed n v) =
      dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A₂ v))
    (h1_orth : ∀ ψ ∈ (symmetricSubspace n)ᗮ,
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₁ ψ ∈ (symmetricSubspace n)ᗮ)
    (h2_zero : ∀ ψ ∈ (symmetricSubspace n)ᗮ,
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₂ ψ = 0) :
    (∀ v, Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (matComm B₁ B₂) (dickeEmbed n v) =
      dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (matComm A₁ A₂) v)) ∧
    (∀ ψ ∈ (symmetricSubspace n)ᗮ,
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (matComm B₁ B₂) ψ = 0) := by
  constructor
  · intro v
    rw [matComm_eq, matComm_eq, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul,
      sub_apply, sub_apply]
    change Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₁
        (Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₂ (dickeEmbed n v)) -
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₂
        (Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₁ (dickeEmbed n v)) =
      dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A₁
        (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A₂ v) -
      Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A₂
        (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A₁ v))
    rw [h2 v, h1, h1 v, h2, map_sub]
  · intro ψ hψ
    rw [matComm_eq, map_sub, map_mul, map_mul, sub_apply]
    change Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₁
        (Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₂ ψ) -
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₂
        (Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₁ ψ) = 0
    rw [h2_zero ψ hψ, map_zero, h2_zero _ (h1_orth ψ hψ), sub_self]

/-- Exact equality of full `2^n × 2^n` and Dicke-subspace `(n + 1) × (n + 1)` nested commutator
norm sums `δ_q` for `q ≥ 1`. -/
theorem nestedCommNormSum_ctqw_eq_dicke (n : ℕ) {q : ℕ} (hq : 1 ≤ q) (α : ℝ) :
    nestedCommNormSum q ((-Complex.I) • zeroProjMatrix n)
        ((-Complex.I * (α : ℂ)) • mixerMatrix n) =
      nestedCommNormSum q ((-Complex.I) • dickeZeroProjMatrix n)
        ((-Complex.I * (α : ℂ)) • dickeMixerMatrix n) := by
  let B₁ : Matrix (BitString n) (BitString n) ℂ := (-Complex.I) • zeroProjMatrix n
  let B₂ : Matrix (BitString n) (BitString n) ℂ := (-Complex.I * (α : ℂ)) • mixerMatrix n
  let A₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (-Complex.I) • dickeZeroProjMatrix n
  let A₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (-Complex.I * (α : ℂ)) • dickeMixerMatrix n
  have hB₁_int : ∀ v, Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₁ (dickeEmbed n v) =
      dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A₁ v) := fun v ↦ by
    simp only [B₁, A₁, map_smul, smul_apply, zeroProjMatrix_dickeEmbed]
  have hB₂_int : ∀ v, Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₂ (dickeEmbed n v) =
      dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A₂ v) := fun v ↦ by
    simp only [B₂, A₂, map_smul, smul_apply, mixerMatrix_dickeEmbed]
  have hB₁_zero : ∀ ψ ∈ (symmetricSubspace n)ᗮ,
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₁ ψ = 0 := fun ψ hψ ↦ by
    simp only [B₁, map_smul, smul_apply, zeroProjMatrix_eq_zero_on_orth n hψ, smul_zero]
  have hB₁_orth : ∀ ψ ∈ (symmetricSubspace n)ᗮ,
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₁ ψ ∈ (symmetricSubspace n)ᗮ :=
    fun ψ hψ ↦ by rw [hB₁_zero ψ hψ]; exact Submodule.zero_mem _
  have hB₂_orth : ∀ ψ ∈ (symmetricSubspace n)ᗮ,
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B₂ ψ ∈ (symmetricSubspace n)ᗮ :=
    fun ψ hψ ↦ by
      simp only [B₂, map_smul, smul_apply]
      exact Submodule.smul_mem _ _ (mixerMatrix_mem_orth n hψ)
  rw [nestedCommNormSum_eq, nestedCommNormSum_eq]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  let tail : List Bool := (List.ofFn fun i : Fin (q - 1) ↦ μ ⟨i.val + 2, by omega⟩).reverse
  have hlistB :
      (List.ofFn fun i : Fin q ↦ if μ i.succ then B₂ else B₁).reverse =
        (tail.map fun b ↦ if b then B₂ else B₁) ++ [if μ ⟨1, by omega⟩ then B₂ else B₁] := by
    have hof : (List.ofFn fun i : Fin q ↦ if μ i.succ then B₂ else B₁) =
        (if μ ⟨1, by omega⟩ then B₂ else B₁) ::
          (List.ofFn fun i : Fin (q - 1) ↦ if μ ⟨i.val + 2, by omega⟩ then B₂ else B₁) := by
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 h2
        cases idx with
        | zero => simp
        | succ idx =>
          simp only [List.getElem_ofFn, List.getElem_cons_succ, Fin.succ_mk]
    rw [hof, List.reverse_cons]; congr 1
    simp only [tail, List.map_reverse, List.map_ofFn]; rfl
  have hlistA :
      (List.ofFn fun i : Fin q ↦ if μ i.succ then A₂ else A₁).reverse =
        (tail.map fun b ↦ if b then A₂ else A₁) ++ [if μ ⟨1, by omega⟩ then A₂ else A₁] := by
    have hof : (List.ofFn fun i : Fin q ↦ if μ i.succ then A₂ else A₁) =
        (if μ ⟨1, by omega⟩ then A₂ else A₁) ::
          (List.ofFn fun i : Fin (q - 1) ↦ if μ ⟨i.val + 2, by omega⟩ then A₂ else A₁) := by
      apply List.ext_getElem
      · simp; omega
      · intro idx h1 h2
        cases idx with
        | zero => simp
        | succ idx =>
          simp only [List.getElem_ofFn, List.getElem_cons_succ, Fin.succ_mk]
    rw [hof, List.reverse_cons]; congr 1
    simp only [tail, List.map_reverse, List.map_ofFn]; rfl
  rw [hlistB, hlistA, applyAds_append, applyAds_append]
  simp only [applyAds_cons, applyAds_nil]
  have hbase :
      (∀ v, Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
          (matComm (if μ ⟨1, by omega⟩ then B₂ else B₁) (if μ 0 then B₂ else B₁)) (dickeEmbed n v) =
        dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
          (matComm (if μ ⟨1, by omega⟩ then A₂ else A₁) (if μ 0 then A₂ else A₁)) v)) ∧
      (∀ ψ ∈ (symmetricSubspace n)ᗮ,
        Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
          (matComm (if μ ⟨1, by omega⟩ then B₂ else B₁) (if μ 0 then B₂ else B₁)) ψ = 0) := by
    cases μ 0 <;> cases μ ⟨1, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, matComm_eq, sub_self, map_zero, zero_apply]
      exact ⟨fun _ ↦ by simp, fun _ _ ↦ trivial⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact comm_intertwine_and_orth_zero n hB₂_int hB₁_int hB₂_orth hB₁_zero
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hcomm := comm_intertwine_and_orth_zero n hB₂_int hB₁_int hB₂_orth hB₁_zero
      have hnegB : matComm B₁ B₂ = -matComm B₂ B₁ := by rw [matComm_eq, matComm_eq]; abel
      have hnegA : matComm A₁ A₂ = -matComm A₂ A₁ := by rw [matComm_eq, matComm_eq]; abel
      rw [hnegB, hnegA]
      exact ⟨fun v ↦ by simp [hcomm.1 v], fun ψ hψ ↦ by simp [hcomm.2 ψ hψ]⟩
    · simp only [↓reduceIte, matComm_eq, sub_self, map_zero, zero_apply]
      exact ⟨fun _ ↦ by simp, fun _ _ ↦ trivial⟩
  have hind : ∀ (bs : List Bool)
      {M_A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {M_B : Matrix (BitString n) (BitString n) ℂ},
      (∀ v, Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) M_B (dickeEmbed n v) =
        dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) M_A v)) →
      (∀ ψ ∈ (symmetricSubspace n)ᗮ,
        Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) M_B ψ = 0) →
      (∀ v, Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
          (applyAds (bs.map fun b ↦ if b then B₂ else B₁) M_B) (dickeEmbed n v) =
        dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
          (applyAds (bs.map fun b ↦ if b then A₂ else A₁) M_A) v)) ∧
      (∀ ψ ∈ (symmetricSubspace n)ᗮ,
        Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
          (applyAds (bs.map fun b ↦ if b then B₂ else B₁) M_B) ψ = 0) := by
    intro bs
    induction bs with
    | nil =>
      intro _ _ h1 h2
      simp only [List.map_nil, applyAds_nil]
      exact ⟨h1, h2⟩
    | cons b bs ih =>
      intro M_A M_B h1 h2
      rcases ih h1 h2 with ⟨ih1, ih2⟩
      simp only [List.map_cons, applyAds_cons]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact comm_intertwine_and_orth_zero n hB₁_int ih1 hB₁_orth ih2
      · simp only [↓reduceIte]
        exact comm_intertwine_and_orth_zero n hB₂_int ih1 hB₂_orth ih2
  rcases hind tail hbase.1 hbase.2 with ⟨hfull_int, hfull_orth⟩
  exact opNorm_eq_reduced_of_intertwine_and_orth_zero n hfull_int hfull_orth

/-- Section III, Eq. (22) on the full `2^n × 2^n` space: for `q ≥ 1` and `α ≥ 0`,
`δ_q(-i H_0, -i α H_x) ≤ 2 (n + 1) (2 α (n + 1) + 1)^q`. -/
theorem nestedCommNormSum_ctqw_le (n : ℕ) {q : ℕ} (hq : 1 ≤ q) {α : ℝ} (hα : 0 ≤ α) :
    nestedCommNormSum q ((-Complex.I) • zeroProjMatrix n)
        ((-Complex.I * (α : ℂ)) • mixerMatrix n) ≤
      2 * ((n : ℝ) + 1) * (2 * α * ((n : ℝ) + 1) + 1) ^ q := by
  rw [nestedCommNormSum_ctqw_eq_dicke n hq α]
  have h := nestedCommNormSum_dicke_le_half n hq hα
  have hnn : 0 ≤ ((n : ℝ) + 1) * (2 * α * ((n : ℝ) + 1) + 1) ^ q := by positivity
  linarith

end Papers.arxiv_2403_15540
