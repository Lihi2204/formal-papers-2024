module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Damle, Silke Glas, Alex Townsend,
   Annan Yu, "How to reveal the rank of a matrix?", arXiv:2405.04330,
   https://arxiv.org/abs/2405.04330. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04330.GreedyPivoting
public import Papers.arxiv_2405_04330.QRFactorization

/-!
# GECP & CPQR Complexity and Volume Counterexamples (`arXiv:2405.04330`)

Formalizes Sections 5.1.1 and 5.2 of Anil Damle, Silke Glas, Alex Townsend, and Annan Yu,
*"How to reveal the rank of a matrix?"* (`arXiv:2405.04330`):

- Explicit `2000 × 2000` (`k = 2`) counterexample `gecp_volume_literal_counterexample` to the
  un-exponentiated literal `lem:GECPvolume` inequality.
- Operation-count bound and closed form `gecp_flop_count_le_formula` (`§5.1.1`, with factor `1/2`
  repairing the typo `1/6`, witnessed by `gecp_flop_count_literal_one_sixth_ne`).
- Column-pivoted QR predicate `IsCPQRPivot`, repaired CPQR volume lower bound
  `cpqr_volume_lower_bound_repaired` (with missing exponent `k`), and explicit `2 × 2000`
  (`k = 2`) counterexample `cpqr_volume_literal_counterexample` to the literal §5.2 formula.

## Formalization Notes

1. Section 5.1 (`lem:GECPvolume`) omits the outer exponent `k` on the denominator factor
   `(4^{k+1}(k + ρ_{k+1})√((m-k)(n-k)))^k`.
2. Section 5.1.1 writes `3 ∑_{j=1}^k (m-j+1)(n-j+1) = (1/6) k (2k² - 3k(m+n+1) + m(6n+3) + 3n + 1)`;
   the factor `1/6` equals `∑_{j=1}^k (m-j+1)(n-j+1)`, so with factor `3` the right-hand side
   coefficient is `1/2`.
3. Section 5.2 (`§5.2`) similarly omits the exponent `k` on `1 / (2^k √(n - k))` in the CPQR
   volume lower bound.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2405_04330

/-! ### 1. Counterexample to Literal `lem:GECPvolume` Without Exponent `k` -/

section LiteralGECPCounterexample

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma card_filter_fin_offset (N a k : ℕ) (hk : a + k ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ a ≤ j.1 ∧ j.1 < a + k).card = k := by
  let emb : Fin k ↪ Fin N :=
    ⟨fun r ↦ ⟨a + r.1, by omega⟩, fun x y h ↦ by
      have hv := congrArg (Fin.val : Fin N → ℕ) h
      change a + x.1 = a + y.1 at hv
      exact Fin.ext (Nat.add_left_cancel hv)⟩
  have heq : (Finset.univ.filter fun j : Fin N ↦ a ≤ j.1 ∧ j.1 < a + k) =
      Finset.univ.map emb := by
    ext ⟨j, hj⟩
    rw [Finset.mem_filter, Finset.mem_map]
    simp only [Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, hlt⟩
      exact ⟨⟨j - a, by omega⟩, Fin.ext (by change a + (j - a) = j; omega)⟩
    · rintro ⟨r, hr⟩
      have hv := congrArg (Fin.val : Fin N → ℕ) hr
      change a + r.1 = j at hv
      omega
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_lt_2000 :
    (Finset.univ.filter fun i : Fin 2000 ↦ i.1 < 1000).card = 1000 := by
  have heq : (Finset.univ.filter fun i : Fin 2000 ↦ i.1 < 1000) =
      Finset.univ.filter fun i : Fin 2000 ↦ 0 ≤ i.1 ∧ i.1 < 0 + 1000 := by
    ext i; simp
  rw [heq]
  exact card_filter_fin_offset 2000 0 1000 (by decide)

private lemma card_filter_ge_2000 :
    (Finset.univ.filter fun i : Fin 2000 ↦ ¬ i.1 < 1000).card = 1000 := by
  have heq : (Finset.univ.filter fun i : Fin 2000 ↦ ¬ i.1 < 1000) =
      Finset.univ.filter fun i : Fin 2000 ↦ 1000 ≤ i.1 ∧ i.1 < 1000 + 1000 := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [heq]
  exact card_filter_fin_offset 2000 1000 1000 (by decide)

private lemma matrixSingularValue_one_fin_two_one :
    Matrix.matrixSingularValue (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 := by
  have hvol : Matrix.matrixVolume (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    Matrix.matrixVolume_one
  rw [Matrix.matrixVolume_def] at hvol
  change (∏ j : Fin 2, Matrix.matrixSingularValue (1 : Matrix (Fin 2) (Fin 2) ℝ) j.1) = 1 at hvol
  rw [Fin.prod_univ_two, Fin.val_zero, Fin.val_one,
    ← l2OpNorm_eq_matrixSingularValue_zero, l2OpNorm_one, one_mul] at hvol
  exact hvol

/-- **Explicit counterexample to the literal `lem:GECPvolume` (`§5.1`)**: on `A = diag(1_{1000},
1_{1000}) ∈ ℝ^{2000×2000}` with `k = 2`, a valid GECP pivot selects `I₂` (`vol = 1`), yet
`σ₀(A) = σ₁(A) ≥ 1000` gives `(1 / (4³ (2 + ρ₃) √(1998·1998))) σ₀(A) σ₁(A) > 1 = vol(A₁₁)`. -/
theorem gecp_volume_literal_counterexample :
    ∃ (A : Matrix (Fin 2000) (Fin 2000) ℝ) (F : PartialLU A 2),
      IsGECPPivot F ∧
      Matrix.matrixVolume F.A11 <
        (1 / ((4 : ℝ) ^ (2 + 1) * ((2 : ℝ) + gecpGrowth (2 + 1)) *
          Real.sqrt (((2000 - 2 : ℕ) : ℝ) * ((2000 - 2 : ℕ) : ℝ)))) *
          (∏ j : Fin 2, Matrix.matrixSingularValue A j.1) := by
  let A : Matrix (Fin 2000) (Fin 2000) ℝ :=
    Matrix.of fun i j ↦ if (i.1 < 1000 ↔ j.1 < 1000) then 1 else 0
  let p0 : Fin 2000 := ⟨1, by decide⟩
  let q0 : Fin 2000 := ⟨1000, by decide⟩
  let σ : Equiv.Perm (Fin 2000) := Equiv.swap p0 q0
  have hσ_symm : σ.symm = σ := Equiv.symm_swap p0 q0
  have hσ0 : σ ⟨0, by decide⟩ = ⟨0, by decide⟩ := by
    apply Equiv.swap_apply_of_ne_of_ne <;> decide
  have hσ1 : σ ⟨1, by decide⟩ = ⟨1000, by decide⟩ := Equiv.swap_apply_left p0 q0
  have hperm_apply : ∀ a b : Fin 2000,
      (σ.permMatrix ℝ * A * σ.permMatrix ℝ) a b = A (σ a) (σ b) := fun a b ↦ by
    rw [permMatrix_mul_mul_permMatrix_apply, hσ_symm]
  have hA11_eq : ((σ.permMatrix ℝ * A * σ.permMatrix ℝ).submatrix
      (headEmb (by decide : 2 ≤ 2000)) (headEmb (by decide : 2 ≤ 2000))) = 1 := by
    ext i j
    rw [Matrix.submatrix_apply, hperm_apply]
    have hhead0 : headEmb (by decide : 2 ≤ 2000) 0 = ⟨0, by decide⟩ := rfl
    have hhead1 : headEmb (by decide : 2 ≤ 2000) 1 = ⟨1, by decide⟩ := rfl
    rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl
    · rw [hhead0, hσ0]; simp [A]
    · rw [hhead0, hhead1, hσ0, hσ1]; simp [A]
    · rw [hhead0, hhead1, hσ0, hσ1]; simp [A]
    · rw [hhead1, hσ1]; simp [A]
  have hdet_A11 : IsUnit (((σ.permMatrix ℝ * A * σ.permMatrix ℝ).submatrix
      (headEmb (by decide : 2 ≤ 2000)) (headEmb (by decide : 2 ≤ 2000))).det) := by
    rw [hA11_eq, Matrix.det_one]; exact isUnit_one
  let F : PartialLU A 2 := ⟨by decide, by decide, σ, σ, hdet_A11⟩
  have hF_A11 : F.A11 = 1 := hA11_eq
  have hF_perm_apply : ∀ a b : Fin 2000, F.permuted a b = A (σ a) (σ b) := fun a b ↦ by
    rw [PartialLU.permuted_def]
    exact hperm_apply a b
  have hprefix : ∀ (r : ℕ) (hr : r ≤ 2),
      IsUnit ((F.permuted.submatrix (headEmb (hr.trans F.hk_m))
        (headEmb (hr.trans F.hk_n))).det) := by
    intro r hr
    rcases Nat.le_succ_iff.mp hr with hr1 | rfl
    · rcases Nat.le_succ_iff.mp hr1 with hr0 | rfl
      · obtain rfl : r = 0 := Nat.le_zero.mp hr0
        rw [Matrix.det_isEmpty]; exact isUnit_one
      · have h1 : (F.permuted.submatrix (headEmb (by decide : 1 ≤ 2000))
            (headEmb (by decide : 1 ≤ 2000))) = 1 := by
          ext i j
          obtain rfl : i = 0 := Fin.eq_zero i
          obtain rfl : j = 0 := Fin.eq_zero j
          rw [Matrix.submatrix_apply, hF_perm_apply,
            show headEmb (by decide : 1 ≤ 2000) 0 = ⟨0, by decide⟩ from rfl, hσ0]
          simp [A]
        rw [h1, Matrix.det_one]; exact isUnit_one
    · exact hdet_A11
  have hpivot : ∀ (r : ℕ) (hr : r < 2),
      let Fr : PartialLU A r :=
        ⟨hr.le.trans F.hk_m, hr.le.trans F.hk_n, F.rowPerm, F.colPerm, hprefix r hr.le⟩
      let i0 : Fin (2000 - r) := ⟨0, Nat.sub_pos_of_lt (hr.trans_le F.hk_m)⟩
      let j0 : Fin (2000 - r) := ⟨0, Nat.sub_pos_of_lt (hr.trans_le F.hk_n)⟩
      ∀ (a : Fin (2000 - r)) (b : Fin (2000 - r)), |Fr.schur a b| ≤ |Fr.schur i0 j0| := by
    intro r hr Fr i0 j0 a b
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hr1 | hr_eq
    · obtain rfl : r = 0 := Nat.lt_one_iff.mp hr1
      rw [partialLU_schur_apply_zero, partialLU_schur_apply_zero]
      have hFr_perm : ∀ x y : Fin 2000, Fr.permuted x y = A (σ x) (σ y) := fun x y ↦ by
        rw [PartialLU.permuted_def]
        exact hperm_apply x y
      simp only [hFr_perm]
      have hi0_eq : (⟨i0.1, Nat.add_lt_of_lt_sub i0.2⟩ : Fin 2000) = ⟨0, by decide⟩ := rfl
      have hj0_eq : (⟨j0.1, Nat.add_lt_of_lt_sub j0.2⟩ : Fin 2000) = ⟨0, by decide⟩ := rfl
      rw [hi0_eq, hj0_eq, hσ0]
      simp only [A, Matrix.of_apply]
      norm_num
      split_ifs <;> norm_num
    · subst hr_eq
      have hFr_perm : ∀ x y : Fin 2000, Fr.permuted x y = A (σ x) (σ y) := fun x y ↦ by
        rw [PartialLU.permuted_def]
        exact hperm_apply x y
      have hFr11 : Fr.A11 = 1 := by
        ext i j
        obtain rfl : i = 0 := Fin.eq_zero i
        obtain rfl : j = 0 := Fin.eq_zero j
        rw [PartialLU.A11_def, Matrix.submatrix_apply, hFr_perm,
          show headEmb (by decide : 1 ≤ 2000) 0 = ⟨0, by decide⟩ from rfl, hσ0]
        simp [A]
      have hsch_val : ∀ x y : Fin (2000 - 1), Fr.schur x y =
          if ¬ (σ (tailEmb (by decide : 1 ≤ 2000) x)).1 < 1000 ∧
              ¬ (σ (tailEmb (by decide : 1 ≤ 2000) y)).1 < 1000 then (1 : ℝ) else 0 := by
        intro x y
        rw [PartialLU.schur_def, Matrix.sub_apply, hFr11, inv_one, Matrix.mul_one,
          PartialLU.A22_def, PartialLU.A21_def, PartialLU.A12_def]
        simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.submatrix_apply]
        rw [hFr_perm, hFr_perm, hFr_perm]
        have hhead : (headEmb (by decide : 1 ≤ 2000) 0) = ⟨0, by decide⟩ := rfl
        rw [hhead, hσ0]
        simp only [A, Matrix.of_apply]
        by_cases hx : (σ (tailEmb (by decide : 1 ≤ 2000) x)).1 < 1000 <;>
          by_cases hy : (σ (tailEmb (by decide : 1 ≤ 2000) y)).1 < 1000 <;>
          simp [hx, hy]
      have htail0 : tailEmb (by decide : 1 ≤ 2000) i0 = ⟨1, by decide⟩ := rfl
      have hj0_eq : j0 = i0 := rfl
      rw [hsch_val a b, hsch_val i0 j0, hj0_eq, htail0, hσ1]
      have h1000 : ¬ (1000 : ℕ) < 1000 := by decide
      simp only [h1000, not_false_eq_true, and_self, ↓reduceIte, abs_one]
      split_ifs <;> norm_num
  have hGECP : IsGECPPivot F := ⟨hprefix, hpivot⟩
  let s1000 : ℝ := Real.sqrt 1000
  have hs1000_pos : 0 < s1000 := Real.sqrt_pos.mpr (by norm_num)
  have hs1000_sq : s1000 ^ 2 = 1000 := Real.sq_sqrt (by norm_num)
  have hs1000_inv_sq : s1000⁻¹ * s1000⁻¹ = (1000 : ℝ)⁻¹ := by
    rw [← sq, inv_pow, hs1000_sq]
  let U : Matrix (Fin 2000) (Fin 2) ℝ :=
    Matrix.of fun i c ↦ if (i.1 < 1000 ↔ c = 0) then s1000⁻¹ else 0
  have hU_orth : Uᵀ * U = 1 := by
    ext a b
    rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin 2000 ↦ i.1 < 1000)]
    rcases fin2_cases a with rfl | rfl <;>
      rcases fin2_cases b with rfl | rfl
    · have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin 2000 ↦ i.1 < 1000), Uᵀ 0 i * U i 0 = 1 := by
        have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin 2000 ↦ i.1 < 1000),
            Uᵀ 0 i * U i 0 = (1000 : ℝ)⁻¹ := fun i hi ↦ by
          have hlt := (Finset.mem_filter.mp hi).2
          simp only [Matrix.transpose_apply, U, Matrix.of_apply, hlt, ↓reduceIte]
          exact hs1000_inv_sq
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_lt_2000, nsmul_eq_mul]
        norm_num
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin 2000 ↦ ¬ i.1 < 1000),
          Uᵀ 0 i * U i 0 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hge := (Finset.mem_filter.mp hi).2
          simp [U, hge]
      rw [h1, h2, add_zero, Matrix.one_apply_eq]
    · have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin 2000 ↦ i.1 < 1000),
          Uᵀ 0 i * U i 1 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [U, (Finset.mem_filter.mp hi).2]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin 2000 ↦ ¬ i.1 < 1000),
          Uᵀ 0 i * U i 1 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [U, (Finset.mem_filter.mp hi).2]
      rw [h1, h2, add_zero, Matrix.one_apply_ne (by decide)]
    · have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin 2000 ↦ i.1 < 1000),
          Uᵀ 1 i * U i 0 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [U, (Finset.mem_filter.mp hi).2]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin 2000 ↦ ¬ i.1 < 1000),
          Uᵀ 1 i * U i 0 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [U, (Finset.mem_filter.mp hi).2]
      rw [h1, h2, add_zero, Matrix.one_apply_ne (by decide)]
    · have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin 2000 ↦ i.1 < 1000),
          Uᵀ 1 i * U i 1 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [U, (Finset.mem_filter.mp hi).2]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin 2000 ↦ ¬ i.1 < 1000),
          Uᵀ 1 i * U i 1 = 1 := by
        have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin 2000 ↦ ¬ i.1 < 1000),
            Uᵀ 1 i * U i 1 = (1000 : ℝ)⁻¹ := fun i hi ↦ by
          have hge := (Finset.mem_filter.mp hi).2
          simp only [Matrix.transpose_apply, U, Matrix.of_apply, hge, one_ne_zero, iff_self,
            ↓reduceIte]
          exact hs1000_inv_sq
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_ge_2000, nsmul_eq_mul]
        norm_num
      rw [h1, h2, zero_add, Matrix.one_apply_eq]
  have hU_unit : U.IsUnitaryCols := by
    rwa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hl2_U : l2OpNorm U = 1 := by
    calc l2OpNorm U = l2OpNorm (U * (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by rw [Matrix.mul_one]
      _ = l2OpNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) := l2OpNorm_isUnitaryCols_mul hU_unit _
      _ = 1 := l2OpNorm_one
  have hl2_Ut : l2OpNorm Uᵀ = 1 := by rw [l2OpNorm_transpose, hl2_U]
  have h1000_mul : (1000 : ℝ) * s1000⁻¹ = s1000 := by
    calc (1000 : ℝ) * s1000⁻¹ = s1000 ^ 2 * s1000⁻¹ := by rw [hs1000_sq]
      _ = s1000 := by field_simp [hs1000_pos.ne']
  have hAU : A * U = (1000 : ℝ) • U := by
    ext i c
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 2000 ↦ j.1 < 1000)]
    rcases fin2_cases c with rfl | rfl
    · by_cases hi : i.1 < 1000
      · have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin 2000 ↦ j.1 < 1000),
            A i j * U j 0 = s1000 := by
          have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin 2000 ↦ j.1 < 1000),
              A i j * U j 0 = s1000⁻¹ := fun j hj ↦ by
            simp [A, U, hi, (Finset.mem_filter.mp hj).2]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_lt_2000, nsmul_eq_mul,
            Nat.cast_ofNat, h1000_mul]
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin 2000 ↦ ¬ j.1 < 1000),
            A i j * U j 0 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [U, (Finset.mem_filter.mp hj).2]
        rw [h1, h2, add_zero]
        simp [U, hi, h1000_mul]
      · have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin 2000 ↦ j.1 < 1000),
            A i j * U j 0 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [A, hi, (Finset.mem_filter.mp hj).2]
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin 2000 ↦ ¬ j.1 < 1000),
            A i j * U j 0 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [U, (Finset.mem_filter.mp hj).2]
        rw [h1, h2, add_zero]
        simp [U, hi]
    · by_cases hi : i.1 < 1000
      · have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin 2000 ↦ j.1 < 1000),
            A i j * U j 1 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [U, (Finset.mem_filter.mp hj).2]
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin 2000 ↦ ¬ j.1 < 1000),
            A i j * U j 1 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [A, hi, (Finset.mem_filter.mp hj).2]
        rw [h1, h2, add_zero]
        simp [U, hi]
      · have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin 2000 ↦ j.1 < 1000),
            A i j * U j 1 = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [U, (Finset.mem_filter.mp hj).2]
        have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin 2000 ↦ ¬ j.1 < 1000),
            A i j * U j 1 = s1000 := by
          have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin 2000 ↦ ¬ j.1 < 1000),
              A i j * U j 1 = s1000⁻¹ := fun j hj ↦ by
            simp [A, U, hi, (Finset.mem_filter.mp hj).2]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_ge_2000, nsmul_eq_mul,
            Nat.cast_ofNat, h1000_mul]
        rw [h1, h2, zero_add]
        simp [U, hi, h1000_mul]
  have hUAU : Uᵀ * A * U = (1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.mul_assoc, hAU, Matrix.mul_smul, hU_orth]
  have hsv_1000 : Matrix.matrixSingularValue
      ((1000 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 = 1000 := by
    rw [Matrix.matrixSingularValue_smul, matrixSingularValue_one_fin_two_one, mul_one]
    norm_num
  have hA_sv1 : (1000 : ℝ) ≤ Matrix.matrixSingularValue A 1 := by
    have h1 := Matrix.matrixSingularValue_mul_le_l2OpNorm_left Uᵀ (A * U) 1
    have h2 := Matrix.matrixSingularValue_mul_le_l2OpNorm_right A U 1
    change Matrix.matrixSingularValue (Uᵀ * (A * U)) 1 ≤
        l2OpNorm Uᵀ * Matrix.matrixSingularValue (A * U) 1 at h1
    change Matrix.matrixSingularValue (A * U) 1 ≤
        Matrix.matrixSingularValue A 1 * l2OpNorm U at h2
    rw [← Matrix.mul_assoc, hUAU, hsv_1000, hl2_Ut, one_mul] at h1
    rw [hl2_U, mul_one] at h2
    exact h1.trans h2
  have hA_sv0 : (1000 : ℝ) ≤ Matrix.matrixSingularValue A 0 :=
    hA_sv1.trans (Matrix.matrixSingularValue_antitone A (by decide))
  have hprod_ge : (1000000 : ℝ) ≤ ∏ j : Fin 2, Matrix.matrixSingularValue A j.1 := by
    rw [Fin.prod_univ_two]
    exact (by norm_num : (1000000 : ℝ) ≤ 1000 * 1000).trans
      (mul_le_mul hA_sv0 hA_sv1 (by norm_num) (Matrix.matrixSingularValue_nonneg _ _))
  have hvol_F : Matrix.matrixVolume F.A11 = 1 := by rw [hF_A11, Matrix.matrixVolume_one]
  have hρ3 : gecpGrowth 3 ≤ 4 := by
    have h := gecpGrowth_le_two_pow (by decide : 1 ≤ 3)
    norm_num at h; exact h
  have hρ3_nonneg : 1 ≤ gecpGrowth 3 := one_le_gecpGrowth (by decide : 1 ≤ 3)
  have h1998 : ((2000 - 2 : ℕ) : ℝ) = 1998 := by norm_num
  have hsqrt : Real.sqrt (((2000 - 2 : ℕ) : ℝ) * ((2000 - 2 : ℕ) : ℝ)) = 1998 := by
    rw [h1998, ← sq, Real.sqrt_sq (by norm_num)]
  have hden_le : (4 : ℝ) ^ (2 + 1) * ((2 : ℝ) + gecpGrowth (2 + 1)) *
      Real.sqrt (((2000 - 2 : ℕ) : ℝ) * ((2000 - 2 : ℕ) : ℝ)) ≤ 767232 := by
    rw [hsqrt]
    have h4 : (4 : ℝ) ^ (2 + 1) = 64 := by norm_num
    rw [h4]
    linarith [hρ3]
  have hden_pos : 0 < (4 : ℝ) ^ (2 + 1) * ((2 : ℝ) + gecpGrowth (2 + 1)) *
      Real.sqrt (((2000 - 2 : ℕ) : ℝ) * ((2000 - 2 : ℕ) : ℝ)) := by
    rw [hsqrt]
    have h4 : (4 : ℝ) ^ (2 + 1) = 64 := by norm_num
    rw [h4]
    linarith [hρ3_nonneg]
  refine ⟨A, F, hGECP, ?_⟩
  rw [hvol_F, one_div_mul_eq_div, lt_div_iff₀ hden_pos, one_mul]
  linarith

end LiteralGECPCounterexample

/-! ### 2. GECP Flop Count Formula (`§5.1.1`) -/

section GECPFlopCount

/-- Closed form for `3 ∑_{j=1}^k (m - j + 1)(n - j + 1)` (`k ≤ min m n`, `§5.1.1`). -/
theorem gecp_flop_sum_closed_form (m n : ℕ) : ∀ {k : ℕ}, k ≤ min m n →
    3 * (∑ j ∈ Finset.Icc 1 k,
      ((m - j + 1 : ℕ) : ℝ) * ((n - j + 1 : ℕ) : ℝ)) =
      (1 / 2 : ℝ) * (k : ℝ) *
        (2 * (k : ℝ) ^ 2 - 3 * (k : ℝ) * ((m : ℝ) + (n : ℝ) + 1) +
          (m : ℝ) * (6 * (n : ℝ) + 3) + 3 * (n : ℝ) + 1)
  | 0, _ => by simp
  | k + 1, hk => by
    have hk' : k ≤ min m n := (Nat.le_succ k).trans hk
    have ih := gecp_flop_sum_closed_form m n hk'
    have hm : k + 1 ≤ m := hk.trans (min_le_left m n)
    have hn : k + 1 ≤ n := hk.trans (min_le_right m n)
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot, mul_add, add_comm (3 * _), ih]
    have hcast_m : ((m - (k + 1) + 1 : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := by
      have : m - (k + 1) + 1 = m - k := by omega
      rw [this, Nat.cast_sub (Nat.le_of_succ_le hm)]
    have hcast_n : ((n - (k + 1) + 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
      have : n - (k + 1) + 1 = n - k := by omega
      rw [this, Nat.cast_sub (Nat.le_of_succ_le hn)]
    rw [hcast_m, hcast_n]
    push_cast
    ring

/-- **GECP operation-count bound (`§5.1.1`)**: over `k ≤ min m n` steps, the comparisons and
Schur updates take at most `3 ∑_{j=1}^k (m - j + 1)(n - j + 1)` flops, which equals
`(1/2) k (2k² - 3k(m + n + 1) + m(6n + 3) + 3n + 1)`. -/
theorem gecp_flop_count_le_formula {m n k : ℕ} (hk : k ≤ min m n) :
    (∑ j ∈ Finset.Icc 1 k,
      ((((m - j + 1 : ℕ) : ℝ) * ((n - j + 1 : ℕ) : ℝ) - 1) +
        ((m - j : ℕ) : ℝ) * (2 * ((n - j : ℕ) : ℝ) + 1))) ≤
      (1 / 2 : ℝ) * (k : ℝ) *
        (2 * (k : ℝ) ^ 2 - 3 * (k : ℝ) * ((m : ℝ) + (n : ℝ) + 1) +
          (m : ℝ) * (6 * (n : ℝ) + 3) + 3 * (n : ℝ) + 1) := by
  rw [← gecp_flop_sum_closed_form m n hk, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  have hjm : j ≤ m := hjk.trans (hk.trans (min_le_left m n))
  have hjn : j ≤ n := hjk.trans (hk.trans (min_le_right m n))
  have hcm : ((m - j + 1 : ℕ) : ℝ) = ((m - j : ℕ) : ℝ) + 1 := by push_cast; rfl
  have hcn : ((n - j + 1 : ℕ) : ℝ) = ((n - j : ℕ) : ℝ) + 1 := by push_cast; rfl
  have hnn_m : (0 : ℝ) ≤ ((m - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hnn_n : (0 : ℝ) ≤ ((n - j : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [hcm, hcn]
  nlinarith

/-- Witness showing the factor `1/6` printed in `§5.1.1` does not equal `3 ∑_{j=1}^k ...`
(at `m = n = k = 1`, `3 ≠ 1`). -/
theorem gecp_flop_count_literal_one_sixth_ne :
    3 * (∑ j ∈ Finset.Icc 1 1,
      ((1 - j + 1 : ℕ) : ℝ) * ((1 - j + 1 : ℕ) : ℝ)) ≠
      (1 / 6 : ℝ) * (1 : ℝ) *
        (2 * (1 : ℝ) ^ 2 - 3 * (1 : ℝ) * ((1 : ℝ) + (1 : ℝ) + 1) +
          (1 : ℝ) * (6 * (1 : ℝ) + 3) + 3 * (1 : ℝ) + 1) := by
  norm_num

end GECPFlopCount

/-! ### 3. CPQR Volume Lower Bound, Counterexample, and Path Lengths (`§5.1.2`, `§5.2`) -/

section CPQRAndPathLength

/-- A rank-`k` partial QR factorization `F : PartialQR A k` represents a **CPQR pivot** if at
every step `r < k`, column `r` of `[R₁₁ R₁₂; 0 R₂₂]` has the largest remaining trailing Euclidean
norm from row `r` onwards across all columns `j ≥ r`. -/
structure IsCPQRPivot {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) : Prop where
  /-- Trailing Euclidean norm of column `j ≥ r` in `R₁₁` is at most `|R₁₁ r r|`. -/
  hcol_R11 : ∀ (r j : Fin k), r.1 ≤ j.1 →
    ∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ r.1 ≤ t.1), F.R11 t j ^ 2 ≤ F.R11 r r ^ 2
  /-- Trailing Euclidean norm of column `j'` in `[R₁₂; R₂₂]` is at most `|R₁₁ r r|`. -/
  hcol_R12 : ∀ (r : Fin k) (j' : Fin (n - k)),
    (∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ r.1 ≤ t.1), F.R12 t j' ^ 2) +
      (∑ i : Fin (min m n - k), F.R22 i j' ^ 2) ≤ F.R11 r r ^ 2

private lemma nat_succ_le_four_pow (k : ℕ) : k + 1 ≤ 4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    rw [pow_succ]
    omega

/-- **Repaired CPQR volume lower bound (`§5.2`)**: for `k < n` and any `F : PartialQR A k`
satisfying `IsCPQRPivot F`,
`1 / (2^k * √(n - k))^k * ∏ j < k, σ_j(A) ≤ vol(F.selectedCols)`. -/
theorem cpqr_volume_lower_bound_repaired {m n k : ℕ} (hk_n : k < n)
    {A : Matrix (Fin m) (Fin n) ℝ} (F : PartialQR A k) (hC : IsCPQRPivot F) :
    (1 / ((2 : ℝ) ^ k * Real.sqrt ((n - k : ℕ) : ℝ)) ^ k) *
      (∏ j : Fin k, Matrix.matrixSingularValue A j.1) ≤ Matrix.matrixVolume F.selectedCols := by
  have hvol_sel : Matrix.matrixVolume F.selectedCols = |F.R11.det| := by
    have hsq : Matrix.matrixVolume F.selectedCols ^ 2 = F.R11.det ^ 2 := by
      rw [F.selectedCols_eq, Matrix.matrixVolume_sq_eq_det_transpose_mul_self F.hk_m]
      have hQ1 : F.Q1ᵀ * F.Q1 = 1 := by
        simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial]
          using F.hQ1
      have hgr : (F.Q1 * F.R11)ᵀ * (F.Q1 * F.R11) = F.R11ᵀ * F.R11 := by
        calc (F.Q1 * F.R11)ᵀ * (F.Q1 * F.R11)
            = F.R11ᵀ * (F.Q1ᵀ * F.Q1) * F.R11 := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = F.R11ᵀ * F.R11 := by rw [hQ1, Matrix.mul_one]
      rw [hgr, Matrix.det_mul, Matrix.det_transpose, sq]
    rw [← Real.sqrt_sq (Matrix.matrixVolume_nonneg _), hsq, Real.sqrt_sq_eq_abs]
  by_cases hk0 : k = 0
  · subst hk0
    rw [hvol_sel]
    simp
  · have hnk_pos : 0 < n - k := by omega
    let R : Matrix (Fin (min m n)) (Fin n) ℝ :=
      packBlocks F.hk_min F.hk_n F.R11 F.R12 0 F.R22
    obtain ⟨_, _, _, hR_sv, _, _⟩ := F.partialCholesky_eq
    let C : ℝ := (2 : ℝ) ^ k * Real.sqrt ((n - k : ℕ) : ℝ)
    have hC_pos : 0 < C := by positivity
    have hsv_le : ∀ r : Fin k,
        Matrix.matrixSingularValue A r.1 ≤ C * |F.R11 r r| := fun r ↦ by
      have hr : r.1 ≤ min m n := r.2.le.trans F.hk_min
      let E : Matrix (Fin (min m n)) (Fin r.1) ℝ :=
        Matrix.of fun i t ↦ if i.1 = t.1 then 1 else 0
      let R_sub : Matrix (Fin r.1) (Fin n) ℝ :=
        Matrix.of fun t j ↦ R ⟨t.1, t.2.trans_le hr⟩ j
      let R_top : Matrix (Fin (min m n)) (Fin n) ℝ := E * R_sub
      have hrank : R_top.rank ≤ r.1 :=
        (Matrix.rank_mul_le_left E R_sub).trans (by simpa using E.rank_le_card_width)
      have hsub_eq : ∀ i : Fin (min m n), ∀ j : Fin n,
          (R - R_top) i j = if r.1 ≤ i.1 then R i j else 0 := fun i j ↦ by
        rw [Matrix.sub_apply]
        have htop : R_top i j = if i.1 < r.1 then R i j else 0 := by
          simp only [R_top, Matrix.mul_apply, E, R_sub, Matrix.of_apply]
          by_cases hi : i.1 < r.1
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
            have hsingle : ∀ t ∈ (Finset.univ : Finset (Fin r.1)), t ≠ ⟨i.1, hi⟩ →
                (if i.1 = t.1 then (1 : ℝ) else 0) * R ⟨t.1, t.2.trans_le hr⟩ j = 0 := by
              intro t _ ht
              have hne : i.1 ≠ t.1 := fun h ↦ ht (Fin.ext h.symm)
              simp [hne]
            rw [Finset.sum_eq_single ⟨i.1, hi⟩ hsingle (by simp)]
            simp
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            have hne : i.1 ≠ t.1 := by have := t.2; omega
            simp [hne]
        rw [htop]
        split_ifs with h1 h2 <;> [omega; simp; simp; omega]
      have hfrob_sq : frobNorm (R - R_top) ^ 2 ≤ ((n - r.1 : ℕ) : ℝ) * F.R11 r r ^ 2 := by
        rw [frobNorm_sq, Finset.sum_comm]
        have hsplit_j : (∑ j : Fin n, ∑ i : Fin (min m n), (R - R_top) i j ^ 2) =
            (∑ j1 : Fin k, ∑ i : Fin (min m n), (R - R_top) i (headEmb F.hk_n j1) ^ 2) +
              (∑ j2 : Fin (n - k), ∑ i : Fin (min m n),
                (R - R_top) i (tailEmb F.hk_n j2) ^ 2) := by
          rw [← ((splitEquiv F.hk_n).symm.sum_comp fun j ↦
            ∑ i : Fin (min m n), (R - R_top) i j ^ 2)]
          simp only [Fintype.sum_sum_type, splitEquiv_symm_inl, splitEquiv_symm_inr]
        rw [hsplit_j]
        have hpart1 : (∑ j1 : Fin k, ∑ i : Fin (min m n),
            (R - R_top) i (headEmb F.hk_n j1) ^ 2) ≤
            ((k - r.1 : ℕ) : ℝ) * F.R11 r r ^ 2 := by
          have hcol : ∀ j1 : Fin k,
              (∑ i : Fin (min m n), (R - R_top) i (headEmb F.hk_n j1) ^ 2) ≤
                if r.1 ≤ j1.1 then F.R11 r r ^ 2 else 0 := fun j1 ↦ by
            rw [← ((splitEquiv F.hk_min).symm.sum_comp fun i ↦
              (R - R_top) i (headEmb F.hk_n j1) ^ 2), Fintype.sum_sum_type]
            simp only [splitEquiv_symm_inl, splitEquiv_symm_inr]
            have hbot : ∑ i2 : Fin (min m n - k),
                (R - R_top) (tailEmb F.hk_min i2) (headEmb F.hk_n j1) ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun i2 _ ↦ ?_
              have h0 : R (tailEmb F.hk_min i2) (headEmb F.hk_n j1) = 0 :=
                congrFun (congrFun (packBlocks_submatrix_tail_head F.hk_min F.hk_n
                  F.R11 F.R12 0 F.R22) i2) j1
              rw [hsub_eq, h0]
              split_ifs <;> norm_num
            rw [hbot, add_zero]
            have htop_eq : ∀ i1 : Fin k,
                (R - R_top) (headEmb F.hk_min i1) (headEmb F.hk_n j1) ^ 2 =
                  if r.1 ≤ i1.1 then F.R11 i1 j1 ^ 2 else 0 := fun i1 ↦ by
              have h11 : R (headEmb F.hk_min i1) (headEmb F.hk_n j1) = F.R11 i1 j1 :=
                congrFun (congrFun (packBlocks_submatrix_head_head F.hk_min F.hk_n
                  F.R11 F.R12 0 F.R22) i1) j1
              rw [hsub_eq, h11]
              simp [headEmb_apply]
            simp_rw [htop_eq, ← Finset.sum_filter]
            by_cases hrj : r.1 ≤ j1.1
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hrj h]
              exact hC.hcol_R11 r j1 hrj
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrj]
              refine le_of_eq (Finset.sum_eq_zero fun i1 hi1 ↦ ?_)
              have hri : r.1 ≤ i1.1 := (Finset.mem_filter.mp hi1).2
              have hlt : j1 < i1 := Fin.lt_def.mpr (by omega)
              simp [F.hR11_tri hlt]
          refine (Finset.sum_le_sum fun j1 _ ↦ hcol j1).trans_eq ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcard : (Finset.univ.filter fun j1 : Fin k ↦ r.1 ≤ j1.1).card = k - r.1 := by
            let emb : Fin (k - r.1) ↪ Fin k :=
              ⟨fun t ↦ ⟨r.1 + t.1, by omega⟩, fun a b h ↦ by
                have := congrArg Fin.val h
                exact Fin.ext (by dsimp at this; omega)⟩
            have himg : (Finset.univ.filter fun j1 : Fin k ↦ r.1 ≤ j1.1) =
                Finset.univ.image emb := by
              ext j1
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hj1
                exact ⟨⟨j1.1 - r.1, by omega⟩,
                  Fin.ext (by change r.1 + (j1.1 - r.1) = j1.1; omega)⟩
              · rintro ⟨t, rfl⟩
                change r.1 ≤ r.1 + t.1
                omega
            rw [himg, Finset.card_image_of_injective _ emb.injective, Finset.card_fin]
          rw [hcard]
        have hpart2 : (∑ j2 : Fin (n - k), ∑ i : Fin (min m n),
            (R - R_top) i (tailEmb F.hk_n j2) ^ 2) ≤
            ((n - k : ℕ) : ℝ) * F.R11 r r ^ 2 := by
          have hcol : ∀ j2 : Fin (n - k),
              (∑ i : Fin (min m n), (R - R_top) i (tailEmb F.hk_n j2) ^ 2) ≤
                F.R11 r r ^ 2 := fun j2 ↦ by
            rw [← ((splitEquiv F.hk_min).symm.sum_comp fun i ↦
              (R - R_top) i (tailEmb F.hk_n j2) ^ 2), Fintype.sum_sum_type]
            simp only [splitEquiv_symm_inl, splitEquiv_symm_inr]
            have htop_eq : ∀ i1 : Fin k,
                (R - R_top) (headEmb F.hk_min i1) (tailEmb F.hk_n j2) ^ 2 =
                  if r.1 ≤ i1.1 then F.R12 i1 j2 ^ 2 else 0 := fun i1 ↦ by
              have h12 : R (headEmb F.hk_min i1) (tailEmb F.hk_n j2) = F.R12 i1 j2 :=
                congrFun (congrFun (packBlocks_submatrix_head_tail F.hk_min F.hk_n
                  F.R11 F.R12 0 F.R22) i1) j2
              rw [hsub_eq, h12]
              simp [headEmb_apply]
            have hbot_eq : ∀ i2 : Fin (min m n - k),
                (R - R_top) (tailEmb F.hk_min i2) (tailEmb F.hk_n j2) ^ 2 =
                  F.R22 i2 j2 ^ 2 := fun i2 ↦ by
              have h22 : R (tailEmb F.hk_min i2) (tailEmb F.hk_n j2) = F.R22 i2 j2 :=
                congrFun (congrFun (packBlocks_submatrix_tail_tail F.hk_min F.hk_n
                  F.R11 F.R12 0 F.R22) i2) j2
              rw [hsub_eq, tailEmb_apply, h22]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
            simp_rw [htop_eq, hbot_eq, ← Finset.sum_filter]
            exact hC.hcol_R12 r j2
          refine (Finset.sum_le_sum fun j2 _ ↦ hcol j2).trans_eq ?_
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hsum_nat : ((k - r.1 : ℕ) : ℝ) + ((n - k : ℕ) : ℝ) = ((n - r.1 : ℕ) : ℝ) := by
          have : k - r.1 + (n - k) = n - r.1 := by have := r.2; omega
          exact_mod_cast this
        calc (∑ j1 : Fin k, ∑ i : Fin (min m n), (R - R_top) i (headEmb F.hk_n j1) ^ 2) +
              (∑ j2 : Fin (n - k), ∑ i : Fin (min m n), (R - R_top) i (tailEmb F.hk_n j2) ^ 2)
            ≤ ((k - r.1 : ℕ) : ℝ) * F.R11 r r ^ 2 + ((n - k : ℕ) : ℝ) * F.R11 r r ^ 2 :=
              add_le_add hpart1 hpart2
          _ = ((n - r.1 : ℕ) : ℝ) * F.R11 r r ^ 2 := by rw [← add_mul, hsum_nat]
      have hfrob : frobNorm (R - R_top) ≤ Real.sqrt ((n - r.1 : ℕ) : ℝ) * |F.R11 r r| := by
        refine (sq_le_sq₀ (frobNorm_nonneg _) (by positivity)).mp ?_
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_abs]
        exact hfrob_sq
      have hsqrt_le : Real.sqrt ((n - r.1 : ℕ) : ℝ) ≤ C := by
        have hnat : n - r.1 ≤ 4 ^ k * (n - k) := by
          have h1 : n - r.1 ≤ (n - k) + k := by omega
          have h2 : (n - k) + k ≤ (k + 1) * (n - k) := by
            nlinarith [hnk_pos]
          have h3 : (k + 1) * (n - k) ≤ 4 ^ k * (n - k) :=
            Nat.mul_le_mul_right (n - k) (nat_succ_le_four_pow k)
          exact h1.trans (h2.trans h3)
        have hreal : ((n - r.1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 * ((n - k : ℕ) : ℝ) := by
          have hreal' : ((n - r.1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ k * ((n - k : ℕ) : ℝ) := by
            exact_mod_cast hnat
          simpa [show ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num] using hreal'
        refine (Real.sqrt_le_sqrt hreal).trans_eq ?_
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      calc Matrix.matrixSingularValue A r.1
          = Matrix.matrixSingularValue R r.1 := (hR_sv r.1).symm
        _ ≤ Matrix.matrixSingularValue (R - R_top) 0 := by
            simpa using Matrix.matrixSingularValue_le_matrixSingularValue_sub_of_rank_le R hrank 0
        _ = l2OpNorm (R - R_top) := (l2OpNorm_eq_matrixSingularValue_zero _).symm
        _ ≤ frobNorm (R - R_top) := l2OpNorm_le_frobNorm _
        _ ≤ Real.sqrt ((n - r.1 : ℕ) : ℝ) * |F.R11 r r| := hfrob
        _ ≤ C * |F.R11 r r| := mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg _)
    have hprod : ∏ j : Fin k, Matrix.matrixSingularValue A j.1 ≤
        C ^ k * |F.R11.det| := by
      have h1 : ∏ j : Fin k, Matrix.matrixSingularValue A j.1 ≤
          ∏ j : Fin k, (C * |F.R11 j j|) :=
        Finset.prod_le_prod₀ (fun j _ ↦ Matrix.matrixSingularValue_nonneg _ _) fun j _ ↦ hsv_le j
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      have hdet : |F.R11.det| = ∏ j : Fin k, |F.R11 j j| := by
        rw [Matrix.det_of_isUpperTriangular F.hR11_tri, Finset.abs_prod]
      rwa [← hdet] at h1
    have hCk_pos : 0 < C ^ k := pow_pos hC_pos k
    rw [hvol_sel, one_div_mul_eq_div, div_le_iff₀ hCk_pos, mul_comm]
    exact hprod

private lemma card_filter_Icc_2_1000 :
    (Finset.univ.filter fun j : Fin 2000 ↦ 2 ≤ j.1 ∧ j.1 ≤ 1000).card = 999 := by
  have heq : (Finset.univ.filter fun j : Fin 2000 ↦ 2 ≤ j.1 ∧ j.1 ≤ 1000) =
      Finset.univ.filter fun j : Fin 2000 ↦ 2 ≤ j.1 ∧ j.1 < 2 + 999 := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [heq]
  exact card_filter_fin_offset 2000 2 999 (by decide)

private lemma card_filter_gt_1000 :
    (Finset.univ.filter fun j : Fin 2000 ↦ 1000 < j.1).card = 999 := by
  have heq : (Finset.univ.filter fun j : Fin 2000 ↦ 1000 < j.1) =
      Finset.univ.filter fun j : Fin 2000 ↦ 1001 ≤ j.1 ∧ j.1 < 1001 + 999 := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [heq]
  exact card_filter_fin_offset 2000 1001 999 (by decide)

/-- **Counterexample to the literal §5.2 CPQR volume formula without exponent `k`**:
on `A ∈ ℝ^{2 × 2000}` with columns `[e₀, e₁, (0.99)e₀^{×999}, (0.99)e₁^{×999}]` and `k = 2`,
unpivoted CPQR uniquely picks `[e₀, e₁]` (`vol(B) = 1`), while `∏_{j=0}^1 σ_j(A) > 4 √1998`. -/
theorem cpqr_volume_literal_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2000) ℝ) (F : PartialQR A 2),
      IsCPQRPivot F ∧
      Matrix.matrixVolume F.selectedCols <
        (1 / ((2 : ℝ) ^ 2 * Real.sqrt ((2000 - 2 : ℕ) : ℝ))) *
          (∏ j : Fin 2, Matrix.matrixSingularValue A j.1) := by
  let A : Matrix (Fin 2) (Fin 2000) ℝ := Matrix.of fun i j ↦
    if j.1 = 0 then (if i.1 = 0 then 1 else 0)
    else if j.1 = 1 then (if i.1 = 1 then 1 else 0)
    else if j.1 ≤ 1000 then (if i.1 = 0 then (99 / 100 : ℝ) else 0)
    else (if i.1 = 1 then (99 / 100 : ℝ) else 0)
  have hQ1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_one, Matrix.one_mul]
  have hQ2 : (0 : Matrix (Fin 2) (Fin (min 2 2000 - 2)) ℝ).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i _; exact Fin.elim0 ⟨i.1, by omega⟩
  have hQ12 : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
      (0 : Matrix (Fin 2) (Fin (min 2 2000 - 2)) ℝ) = 0 := Matrix.mul_zero _
  have hR11_tri : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsUpperTriangular := fun _ _ hij ↦
    Matrix.one_apply_ne (ne_of_gt hij)
  have hR11_det : IsUnit (1 : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [Matrix.det_one]; exact isUnit_one
  let R12 : Matrix (Fin 2) (Fin (2000 - 2)) ℝ := A.submatrix id (tailEmb (by decide : 2 ≤ 2000))
  have hfac : A * (1 : Equiv.Perm (Fin 2000)).permMatrix ℝ =
      mergeCols (by decide : 2 ≤ 2000)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) * 1)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) * R12 +
          (0 : Matrix (Fin 2) (Fin (min 2 2000 - 2)) ℝ) *
            (0 : Matrix (Fin (min 2 2000 - 2)) (Fin (2000 - 2)) ℝ)) := by
    rw [Matrix.permMatrix_one, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
      Matrix.zero_mul, add_zero]
    ext i j
    rcases (splitEquiv (by decide : 2 ≤ 2000)).symm.surjective j with ⟨j', rfl⟩
    cases j' with
    | inl j1 =>
      rw [splitEquiv_symm_inl]
      have hcol : mergeCols (by decide : 2 ≤ 2000) (1 : Matrix (Fin 2) (Fin 2) ℝ) R12 i
          (headEmb (by decide : 2 ≤ 2000) j1) = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j1 :=
        congrFun (congrFun (mergeCols_submatrix_headEmb (by decide : 2 ≤ 2000)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) R12) i) j1
      rw [hcol]
      rcases fin2_cases i with rfl | rfl <;>
        rcases fin2_cases j1 with rfl | rfl <;>
        simp [A, headEmb_apply]
    | inr j2 =>
      rw [splitEquiv_symm_inr]
      have hcol : mergeCols (by decide : 2 ≤ 2000) (1 : Matrix (Fin 2) (Fin 2) ℝ) R12 i
          (tailEmb (by decide : 2 ≤ 2000) j2) = R12 i j2 :=
        congrFun (congrFun (mergeCols_submatrix_tailEmb (by decide : 2 ≤ 2000)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) R12) i) j2
      rw [hcol]
      simp [R12]
  let F : PartialQR A 2 :=
    ⟨by decide, 1, 1, 0, 1, R12, 0, hQ1, hQ2, hQ12, hR11_tri, hR11_det, hfac⟩
  have hC : IsCPQRPivot F := by
    refine ⟨fun r j hrj ↦ ?_, fun r j' ↦ ?_⟩
    · rcases fin2_cases r with rfl | rfl <;>
        rcases fin2_cases j with rfl | rfl
      · simp [F, Fin.sum_univ_two]
      · simp [F, Fin.sum_univ_two]
      · exact absurd hrj (by decide)
      · simp [F, Finset.sum_filter, Fin.sum_univ_two]
    · have hne0 : 2 + j'.1 ≠ 0 := by omega
      have hne1 : 2 + j'.1 ≠ 1 := by omega
      rcases fin2_cases r with rfl | rfl
      · have hj'_le : F.R12 0 j' ^ 2 + F.R12 1 j' ^ 2 ≤ 1 := by
          change A 0 (tailEmb (by decide : 2 ≤ 2000) j') ^ 2 +
            A 1 (tailEmb (by decide : 2 ≤ 2000) j') ^ 2 ≤ 1
          simp only [tailEmb_apply, A, Matrix.of_apply, hne0, hne1, ↓reduceIte]
          by_cases h1000 : 2 + j'.1 ≤ 1000 <;> simp [h1000] <;> norm_num
        simpa [F, Finset.sum_filter, Fin.sum_univ_two] using hj'_le
      · have hj'_le : F.R12 1 j' ^ 2 ≤ 1 := by
          change A 1 (tailEmb (by decide : 2 ≤ 2000) j') ^ 2 ≤ 1
          simp only [tailEmb_apply, A, Matrix.of_apply, hne0, hne1, ↓reduceIte]
          by_cases h1000 : 2 + j'.1 ≤ 1000 <;> simp [h1000] ; norm_num
        simpa [F, Finset.sum_filter, Fin.sum_univ_two] using hj'_le
  have hvol_sel : Matrix.matrixVolume F.selectedCols = 1 := by
    rw [F.selectedCols_eq]
    simp [F, Matrix.matrixVolume_one]
  let c : ℝ := 1 + 999 * (99 / 100 : ℝ) ^ 2
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hAAt : A * Aᵀ = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    rcases fin2_cases a with rfl | rfl <;>
      rcases fin2_cases b with rfl | rfl
    · rw [Matrix.one_apply_eq, mul_one]
      have hj0 : ∀ j : Fin 2000, A 0 j * Aᵀ j 0 =
          (if j.1 = 0 then (1 : ℝ) else 0) +
            (if 2 ≤ j.1 ∧ j.1 ≤ 1000 then (99 / 100 : ℝ) ^ 2 else 0) := fun j ↦ by
        simp only [Matrix.transpose_apply, A, Matrix.of_apply]
        by_cases h0 : j.1 = 0
        · simp [h0]
        · by_cases h1 : j.1 = 1
          · simp [h1]
          · by_cases h2 : j.1 ≤ 1000
            · have hge : 2 ≤ j.1 ∧ j.1 ≤ 1000 := ⟨by omega, h2⟩
              simp [h0, h1, h2, hge, sq]
            · simp [h0, h1, h2]
      simp_rw [hj0, Finset.sum_add_distrib, ← Finset.sum_filter]
      have hsing : (Finset.univ.filter fun j : Fin 2000 ↦ j.1 = 0) = {(0 : Fin 2000)} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
          Fin.val_zero]
      rw [hsing, Finset.sum_singleton, Finset.sum_const, card_filter_Icc_2_1000, nsmul_eq_mul,
        Nat.cast_ofNat]
    · rw [Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [Matrix.transpose_apply, A, Matrix.of_apply, Fin.val_zero, Fin.val_one]
      by_cases h0 : j.1 = 0 <;> by_cases h1 : j.1 = 1 <;> by_cases h2 : j.1 ≤ 1000 <;>
        simp [h0, h1, h2]
    · rw [Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp only [Matrix.transpose_apply, A, Matrix.of_apply, Fin.val_zero, Fin.val_one]
      by_cases h0 : j.1 = 0 <;> by_cases h1 : j.1 = 1 <;> by_cases h2 : j.1 ≤ 1000 <;>
        simp [h0, h1, h2]
    · rw [Matrix.one_apply_eq, mul_one]
      have hj1 : ∀ j : Fin 2000, A 1 j * Aᵀ j 1 =
          (if j.1 = 1 then (1 : ℝ) else 0) +
            (if 1000 < j.1 then (99 / 100 : ℝ) ^ 2 else 0) := fun j ↦ by
        simp only [Matrix.transpose_apply, A, Matrix.of_apply]
        by_cases h0 : j.1 = 0
        · simp [h0]
        · by_cases h1 : j.1 = 1
          · simp [h1]
          · by_cases h2 : j.1 ≤ 1000
            · have hne : ¬ 1000 < j.1 := by omega
              simp [h0, h1, h2, hne]
            · have hgt : 1000 < j.1 := by omega
              simp [h0, h1, h2, hgt, sq]
      simp_rw [hj1, Finset.sum_add_distrib, ← Finset.sum_filter]
      have hsing : (Finset.univ.filter fun j : Fin 2000 ↦ j.1 = 1) = {(1 : Fin 2000)} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
          Fin.val_one]
      rw [hsing, Finset.sum_singleton, Finset.sum_const, card_filter_gt_1000, nsmul_eq_mul,
        Nat.cast_ofNat]
  have hsv_sq : ∀ r : Fin 2, Matrix.matrixSingularValue A r.1 ^ 2 = c := fun r ↦ by
    rw [← Matrix.matrixSingularValue_transpose A r.1,
      ← Matrix.matrixSingularValue_transpose_mul_self Aᵀ r.1,
      Matrix.transpose_transpose, hAAt, Matrix.matrixSingularValue_smul]
    have hr1 : Matrix.matrixSingularValue (1 : Matrix (Fin 2) (Fin 2) ℝ) r.1 = 1 := by
      rcases fin2_cases r with rfl | rfl
      · rw [Fin.val_zero, ← l2OpNorm_eq_matrixSingularValue_zero, l2OpNorm_one]
      · exact matrixSingularValue_one_fin_two_one
    rw [hr1, mul_one, abs_of_nonneg hc0]
  have hsv0 : Matrix.matrixSingularValue A 0 = Real.sqrt c := by
    rw [← Real.sqrt_sq (Matrix.matrixSingularValue_nonneg A 0)]
    have h0 := hsv_sq 0
    simp only [Fin.val_zero] at h0
    rw [h0]
  have hsv1 : Matrix.matrixSingularValue A 1 = Real.sqrt c := by
    rw [← Real.sqrt_sq (Matrix.matrixSingularValue_nonneg A 1)]
    have h1 := hsv_sq 1
    simp only [Fin.val_one] at h1
    rw [h1]
  have hprod : ∏ j : Fin 2, Matrix.matrixSingularValue A j.1 = c := by
    rw [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, hsv0, hsv1, Real.mul_self_sqrt hc0]
  have h1998 : ((2000 - 2 : ℕ) : ℝ) = 1998 := by norm_num
  have hsqrt_lt : Real.sqrt ((2000 - 2 : ℕ) : ℝ) < 45 := by
    rw [h1998]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden_pos : 0 < (2 : ℝ) ^ 2 * Real.sqrt ((2000 - 2 : ℕ) : ℝ) := by positivity
  have hc_gt : (980 : ℝ) < c := by dsimp [c]; norm_num
  refine ⟨A, F, hC, ?_⟩
  rw [hvol_sel, hprod, one_div_mul_eq_div, lt_div_iff₀ hden_pos, one_mul]
  linarith

end CPQRAndPathLength

end Papers.arxiv_2405_04330
