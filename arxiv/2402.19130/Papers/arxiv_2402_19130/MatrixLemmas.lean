module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roja Hosseinzadeh, Tatjana Petek, "Maps
   preserving ascent/descent of triple Jordan product", arXiv:2402.19130,
   https://arxiv.org/abs/2402.19130. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19130.Basic

/-!
# Auxiliary Separation Matrices for Triple Jordan Products (Lemmas 2.2–2.5)

Explicit $3 \times 3$ and $4 \times 4$ matrix families and their triple-Jordan-product ascent and
descent evaluations used in Section 2 of Hosseinzadeh and Petek (`arXiv:2402.19130`), formalized in
standard Lean axioms.

## Main declarations

- **Diagonal separation (`lem:list`, Lemma 2.2)**: `matCa`, `matCb`, `matTa`,
  `matTa_isIntegral_and_minpoly_natDegree`, `lemma_list`.
- **Unipotent Jordan block separation (`lem:12`, Lemma 2.3)**: `matA0`, `matB0`, `matT12`,
  `minpoly_natDegree_matT12`, `lemma_12`.
- **Idempotent-shift separation (`lem:125`, Lemma 2.4)**: `matA125`, `matB125`, `matT125`,
  `minpoly_natDegree_matT125`, `lemma_125`.
- **Companion-block separation (`lem:13`, Lemma 2.5)**: `matAab`, `matBabw`, `matNt`,
  `minpoly_natDegree_matNt`, `minpoly_natDegree_one_add_matNt_zero`, `lemma_13_a`, `lemma_13_b`.

## Source correspondence

Corresponds to `arXiv:2402.19130` (`main.tex`, compiled text only):
- Section 2, Lemma 2.2: `matCa`, `matCb`, `matTa`, `lemma_list`.
- Section 2, Lemma 2.3: `matA0`, `matB0`, `matT12`, `lemma_12`.
- Section 2, Lemma 2.4: `matA125`, `matB125`, `matT125`, `lemma_125`.
- Section 2, Lemma 2.5: `matAab`, `matBabw`, `matNt`, `lemma_13_a`,
  `lemma_13_b`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_19130

section MatrixLemmas

variable {K : Type*} [Field K]

private lemma minpoly_natDegree_eq_of_annihilate {n : ℕ} {M : Matrix (Fin n) (Fin n) K} {d : ℕ}
    {p : Polynomial K} (hp_monic : p.Monic) (hp_deg : p.natDegree = d)
    (hp_eval : Polynomial.aeval M p = 0)
    (hmin : ∀ q : Polynomial K, q.natDegree < d → Polynomial.aeval M q = 0 → q = 0) :
    (minpoly K M).natDegree = d := by
  have hle : (minpoly K M).natDegree ≤ d :=
    hp_deg ▸ Polynomial.natDegree_le_of_dvd (minpoly.dvd K M hp_eval) hp_monic.ne_zero
  refine le_antisymm hle ?_
  by_contra hlt; push Not at hlt
  exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral M)
    (hmin (minpoly K M) hlt (minpoly.aeval K M))

private lemma aeval_eq_sum_three {n : ℕ} (M : Matrix (Fin n) (Fin n) K) {q : Polynomial K}
    (hq : q.natDegree < 3) :
    Polynomial.aeval M q =
      q.coeff 0 • (1 : Matrix (Fin n) (Fin n) K) + q.coeff 1 • M + q.coeff 2 • M ^ 2 := by
  conv_lhs => rw [Polynomial.as_sum_range' q 3 hq]
  simp [Finset.sum_range_succ, Algebra.algebraMap_eq_smul_one]

private lemma aeval_eq_sum_four {n : ℕ} (M : Matrix (Fin n) (Fin n) K) {q : Polynomial K}
    (hq : q.natDegree < 4) :
    Polynomial.aeval M q =
      q.coeff 0 • (1 : Matrix (Fin n) (Fin n) K) + q.coeff 1 • M +
        q.coeff 2 • M ^ 2 + q.coeff 3 • M ^ 3 := by
  conv_lhs => rw [Polynomial.as_sum_range' q 4 hq]
  simp [Finset.sum_range_succ, Algebra.algebraMap_eq_smul_one]

private lemma poly_eq_zero_of_coeffs {q : Polynomial K} {d : ℕ}
    (hq : q.natDegree < d) (hc : ∀ k < d, q.coeff k = 0) : q = 0 := by
  ext k; rcases lt_or_ge k d with hk | hk
  · simpa using hc k hk
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hq hk)

private lemma minpoly_natDegree_three_of_cube_eq_smul_sq {n : ℕ} {M : Matrix (Fin n) (Fin n) K}
    {μ : K} (hcube : M ^ 3 = μ • M ^ 2)
    (hmin : ∀ q : Polynomial K, q.natDegree < 3 → Polynomial.aeval M q = 0 → q = 0) :
    (minpoly K M).natDegree = 3 := by
  let p : Polynomial K := Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C μ)
  have hp_eval : Polynomial.aeval M p = 0 := by
    simp only [p, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, mul_sub]
    rw [← pow_succ, show (2 + 1 : ℕ) = 3 by rfl, ← Algebra.commutes, ← Algebra.smul_def, hcube,
      sub_self]
  exact minpoly_natDegree_eq_of_annihilate
    ((Polynomial.monic_X_pow 2).mul (Polynomial.monic_X_sub_C μ))
    (by rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero)
          (Polynomial.monic_X_sub_C μ).ne_zero, Polynomial.natDegree_X_pow,
          Polynomial.natDegree_X_sub_C])
    hp_eval hmin

private lemma matrixAscent_and_descent_of_nilp {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) K} {k : ℕ} (hpow : M ^ (k + 1) = 0) (hne : M ^ k ≠ 0) :
    matrixAscent M = (k + 1 : ℕ) ∧ matrixDescent M = (k + 1 : ℕ) := by
  have hnc : nilpotencyClass M = k + 1 := nilpotencyClass_eq_succ_iff.mpr ⟨hpow, hne⟩
  simpa [hnc] using matrixAscent_and_descent_of_isNilpotent ⟨k + 1, hpow⟩

/-! #### Auxiliary $3 \times 3$ matrices for diagonal separation (Lemma 2.2) -/

/-- The diagonal matrix $\mathrm{diag}(1, 1, a) \in M_3(K)$. -/
def matCa (a : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => a | _, _ => 0
/-- The diagonal matrix $\mathrm{diag}(1, 1, b) \in M_3(K)$. -/
def matCb (b : K) : Matrix (Fin 3) (Fin 3) K := matCa b
/-- The test matrix $T_a \in M_3(K)$ separating $C_a$ and $C_b$ under $T_a (\cdot) T_a$. -/
noncomputable def matTa (a : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 1, 0 => (a - 1)⁻¹ | 2, 0 => -(a - 1)⁻¹ | _, _ => 0

/-- For $a \ne 1$, `matTa a` is integral over $K$ with minimal polynomial of degree $3$. -/
theorem matTa_isIntegral_and_minpoly_natDegree {a : K} (ha : a ≠ 1) :
    IsIntegral K (matTa a) ∧ (minpoly K (matTa a)).natDegree = 3 := by
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  have hsq : matTa a ^ 2 = Matrix.of (fun i j : Fin 3 ↦
      match i, j with | 0, _ => (1 : K) | 1, _ => (a - 1)⁻¹ | 2, _ => -(a - 1)⁻¹) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matTa, sq, Matrix.mul_apply, Fin.sum_univ_three]
  have hcube : matTa a ^ 3 = (1 : K) • matTa a ^ 2 := by
    rw [one_smul, pow_succ, hsq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matTa, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨Algebra.IsIntegral.isIntegral _,
    minpoly_natDegree_three_of_cube_eq_smul_sq hcube fun q hq hqe ↦ ?_⟩
  rw [aeval_eq_sum_three _ hq, hsq] at hqe
  have hc2 : q.coeff 2 = 0 :=
    (by simpa [matTa] using congrFun (congrFun hqe 1) 2 :
      q.coeff 2 = 0 ∨ a - 1 = 0).resolve_right ha1
  have hc1 : q.coeff 1 = 0 := by simpa [matTa, hc2] using congrFun (congrFun hqe 0) 1
  have hc0 : q.coeff 0 = 0 := by simpa [matTa, hc1, hc2] using congrFun (congrFun hqe 0) 0
  exact poly_eq_zero_of_coeffs hq fun k hk ↦ by interval_cases k <;> assumption

private noncomputable def matWList (a b : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => (a - b) * (a - 1)⁻¹ | 0, _ => 1 | 1, _ => (a - 1)⁻¹ | 2, _ => -(a - 1)⁻¹

private noncomputable def matWListSq (a b : K) : Matrix (Fin 3) (Fin 3) K :=
  let d := (a - 1)⁻¹; let lam := (a - b) * (a - 1)⁻¹
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => lam ^ 2 | 0, _ => lam | 1, 0 => d * lam | 1, _ => d
    | 2, 0 => -(d * lam) | 2, _ => -d

private lemma matTa_mul_matCb_mul_matTa_forms {a b : K} (ha : a ≠ 1) :
    matTa a * matCb b * matTa a = matWList a b ∧
    (matTa a * matCb b * matTa a) ^ 2 = matWListSq a b ∧
    (matTa a * matCb b * matTa a) ^ 3 =
      ((a - b) * (a - 1)⁻¹) • (matTa a * matCb b * matTa a) ^ 2 := by
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  have h1 : matTa a * matCb b * matTa a = matWList a b := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matTa, matCb, matCa, matWList, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp [ha1]; ring
  have h2 : (matTa a * matCb b * matTa a) ^ 2 = matWListSq a b := by
    rw [sq, h1]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matWList, matWListSq, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  refine ⟨h1, h2, ?_⟩
  rw [pow_succ, h2, h1]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [matWList, matWListSq, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Combined $3 \times 3$ diagonal separation statement for `matCa`, `matCb`, and `matTa`. -/
theorem lemma_list {a b : K} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b) :
    matrixAscent (matTa a * matCa a * matTa a) = 3 ∧
      matrixDescent (matTa a * matCa a * matTa a) = 3 ∧
      matrixAscent (matTa a * matCb b * matTa a) = 2 ∧
      matrixDescent (matTa a * matCb b * matTa a) = 2 ∧
      IsIntegral K (matTa a) ∧ (minpoly K (matTa a)).natDegree = 3 := by
  have ha1 : a - 1 ≠ 0 := sub_ne_zero.mpr ha
  obtain ⟨_, hsqa, hcubea⟩ := matTa_mul_matCb_mul_matTa_forms (b := a) ha
  have hcubea' : (matTa a * matCa a * matTa a) ^ 3 = 0 := by simpa [matCb] using hcubea
  have hsqa_ne : (matTa a * matCa a * matTa a) ^ 2 ≠ 0 := fun h0 ↦ by
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 1 1)
      (hsqa.symm.trans (by simpa [matCb] using h0))
    exact ha1 (by simpa [matWListSq] using h11)
  have hAa := matrixAscent_and_descent_of_nilp hcubea' hsqa_ne
  obtain ⟨h1b, h2b, h3b⟩ := matTa_mul_matCb_mul_matTa_forms (b := b) ha
  have hlam : (a - b) * (a - 1)⁻¹ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hab) (inv_ne_zero ha1)
  have hneb : (matTa a * matCb b * matTa a) ^ 2 ≠
      ((a - b) * (a - 1)⁻¹) • (matTa a * matCb b * matTa a) := fun heq ↦ by
    have h11 := congrFun (congrFun heq 1) 1
    rw [h2b, Matrix.smul_apply, h1b] at h11
    simp only [matWListSq, matWList, Matrix.of_apply, smul_eq_mul] at h11
    have hcancel := congrArg ((a - 1) * ·) h11
    field_simp [ha1] at hcancel; exact hb (by linear_combination hcancel)
  have hAb := matrixAscent_and_descent_of_cube_eq_smul_sq hlam h3b hneb
  obtain ⟨hint, hdeg⟩ := matTa_isIntegral_and_minpoly_natDegree ha
  exact ⟨by simpa using hAa.1, by simpa using hAa.2, hAb.1, hAb.2, hint, hdeg⟩

/-! #### Auxiliary $3 \times 3$ matrices for Jordan block separation (Lemma 2.3) -/

/-- The unipotent upper-triangular matrix $A_0(u) = I_3 + u E_{12} \in M_3(K)$. -/
def matA0 (u : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with | 0, 0 => 1 | 0, 1 => u | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0
/-- The unipotent upper-triangular matrix $B_0(v) = I_3 + v E_{12} \in M_3(K)$. -/
def matB0 (v : K) : Matrix (Fin 3) (Fin 3) K := matA0 v
/-- The test matrix $T(u, v) \in M_3(K)$ separating $A_0(u)$ and $B_0(v)$. -/
noncomputable def matT12 (u v : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => -2 * u | 1, 0 => 1 | 2, 0 => (2 * (v - u))⁻¹ | 2, 1 => 1 | _, _ => 0

/-- For $u \ne 0$, the matrix `matT12 u v` has minimal polynomial of degree $3$. -/
theorem minpoly_natDegree_matT12 [CharZero K] {u v : K} (hu : u ≠ 0) :
    (minpoly K (matT12 u v)).natDegree = 3 := by
  have hsq : matT12 u v ^ 2 = Matrix.of (fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 4 * u ^ 2 | 1, 0 => -2 * u
      | 2, 0 => 1 - 2 * u * (2 * (v - u))⁻¹ | _, _ => 0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matT12, sq, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hcube : matT12 u v ^ 3 = (-2 * u) • matT12 u v ^ 2 := by
    rw [pow_succ, hsq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matT12, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  refine minpoly_natDegree_three_of_cube_eq_smul_sq hcube fun q hq hqe ↦ ?_
  rw [aeval_eq_sum_three _ hq, hsq] at hqe
  have hc0 : q.coeff 0 = 0 := by simpa [matT12] using congrFun (congrFun hqe 2) 2
  have hc1 : q.coeff 1 = 0 := by simpa [matT12, hc0] using congrFun (congrFun hqe 2) 1
  have hc2 : q.coeff 2 = 0 := by
    have h : q.coeff 2 = 0 ∨ (4 : K) = 0 ∨ u = 0 := by
      simpa [matT12, hc0, hc1] using congrFun (congrFun hqe 0) 0
    rcases h with h | h | h; · exact h
    · norm_num at h
    · exact absurd h hu
  exact poly_eq_zero_of_coeffs hq fun k hk ↦ by interval_cases k <;> assumption

private noncomputable def matW12 (u v w : K) : Matrix (Fin 3) (Fin 3) K :=
  let c := (2 * (v - u))⁻¹
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => w - 2 * u | 0, 1 => w * (w - 2 * u)
    | 1, 0 => 1 | 1, 1 => w | 2, 0 => c | 2, 1 => c * w + 1 | _, _ => 0

private noncomputable def matW12Sq (u v w : K) : Matrix (Fin 3) (Fin 3) K :=
  let c := (2 * (v - u))⁻¹
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 2 * (w - u) * (w - 2 * u) | 0, 1 => 2 * w * (w - u) * (w - 2 * u)
    | 1, 0 => 2 * (w - u) | 1, 1 => 2 * w * (w - u)
    | 2, 0 => 2 * c * (w - u) + 1 | 2, 1 => w * (2 * c * (w - u) + 1) | _, _ => 0

private lemma matA0_mul_matT12_mul_matA0_forms (u v w : K) :
    matA0 w * matT12 u v * matA0 w = matW12 u v w ∧
    (matA0 w * matT12 u v * matA0 w) ^ 2 = matW12Sq u v w := by
  have h1 : matA0 w * matT12 u v * matA0 w = matW12 u v w := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matA0, matT12, matW12, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  refine ⟨h1, ?_⟩
  rw [sq, h1]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [matW12, matW12Sq, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Combined $3 \times 3$ Jordan-block separation statement for `matA0`, `matB0`, and `matT12`. -/
theorem lemma_12 [CharZero K] {u v : K} (hu : u ≠ 0) (huv : u ≠ v) :
    matrixAscent (matA0 u * matT12 u v * matA0 u) = 3 ∧
      matrixDescent (matA0 u * matT12 u v * matA0 u) = 3 ∧
      matrixAscent (matB0 v * matT12 u v * matB0 v) = 2 ∧
      matrixDescent (matB0 v * matT12 u v * matB0 v) = 2 ∧
      (minpoly K (matT12 u v)).natDegree = 3 := by
  obtain ⟨h1u, h2u⟩ := matA0_mul_matT12_mul_matA0_forms u v u
  have hcubeu : (matA0 u * matT12 u v * matA0 u) ^ 3 = 0 := by
    rw [pow_succ, h2u, h1u]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matW12, matW12Sq, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hsqu_ne : (matA0 u * matT12 u v * matA0 u) ^ 2 ≠ 0 := fun h0 ↦ by
    have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 2 0) (h2u.symm.trans h0)
    simp [matW12Sq] at h20
  have hAu := matrixAscent_and_descent_of_nilp hcubeu hsqu_ne
  have h2vu : 2 * (v - u) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr huv.symm)
  obtain ⟨h1v, h2v⟩ := matA0_mul_matT12_mul_matA0_forms u v v
  have h3v : (matB0 v * matT12 u v * matB0 v) ^ 3 =
      (2 * (v - u)) • (matB0 v * matT12 u v * matB0 v) ^ 2 := by
    change (matA0 v * matT12 u v * matA0 v) ^ 3 =
      (2 * (v - u)) • (matA0 v * matT12 u v * matA0 v) ^ 2
    rw [pow_succ, h2v, h1v]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matW12, matW12Sq, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hnev : (matB0 v * matT12 u v * matB0 v) ^ 2 ≠
      (2 * (v - u)) • (matB0 v * matT12 u v * matB0 v) := fun heq ↦ by
    have h20 := congrFun (congrFun heq 2) 0
    change ((matA0 v * matT12 u v * matA0 v) ^ 2) 2 0 =
      ((2 * (v - u)) • (matA0 v * matT12 u v * matA0 v)) 2 0 at h20
    rw [h2v, Matrix.smul_apply, h1v] at h20
    simp only [matW12Sq, matW12, Matrix.of_apply, smul_eq_mul] at h20
    field_simp [h2vu] at h20; exact one_ne_zero (by linear_combination h20)
  have hBv := matrixAscent_and_descent_of_cube_eq_smul_sq h2vu h3v hnev
  exact ⟨by simpa using hAu.1, by simpa using hAu.2, hBv.1, hBv.2, minpoly_natDegree_matT12 hu⟩

/-! #### Auxiliary $3 \times 3$ matrices for idempotent-shift separation (Lemma 2.4) -/

/-- The projection matrix $\mathrm{diag}(1, 1, 0) \in M_3(K)$. -/
def matA125 : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with | 0, 0 => 1 | 1, 1 => 1 | _, _ => 0
/-- The matrix $\mathrm{diag}(0, 0, -1) \in M_3(K)$. -/
def matB125 : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with | 2, 2 => -1 | _, _ => 0
/-- The test matrix $T \in M_3(K)$ separating `matA125` and `matB125` under $T (\cdot) T$. -/
def matT125 : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 2 => 1 | 2, 0 => -1 | _, _ => 0

/-- The matrix `matT125` has minimal polynomial of degree $3$. -/
theorem minpoly_natDegree_matT125 :
    (minpoly K (matT125 : Matrix (Fin 3) (Fin 3) K)).natDegree = 3 := by
  have hsq : (matT125 : Matrix (Fin 3) (Fin 3) K) ^ 2 = Matrix.of (fun i j : Fin 3 ↦
      (match i, j with
      | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 1 | 1, 1 => 1 | 2, 0 => -1 | 2, 1 => -1
      | _, _ => 0 : K)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matT125, sq, Matrix.mul_apply, Fin.sum_univ_three]; ring
  let p : Polynomial K := (Polynomial.X + Polynomial.C 1) * (Polynomial.X - Polynomial.C 1) ^ 2
  have hp_eval : Polynomial.aeval (matT125 : Matrix (Fin 3) (Fin 3) K) p = 0 := by
    simp only [p, map_mul, map_pow, map_add, map_sub, Polynomial.aeval_X, map_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matT125, sq, Matrix.mul_apply, Fin.sum_univ_three]
  refine minpoly_natDegree_eq_of_annihilate
    ((Polynomial.monic_X_add_C 1).mul ((Polynomial.monic_X_sub_C 1).pow 2))
    (by rw [Polynomial.natDegree_mul (Polynomial.monic_X_add_C 1).ne_zero
          ((Polynomial.monic_X_sub_C 1).pow 2).ne_zero, Polynomial.natDegree_X_add_C,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C])
    hp_eval fun q hq hqe ↦ ?_
  rw [aeval_eq_sum_three _ hq, hsq] at hqe
  have hc2 : q.coeff 2 = 0 := by simpa [matT125] using congrFun (congrFun hqe 0) 2
  have hc1 : q.coeff 1 = 0 := by simpa [matT125, hc2] using congrFun (congrFun hqe 0) 1
  have hc0 : q.coeff 0 = 0 := by simpa [matT125, hc1, hc2] using congrFun (congrFun hqe 0) 0
  exact poly_eq_zero_of_coeffs hq fun k hk ↦ by interval_cases k <;> assumption

/-- Combined $3 \times 3$ separation statement for `matA125`, `matB125`, and `matT125`. -/
theorem lemma_125 [CharZero K] :
    (minpoly K (matT125 : Matrix (Fin 3) (Fin 3) K)).natDegree = 3 ∧
      matrixAscent ((matT125 : Matrix (Fin 3) (Fin 3) K) * matA125 * matT125) = 1 ∧
      matrixDescent ((matT125 : Matrix (Fin 3) (Fin 3) K) * matA125 * matT125) = 1 ∧
      matrixAscent ((matT125 : Matrix (Fin 3) (Fin 3) K) * matB125 * matT125) = 2 ∧
      matrixDescent ((matT125 : Matrix (Fin 3) (Fin 3) K) * matB125 * matT125) = 2 := by
  set P : Matrix (Fin 3) (Fin 3) K := matT125 * matA125 * matT125
  have hP : P = Matrix.of (fun i j : Fin 3 ↦
      (match i, j with
      | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 1 | 1, 0 => 1 | 1, 1 => 1
      | 2, 0 => -1 | 2, 1 => -1 | _, _ => 0 : K)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, matT125, matA125, Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hP2 : P ^ 2 = Matrix.of (fun i j : Fin 3 ↦
      (match i, j with
      | 0, 0 => 4 | 0, 1 => 2 | 0, 2 => 2 | 1, 0 => 3 | 1, 1 => 2 | 1, 2 => 1
      | 2, 0 => -3 | 2, 1 => -2 | 2, 2 => -1 : K)) := by
    rw [sq, hP]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hpoly : (2 : K) • P = ((3 : K) • (1 : Matrix (Fin 3) (Fin 3) K) - P) * P ^ 2 := by
    rw [hP2, hP]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hasc1 : Module.End.HasAscentAt (Matrix.toLin' P) 1 := by
    rw [Module.End.hasAscentAt_iff, pow_one, matrixToLin'_pow]
    have hle := LinearMap.ker_pow_le_succ (Matrix.toLin' P) 1
    rw [pow_one, matrixToLin'_pow] at hle
    refine le_antisymm hle fun x hx ↦ ?_
    rw [LinearMap.mem_ker] at hx ⊢
    change P.mulVec x = 0; change (P ^ 2).mulVec x = 0 at hx
    have hmul : (2 : K) • P.mulVec x =
        ((3 : K) • (1 : Matrix (Fin 3) (Fin 3) K) - P).mulVec ((P ^ 2).mulVec x) := by
      rw [← Matrix.smul_mulVec, hpoly, Matrix.mulVec_mulVec]
    rw [hx, Matrix.mulVec_zero, smul_eq_zero] at hmul; exact hmul.resolve_left (by norm_num)
  have hnot0 : ¬ Module.End.HasAscentAt (Matrix.toLin' P) 0 := fun h0 ↦ by
    have hker : LinearMap.ker (Matrix.toLin' P) = ⊥ :=
      (Module.End.ascent_eq_zero_iff _).mp
        (le_antisymm ((Module.End.ascent_le_natCast_iff _ 0).mpr h0) zero_le)
    let v : Fin 3 → K := fun i ↦ match i with | 0 => 1 | 1 => -1 | 2 => -1
    have hv : v ∈ LinearMap.ker (Matrix.toLin' P) := by
      rw [LinearMap.mem_ker]; ext i; fin_cases i <;>
        simp [hP, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    rw [hker, Submodule.mem_bot] at hv; exact one_ne_zero (congrFun hv 0)
  have hascP : matrixAscent P = 1 :=
    (Module.End.ascent_eq_natCast_iff (Matrix.toLin' P) 1).mpr
      ⟨hasc1, fun m hm ↦ (Nat.lt_one_iff.mp hm) ▸ hnot0⟩
  set Q : Matrix (Fin 3) (Fin 3) K := matT125 * matB125 * matT125
  have hQ : Q = Matrix.of (fun i j : Fin 3 ↦ (match i, j with | 1, 0 => 1 | _, _ => 0 : K)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, matT125, matB125, Matrix.mul_apply, Fin.sum_univ_three]
  have hsqQ : Q ^ 2 = 0 := by
    rw [sq, hQ]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hneQ : Q ≠ 0 := fun h0 ↦ by
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 1 0) (hQ.symm.trans h0)
    simp at h10
  have hQad := matrixAscent_and_descent_of_nilp hsqQ (by simpa using hneQ)
  exact ⟨minpoly_natDegree_matT125, hascP, (matrixAscent_eq_matrixDescent P).symm.trans hascP,
    by simpa using hQad.1, by simpa using hQad.2⟩

/-! #### Auxiliary $4 \times 4$ companion-block matrices (Lemma 2.5) -/

/-- The block-companion matrix $A(a, b) \in M_4(K)$. -/
def matAab (a b : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 1 => b | 1, 0 => 1 | 1, 1 => a | 2, 3 => b | 3, 2 => 1 | 3, 3 => a | _, _ => 0
/-- The shifted block-companion matrix $B(a, b, w) = w I_4 + A(a, b) \in M_4(K)$. -/
def matBabw (a b w : K) : Matrix (Fin 4) (Fin 4) K :=
  w • (1 : Matrix (Fin 4) (Fin 4) K) + matAab a b
/-- The strictly lower-triangular nilpotent test matrix $N(t) \in M_4(K)$. -/
def matNt (t : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with | 1, 0 => 1 | 2, 0 => t | 2, 1 => 1 | 3, 1 => t | 3, 2 => 1 | _, _ => 0

private def matNtSq (t : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j : Fin 4 ↦
    (match i, j with | 2, 0 => 1 | 3, 0 => 2 * t | 3, 1 => 1 | _, _ => 0 : K)

private def matNtCube : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j : Fin 4 ↦ (match i, j with | 3, 0 => 1 | _, _ => 0 : K)

private lemma matNt_pows (t : K) :
    matNt t ^ 2 = matNtSq t ∧ matNt t ^ 3 = matNtCube ∧ matNt t ^ 4 = 0 := by
  have h2 : matNt t ^ 2 = matNtSq t := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matNt, matNtSq, sq, Matrix.mul_apply, Fin.sum_univ_four]; ring
  have h3 : matNt t ^ 3 = matNtCube := by
    rw [pow_succ, h2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matNt, matNtSq, matNtCube, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨h2, h3, ?_⟩
  rw [pow_succ, h3]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [matNt, matNtCube, Matrix.mul_apply, Fin.sum_univ_four]

/-- For every $t \in K$, `matNt t` has minimal polynomial of degree $4$. -/
theorem minpoly_natDegree_matNt (t : K) : (minpoly K (matNt t)).natDegree = 4 := by
  obtain ⟨h2, h3, h4⟩ := matNt_pows t
  refine minpoly_natDegree_eq_of_annihilate
    (Polynomial.monic_X_pow 4) (Polynomial.natDegree_X_pow 4)
    (by simp [h4]) fun q hq hqe ↦ ?_
  rw [aeval_eq_sum_four _ hq, h2, h3] at hqe
  have hc0 : q.coeff 0 = 0 := by
    simpa [matNt, matNtSq, matNtCube] using congrFun (congrFun hqe 0) 0
  have hc1 : q.coeff 1 = 0 := by
    simpa [matNt, matNtSq, matNtCube, hc0] using congrFun (congrFun hqe 1) 0
  have hc2 : q.coeff 2 = 0 := by
    simpa [matNt, matNtSq, matNtCube, hc0, hc1] using congrFun (congrFun hqe 2) 0
  have hc3 : q.coeff 3 = 0 := by
    simpa [matNt, matNtSq, matNtCube, hc0, hc1, hc2] using congrFun (congrFun hqe 3) 0
  exact poly_eq_zero_of_coeffs hq fun k hk ↦ by interval_cases k <;> assumption

private def matM13b : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 1 => 1 | 2, 2 => 1 | 3, 2 => 1 | 3, 3 => 1
    | _, _ => 0

private lemma one_add_matNt_zero_eq :
    (1 : Matrix (Fin 4) (Fin 4) K) + matNt (0 : K) = matM13b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matNt, matM13b]

private def matMSq : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j : Fin 4 ↦
    (match i, j with
    | 0, 0 => 1 | 1, 0 => 2 | 1, 1 => 1 | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 1
    | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 1 | _, _ => 0 : K)

private lemma matM13b_sq : (matM13b : Matrix (Fin 4) (Fin 4) K) ^ 2 = matMSq := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [matM13b, matMSq, sq, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The matrix $M = I_4 + N(0) \in M_4(K)$ has minimal polynomial of degree $4$. -/
theorem minpoly_natDegree_one_add_matNt_zero :
    (minpoly K ((1 : Matrix (Fin 4) (Fin 4) K) + matNt (0 : K))).natDegree = 4 := by
  rw [one_add_matNt_zero_eq]
  have h2 : (matM13b : Matrix (Fin 4) (Fin 4) K) ^ 2 = matMSq := matM13b_sq
  have h3 : (matM13b : Matrix (Fin 4) (Fin 4) K) ^ 3 = Matrix.of (fun i j : Fin 4 ↦
      (match i, j with
      | 0, 0 => 1 | 1, 0 => 3 | 1, 1 => 1 | 2, 0 => 3 | 2, 1 => 3 | 2, 2 => 1
      | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 1 | _, _ => 0 : K)) := by
    rw [pow_succ, h2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matM13b, matMSq, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have h4 : (matM13b : Matrix (Fin 4) (Fin 4) K) ^ 4 = Matrix.of (fun i j : Fin 4 ↦
      (match i, j with
      | 0, 0 => 1 | 1, 0 => 4 | 1, 1 => 1 | 2, 0 => 6 | 2, 1 => 4 | 2, 2 => 1
      | 3, 0 => 4 | 3, 1 => 6 | 3, 2 => 4 | 3, 3 => 1 | _, _ => 0 : K)) := by
    rw [pow_succ, h3]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matM13b, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have hp_eval : Polynomial.aeval (matM13b : Matrix (Fin 4) (Fin 4) K)
      ((Polynomial.X - Polynomial.C (1 : K)) ^ 4) = 0 := by
    simp only [map_pow, map_sub, Polynomial.aeval_X, map_one, ← one_add_matNt_zero_eq,
      add_sub_cancel_left]
    exact (matNt_pows (0 : K)).2.2
  refine minpoly_natDegree_eq_of_annihilate ((Polynomial.monic_X_sub_C 1).pow 4)
    (by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]) hp_eval fun q hq hqe ↦ ?_
  rw [aeval_eq_sum_four _ hq, h2, h3] at hqe
  have hc3 : q.coeff 3 = 0 := by
    simpa [matM13b, matMSq] using congrFun (congrFun hqe 3) 0
  have hc2 : q.coeff 2 = 0 := by
    simpa [matM13b, matMSq, hc3] using congrFun (congrFun hqe 2) 0
  have hc1 : q.coeff 1 = 0 := by
    simpa [matM13b, matMSq, hc2, hc3] using congrFun (congrFun hqe 1) 0
  have hc0 : q.coeff 0 = 0 := by
    simpa [matM13b, matMSq, hc1, hc2, hc3] using congrFun (congrFun hqe 0) 0
  exact poly_eq_zero_of_coeffs hq fun k hk ↦ by interval_cases k <;> assumption

private def matW13B (a b w t : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 1, 0 => b | 2, 0 => a + b * t + w
    | 3, 0 => t * (2 * w + a) | 3, 1 => b * t + w | 3, 2 => b | _, _ => 0

private lemma matNt_triple_forms (a b w t : K) :
    (matNt t * matAab a b * matNt t) ^ 2 = Matrix.of (fun i j : Fin 4 ↦
      match i, j with | 3, 0 => b * (a + 2 * b * t) | _, _ => 0) ∧
    (matNt t * matAab a b * matNt t) ^ 3 = 0 ∧
    matNt t * matBabw a b w * matNt t = matW13B a b w t ∧
    (matNt t * matBabw a b w * matNt t) ^ 2 = Matrix.of (fun i j : Fin 4 ↦
      match i, j with | 3, 0 => b * (a + 2 * b * t + 2 * w) | _, _ => 0) := by
  have hAN : matAab a b * matNt t = Matrix.of (fun i j : Fin 4 ↦
      match i, j with
      | 0, 0 => b | 1, 0 => a | 2, 1 => b * t | 2, 2 => b
      | 3, 0 => t | 3, 1 => 1 + a * t | 3, 2 => a | _, _ => 0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matNt, matAab, Matrix.mul_apply, Fin.sum_univ_four]
  have hWA : matNt t * matAab a b * matNt t = Matrix.of (fun i j : Fin 4 ↦
      match i, j with
      | 1, 0 => b | 2, 0 => a + b * t
      | 3, 0 => a * t | 3, 1 => b * t | 3, 2 => b | _, _ => 0) := by
    rw [mul_assoc, hAN]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matNt, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have hWA2 : (matNt t * matAab a b * matNt t) ^ 2 = Matrix.of (fun i j : Fin 4 ↦
      match i, j with | 3, 0 => b * (a + 2 * b * t) | _, _ => 0) := by
    rw [sq, hWA]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]; ring
  have hWA3 : (matNt t * matAab a b * matNt t) ^ 3 = 0 := by
    rw [pow_succ, hWA2, hWA]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hWB_split : matNt t * matBabw a b w * matNt t =
      w • matNt t ^ 2 + matNt t * matAab a b * matNt t := by
    simp only [matBabw, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, sq]
  have hWB : matNt t * matBabw a b w * matNt t = matW13B a b w t := by
    rw [hWB_split, (matNt_pows t).1, hWA]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matNtSq, matW13B] <;> ring
  have hWB2 : (matNt t * matBabw a b w * matNt t) ^ 2 = Matrix.of (fun i j : Fin 4 ↦
      match i, j with | 3, 0 => b * (a + 2 * b * t + 2 * w) | _, _ => 0) := by
    rw [sq, hWB]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matW13B, Matrix.mul_apply, Fin.sum_univ_four]; ring
  exact ⟨hWA2, hWA3, hWB, hWB2⟩

/-- When $b \ne 0$ and $w \ne 0$, there exists $t_0 \in K$ such that $N(t_0) A(a, b) N(t_0)$ has
ascent and descent $3$, $N(t_0) B(a, b, w) N(t_0)$ has ascent and descent $2$, and $N(t_0)$ has
minimal polynomial of degree $4$. -/
theorem lemma_13_a [CharZero K] {a b w : K} (hw : w ≠ 0) (hb : b ≠ 0) :
    ∃ t₀ : K,
      matrixAscent (matNt t₀ * matAab a b * matNt t₀) = 3 ∧
        matrixDescent (matNt t₀ * matAab a b * matNt t₀) = 3 ∧
        matrixAscent (matNt t₀ * matBabw a b w * matNt t₀) = 2 ∧
        matrixDescent (matNt t₀ * matBabw a b w * matNt t₀) = 2 ∧
        (minpoly K (matNt t₀)).natDegree = 4 := by
  have h2b : 2 * b ≠ 0 := mul_ne_zero (by norm_num) hb
  refine ⟨-(a + 2 * w) * (2 * b)⁻¹, ?_⟩
  set t₀ : K := -(a + 2 * w) * (2 * b)⁻¹
  have ht₀ : a + 2 * b * t₀ + 2 * w = 0 := by dsimp only [t₀]; field_simp [h2b]; ring
  obtain ⟨hWA2, hWA3, hWB, hWB2⟩ := matNt_triple_forms a b w t₀
  have hsqA_ne : (matNt t₀ * matAab a b * matNt t₀) ^ 2 ≠ 0 := fun h0 ↦ by
    have h30 : b = 0 ∨ a + 2 * b * t₀ = 0 := by
      simpa using congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 3 0) (hWA2.symm.trans h0)
    have h2w : 2 * w = 0 := by linear_combination ht₀ - h30.resolve_left hb
    exact mul_ne_zero (by norm_num) hw h2w
  have hA := matrixAscent_and_descent_of_nilp hWA3 hsqA_ne
  have hWB2_zero : (matNt t₀ * matBabw a b w * matNt t₀) ^ 2 = 0 := by
    rw [hWB2]; ext i j; fin_cases i <;> fin_cases j <;> simp [ht₀]
  have hB_ne : matNt t₀ * matBabw a b w * matNt t₀ ≠ 0 := fun h0 ↦ by
    have h10 := congrArg (fun M : Matrix (Fin 4) (Fin 4) K ↦ M 1 0) (hWB.symm.trans h0)
    exact hb (by simpa [matW13B] using h10)
  have hB := matrixAscent_and_descent_of_nilp hWB2_zero (by simpa using hB_ne)
  exact ⟨by simpa using hA.1, by simpa using hA.2, by simpa using hB.1, by simpa using hB.2,
    minpoly_natDegree_matNt t₀⟩

/-- For $M = I_4 + N(0)$ and $w \ne 0$, $M A(0, 0) M$ has ascent and descent $3$, $M B(0, 0, w) M$
is invertible, and $M$ has minimal polynomial of degree $4$. -/
theorem lemma_13_b [CharZero K] {w : K} (hw : w ≠ 0) :
    let M : Matrix (Fin 4) (Fin 4) K := 1 + matNt 0
    matrixAscent (M * matAab 0 0 * M) = 3 ∧
      matrixDescent (M * matAab 0 0 * M) = 3 ∧
      IsUnit (M * matBabw 0 0 w * M) ∧
      (minpoly K M).natDegree = 4 := by
  dsimp only
  have hAM : matAab (0 : K) 0 * matM13b = Matrix.of (fun i j : Fin 4 ↦
      (match i, j with | 1, 0 => 1 | 3, 1 => 1 | 3, 2 => 1 | _, _ => 0 : K)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [matM13b, matAab, Matrix.mul_apply, Fin.sum_univ_four]
  have hWA : matM13b * matAab (0 : K) 0 * matM13b = Matrix.of (fun i j : Fin 4 ↦
      (match i, j with | 1, 0 => 1 | 2, 0 => 1 | 3, 1 => 1 | 3, 2 => 1 | _, _ => 0 : K)) := by
    rw [mul_assoc, hAM]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [matM13b, Matrix.mul_apply, Fin.sum_univ_four]
  have hWA2 : (matM13b * matAab (0 : K) 0 * matM13b) ^ 2 = Matrix.of (fun i j : Fin 4 ↦
      (match i, j with | 3, 0 => 2 | _, _ => 0 : K)) := by
    rw [sq, hWA]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]; ring
  have hWA3 : (matM13b * matAab (0 : K) 0 * matM13b) ^ 3 = 0 := by
    rw [pow_succ, hWA2, hWA]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hsq_ne : (matM13b * matAab (0 : K) 0 * matM13b) ^ 2 ≠ 0 := fun h0 ↦ by
    have h30 := congrArg (fun N : Matrix (Fin 4) (Fin 4) K ↦ N 3 0) (hWA2.symm.trans h0)
    simp at h30
  have hA := matrixAscent_and_descent_of_nilp hWA3 hsq_ne
  have hWB_split : matM13b * matBabw 0 0 w * matM13b =
      w • matM13b ^ 2 + matM13b * matAab (0 : K) 0 * matM13b := by
    simp only [matBabw, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, sq]
  have hWB : matM13b * matBabw 0 0 w * matM13b = Matrix.of (fun i j : Fin 4 ↦
      match i, j with
      | 0, 0 => w | 1, 0 => 1 + 2 * w | 1, 1 => w
      | 2, 0 => 1 + w | 2, 1 => 2 * w | 2, 2 => w
      | 3, 1 => 1 + w | 3, 2 => 1 + 2 * w | 3, 3 => w | _, _ => 0) := by
    rw [hWB_split, matM13b_sq, hWA]
    ext i j; fin_cases i <;> fin_cases j <;> simp [matMSq] <;> ring
  have hunit : IsUnit (matM13b * matBabw 0 0 w * matM13b) := by
    refine Matrix.mulVec_injective_iff_isUnit.mp
      ((injective_iff_map_eq_zero (matM13b * matBabw 0 0 w * matM13b).mulVecLin).mpr
        fun v hv ↦ ?_)
    have h0 : w * v 0 = 0 := by
      simpa [hWB, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hv 0
    have hv0 : v 0 = 0 := (mul_eq_zero.mp h0).resolve_left hw
    have h1 : w * v 1 = 0 := by
      simpa [hWB, hv0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hv 1
    have hv1 : v 1 = 0 := (mul_eq_zero.mp h1).resolve_left hw
    have h2 : w * v 2 = 0 := by
      simpa [hWB, hv0, hv1, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hv 2
    have hv2 : v 2 = 0 := (mul_eq_zero.mp h2).resolve_left hw
    have h3 : w * v 3 = 0 := by
      simpa [hWB, hv0, hv1, hv2, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hv 3
    have hv3 : v 3 = 0 := (mul_eq_zero.mp h3).resolve_left hw
    ext i; fin_cases i <;> assumption
  rw [one_add_matNt_zero_eq]
  exact ⟨by simpa using hA.1, by simpa using hA.2, hunit,
    by rw [← one_add_matNt_zero_eq]; exact minpoly_natDegree_one_add_matNt_zero (K := K)⟩

end MatrixLemmas

end Papers.arxiv_2402_19130
