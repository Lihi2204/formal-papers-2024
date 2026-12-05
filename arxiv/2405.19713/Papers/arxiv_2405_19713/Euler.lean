module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Wang, JungHo Lee, Lek-Heng Lim,
   "Summing divergent matrix series", arXiv:2405.19713v2, https://arxiv.org/abs/2405.19713v2,
   journal DOI: https://doi.org/10.1007/s00211-025-01493-4. Original preprint copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19713.Defs
import Papers.arxiv_2405_19713.Sequential
import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Section 3.2: Matrix Euler Summation

Formalization of Section 3.2 (Euler method) of Rongbiao Wang, JungHo Lee, and Lek-Heng Lim,
*Summing divergent matrix series* (`arXiv:2405.19713v2`, Numerische Mathematik, 2025).

## Main declarations

* `Papers.arxiv_2405_19713.partialSum_eulerTransform_eq`: sequential matrix representation of
  the `P`-Euler transform via Chu–Vandermonde.
* `Papers.arxiv_2405_19713.eulerSummable_of_convSummable`: regularity of `(\mathsf{E}, P)`
  summation for every `P ≻ 0` (Corollary 3.8).
* `Papers.arxiv_2405_19713.eulerTransform_eulerTransform`: composition identity for commuting
  positive definite Euler weights.
* `Papers.arxiv_2405_19713.eulerSummable_of_loewner_gt`: monotonicity of `(\mathsf{E}, P)`
  summability for commuting `P₂ ≻ P₁ ≻ 0` (Theorem 3.9).
* `Papers.arxiv_2405_19713.eulerTransform_neumann` and
  `Papers.arxiv_2405_19713.eulerSummable_neumann_iff`: Euler summability characterization for
  matrix Neumann series (Proposition 3.10).
* `Papers.arxiv_2405_19713.eulerSummable_scalar_neumann_iff`: scalar `(\mathsf{E}, ρ)`
  summability of matrix Neumann series (Corollary 3.11).
* `Papers.arxiv_2405_19713.norlundMean_cesaroOrderWeight_zero`,
  `Papers.arxiv_2405_19713.norlundMean_cesaroOrderWeight_one`, and
  `Papers.arxiv_2405_19713.norlundWeight_cesaroOrderWeight_succ`: `(C, 0)` and `(C, 1)` Nörlund
  reductions and `(C, j + 1)` Nörlund weight regularity.
* `Papers.arxiv_2405_19713.exists_norlundWeight` and
  `Papers.arxiv_2405_19713.exists_abelianMeanWeight`: non-vacuity witnesses for `NorlundWeight`
  and `AbelianMeanWeight`.

## Source correspondence

Corresponds to Section 3.1 (`arXiv.tex:355–359`, where `v2` defines `(C, j)` for `j ∈ ℕ \ {0}`,
with `j = 0` retained as conventional summation) and Section 3.2
(`sec:euler`, Corollary `cor:regEu`, Theorem 3.9, Proposition 3.10,
Corollary `cor:euneu`, `arXiv.tex:527–626`) of `arXiv.tex`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_19713

open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ### Helper lemmas for positive definite matrices and diagonalization -/

private lemma posDef_one_add {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) :
    (1 + P).PosDef :=
  Matrix.PosDef.one.add hP

private lemma isUnit_one_add_of_posDef {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) :
    IsUnit (1 + P) :=
  (posDef_one_add hP).isUnit

private lemma mul_inv_one_add {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) :
    (1 + P) * (1 + P)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_posDef hP))

private lemma inv_one_add_mul {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) :
    (1 + P)⁻¹ * (1 + P) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_posDef hP))

private lemma commute_one_add_inv {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef) :
    Commute P (1 + P)⁻¹ := by
  have hcomm : Commute (1 + P) P := by
    rw [Commute, SemiconjBy, add_mul, mul_add, one_mul, mul_one]
  have hmul : (1 + P)⁻¹ * P * (1 + P) = P := by
    rw [Matrix.mul_assoc, ← hcomm.eq, ← Matrix.mul_assoc, inv_one_add_mul hP, Matrix.one_mul]
  rw [Commute, SemiconjBy]
  calc P * (1 + P)⁻¹ = (1 + P)⁻¹ * P * (1 + P) * (1 + P)⁻¹ := by rw [hmul]
    _ = (1 + P)⁻¹ * P * ((1 + P) * (1 + P)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = (1 + P)⁻¹ * P := by rw [mul_inv_one_add hP, Matrix.mul_one]

private lemma unitary_conj_l2OpNorm {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖U * A * Uᴴ‖ = ‖A‖ := by
  have hU_mul : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.2
  have hUh_mul : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  have hU_norm : ‖U‖ ≤ 1 := by
    by_cases hd : Nonempty (Fin d)
    · have hsq : ‖U‖ * ‖U‖ = 1 := by
        rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hUh_mul, norm_one]
      nlinarith [norm_nonneg U]
    · have : IsEmpty (Fin d) := not_nonempty_iff.mp hd
      have hU0 : U = 0 := Subsingleton.elim U 0
      rw [hU0, norm_zero]; norm_num
  have hUh_norm : ‖Uᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hU_norm
  apply le_antisymm
  · calc ‖U * A * Uᴴ‖ ≤ ‖U * A‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖A‖) * ‖Uᴴ‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖A‖) * 1 := by gcongr
      _ = ‖A‖ := by ring
  · have hA : A = Uᴴ * (U * A * Uᴴ) * U := by
      calc A = (Uᴴ * U) * A * (Uᴴ * U) := by rw [hUh_mul, Matrix.one_mul, Matrix.mul_one]
        _ = Uᴴ * (U * A * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    calc ‖A‖ = ‖Uᴴ * (U * A * Uᴴ) * U‖ := by rw [← hA]
      _ ≤ ‖Uᴴ * (U * A * Uᴴ)‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Uᴴ‖ * ‖U * A * Uᴴ‖) * ‖U‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖U * A * Uᴴ‖) * 1 := by gcongr
      _ = ‖U * A * Uᴴ‖ := by ring

private lemma unitary_conj_pow {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (D : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    (U * D * Uᴴ) ^ k = U * D ^ k * Uᴴ := by
  have hU_mul : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.2
  have hUh_mul : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  induction k with
  | zero => simp [hU_mul]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc U * D ^ k * Uᴴ * (U * D * Uᴴ)
        = U * D ^ k * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D ^ k * D) * Uᴴ := by rw [hUh_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma unitary_conj_inv_one_add {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (v : Fin d → ℝ) (hv : ∀ i, 0 < v i) :
    (1 + U * Matrix.diagonal (fun i ↦ (v i : ℂ)) * Uᴴ)⁻¹ =
      U * Matrix.diagonal (fun i ↦ ((1 + v i : ℝ) : ℂ)⁻¹) * Uᴴ := by
  have hU_mul : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.2
  have hUh_mul : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ) + U * Matrix.diagonal (fun i ↦ (v i : ℂ)) * Uᴴ =
      U * Matrix.diagonal (fun i ↦ ((1 + v i : ℝ) : ℂ)) * Uᴴ := by
    calc (1 : Matrix (Fin d) (Fin d) ℂ) + U * Matrix.diagonal (fun i ↦ (v i : ℂ)) * Uᴴ
        = U * (1 : Matrix (Fin d) (Fin d) ℂ) * Uᴴ +
            U * Matrix.diagonal (fun i ↦ (v i : ℂ)) * Uᴴ := by
            rw [Matrix.mul_one, hU_mul]
      _ = U * (1 + Matrix.diagonal (fun i ↦ (v i : ℂ))) * Uᴴ := by
            rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * Matrix.diagonal (fun i ↦ ((1 + v i : ℝ) : ℂ)) * Uᴴ := by
            congr 2; ext i j; by_cases h : i = j <;> simp [h]
  rw [h1]
  refine Matrix.inv_eq_right_inv ?_
  calc U * Matrix.diagonal (fun i ↦ ((1 + v i : ℝ) : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i ↦ ((1 + v i : ℝ) : ℂ)⁻¹) * Uᴴ)
      = U * Matrix.diagonal (fun i ↦ ((1 + v i : ℝ) : ℂ)) * (Uᴴ * U) *
          Matrix.diagonal (fun i ↦ ((1 + v i : ℝ) : ℂ)⁻¹) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i ↦ ((1 + v i : ℝ) : ℂ)) *
          Matrix.diagonal (fun i ↦ ((1 + v i : ℝ) : ℂ)⁻¹)) * Uᴴ := by
          rw [hUh_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U * 1 * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases h : i = j
          · subst h
            have hne : ((1 + v i : ℝ) : ℂ) ≠ 0 := by
              exact_mod_cast (by linarith [hv i] : (1 + v i : ℝ) ≠ 0)
            rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_inv_cancel₀ hne]
          · simp [h]
    _ = 1 := by rw [Matrix.mul_one, hU_mul]

private lemma exists_unitary_diagonal_of_posDef {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosDef) :
    ∃ (U : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℝ),
      U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧ (∀ i, 0 < v i) ∧
      P = U * Matrix.diagonal (fun i ↦ (v i : ℂ)) * Uᴴ := by
  have hH : P.IsHermitian := hP.isHermitian
  refine ⟨(hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ), hH.eigenvalues,
    hH.eigenvectorUnitary.prop, fun i ↦ hP.eigenvalues_pos i, ?_⟩
  have hspec := hH.spectral_theorem
  simpa [Function.comp_def, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hspec

private lemma isDiag_of_isHermitian_of_isUpperTriangular {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hH : A.IsHermitian) (hT : A.IsUpperTriangular) :
    A.IsDiag := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hji : A j i = 0 := hT hlt
    have heq : A i j = star (A j i) := by
      have := congrFun (congrFun hH i) j
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [heq, hji, star_zero]
  · exact hT hgt

private lemma posDef_iff_diagonal_pos {d : ℕ} (v : Fin d → ℝ) :
    (Matrix.diagonal (fun i ↦ (v i : ℂ))).PosDef ↔ ∀ i, 0 < v i := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro hD i
    have hpos := hD.2 (x := Pi.single i (1 : ℂ)) (by
      intro h0
      have := congrFun h0 i
      simp at this)
    have heval : star (Pi.single i (1 : ℂ)) ⬝ᵥ
        Matrix.diagonal (fun j ↦ (v j : ℂ)) *ᵥ Pi.single i (1 : ℂ) = (v i : ℂ) := by
      simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    rw [heval] at hpos
    exact_mod_cast hpos
  · intro hv
    refine ⟨?_, ?_⟩
    · ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
    · intro x hx
      have heval : star x ⬝ᵥ Matrix.diagonal (fun j ↦ (v j : ℂ)) *ᵥ x =
          ((∑ i : Fin d, v i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.ofReal_sum,
          Complex.ofReal_mul, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmul : star (x i) * x i = (‖x i‖ : ℂ) ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul']
        calc star (x i) * ((v i : ℂ) * x i)
            = (v i : ℂ) * (star (x i) * x i) := by ring
          _ = (v i : ℂ) * (‖x i‖ : ℂ) ^ 2 := by rw [hmul]
      rw [heval]
      have hex : ∃ i : Fin d, x i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hpos_real : (0 : ℝ) < ∑ i : Fin d, v i * ‖x i‖ ^ 2 := by
        refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hv i).le (sq_nonneg _))
          ⟨i₀, Finset.mem_univ _, mul_pos (hv i₀) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩
      exact_mod_cast hpos_real

private lemma posDef_conj_unitary {d : ℕ} {U A : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (hA : A.PosDef) :
    (U * A * Uᴴ).PosDef := by
  have hU_mul : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.2
  have hsurj : Function.Injective Uᴴ.mulVec := by
    intro x y hxy
    have h1 : U.mulVec (Uᴴ.mulVec x) = U.mulVec (Uᴴ.mulVec y) := congrArg U.mulVec hxy
    simp only [Matrix.mulVec_mulVec] at h1
    simpa [hU_mul] using h1
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.1.eq, Matrix.mul_assoc]
  · intro x hx
    have hUx : Uᴴ *ᵥ x ≠ 0 := by
      intro h0
      exact hx (hsurj (by rw [h0, Matrix.mulVec_zero]))
    have hquad : star x ⬝ᵥ (U * A * Uᴴ) *ᵥ x = star (Uᴴ *ᵥ x) ⬝ᵥ A *ᵥ (Uᴴ *ᵥ x) := by
      calc star x ⬝ᵥ (U * A * Uᴴ) *ᵥ x
          = star x ⬝ᵥ U *ᵥ (A *ᵥ (Uᴴ *ᵥ x)) := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = star (Uᴴ *ᵥ x) ⬝ᵥ A *ᵥ (Uᴴ *ᵥ x) := by
            rw [Matrix.dotProduct_mulVec]
            congr 1
            ext i
            simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
              mul_comm]
    rw [hquad]
    exact hA.2 hUx

/-! ### Chu–Vandermonde identity and sequential representation of Euler transform -/

private lemma chu_vandermonde_shifted (n k r : ℕ) (hr : r ≤ k) (hk : k ≤ n) :
    ∑ m ∈ Finset.Icc r n, (n - m).choose (k - r) * m.choose r = (n + 1).choose (k + 1) := by
  induction n generalizing k r with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero (hr.trans hk)
    subst hk0 hr0
    simp
  | succ n ih =>
    by_cases hkn : k ≤ n
    · have hsplit : Finset.Icc r (n + 1) = insert (n + 1) (Finset.Icc r n) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have htop : (n + 1 - (n + 1)).choose (k - r) * (n + 1).choose r =
          if k = r then (n + 1).choose r else 0 := by
        simp only [Nat.sub_self]
        by_cases hkr : k = r
        · subst hkr; simp
        · have hpos : 0 < k - r := by omega
          simp [hkr, Nat.choose_eq_zero_of_lt hpos]
      rw [htop]
      have hsum_step : ∑ m ∈ Finset.Icc r n, (n + 1 - m).choose (k - r) * m.choose r =
          (∑ m ∈ Finset.Icc r n, (n - m).choose (k - r) * m.choose r) +
          if k = r then 0 else ∑ m ∈ Finset.Icc r n, (n - m).choose (k - r - 1) * m.choose r := by
        by_cases hkr : k = r
        · subst hkr; simp
        · simp only [hkr, ↓reduceIte, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmle : m ≤ n := (Finset.mem_Icc.mp hm).2
          have hsub : n + 1 - m = (n - m) + 1 := by omega
          have hkr_eq : k - r = (k - r - 1) + 1 := by omega
          rw [hsub, hkr_eq, Nat.choose_succ_succ, add_mul, add_comm]
          simp
      rw [hsum_step, ih k r hr hkn]
      by_cases hkr : k = r
      · subst hkr
        simp only [↓reduceIte, add_zero]
        rw [Nat.choose_succ_succ (n + 1) k, add_comm]
      · simp only [hkr, ↓reduceIte, zero_add]
        have hk1 : k - 1 ≤ n := by omega
        have hr1 : r ≤ k - 1 := by omega
        have hsub_eq : k - r - 1 = (k - 1) - r := by omega
        have hih2 := ih (k - 1) r hr1 hk1
        rw [hsub_eq, hih2]
        have hk_eq : k = (k - 1) + 1 := by omega
        rw [← hk_eq, add_comm, ← Nat.choose_succ_succ (n + 1) k]
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      rw [Nat.choose_self]
      have hterm : ∀ m ∈ Finset.Icc r (n + 1),
          (n + 1 - m).choose (n + 1 - r) * m.choose r = if m = r then 1 else 0 := by
        intro m hm
        have hrm : r ≤ m := (Finset.mem_Icc.mp hm).1
        have hmle : m ≤ n + 1 := (Finset.mem_Icc.mp hm).2
        by_cases hmr : m = r
        · subst hmr; simp
        · have hlt : n + 1 - m < n + 1 - r := by omega
          simp [hmr, Nat.choose_eq_zero_of_lt hlt]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hr]

/-- Sequential summation representation of the `P`-Euler transform:
`∑_{k=0}^n ℰ_k^P(A) = ∑_{k=0}^n C(n + 1, k + 1) P^{n - k} (I + P)^{-(n + 1)} S_k`. -/
theorem partialSum_eulerTransform_eq {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ} (hP : P.PosDef)
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    partialSum (eulerTransform P A) n =
      ∑ k ∈ Finset.range (n + 1),
        (((n + 1).choose (k + 1) : ℂ) • (P ^ (n - k) * (1 + P)⁻¹ ^ (n + 1) * partialSum A k)) := by
  have hcomm : Commute P (1 + P)⁻¹ := commute_one_add_inv hP
  have hinv_mul : (1 + P) * (1 + P)⁻¹ = 1 := mul_inv_one_add hP
  have hinv_mul' : (1 + P)⁻¹ * (1 + P) = 1 := inv_one_add_mul hP
  have hcomm_1P : Commute (1 + P) (1 + P)⁻¹ := hinv_mul.trans hinv_mul'.symm
  have hpow_mul : (1 + P) ^ (n + 1) * (1 + P)⁻¹ ^ (n + 1) = 1 := by
    rw [← hcomm_1P.mul_pow, hinv_mul, one_pow]
  have hpow_mul' : (1 + P)⁻¹ ^ (n + 1) * (1 + P) ^ (n + 1) = 1 := by
    rw [← hcomm_1P.symm.mul_pow, hinv_mul', one_pow]
  have hmain : (1 + P) ^ (n + 1) * partialSum (eulerTransform P A) n =
      ∑ k ∈ Finset.range (n + 1),
        (((n + 1).choose (k + 1) : ℂ) • (P ^ (n - k) * partialSum A k)) := by
    rw [partialSum_def, Finset.mul_sum]
    have hstep1 : ∑ m ∈ Finset.range (n + 1), (1 + P) ^ (n + 1) * eulerTransform P A m =
        ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℂ) • ((1 + P) ^ (n - m) * P ^ (m - r) * A r)) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [eulerTransform_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.mul_smul]
      congr 1
      have hsplit : n + 1 = (n - m) + (m + 1) := by omega
      have hcancel : (1 + P) ^ (n + 1) * (1 + P)⁻¹ ^ (m + 1) = (1 + P) ^ (n - m) := by
        rw [hsplit, pow_add, Matrix.mul_assoc]
        have hm1 : (1 + P) ^ (m + 1) * (1 + P)⁻¹ ^ (m + 1) = 1 := by
          rw [← hcomm_1P.mul_pow, hinv_mul, one_pow]
        rw [hm1, Matrix.mul_one]
      calc (1 + P) ^ (n + 1) * ((1 + P)⁻¹ ^ (m + 1) * P ^ (m - r) * A r)
          = ((1 + P) ^ (n + 1) * (1 + P)⁻¹ ^ (m + 1)) * P ^ (m - r) * A r := by
              simp only [Matrix.mul_assoc]
        _ = (1 + P) ^ (n - m) * P ^ (m - r) * A r := by rw [hcancel]
    rw [hstep1]
    have hbinom : ∀ m ∈ Finset.range (n + 1), ∀ r ∈ Finset.range (m + 1),
        (1 + P) ^ (n - m) * P ^ (m - r) =
          ∑ j ∈ Finset.range (n - m + 1), (((n - m).choose j : ℂ) • P ^ (j + (m - r))) := by
      intro m _ r _
      have hexp : (P + 1) ^ (n - m) =
          ∑ j ∈ Finset.range (n - m + 1), ((n - m).choose j : ℂ) • P ^ j := by
        rw [(Commute.one_right P).add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [one_pow, mul_one, ← nsmul_eq_mul', Nat.cast_smul_eq_nsmul]
      rw [add_comm (1 : Matrix (Fin d) (Fin d) ℂ) P, hexp, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_mul, pow_add]
    have hstep2 : ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (m + 1),
          ((m.choose r : ℂ) • ((1 + P) ^ (n - m) * P ^ (m - r) * A r)) =
        ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (m + 1),
          ∑ k ∈ Finset.Icc r n,
            (((m.choose r * (n - m).choose (k - r) : ℕ) : ℂ) • (P ^ (n - k) * A r)) := by
      refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun r hr ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [hbinom m hm r hr, Finset.sum_mul, Finset.smul_sum]
      have h1 : ∑ j ∈ Finset.range (n - m + 1),
            (m.choose r : ℂ) • (((n - m).choose j : ℂ) • P ^ (j + (m - r)) * A r) =
          ∑ j ∈ Finset.range (n - m + 1),
            (((m.choose r * (n - m).choose j : ℕ) : ℂ) • (P ^ (j + (m - r)) * A r)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.smul_mul, smul_smul, Nat.cast_mul]
      rw [h1]
      symm
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (show n - m + r ≤ n by omega))]
      · refine Finset.sum_nbij (fun k ↦ n - k - (m - r)) ?_ ?_ ?_ ?_
        · intro k hk
          have h1' := Finset.mem_Icc.mp hk
          exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1' := Finset.mem_Icc.mp hk₁
          have h2' := Finset.mem_Icc.mp hk₂
          dsimp only at heq
          omega
        · intro j hj
          have hj' := Finset.mem_range.mp hj
          refine ⟨n - j - (m - r), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          dsimp only; omega
        · intro k hk
          have hk' := Finset.mem_Icc.mp hk
          have hpow : n - k - (m - r) + (m - r) = n - k := by omega
          have hch : (n - m).choose (k - r) = (n - m).choose (n - k - (m - r)) := by
            have hle : k - r ≤ n - m := by omega
            have hsub : n - m - (k - r) = n - k - (m - r) := by omega
            rw [← hsub, Nat.choose_symm hle]
          rw [hpow, hch]
      · intro k hk hnot
        have hk' := Finset.mem_Icc.mp hk
        have hgt : n - m < k - r := by
          by_contra hle
          exact hnot (Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩)
        simp [Nat.choose_eq_zero_of_lt hgt]
    rw [hstep2]
    have hswap : ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (m + 1),
          ∑ k ∈ Finset.Icc r n,
            (((m.choose r * (n - m).choose (k - r) : ℕ) : ℂ) • (P ^ (n - k) * A r)) =
        ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (k + 1),
          ∑ m ∈ Finset.Icc r n,
            (((m.choose r * (n - m).choose (k - r) : ℕ) : ℂ) • (P ^ (n - k) * A r)) := by
      have hlhs : ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (m + 1),
            ∑ k ∈ Finset.Icc r n,
              (((m.choose r * (n - m).choose (k - r) : ℕ) : ℂ) • (P ^ (n - k) * A r)) =
          ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
            ∑ k ∈ Finset.range (n + 1),
              if r ≤ m ∧ r ≤ k then
                (((m.choose r * (n - m).choose (k - r) : ℕ) : ℂ) • (P ^ (n - k) * A r))
              else 0 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn))]
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hsub : Finset.Icc r n ⊆ Finset.range (n + 1) := by
            intro k hk; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hrk : r ≤ k := (Finset.mem_Icc.mp hk).1
            simp [hrm, hrk]
          · intro k hk hnot
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hlt : ¬ r ≤ k := fun h ↦ hnot (Finset.mem_Icc.mpr ⟨h, hkn⟩)
            simp [hlt]
        · intro r _ hnot
          have hgt : ¬ r ≤ m := fun h ↦ hnot (Finset.mem_range.mpr (by omega))
          simp [hgt]
      have hrhs : ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (k + 1),
            ∑ m ∈ Finset.Icc r n,
              (((m.choose r * (n - m).choose (k - r) : ℕ) : ℂ) • (P ^ (n - k) * A r)) =
          ∑ k ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
            ∑ m ∈ Finset.range (n + 1),
              if r ≤ m ∧ r ≤ k then
                (((m.choose r * (n - m).choose (k - r) : ℕ) : ℂ) • (P ^ (n - k) * A r))
              else 0 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn))]
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hsub : Finset.Icc r n ⊆ Finset.range (n + 1) := by
            intro m hm; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hrm : r ≤ m := (Finset.mem_Icc.mp hm).1
            simp [hrm, hrk]
          · intro m hm hnot
            have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hlt : ¬ r ≤ m := fun h ↦ hnot (Finset.mem_Icc.mpr ⟨h, hmn⟩)
            simp [hlt]
        · intro r _ hnot
          have hgt : ¬ r ≤ k := fun h ↦ hnot (Finset.mem_range.mpr (by omega))
          simp [hgt]
      rw [hlhs, hrhs, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [partialSum_def, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← Finset.sum_smul]
    congr 1
    have hcv := chu_vandermonde_shifted n k r hrk hkn
    have hcast : (∑ m ∈ Finset.Icc r n, ((m.choose r * (n - m).choose (k - r) : ℕ) : ℂ)) =
        ((∑ m ∈ Finset.Icc r n, (n - m).choose (k - r) * m.choose r : ℕ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hcast, hcv]
  calc partialSum (eulerTransform P A) n
      = (1 + P)⁻¹ ^ (n + 1) * ((1 + P) ^ (n + 1) * partialSum (eulerTransform P A) n) := by
          rw [← Matrix.mul_assoc, hpow_mul', Matrix.one_mul]
    _ = (1 + P)⁻¹ ^ (n + 1) * ∑ k ∈ Finset.range (n + 1),
          (((n + 1).choose (k + 1) : ℂ) • (P ^ (n - k) * partialSum A k)) := by rw [hmain]
    _ = ∑ k ∈ Finset.range (n + 1),
          (((n + 1).choose (k + 1) : ℂ) •
            (P ^ (n - k) * (1 + P)⁻¹ ^ (n + 1) * partialSum A k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_smul]
        congr 1
        have hcp : Commute (P ^ (n - k)) ((1 + P)⁻¹ ^ (n + 1)) :=
          (hcomm.pow_left (n - k)).pow_right (n + 1)
        calc (1 + P)⁻¹ ^ (n + 1) * (P ^ (n - k) * partialSum A k)
            = ((1 + P)⁻¹ ^ (n + 1) * P ^ (n - k)) * partialSum A k := by
                simp only [Matrix.mul_assoc]
          _ = P ^ (n - k) * (1 + P)⁻¹ ^ (n + 1) * partialSum A k := by rw [hcp.eq]

/-! ### Corollary 3.8: Regularity of Euler summation -/

private lemma scalar_euler_weight_sum (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      ((n + 1).choose (k + 1) : ℝ) * lam ^ (n - k) / (1 + lam) ^ (n + 1) =
    1 - (lam / (1 + lam)) ^ (n + 1) := by
  have hpos : (0 : ℝ) < 1 + lam := by linarith
  have h1 : ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℝ) * lam ^ (n - k) =
      (1 + lam) ^ (n + 1) - lam ^ (n + 1) := by
    have hbin := add_pow (1 : ℝ) lam (n + 1)
    rw [Finset.sum_range_succ'] at hbin
    simp only [Nat.choose_zero_right, Nat.cast_one, one_pow, one_mul, mul_one, Nat.sub_zero] at hbin
    have hshift : ∑ k ∈ Finset.range (n + 1),
        lam ^ (n + 1 - (k + 1)) * ((n + 1).choose (k + 1) : ℝ) =
        ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℝ) * lam ^ (n - k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.add_sub_add_right]
      ring
    rw [hshift] at hbin
    linarith
  rw [← Finset.sum_div, h1, div_pow, sub_div, div_self (pow_ne_zero _ hpos.ne')]

private lemma scalar_euler_weight_tendsto_zero (lam : ℝ) (hlam : 0 < lam) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n + 1).choose (k + 1) : ℝ) * lam ^ (n - k) / (1 + lam) ^ (n + 1))
      atTop (𝓝 0) := by
  set r : ℝ := lam / (1 + lam)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    rw [div_lt_one (by linarith : (0 : ℝ) < 1 + lam)]; linarith
  have hpoly : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (k + 1)) * r ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one (k + 1) hr_nonneg hr_lt
  have hpoly_shift : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (k + 1)) * r ^ (n + 1))
      atTop (𝓝 0) :=
    hpoly.comp (tendsto_add_atTop_nat 1)
  have hscale : Tendsto
      (fun n : ℕ ↦ (r ^ (k + 1))⁻¹ * ((((n + 1 : ℕ) : ℝ) ^ (k + 1)) * r ^ (n + 1)))
      atTop (𝓝 0) := by
    simpa using hpoly_shift.const_mul (r ^ (k + 1))⁻¹
  refine squeeze_zero_norm' (a := fun n : ℕ ↦
      (r ^ (k + 1))⁻¹ * ((((n + 1 : ℕ) : ℝ) ^ (k + 1)) * r ^ (n + 1))) ?_ hscale
  filter_upwards [eventually_ge_atTop k] with n hn
  have hnonneg : 0 ≤ ((n + 1).choose (k + 1) : ℝ) * lam ^ (n - k) / (1 + lam) ^ (n + 1) := by
    positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hchoose_le : ((n + 1).choose (k + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (k + 1) := by
    have h1 : ((n + 1).choose (k + 1) : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
      Nat.choose_le_pow_div (k + 1) (n + 1)
    have hfac : (1 : ℝ) ≤ ((k + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (k + 1)
    exact h1.trans (div_le_self (by positivity) hfac)
  have hlam_pos : 0 < 1 + lam := by linarith
  have hr_pos : 0 < r := div_pos hlam hlam_pos
  have hpow_eq : lam ^ (n - k) / (1 + lam) ^ (n + 1) ≤
      (r ^ (k + 1))⁻¹ * r ^ (n + 1) := by
    have h1 : lam ^ (n - k) / (1 + lam) ^ (n + 1) =
        r ^ (n - k) * (1 + lam)⁻¹ ^ (k + 1) := by
      have hexp : n + 1 = (n - k) + (k + 1) := by omega
      rw [hexp, pow_add, div_pow, inv_pow, ← div_eq_mul_inv, div_div]
    rw [h1]
    have h2 : (r ^ (k + 1))⁻¹ * r ^ (n + 1) = r ^ (n - k) := by
      have hexp : n + 1 = (n - k) + (k + 1) := by omega
      rw [hexp, pow_add r (n - k) (k + 1), mul_comm (r ^ (n - k)), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero (k + 1) hr_pos.ne'), one_mul]
    rw [h2]
    have hinv_le : (1 + lam)⁻¹ ^ (k + 1) ≤ 1 := by
      refine pow_le_one₀ (by positivity) ?_
      rw [inv_le_one₀ hlam_pos]; linarith
    calc r ^ (n - k) * (1 + lam)⁻¹ ^ (k + 1) ≤ r ^ (n - k) * 1 :=
          mul_le_mul_of_nonneg_left hinv_le (pow_nonneg hr_nonneg _)
      _ = r ^ (n - k) := mul_one _
  calc ((n + 1).choose (k + 1) : ℝ) * lam ^ (n - k) / (1 + lam) ^ (n + 1)
      = ((n + 1).choose (k + 1) : ℝ) * (lam ^ (n - k) / (1 + lam) ^ (n + 1)) := by ring
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ (k + 1) * ((r ^ (k + 1))⁻¹ * r ^ (n + 1)) :=
        mul_le_mul hchoose_le hpow_eq (by positivity) (by positivity)
    _ = (r ^ (k + 1))⁻¹ * ((((n + 1 : ℕ) : ℝ) ^ (k + 1)) * r ^ (n + 1)) := by ring

/-- Corollary 3.8 (Regularity of Euler summation): for any positive definite matrix `P ≻ 0`,
if `∑_{k=0}^∞ A_k = S` conventionally, then `∑_{k=0}^∞ A_k =_{(E, P)} S`. -/
theorem eulerSummable_of_convSummable {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosDef) (hA : ConvSummable A S) :
    EulerSummable P A S := by
  obtain ⟨U, v, hU, hv, hPU⟩ := exists_unitary_diagonal_of_posDef hP
  have hinv_eq : (1 + P)⁻¹ = U * Matrix.diagonal (fun i ↦ ((1 + v i : ℝ) : ℂ)⁻¹) * Uᴴ := by
    rw [hPU]; exact unitary_conj_inv_one_add hU v hv
  let C : ℕ → ℕ → Matrix (Fin d) (Fin d) ℂ := fun n k ↦
    if k ≤ n then (((n + 1).choose (k + 1) : ℂ) • (P ^ (n - k) * (1 + P)⁻¹ ^ (n + 1))) else 0
  have hC_diag : ∀ n k, k ≤ n →
      C n k = U * Matrix.diagonal (fun i ↦
        ((((n + 1).choose (k + 1) : ℝ) * (v i) ^ (n - k) / (1 + v i) ^ (n + 1) : ℝ) : ℂ)) * Uᴴ := by
    intro n k hkn
    simp only [C, hkn, ↓reduceIte]
    have hUh_mul : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
    rw [hinv_eq, hPU, unitary_conj_pow hU, unitary_conj_pow hU]
    rw [Matrix.diagonal_pow, Matrix.diagonal_pow]
    calc (((n + 1).choose (k + 1) : ℂ) •
            (U * Matrix.diagonal (fun i ↦ (v i : ℂ) ^ (n - k)) * Uᴴ *
              (U * Matrix.diagonal (fun i ↦ ((1 + v i : ℝ) : ℂ)⁻¹ ^ (n + 1)) * Uᴴ)))
        = (((n + 1).choose (k + 1) : ℂ) •
            (U * (Matrix.diagonal (fun i ↦ (v i : ℂ) ^ (n - k)) *
              Matrix.diagonal (fun i ↦ ((1 + v i : ℝ) : ℂ)⁻¹ ^ (n + 1))) * Uᴴ)) := by
            congr 1
            calc U * Matrix.diagonal (fun i ↦ (v i : ℂ) ^ (n - k)) * Uᴴ *
                  (U * Matrix.diagonal (fun i ↦ ((1 + v i : ℝ) : ℂ)⁻¹ ^ (n + 1)) * Uᴴ)
                = U * Matrix.diagonal (fun i ↦ (v i : ℂ) ^ (n - k)) * (Uᴴ * U) *
                    Matrix.diagonal (fun i ↦ ((1 + v i : ℝ) : ℂ)⁻¹ ^ (n + 1)) * Uᴴ := by
                    simp only [Matrix.mul_assoc]
              _ = U * (Matrix.diagonal (fun i ↦ (v i : ℂ) ^ (n - k)) *
                    Matrix.diagonal (fun i ↦ ((1 + v i : ℝ) : ℂ)⁻¹ ^ (n + 1))) * Uᴴ := by
                    rw [hUh_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦
            ((((n + 1).choose (k + 1) : ℝ) * (v i) ^ (n - k) / (1 + v i) ^ (n + 1) : ℝ) : ℂ)) *
              Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal, ← Matrix.smul_mul, ← Matrix.mul_smul,
            ← Matrix.diagonal_smul]
          congr 2; ext i j; by_cases h : i = j
          · subst h
            simp only [Matrix.diagonal_apply_eq, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv,
              Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_inv, Complex.ofReal_pow,
              inv_pow]
            ring
          · simp [h]
  have hC_norm_le : ∀ n k, k ≤ n →
      ‖C n k‖ ≤ ∑ i : Fin d,
        ((n + 1).choose (k + 1) : ℝ) * (v i) ^ (n - k) / (1 + v i) ^ (n + 1) := by
    intro n k hkn
    rw [hC_diag n k hkn, unitary_conj_l2OpNorm hU, Matrix.l2_opNorm_diagonal]
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ by
      have := hv i; positivity)]
    intro i
    have hnonneg : 0 ≤ ((n + 1).choose (k + 1) : ℝ) * (v i) ^ (n - k) / (1 + v i) ^ (n + 1) := by
      have := hv i; positivity
    rw [Complex.norm_real, Real.norm_of_nonneg hnonneg]
    exact Finset.single_le_sum (f := fun j : Fin d ↦
      ((n + 1).choose (k + 1) : ℝ) * (v j) ^ (n - k) / (1 + v j) ^ (n + 1))
      (fun j _ ↦ by have := hv j; positivity) (Finset.mem_univ i)
  have hcond1 : ∃ η > 0, ∀ n, Summable (fun k ↦ ‖C n k‖) ∧ ∑' k, ‖C n k‖ < η := by
    refine ⟨(d : ℝ) + 1, by positivity, fun n ↦ ?_⟩
    have hfin : ∀ k, k ∉ Finset.range (n + 1) → ‖C n k‖ = 0 := by
      intro k hk
      have hgt : ¬ k ≤ n := by
        intro hle; exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      simp [C, hgt]
    refine ⟨summable_of_ne_finset_zero hfin, ?_⟩
    rw [tsum_eq_sum hfin]
    have hle : ∑ k ∈ Finset.range (n + 1), ‖C n k‖ ≤ (d : ℝ) := by
      calc ∑ k ∈ Finset.range (n + 1), ‖C n k‖
          ≤ ∑ k ∈ Finset.range (n + 1), ∑ i : Fin d,
              ((n + 1).choose (k + 1) : ℝ) * (v i) ^ (n - k) / (1 + v i) ^ (n + 1) := by
              refine Finset.sum_le_sum fun k hk ↦
                hC_norm_le n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        _ = ∑ i : Fin d, ∑ k ∈ Finset.range (n + 1),
              ((n + 1).choose (k + 1) : ℝ) * (v i) ^ (n - k) / (1 + v i) ^ (n + 1) :=
              Finset.sum_comm
        _ = ∑ i : Fin d, (1 - (v i / (1 + v i)) ^ (n + 1)) := by
              refine Finset.sum_congr rfl fun i _ ↦ scalar_euler_weight_sum (v i) (hv i) n
        _ ≤ ∑ _i : Fin d, (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hnonneg : 0 ≤ (v i / (1 + v i)) ^ (n + 1) := by have := hv i; positivity
              linarith
        _ = (d : ℝ) := by simp
    linarith
  have hcond2 : ∀ k, Tendsto (fun n ↦ C n k) atTop (𝓝 0) := by
    intro k
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ i : Fin d,
        ((n + 1).choose (k + 1) : ℝ) * (v i) ^ (n - k) / (1 + v i) ^ (n + 1)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ ↦ ∑ i ∈ (Finset.univ : Finset (Fin d)),
          ((n + 1).choose (k + 1) : ℝ) * (v i) ^ (n - k) / (1 + v i) ^ (n + 1)) atTop
          (𝓝 (∑ _i ∈ (Finset.univ : Finset (Fin d)), (0 : ℝ))) := by
        classical
        refine Finset.induction_on (Finset.univ : Finset (Fin d)) (by simp) ?_
        intro a s ha ih
        simp only [Finset.sum_insert ha]
        exact (scalar_euler_weight_tendsto_zero (v a) (hv a) k).add ih
      simpa using this
    refine squeeze_zero_norm' ?_ hsum_lim
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hC_norm_le n k hn
  have hcond3 : Tendsto (fun n ↦ ∑' k, C n k) atTop (𝓝 1) := by
    have htsum_eq : ∀ n, ∑' k, C n k =
        U * Matrix.diagonal (fun i ↦ ((1 - (v i / (1 + v i)) ^ (n + 1) : ℝ) : ℂ)) * Uᴴ := by
      intro n
      have hfin : ∀ k, k ∉ Finset.range (n + 1) → C n k = 0 := by
        intro k hk
        have hgt : ¬ k ≤ n := fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        simp [C, hgt]
      rw [tsum_eq_sum hfin]
      have hsum_diag : ∑ k ∈ Finset.range (n + 1), C n k =
          U * (∑ k ∈ Finset.range (n + 1), Matrix.diagonal (fun i : Fin d ↦
            ((((n + 1).choose (k + 1) : ℝ) * (v i) ^ (n - k) / (1 + v i) ^ (n + 1) : ℝ) : ℂ))) *
              Uᴴ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦
          hC_diag n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      rw [hsum_diag]
      congr 2
      ext i j
      rw [Matrix.sum_apply]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_sum]
        congr 1
        exact scalar_euler_weight_sum (v i) (hv i) n
      · simp [hij]
    simp_rw [htsum_eq]
    have hU_mul : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.2
    have hdiag_lim : Tendsto (fun n : ℕ ↦
        Matrix.diagonal (fun i : Fin d ↦ ((1 - (v i / (1 + v i)) ^ (n + 1) : ℝ) : ℂ)))
        atTop (𝓝 (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        have hr_nonneg : 0 ≤ v i / (1 + v i) := by have := hv i; positivity
        have hr_lt : v i / (1 + v i) < 1 := by
          rw [div_lt_one (by linarith [hv i])]; linarith [hv i]
        have hpow : Tendsto (fun n : ℕ ↦ (v i / (1 + v i)) ^ (n + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).comp (tendsto_add_atTop_nat 1)
        have hsub : Tendsto (fun n : ℕ ↦ 1 - (v i / (1 + v i)) ^ (n + 1)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub hpow
        have hcomp := (Complex.continuous_ofReal.tendsto 1).comp hsub
        simpa [Function.comp_def] using hcomp
      · simp [hij]
    have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ U * M * Uᴴ) :=
      (continuous_const.mul continuous_id).mul continuous_const
    have hlim := (hcont.tendsto 1).comp hdiag_lim
    simpa [Function.comp_def, Matrix.mul_one, hU_mul] using hlim
  have hreg := sequential_summation_regular C hcond1 hcond2 hcond3 hA
  rw [eulerSummable_iff, convSummable_iff]
  refine hreg.2.congr fun n ↦ ?_
  rw [partialSum_eulerTransform_eq hP]
  have hfin : ∀ k, k ∉ Finset.range (n + 1) → C n k * partialSum A k = 0 := by
    intro k hk
    have hgt : ¬ k ≤ n := fun hle ↦ hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    simp [C, hgt]
  have hhas : HasSum (fun k ↦ C n k * partialSum A k)
      (∑ k ∈ Finset.range (n + 1), C n k * partialSum A k) :=
    hasSum_sum_of_ne_finset_zero hfin
  rw [ConvSummable.hasSum_eq_convSum hhas]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [C, hkn, ↓reduceIte, Matrix.smul_mul]

/-! ### Theorem 3.9: Composition and monotonicity of Euler summation -/

/-- Composition identity (`eq:transforms-eq`): for commuting positive definite matrices `P₁` and
`P`, the `P`-Euler transform of the `P₁`-Euler transform equals the `(P₁ + P + P₁ P)`-Euler
transform. -/
theorem eulerTransform_eulerTransform {d : ℕ} {P₁ P : Matrix (Fin d) (Fin d) ℂ}
    (hP₁ : P₁.PosDef) (hP : P.PosDef) (hcomm : Commute P₁ P)
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (m : ℕ) :
    eulerTransform P (eulerTransform P₁ A) m = eulerTransform (P₁ + P + P₁ * P) A m := by
  have h1P : Commute (1 + P) (1 + P₁) := by
    rw [Commute, SemiconjBy]
    simp only [add_mul, mul_add, one_mul, mul_one]
    rw [hcomm.eq]
    abel
  have hprod : (1 + P) * (1 + P₁) = 1 + (P₁ + P + P₁ * P) := by
    simp only [add_mul, mul_add, one_mul, mul_one]
    rw [hcomm.eq]
    abel
  have hinv_prod : (1 + P)⁻¹ * (1 + P₁)⁻¹ = (1 + (P₁ + P + P₁ * P))⁻¹ := by
    rw [← hprod]
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc (1 + P) * (1 + P₁) * ((1 + P)⁻¹ * (1 + P₁)⁻¹)
        = (1 + P₁) * (1 + P) * ((1 + P)⁻¹ * (1 + P₁)⁻¹) := by rw [h1P.eq]
      _ = (1 + P₁) * ((1 + P) * (1 + P)⁻¹) * (1 + P₁)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (1 + P₁) * (1 + P₁)⁻¹ := by rw [mul_inv_one_add hP, Matrix.mul_one]
      _ = 1 := mul_inv_one_add hP₁
  have hc_P_1P1 : Commute P (1 + P₁) := by
    rw [Commute, SemiconjBy, mul_add, add_mul, mul_one, one_mul, hcomm.eq]
  have hc_P_inv1P1 : Commute P (1 + P₁)⁻¹ := by
    have hmul : (1 + P₁)⁻¹ * P * (1 + P₁) = P := by
      rw [Matrix.mul_assoc, hc_P_1P1.eq, ← Matrix.mul_assoc, inv_one_add_mul hP₁, Matrix.one_mul]
    rw [Commute, SemiconjBy]
    calc P * (1 + P₁)⁻¹ = (1 + P₁)⁻¹ * P * (1 + P₁) * (1 + P₁)⁻¹ := by rw [hmul]
      _ = (1 + P₁)⁻¹ * P * ((1 + P₁) * (1 + P₁)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (1 + P₁)⁻¹ * P := by rw [mul_inv_one_add hP₁, Matrix.mul_one]
  have hc_invP_invP1 : Commute (1 + P)⁻¹ (1 + P₁)⁻¹ := by
    have hmul : (1 + P)⁻¹ * (1 + P₁)⁻¹ * ((1 + P) * (1 + P₁)) = 1 := by
      calc (1 + P)⁻¹ * (1 + P₁)⁻¹ * ((1 + P) * (1 + P₁))
          = (1 + P)⁻¹ * (1 + P₁)⁻¹ * ((1 + P₁) * (1 + P)) := by rw [h1P.eq]
        _ = (1 + P)⁻¹ * ((1 + P₁)⁻¹ * (1 + P₁)) * (1 + P) := by simp only [Matrix.mul_assoc]
        _ = (1 + P)⁻¹ * (1 + P) := by rw [inv_one_add_mul hP₁, Matrix.mul_one]
        _ = 1 := inv_one_add_mul hP
    have hmul2 : (1 + P₁)⁻¹ * (1 + P)⁻¹ * ((1 + P) * (1 + P₁)) = 1 := by
      calc (1 + P₁)⁻¹ * (1 + P)⁻¹ * ((1 + P) * (1 + P₁))
          = (1 + P₁)⁻¹ * ((1 + P)⁻¹ * (1 + P)) * (1 + P₁) := by simp only [Matrix.mul_assoc]
        _ = (1 + P₁)⁻¹ * (1 + P₁) := by rw [inv_one_add_mul hP, Matrix.mul_one]
        _ = 1 := inv_one_add_mul hP₁
    have h1 := Matrix.inv_eq_left_inv hmul
    have h2 := Matrix.inv_eq_left_inv hmul2
    rw [Commute, SemiconjBy, ← h1, h2]
  have h1P1_inv : (1 + P₁) * (1 + P₁)⁻¹ = 1 := mul_inv_one_add hP₁
  have hinv_1P1 : (1 + P₁)⁻¹ * (1 + P₁) = 1 := inv_one_add_mul hP₁
  have hc_inv1P1_1P1 : Commute (1 + P₁)⁻¹ (1 + P₁) := hinv_1P1.trans h1P1_inv.symm
  rw [eulerTransform_def, eulerTransform_def]
  have hexpand : ∑ n ∈ Finset.range (m + 1),
        (m.choose n : ℂ) • ((1 + P)⁻¹ ^ (m + 1) * P ^ (m - n) * eulerTransform P₁ A n) =
      ∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (((m.choose n * n.choose k : ℕ) : ℂ) •
          ((1 + P)⁻¹ ^ (m + 1) * (1 + P₁)⁻¹ ^ (m + 1) *
            ((P * (1 + P₁)) ^ (m - n) * P₁ ^ (n - k)) * A k)) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [eulerTransform_def, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_smul, smul_smul, Nat.cast_mul]
    congr 1
    have hsplit : m + 1 = (m - n) + (n + 1) := by omega
    have hcancel : (1 + P₁)⁻¹ ^ (m + 1) * (1 + P₁) ^ (m - n) = (1 + P₁)⁻¹ ^ (n + 1) := by
      rw [hsplit, pow_add, Matrix.mul_assoc]
      have hc : Commute ((1 + P₁)⁻¹ ^ (n + 1)) ((1 + P₁) ^ (m - n)) :=
        (hc_inv1P1_1P1.pow_left (n + 1)).pow_right (m - n)
      rw [hc.eq, ← Matrix.mul_assoc]
      have hmn1 : (1 + P₁)⁻¹ ^ (m - n) * (1 + P₁) ^ (m - n) = 1 := by
        rw [← hc_inv1P1_1P1.mul_pow, hinv_1P1, one_pow]
      rw [hmn1, Matrix.one_mul]
    have hPpow : (P * (1 + P₁)) ^ (m - n) = P ^ (m - n) * (1 + P₁) ^ (m - n) :=
      hc_P_1P1.mul_pow (m - n)
    have hc_P_inv : Commute (P ^ (m - n)) ((1 + P₁)⁻¹ ^ (n + 1)) :=
      (hc_P_inv1P1.pow_left (m - n)).pow_right (n + 1)
    calc (1 + P)⁻¹ ^ (m + 1) * P ^ (m - n) * ((1 + P₁)⁻¹ ^ (n + 1) * P₁ ^ (n - k) * A k)
        = (1 + P)⁻¹ ^ (m + 1) * (P ^ (m - n) * (1 + P₁)⁻¹ ^ (n + 1)) * P₁ ^ (n - k) * A k := by
            simp only [Matrix.mul_assoc]
      _ = (1 + P)⁻¹ ^ (m + 1) * ((1 + P₁)⁻¹ ^ (n + 1) * P ^ (m - n)) * P₁ ^ (n - k) * A k := by
            rw [hc_P_inv.eq]
      _ = (1 + P)⁻¹ ^ (m + 1) * ((1 + P₁)⁻¹ ^ (m + 1) * (1 + P₁) ^ (m - n)) *
            P ^ (m - n) * P₁ ^ (n - k) * A k := by
            rw [← hcancel]; simp only [Matrix.mul_assoc]
      _ = (1 + P)⁻¹ ^ (m + 1) * (1 + P₁)⁻¹ ^ (m + 1) *
            ((1 + P₁) ^ (m - n) * P ^ (m - n) * P₁ ^ (n - k)) * A k := by
            simp only [Matrix.mul_assoc]
      _ = (1 + P)⁻¹ ^ (m + 1) * (1 + P₁)⁻¹ ^ (m + 1) *
            ((P * (1 + P₁)) ^ (m - n) * P₁ ^ (n - k)) * A k := by
            rw [hPpow, (hc_P_1P1.symm.pow_left (m - n)).pow_right (m - n)]
  rw [hexpand]
  have hswap : ∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        (((m.choose n * n.choose k : ℕ) : ℂ) •
          ((1 + P)⁻¹ ^ (m + 1) * (1 + P₁)⁻¹ ^ (m + 1) *
            ((P * (1 + P₁)) ^ (m - n) * P₁ ^ (n - k)) * A k)) =
      ∑ k ∈ Finset.range (m + 1), ∑ n ∈ Finset.Icc k m,
        (((m.choose n * n.choose k : ℕ) : ℂ) •
          ((1 + P)⁻¹ ^ (m + 1) * (1 + P₁)⁻¹ ^ (m + 1) *
            ((P * (1 + P₁)) ^ (m - n) * P₁ ^ (n - k)) * A k)) := by
    have hlhs : ∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
          (((m.choose n * n.choose k : ℕ) : ℂ) •
            ((1 + P)⁻¹ ^ (m + 1) * (1 + P₁)⁻¹ ^ (m + 1) *
              ((P * (1 + P₁)) ^ (m - n) * P₁ ^ (n - k)) * A k)) =
        ∑ n ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
          if k ≤ n then
            (((m.choose n * n.choose k : ℕ) : ℂ) •
              ((1 + P)⁻¹ ^ (m + 1) * (1 + P₁)⁻¹ ^ (m + 1) *
                ((P * (1 + P₁)) ^ (m - n) * P₁ ^ (n - k)) * A k))
          else 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnm))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [hkn]
      · intro k _ hnot
        have hgt : ¬ k ≤ n := fun h ↦ hnot (Finset.mem_range.mpr (by omega))
        simp [hgt]
    have hrhs : ∑ k ∈ Finset.range (m + 1), ∑ n ∈ Finset.Icc k m,
          (((m.choose n * n.choose k : ℕ) : ℂ) •
            ((1 + P)⁻¹ ^ (m + 1) * (1 + P₁)⁻¹ ^ (m + 1) *
              ((P * (1 + P₁)) ^ (m - n) * P₁ ^ (n - k)) * A k)) =
        ∑ k ∈ Finset.range (m + 1), ∑ n ∈ Finset.range (m + 1),
          if k ≤ n then
            (((m.choose n * n.choose k : ℕ) : ℂ) •
              ((1 + P)⁻¹ ^ (m + 1) * (1 + P₁)⁻¹ ^ (m + 1) *
                ((P * (1 + P₁)) ^ (m - n) * P₁ ^ (n - k)) * A k))
          else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hsub : Finset.Icc k m ⊆ Finset.range (m + 1) := by
        intro n hn; exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hkn : k ≤ n := (Finset.mem_Icc.mp hn).1
        simp [hkn]
      · intro n hn hnot
        have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have hgt : ¬ k ≤ n := fun h ↦ hnot (Finset.mem_Icc.mpr ⟨h, hnm⟩)
        simp [hgt]
    rw [hlhs, hrhs, Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc_term : Commute P₁ (P * (1 + P₁)) := by
    rw [Commute, SemiconjBy, mul_add, mul_one, mul_add, add_mul, ← Matrix.mul_assoc, hcomm.eq,
      Matrix.mul_assoc]
  have hsum_bin : (P₁ + P * (1 + P₁)) ^ (m - k) =
      ∑ j ∈ Finset.range (m - k + 1),
        (((m - k).choose j : ℂ) • ((P * (1 + P₁)) ^ (m - k - j) * P₁ ^ j)) := by
    rw [hc_term.add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc_pow : Commute (P₁ ^ j) ((P * (1 + P₁)) ^ (m - k - j)) :=
      (hc_term.pow_left j).pow_right (m - k - j)
    rw [hc_pow.eq, ← nsmul_eq_mul', Nat.cast_smul_eq_nsmul]
  have hPsum : P₁ + P * (1 + P₁) = P₁ + P + P₁ * P := by
    rw [mul_add, mul_one, ← hcomm.eq, add_assoc]
  have hinv_pow : (1 + P)⁻¹ ^ (m + 1) * (1 + P₁)⁻¹ ^ (m + 1) =
      (1 + (P₁ + P + P₁ * P))⁻¹ ^ (m + 1) := by
    rw [← hc_invP_invP1.mul_pow, hinv_prod]
  rw [← hinv_pow, ← hPsum, hsum_bin, Matrix.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_nbij (fun n ↦ n - k) ?_ ?_ ?_ ?_
  · intro n hn
    have hn' := Finset.mem_Icc.mp hn
    exact Finset.mem_range.mpr (by omega)
  · intro n₁ hn₁ n₂ hn₂ heq
    have h1 := Finset.mem_Icc.mp hn₁
    have h2 := Finset.mem_Icc.mp hn₂
    dsimp only at heq
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    refine ⟨j + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    dsimp only; omega
  · intro n hn
    have hn' := Finset.mem_Icc.mp hn
    have hchoose : m.choose n * n.choose k = m.choose k * (m - k).choose (n - k) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hn'.2
      have h2 := Nat.choose_mul_factorial_mul_factorial hn'.1
      have h3 := Nat.choose_mul_factorial_mul_factorial (hn'.1.trans hn'.2)
      have h4 := Nat.choose_mul_factorial_mul_factorial (n := m - k) (k := n - k) (by omega)
      have hsub : m - k - (n - k) = m - n := by omega
      rw [hsub] at h4
      have hpos : 0 < k.factorial * (n - k).factorial * (m - n).factorial := by
        exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k)))
          (Nat.factorial_pos (m - n))
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc m.choose n * n.choose k * (k.factorial * (n - k).factorial * (m - n).factorial)
          = m.choose n * (n.choose k * k.factorial * (n - k).factorial) * (m - n).factorial := by
              ring
        _ = m.choose n * n.factorial * (m - n).factorial := by rw [h2]
        _ = m.factorial := h1
        _ = m.choose k * k.factorial * (m - k).factorial := h3.symm
        _ = m.choose k * k.factorial *
              ((m - k).choose (n - k) * (n - k).factorial * (m - n).factorial) := by rw [h4]
        _ = m.choose k * (m - k).choose (n - k) *
              (k.factorial * (n - k).factorial * (m - n).factorial) := by ring
    have hsub_eq : m - k - (n - k) = m - n := by omega
    rw [hchoose, hsub_eq, Nat.cast_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]

/-- Theorem 3.9: if `P₁, P₂ ∈ ℂ^{d × d}` satisfy `P₂ ≻ P₁ ≻ 0` and `P₁ P₂ = P₂ P₁`, then
`(\mathsf{E}, P₁)`-summability implies `(\mathsf{E}, P₂)`-summability with the same sum. -/
theorem eulerSummable_of_loewner_gt {d : ℕ} {P₁ P₂ : Matrix (Fin d) (Fin d) ℂ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hP₁ : P₁.PosDef) (hdiff : (P₂ - P₁).PosDef) (hcomm : Commute P₁ P₂)
    (hsum : EulerSummable P₁ A S) :
    EulerSummable P₂ A S := by
  have hP₂_pos : P₂.PosDef := by
    have heq : P₂ = P₁ + (P₂ - P₁) := by abel
    rw [heq]; exact hP₁.add hdiff
  let F : Fin 2 → Matrix (Fin d) (Fin d) ℂ := ![P₁, P₂]
  have hpair : Pairwise fun r s ↦ Commute (F r) (F s) := by
    intro r s hrs
    fin_cases r <;> fin_cases s
    · exact (hrs rfl).elim
    · exact hcomm
    · exact hcomm.symm
    · exact (hrs rfl).elim
  obtain ⟨U, hU, htri⟩ :=
    Matrix.exists_mem_unitaryGroup_forall_isUpperTriangular_of_pairwise_commute F hpair
  have hU_mul : U * Uᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.2
  have hUh_mul : Uᴴ * U = 1 := by simpa [Matrix.star_eq_conjTranspose] using hU.1
  have hUh_mem : Uᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    ⟨by simpa [Matrix.star_eq_conjTranspose] using hU_mul,
     by simpa [Matrix.star_eq_conjTranspose] using hUh_mul⟩
  have hD1_herm : (Uᴴ * P₁ * U).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hP₁.isHermitian.eq, Matrix.mul_assoc]
  have hD2_herm : (Uᴴ * P₂ * U).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hP₂_pos.isHermitian.eq, Matrix.mul_assoc]
  have hD1_diag : (Uᴴ * P₁ * U).IsDiag :=
    isDiag_of_isHermitian_of_isUpperTriangular hD1_herm
      (by simpa [F, Matrix.star_eq_conjTranspose] using htri 0)
  have hD2_diag : (Uᴴ * P₂ * U).IsDiag :=
    isDiag_of_isHermitian_of_isUpperTriangular hD2_herm
      (by simpa [F, Matrix.star_eq_conjTranspose] using htri 1)
  let d₁ : Fin d → ℝ := fun i ↦ ((Uᴴ * P₁ * U) i i).re
  let d₂ : Fin d → ℝ := fun i ↦ ((Uᴴ * P₂ * U) i i).re
  have hD1_eq : Uᴴ * P₁ * U = Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, d₁]
      have him : ((Uᴴ * P₁ * U) i i).im = 0 := by
        have := congrFun (congrFun hD1_herm i) i
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff,
          Complex.conj_im] at this
        linarith
      exact Complex.ext rfl (by simpa using him)
    · simp [h, hD1_diag h]
  have hD2_eq : Uᴴ * P₂ * U = Matrix.diagonal (fun i ↦ (d₂ i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, d₂]
      have him : ((Uᴴ * P₂ * U) i i).im = 0 := by
        have := congrFun (congrFun hD2_herm i) i
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.ext_iff,
          Complex.conj_im] at this
        linarith
      exact Complex.ext rfl (by simpa using him)
    · simp [h, hD2_diag h]
  have hP1_eq : P₁ = U * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * Uᴴ := by
    rw [← hD1_eq]
    calc P₁ = (U * Uᴴ) * P₁ * (U * Uᴴ) := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * P₁ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  have hP2_eq : P₂ = U * Matrix.diagonal (fun i ↦ (d₂ i : ℂ)) * Uᴴ := by
    rw [← hD2_eq]
    calc P₂ = (U * Uᴴ) * P₂ * (U * Uᴴ) := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * P₂ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  have hd1_pos : ∀ i, 0 < d₁ i := by
    rw [← posDef_iff_diagonal_pos, ← hD1_eq]
    simpa [Matrix.conjTranspose_conjTranspose] using posDef_conj_unitary hUh_mem hP₁
  have hd_lt : ∀ i, 0 < d₂ i - d₁ i := by
    have hDdiff : Uᴴ * (P₂ - P₁) * U = Matrix.diagonal (fun i ↦ ((d₂ i - d₁ i : ℝ) : ℂ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hD2_eq, hD1_eq]
      ext i j; by_cases h : i = j <;> simp [h]
    rw [← posDef_iff_diagonal_pos, ← hDdiff]
    simpa [Matrix.conjTranspose_conjTranspose] using posDef_conj_unitary hUh_mem hdiff
  let P : Matrix (Fin d) (Fin d) ℂ := (P₂ - P₁) * (1 + P₁)⁻¹
  have hP_diag : P = U * Matrix.diagonal (fun i ↦ (((d₂ i - d₁ i) / (1 + d₁ i) : ℝ) : ℂ)) * Uᴴ := by
    have hinv1 : (1 + P₁)⁻¹ = U * Matrix.diagonal (fun i ↦ ((1 + d₁ i : ℝ) : ℂ)⁻¹) * Uᴴ := by
      rw [hP1_eq]; exact unitary_conj_inv_one_add hU d₁ hd1_pos
    have hdiff_eq : P₂ - P₁ = U * Matrix.diagonal (fun i ↦ ((d₂ i - d₁ i : ℝ) : ℂ)) * Uᴴ := by
      rw [hP2_eq, hP1_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases h : i = j <;> simp [h]
    dsimp only [P]
    rw [hdiff_eq, hinv1]
    calc U * Matrix.diagonal (fun i ↦ ((d₂ i - d₁ i : ℝ) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i ↦ ((1 + d₁ i : ℝ) : ℂ)⁻¹) * Uᴴ)
        = U * Matrix.diagonal (fun i ↦ ((d₂ i - d₁ i : ℝ) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i ↦ ((1 + d₁ i : ℝ) : ℂ)⁻¹) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ ((d₂ i - d₁ i : ℝ) : ℂ)) *
            Matrix.diagonal (fun i ↦ ((1 + d₁ i : ℝ) : ℂ)⁻¹)) * Uᴴ := by
            rw [hUh_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ (((d₂ i - d₁ i) / (1 + d₁ i) : ℝ) : ℂ)) * Uᴴ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            ext i j; by_cases h : i = j <;> simp [h, div_eq_mul_inv]
  have hP_pos : P.PosDef := by
    rw [hP_diag]
    refine posDef_conj_unitary hU ((posDef_iff_diagonal_pos _).mpr fun i ↦ ?_)
    exact div_pos (hd_lt i) (by linarith [hd1_pos i])
  have hcomm_P1_P : Commute P₁ P := by
    rw [Commute, SemiconjBy, hP1_eq, hP_diag]
    have hl : U * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i ↦ (((d₂ i - d₁ i) / (1 + d₁ i) : ℝ) : ℂ)) * Uᴴ) =
        U * (Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) *
          Matrix.diagonal (fun i ↦ (((d₂ i - d₁ i) / (1 + d₁ i) : ℝ) : ℂ))) * Uᴴ := by
      calc U * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i ↦ (((d₂ i - d₁ i) / (1 + d₁ i) : ℝ) : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i ↦ (((d₂ i - d₁ i) / (1 + d₁ i) : ℝ) : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) *
              Matrix.diagonal (fun i ↦ (((d₂ i - d₁ i) / (1 + d₁ i) : ℝ) : ℂ))) * Uᴴ := by
              rw [hUh_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hr : U * Matrix.diagonal (fun i ↦ (((d₂ i - d₁ i) / (1 + d₁ i) : ℝ) : ℂ)) * Uᴴ *
        (U * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * Uᴴ) =
        U * (Matrix.diagonal (fun i ↦ (((d₂ i - d₁ i) / (1 + d₁ i) : ℝ) : ℂ)) *
          Matrix.diagonal (fun i ↦ (d₁ i : ℂ))) * Uᴴ := by
      calc U * Matrix.diagonal (fun i ↦ (((d₂ i - d₁ i) / (1 + d₁ i) : ℝ) : ℂ)) * Uᴴ *
            (U * Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun i ↦ (((d₂ i - d₁ i) / (1 + d₁ i) : ℝ) : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun i ↦ (d₁ i : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i ↦ (((d₂ i - d₁ i) / (1 + d₁ i) : ℝ) : ℂ)) *
              Matrix.diagonal (fun i ↦ (d₁ i : ℂ))) * Uᴴ := by
              rw [hUh_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hl, hr, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 2; ext i j; by_cases h : i = j <;> simp [h, mul_comm]
  have hP2_comb : P₁ + P + P₁ * P = P₂ := by
    have hmul : (1 + P₁) * P = P₂ - P₁ := by
      dsimp only [P]
      have hc : Commute (1 + P₁) (P₂ - P₁) := by
        rw [Commute, SemiconjBy, add_mul, mul_add, one_mul, mul_one, mul_sub, sub_mul, hcomm.eq]
      calc (1 + P₁) * ((P₂ - P₁) * (1 + P₁)⁻¹)
          = (P₂ - P₁) * ((1 + P₁) * (1 + P₁)⁻¹) := by
              rw [← Matrix.mul_assoc, hc.eq, Matrix.mul_assoc]
        _ = P₂ - P₁ := by rw [mul_inv_one_add hP₁, Matrix.mul_one]
    calc P₁ + P + P₁ * P = P₁ + (1 + P₁) * P := by rw [add_mul, one_mul, add_assoc]
      _ = P₁ + (P₂ - P₁) := by rw [hmul]
      _ = P₂ := by abel
  have hreg := eulerSummable_of_convSummable hP_pos (eulerSummable_iff.mp hsum)
  rw [eulerSummable_iff] at hreg ⊢
  have heq : eulerTransform P (eulerTransform P₁ A) = eulerTransform P₂ A := by
    funext m
    rw [eulerTransform_eulerTransform hP₁ hP_pos hcomm_P1_P A m, hP2_comb]
  rwa [heq] at hreg

/-! ### Proposition 3.10 and Corollary 3.11: Euler summability of Neumann series -/

/-- The `P`-Euler transform of the Neumann series `∑ X^k` for commuting `P ≻ 0` and `X` is
`ℰ_n^P(X^•) = (I + P)⁻¹ ((I + P)⁻¹ (P + X))^n`. -/
theorem eulerTransform_neumann {d : ℕ} {P X : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosDef) (hcomm : Commute P X) (n : ℕ) :
    eulerTransform P (fun k ↦ X ^ k) n = (1 + P)⁻¹ * ((1 + P)⁻¹ * (P + X)) ^ n := by
  have hc_inv_P : Commute (1 + P)⁻¹ P := (commute_one_add_inv hP).symm
  have hc_inv_X : Commute (1 + P)⁻¹ X := by
    have hc1 : Commute (1 + P) X := by
      rw [Commute, SemiconjBy, add_mul, mul_add, one_mul, mul_one, hcomm.eq]
    have hmul : (1 + P)⁻¹ * X * (1 + P) = X := by
      rw [Matrix.mul_assoc, ← hc1.eq, ← Matrix.mul_assoc, inv_one_add_mul hP, Matrix.one_mul]
    rw [Commute, SemiconjBy]
    calc (1 + P)⁻¹ * X = (1 + P)⁻¹ * X * ((1 + P) * (1 + P)⁻¹) := by
            rw [mul_inv_one_add hP, Matrix.mul_one]
      _ = ((1 + P)⁻¹ * X * (1 + P)) * (1 + P)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = X * (1 + P)⁻¹ := by rw [hmul]
  have hc_inv_PX : Commute (1 + P)⁻¹ (P + X) := hc_inv_P.add_right hc_inv_X
  rw [eulerTransform_def]
  have hbinom : (P + X) ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) • (P ^ (n - k) * X ^ k) := by
    rw [add_comm P X, hcomm.symm.add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc_pow : Commute (X ^ k) (P ^ (n - k)) := (hcomm.symm.pow_left k).pow_right (n - k)
    rw [hc_pow.eq, ← nsmul_eq_mul', Nat.cast_smul_eq_nsmul]
  rw [hc_inv_PX.mul_pow, ← Matrix.mul_assoc, ← pow_succ', hbinom, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.mul_assoc]

/-- Proposition 3.10 (Euler summability of Neumann series): for `P ≻ 0` commuting with `X`,
`∑_{k=0}^∞ X^k =_{(E, P)} (I - X)⁻¹` if and only if `λ((I + P)⁻¹ (P + X)) ⊆ 𝔻`. -/
theorem eulerSummable_neumann_iff {d : ℕ} {P X : Matrix (Fin d) (Fin d) ℂ}
    (hP : P.PosDef) (hcomm : Commute P X) :
    EulerSummable P (fun k ↦ X ^ k) (1 - X)⁻¹ ↔
      spectrum ℂ ((1 + P)⁻¹ * (P + X)) ⊆ openUnitDisc := by
  let Y : Matrix (Fin d) (Fin d) ℂ := (1 + P)⁻¹ * (P + X)
  have h1Y : 1 - Y = (1 + P)⁻¹ * (1 - X) := by
    dsimp only [Y]
    calc 1 - (1 + P)⁻¹ * (P + X)
        = (1 + P)⁻¹ * (1 + P) - (1 + P)⁻¹ * (P + X) := by rw [inv_one_add_mul hP]
      _ = (1 + P)⁻¹ * ((1 + P) - (P + X)) := by rw [← Matrix.mul_sub]
      _ = (1 + P)⁻¹ * (1 - X) := by congr 1; abel
  have htr : eulerTransform P (fun k ↦ X ^ k) = fun n ↦ (1 + P)⁻¹ * Y ^ n :=
    funext fun n ↦ eulerTransform_neumann hP hcomm n
  rw [eulerSummable_iff, htr]
  constructor
  · intro hconv
    have hmul : ConvSummable (fun n ↦ (1 + P) * ((1 + P)⁻¹ * Y ^ n)) ((1 + P) * (1 - X)⁻¹) :=
      hconv.mul_left (1 + P)
    have hY_conv : ConvSummable (fun n ↦ Y ^ n) ((1 + P) * (1 - X)⁻¹) := by
      have heq : (fun n ↦ (1 + P) * ((1 + P)⁻¹ * Y ^ n)) = fun n ↦ Y ^ n := by
        funext n; rw [← Matrix.mul_assoc, mul_inv_one_add hP, Matrix.one_mul]
      rwa [heq] at hmul
    have hY_zero : Tendsto (fun n ↦ Y ^ n) atTop (𝓝 0) := hY_conv.tendsto_zero
    intro z hz
    rw [mem_openUnitDisc]
    by_contra hge
    push Not at hge
    have hdet : (z • (1 : Matrix (Fin d) (Fin d) ℂ) - Y).det = 0 := by
      rw [spectrum.mem_iff] at hz
      have hnu : ¬ IsUnit (z • (1 : Matrix (Fin d) (Fin d) ℂ) - Y) := by
        simpa [Algebra.algebraMap_eq_smul_one] using hz
      rw [Matrix.isUnit_iff_isUnit_det] at hnu
      exact by_contra fun hne ↦ hnu (Ne.isUnit hne)
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have heig : Y *ᵥ v = z • v := by
      have : (z • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v - Y *ᵥ v = 0 := by
        simpa [Matrix.sub_mulVec] using hv_eq
      have h1 : z • v - Y *ᵥ v = 0 := by simpa [Matrix.smul_mulVec] using this
      exact (sub_eq_zero.mp h1).symm
    have hpow_v : ∀ n : ℕ, (Y ^ n) *ᵥ v = z ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, heig, smul_smul, pow_succ]
    have hv_lim : Tendsto (fun n : ℕ ↦ (Y ^ n) *ᵥ v) atTop (𝓝 0) := by
      let L : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin d → ℂ) :=
        { toFun := fun M ↦ M *ᵥ v
          map_add' := fun M N ↦ Matrix.add_mulVec M N v
          map_smul' := fun c M ↦ Matrix.smul_mulVec c M v }
      have hcont : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M *ᵥ v) :=
        L.continuous_of_finiteDimensional
      have hcomp := (hcont.tendsto 0).comp hY_zero
      simpa [Function.comp_def, Matrix.zero_mulVec] using hcomp
    simp_rw [hpow_v] at hv_lim
    have hnorm_lim : Tendsto (fun n : ℕ ↦ ‖z ^ n • v‖) atTop (𝓝 0) := by
      simpa using hv_lim.norm
    have hnorm_ge : ∀ n : ℕ, ‖v‖ ≤ ‖z ^ n • v‖ := by
      intro n
      rw [norm_smul, norm_pow]
      exact le_mul_of_one_le_left (norm_nonneg v) (one_le_pow₀ hge)
    have hle0 : ‖v‖ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm_lim hnorm_ge
    exact hv_ne (norm_le_zero_iff.mp hle0)
  · intro hspec
    have hY_conv : ConvSummable (fun n ↦ Y ^ n) (1 - Y)⁻¹ :=
      (convSummable_neumann_iff Y).mpr hspec
    have h1Y_unit : IsUnit (1 - Y) := by
      have h1not : (1 : ℂ) ∉ spectrum ℂ Y := fun hmem ↦ by
        have := mem_openUnitDisc.mp (hspec hmem)
        simp at this
      rw [spectrum.mem_iff, not_not] at h1not
      simpa [Algebra.algebraMap_eq_smul_one] using h1not
    have hinv_eq : (1 + P)⁻¹ * (1 - Y)⁻¹ = (1 - X)⁻¹ := by
      have h1X_mul : (1 - X) * ((1 + P)⁻¹ * (1 - Y)⁻¹) = 1 := by
        have h1X_eq : 1 - X = (1 + P) * (1 - Y) := by
          rw [h1Y, ← Matrix.mul_assoc, mul_inv_one_add hP, Matrix.one_mul]
        have hY_inv_l : (1 - Y) * (1 - Y)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1Y_unit)
        have h1P_inv_comm : Commute (1 + P) (1 - Y) := by
          rw [h1Y, Commute, SemiconjBy]
          have hc1 : Commute (1 + P) (1 - X) := by
            rw [Commute, SemiconjBy]
            simp only [add_mul, mul_add, mul_sub, sub_mul, one_mul, mul_one, hcomm.eq]
            abel
          calc (1 + P) * ((1 + P)⁻¹ * (1 - X))
              = ((1 + P) * (1 + P)⁻¹) * (1 - X) := by simp only [Matrix.mul_assoc]
            _ = 1 - X := by rw [mul_inv_one_add hP, Matrix.one_mul]
            _ = (1 + P)⁻¹ * ((1 + P) * (1 - X)) := by
                rw [← Matrix.mul_assoc, inv_one_add_mul hP, Matrix.one_mul]
            _ = (1 + P)⁻¹ * ((1 - X) * (1 + P)) := by rw [hc1.eq]
            _ = (1 + P)⁻¹ * (1 - X) * (1 + P) := by simp only [Matrix.mul_assoc]
        calc (1 - X) * ((1 + P)⁻¹ * (1 - Y)⁻¹)
            = (1 + P) * (1 - Y) * (1 + P)⁻¹ * (1 - Y)⁻¹ := by
                rw [h1X_eq]; simp only [Matrix.mul_assoc]
          _ = (1 - Y) * (1 + P) * (1 + P)⁻¹ * (1 - Y)⁻¹ := by rw [h1P_inv_comm.eq]
          _ = (1 - Y) * ((1 + P) * (1 + P)⁻¹) * (1 - Y)⁻¹ := by simp only [Matrix.mul_assoc]
          _ = (1 - Y) * (1 - Y)⁻¹ := by rw [mul_inv_one_add hP, Matrix.mul_one]
          _ = 1 := hY_inv_l
      exact (Matrix.inv_eq_right_inv h1X_mul).symm
    rw [← hinv_eq]
    exact hY_conv.mul_left (1 + P)⁻¹

/-- Corollary 3.11 (`cor:euneu`): for `X ∈ ℂ^{d × d}` and `ρ > 0`, the Neumann series is
`(\mathsf{E}, ρ)`-summable to `(I - X)⁻¹` if and only if
`λ(X) ⊆ {z ∈ ℂ : |z + ρ| < 1 + ρ}`. -/
theorem eulerSummable_scalar_neumann_iff {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    EulerSummable ((ρ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) (fun k ↦ X ^ k) (1 - X)⁻¹ ↔
      spectrum ℂ X ⊆ {z : ℂ | ‖z + (ρ : ℂ)‖ < 1 + ρ} := by
  let P : Matrix (Fin d) (Fin d) ℂ := (ρ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hP : P.PosDef := by
    have hdiag : P = Matrix.diagonal (fun _ : Fin d ↦ (ρ : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [P, h]
    rw [hdiag]
    exact (posDef_iff_diagonal_pos _).mpr fun _ ↦ hρ
  have hcomm : Commute P X := by
    dsimp only [P]; rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  rw [eulerSummable_neumann_iff hP hcomm]
  have hne : ((1 + ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + ρ : ℝ) ≠ 0)
  have h1P_inv : (1 + P)⁻¹ = ((1 + ρ : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    have h1P : 1 + P = ((1 + ρ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      dsimp only [P]; rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
    rw [h1P, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hne, one_smul, one_mul]
  have hY_eq : (1 + P)⁻¹ * (P + X) =
      ((1 + ρ : ℝ) : ℂ)⁻¹ • ((ρ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + X) := by
    rw [h1P_inv, Matrix.smul_mul, one_mul]
  rw [hY_eq]
  have hsmul_unit : ∀ (c : ℂ) (M : Matrix (Fin d) (Fin d) ℂ),
      c ≠ 0 → IsUnit M → IsUnit (c • M) := by
    intro c M hc ⟨u, hu⟩
    refine ⟨⟨c • u.val, c⁻¹ • u.inv, ?_, ?_⟩, by simp [hu]⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, u.val_inv]
    · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, u.inv_val]
  have hspec_eq :
      spectrum ℂ (((1 + ρ : ℝ) : ℂ)⁻¹ • ((ρ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + X)) =
        (fun z : ℂ ↦ ((1 + ρ : ℝ) : ℂ)⁻¹ * (z + (ρ : ℂ))) '' spectrum ℂ X := by
    ext w
    simp only [Set.mem_image, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    constructor
    · intro hw
      refine ⟨((1 + ρ : ℝ) : ℂ) * w - (ρ : ℂ), ?_, ?_⟩
      · intro hu
        apply hw
        have hrew : w • (1 : Matrix (Fin d) (Fin d) ℂ) -
              ((1 + ρ : ℝ) : ℂ)⁻¹ • ((ρ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + X) =
            ((1 + ρ : ℝ) : ℂ)⁻¹ • ((((1 + ρ : ℝ) : ℂ) * w - (ρ : ℂ)) •
              (1 : Matrix (Fin d) (Fin d) ℂ) - X) := by
          rw [smul_sub, smul_add, smul_smul, smul_smul, mul_sub, sub_smul]
          have hc1 : ((1 + ρ : ℝ) : ℂ)⁻¹ * (((1 + ρ : ℝ) : ℂ) * w) = w := by
            field_simp [hne]
          rw [hc1]
          abel
        rw [hrew]
        exact hsmul_unit _ _ (inv_ne_zero hne) hu
      · field_simp [hne]; ring
    · rintro ⟨z, hz, rfl⟩
      intro hu
      apply hz
      have hrew : z • (1 : Matrix (Fin d) (Fin d) ℂ) - X =
          ((1 + ρ : ℝ) : ℂ) • ((((1 + ρ : ℝ) : ℂ)⁻¹ * (z + (ρ : ℂ))) •
            (1 : Matrix (Fin d) (Fin d) ℂ) -
            ((1 + ρ : ℝ) : ℂ)⁻¹ • ((ρ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + X)) := by
        rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hne, one_smul]
        have hc1 : ((1 + ρ : ℝ) : ℂ) * (((1 + ρ : ℝ) : ℂ)⁻¹ * (z + (ρ : ℂ))) = z + (ρ : ℂ) := by
          field_simp [hne]
        rw [hc1, add_smul]
        abel
      rw [hrew]
      exact hsmul_unit _ _ hne hu
  rw [hspec_eq, Set.image_subset_iff]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · have hlt : ‖((1 + ρ : ℝ) : ℂ)⁻¹ * (z + (ρ : ℂ))‖ < 1 := mem_openUnitDisc.mp (h hz)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hlt
    have hpos : (0 : ℝ) < 1 + ρ := by linarith
    rwa [inv_mul_lt_iff₀ hpos, mul_one] at hlt
  · have hlt : ‖z + (ρ : ℂ)‖ < 1 + ρ := h hz
    rw [Set.mem_preimage, mem_openUnitDisc, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    have hpos : (0 : ℝ) < 1 + ρ := by linarith
    rwa [inv_mul_lt_iff₀ hpos, mul_one]

/-! ### Cesàro Nörlund reductions, regularity, and weight non-vacuity witnesses -/

/-- Reduction of the `j = 0` Nörlund weight (`P_0 = I`, `P_k = 0` for `k ≥ 1`) to the `n`-th
partial sum (`v2` specifies `(C, j)` for `j ∈ ℕ \ {0}`). -/
theorem norlundMean_cesaroOrderWeight_zero {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    norlundMean (cesaroOrderWeight 0 d) A n = partialSum A n := by
  rw [norlundMean_def]
  have hsumP : ∑ j ∈ Finset.range (n + 1), cesaroOrderWeight 0 d j =
      (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Finset.sum_range_succ']
    simp
  have hsumS : ∑ k ∈ Finset.range (n + 1), cesaroOrderWeight 0 d (n - k) * partialSum A k =
      partialSum A n := by
    rw [Finset.sum_range_succ]
    have hzero : ∑ k ∈ Finset.range n, cesaroOrderWeight 0 d (n - k) * partialSum A k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - k ≠ 0)
      rw [hm, cesaroOrderWeight_zero_succ, zero_mul]
    rw [hzero, zero_add, Nat.sub_self, cesaroOrderWeight_zero_zero, one_mul]
  have hinv1 : (1 : Matrix (Fin d) (Fin d) ℂ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  rw [hsumP, hinv1, hsumS, one_mul]

/-- Reduction of the `(C, 1)` Nörlund mean to the `(n + 1)`-st Cesàro mean. -/
theorem norlundMean_cesaroOrderWeight_one {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    norlundMean (cesaroOrderWeight 1 d) A n = cesaroMean A (n + 1) := by
  rw [norlundMean_def, cesaroMean_def]
  have hw : ∀ k, cesaroOrderWeight 1 d k = (1 : Matrix (Fin d) (Fin d) ℂ) := fun k ↦ by
    simp [cesaroOrderWeight_succ]
  simp_rw [hw, one_mul]
  have hsumP : ∑ _j ∈ Finset.range (n + 1), (1 : Matrix (Fin d) (Fin d) ℂ) =
      (((n + 1 : ℕ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ]
  have hne : (((n + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hinv : ((((n + 1 : ℕ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹ =
      (((n + 1 : ℕ) : ℂ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hne, one_smul, one_mul]
  rw [hsumP, hinv, Matrix.smul_mul, one_mul]

private lemma sum_range_add_choose (j k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), (m + j).choose j = (k + j + 1).choose (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show k + 1 + j + 1 = (k + j + 1) + 1 by omega,
      show k + 1 + j = k + j + 1 by omega, Nat.choose_succ_succ (k + j + 1) j, add_comm]

private lemma choose_div_succ_choose (j k : ℕ) :
    ((k + j).choose j : ℝ) / ((k + j + 1).choose (j + 1) : ℝ) =
      (j + 1 : ℝ) / ((k : ℝ) + (j : ℝ) + 1) := by
  have h1 : (k + j + 1).choose (j + 1) * (j + 1) = (k + j + 1) * (k + j).choose j := by
    have ha := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j k)
    have hb := Nat.choose_mul_factorial_mul_factorial (by omega : j + 1 ≤ k + j + 1)
    rw [Nat.add_sub_cancel] at ha
    rw [show k + j + 1 - (j + 1) = k by omega] at hb
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos k))
    calc (k + j + 1).choose (j + 1) * (j + 1) * (j.factorial * k.factorial)
        = (k + j + 1).choose (j + 1) * (j + 1).factorial * k.factorial := by
            rw [Nat.factorial_succ j]; ring
      _ = (k + j + 1).factorial := hb
      _ = (k + j + 1) * ((k + j).choose j * j.factorial * k.factorial) := by
            rw [Nat.factorial_succ, ha]
      _ = (k + j + 1) * (k + j).choose j * (j.factorial * k.factorial) := by ring
  have h1R : (((k + j + 1).choose (j + 1) : ℝ)) * (j + 1 : ℝ) =
      ((k : ℝ) + (j : ℝ) + 1) * ((k + j).choose j : ℝ) := by exact_mod_cast h1
  have hden1 : ((k + j + 1).choose (j + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : j + 1 ≤ k + j + 1)).ne'
  rw [div_eq_div_iff hden1 (by positivity)]
  linarith

/-- Regularity of the `(C, j + 1)` Cesàro weight sequence as a matrix Nörlund weight. -/
theorem norlundWeight_cesaroOrderWeight_succ (j d : ℕ) :
    NorlundWeight (cesaroOrderWeight (j + 1) d) := by
  rw [norlundWeight_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [cesaroOrderWeight_succ]
    have hdiag : ((Nat.choose (k + j) j : ℕ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        Matrix.diagonal (fun _ : Fin d ↦ ((Nat.choose (k + j) j : ℝ) : ℂ)) := by
      ext r s; by_cases h : r = s <;> simp [h]
    rw [hdiag]
    refine (posDef_iff_diagonal_pos _).mpr fun _ ↦ ?_
    exact_mod_cast Nat.choose_pos (Nat.le_add_left j k)
  · have hsum_eq : ∀ k : ℕ,
        (∑ m ∈ Finset.range (k + 1), cesaroOrderWeight (j + 1) d m)⁻¹ =
          (((k + j + 1).choose (j + 1) : ℝ) : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      intro k
      have hs : ∑ m ∈ Finset.range (k + 1), cesaroOrderWeight (j + 1) d m =
          (((k + j + 1).choose (j + 1) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        simp_rw [cesaroOrderWeight_succ, ← Finset.sum_smul, ← Nat.cast_sum, sum_range_add_choose,
          Complex.ofReal_natCast]
      have hne : (((k + j + 1).choose (j + 1) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : j + 1 ≤ k + j + 1)).ne'
      rw [hs]
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hne, one_smul, one_mul]
    have hnorm_le : ∀ k : ℕ,
        ‖(∑ m ∈ Finset.range (k + 1), cesaroOrderWeight (j + 1) d m)⁻¹‖ *
            ‖cesaroOrderWeight (j + 1) d k‖ ≤
          (j + 1 : ℝ) / ((k : ℝ) + (j : ℝ) + 1) := by
      intro k
      rw [hsum_eq k, cesaroOrderWeight_succ, norm_smul, norm_smul, norm_inv, Complex.norm_real,
        Complex.norm_natCast, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ ≤ 1 := by
        cases d with
        | zero =>
          have h0 : (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := Subsingleton.elim _ _
          rw [h0, norm_zero]; norm_num
        | succ d => rw [norm_one]
      calc ((k + j + 1).choose (j + 1) : ℝ)⁻¹ * ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖ *
              (((k + j).choose j : ℝ) * ‖(1 : Matrix (Fin d) (Fin d) ℂ)‖)
          ≤ ((k + j + 1).choose (j + 1) : ℝ)⁻¹ * 1 * (((k + j).choose j : ℝ) * 1) := by gcongr
        _ = ((k + j).choose j : ℝ) / ((k + j + 1).choose (j + 1) : ℝ) := by ring
        _ = (j + 1 : ℝ) / ((k : ℝ) + (j : ℝ) + 1) := choose_div_succ_choose j k
    have hlim : Tendsto (fun k : ℕ ↦ (j + 1 : ℝ) / ((k : ℝ) + (j : ℝ) + 1)) atTop (𝓝 0) := by
      have hden : Tendsto (fun k : ℕ ↦ (k : ℝ) + (j : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop hden
    refine squeeze_zero (fun k ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hnorm_le hlim

/-- Non-vacuity witness for `NorlundWeight`: the `(C, 1)` weight sequence `P_k = I`. -/
theorem exists_norlundWeight (d : ℕ) :
    ∃ P : ℕ → Matrix (Fin d) (Fin d) ℂ, NorlundWeight P ∧ P 0 = 1 :=
  ⟨cesaroOrderWeight 1 d, norlundWeight_cesaroOrderWeight_succ 0 d, by simp⟩

/-- Non-vacuity witness for `AbelianMeanWeight`: `P_k = (k + 1) I` for `d > 0`. -/
theorem exists_abelianMeanWeight (d : ℕ) (hd : 0 < d) :
    ∃ P : ℕ → Matrix (Fin d) (Fin d) ℂ, AbelianMeanWeight P ∧ P 0 = 1 := by
  refine ⟨fun k ↦ (((k + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ), ?_, by simp⟩
  rw [abelianMeanWeight_iff]
  refine ⟨?_, fun k ↦ ?_, ?_⟩
  · simpa using (Matrix.PosDef.one : (1 : Matrix (Fin d) (Fin d) ℂ).PosDef)
  · have hdiff : (((k + 1 + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
        (((k + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
      push_cast; rw [add_smul, add_smul, one_smul]; abel
    rw [hdiff]; exact Matrix.PosDef.one
  · cases d with
    | zero => omega
    | succ d =>
      have hnorm : ∀ k : ℕ,
          ‖(((k + 1 : ℕ) : ℝ) : ℂ) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)‖ =
            (k : ℝ) + 1 := by
        intro k
        rw [norm_smul, norm_one, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        push_cast; rfl
      simp_rw [hnorm]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

end Papers.arxiv_2405_19713
