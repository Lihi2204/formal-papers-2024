module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Jourdan, Peter Macgregor, He Sun,
   "Polynomial-Time Algorithms for Weaver's Discrepancy Problem in a Dense Regime",
   arXiv:2402.08545, https://arxiv.org/abs/2402.08545. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08545.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog

/-!
# Preliminaries for Weaver's Discrepancy Algorithms (`arXiv:2402.08545`, Section 2)

This module proves all preliminary linear-algebraic, spectral, and analytic lemmas from Section 2
(plus Chebyshev's Sum Inequality from Section 3.3) of `arXiv:2402.08545`:

* `card_mul_normSq_eq_dim` (`lem:amd`): `m * α = d` for an isotropic equal-norm frame, together
  with the matrix identity `sumOuter_univ_eq_one` (`∑_{i=1}^m v_i v_i^* = I`).
* `det_mul_eq` (`lem:det_product`): `det(A * B) = det(A) * det(B)`.
* `det_rpow_inv_le_trace_div` (`lem:det_vs_tr`): `det(A)^(1/d) ≤ tr(A) / d` for Hermitian positive
  definite `A`.
* `matrixDeterminantLemma` (`lem:MDL`): `det(A + u v^*) = (1 + v^* A⁻¹ u) * det(A)`.
* `trace_matrixLog_eq_log_det`, `trace_matrixLog_mul`, `matrixLog_mul_of_commute`, `matrixLog_inv`
  (`lem:matrixlogrules`), and `potential_eq_neg_log_det` (`eq:potential_rewrite`).
* `condNumber_le_merikoski_virtanen` (`lem:condition`): Merikoski–Virtanen condition number bound
  `κ(A) ≤ (1 + x) / (1 - x)` with `x = √(1 - (d / tr(A))^d det(A))`.
* `chebyshev_sum_ineq_monotone`, `chebyshev_sum_ineq_antitone`, and
  `chebyshev_sum_ineq_antitoneOn_fin` (`lem:sum_prod_decreasing_funcs`).
-/

public section

open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator BigOperators InnerProductSpace

namespace Papers.arxiv_2402_08545

/-! ### Lemma 2.1 (`lem:amd`) and Isotropic Frame Matrix Identity -/

/-- **Lemma 2.1 (`lem:amd`)**: If `v_1, …, v_m ∈ ℂ^d` satisfy `∑_i |⟨u, v_i⟩|^2 = 1` for every unit
vector `u ∈ ℂ^d` and `‖v_i‖^2 = α` for all `i`, then `m * α = d`. -/
theorem card_mul_normSq_eq_dim {d m : ℕ} {v : Fin m → EuclideanSpace ℂ (Fin d)} {α : ℝ}
    (hiso : IsIsotropicFrame v) (hnorm : HasEqualNormSq v α) :
    (m : ℝ) * α = d := by
  by_cases hm : m = 0
  · subst hm
    have hd : d = 0 := by
      by_contra hd0
      have hpos : 0 < d := Nat.pos_of_ne_zero hd0
      let e : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single ⟨0, hpos⟩ 1
      have he : ‖e‖ = 1 := by simp [e]
      have h1 := hiso.sum_norm_inner_sq he
      simp at h1
    simp [hd]
  · calc
      (m : ℝ) * α = ∑ i : Fin m, ‖v i‖ ^ 2 := by
        simp [hnorm.norm_sq]
      _ = ∑ i : Fin m, ∑ j : Fin d, ‖⟪EuclideanSpace.single j (1 : ℂ), v i⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [EuclideanSpace.inner_single_left]
      _ = ∑ j : Fin d, ∑ i : Fin m, ‖⟪EuclideanSpace.single j (1 : ℂ), v i⟫_ℂ‖ ^ 2 :=
        Finset.sum_comm
      _ = ∑ _j : Fin d, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact hiso.sum_norm_inner_sq (u := EuclideanSpace.single j 1) (by simp)
      _ = d := by simp

/-- Complex polarization: a Hermitian matrix `M ∈ ℂ^{d × d}` whose quadratic form vanishes on all
vectors is identically zero. -/
private theorem eq_zero_of_isHermitian_of_quadForm_eq_zero {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian)
    (hquad : ∀ x : Fin d → ℂ, star x ⬝ᵥ (M *ᵥ x) = 0) :
    M = 0 := by
  have hbil : ∀ x y : Fin d → ℂ, star x ⬝ᵥ (M *ᵥ y) = 0 := by
    intro x y
    have hxy := hquad (x + y)
    have hx := hquad x
    have hy := hquad y
    have h1 : star x ⬝ᵥ (M *ᵥ y) + star y ⬝ᵥ (M *ᵥ x) = 0 := by
      simp only [star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, hx, hy,
        zero_add, add_zero] at hxy
      linear_combination hxy
    have hixy := hquad (x + Complex.I • y)
    have h2 : Complex.I * (star x ⬝ᵥ (M *ᵥ y)) - Complex.I * (star y ⬝ᵥ (M *ᵥ x)) = 0 := by
      simp only [star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, hx,
        zero_add, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, RCLike.star_def, Complex.conj_I] at hixy
      linear_combination hixy + Complex.I ^ 2 * hy
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have h2' : star x ⬝ᵥ (M *ᵥ y) - star y ⬝ᵥ (M *ᵥ x) = 0 := by
      apply mul_left_cancel₀ hI
      linear_combination h2
    have hsum : (2 : ℂ) * (star x ⬝ᵥ (M *ᵥ y)) = 0 := by linear_combination h1 + h2'
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) (by simpa using hsum)
  have _ := hM
  ext i j
  have hij := hbil (Pi.single i 1) (Pi.single j 1)
  have hstar : star (Pi.single i (1 : ℂ) : Fin d → ℂ) = Pi.single i 1 := by
    ext k
    by_cases hk : k = i <;> simp [hk]
  rw [hstar, Matrix.mulVec_single] at hij
  simpa [dotProduct, Pi.single_apply] using hij

/-- An isotropic frame satisfies `∑_{i=1}^m v_i v_i^* = I_d`. -/
theorem sumOuter_univ_eq_one {d m : ℕ} {v : Fin m → EuclideanSpace ℂ (Fin d)}
    (hiso : IsIsotropicFrame v) :
    sumOuter v Finset.univ = 1 := by
  have hsub : sumOuter v Finset.univ - 1 = 0 := by
    apply eq_zero_of_isHermitian_of_quadForm_eq_zero
    · exact (isHermitian_sumOuter v Finset.univ).sub Matrix.isHermitian_one
    · intro x
      by_cases hx : x = 0
      · subst hx; simp
      · let u : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 x
        have hu_ne : u ≠ 0 := fun h ↦ hx (by simpa [u] using congrArg WithLp.ofLp h)
        have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
        let u₀ : EuclideanSpace ℂ (Fin d) := (‖u‖⁻¹ : ℂ) • u
        have hu₀_norm : ‖u₀‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
            inv_mul_cancel₀ hnorm_pos.ne']
        have hquad_u₀ :
            star (WithLp.ofLp u₀) ⬝ᵥ (sumOuter v Finset.univ *ᵥ WithLp.ofLp u₀) = 1 := by
          rw [star_dotProduct_sumOuter_mulVec]
          have h := congrArg Complex.ofReal (hiso.sum_norm_inner_sq hu₀_norm)
          simpa using h
        have hdot_u₀ : star (WithLp.ofLp u₀) ⬝ᵥ WithLp.ofLp u₀ = 1 := by
          have h1 : ⟪u₀, u₀⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, hu₀_norm]
            simp
          rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
          simpa [dotProduct_comm] using h1
        have hscale : WithLp.ofLp u = (‖u‖ : ℂ) • WithLp.ofLp u₀ := by
          ext k
          simp only [u₀, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_smul]
          have hne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
          field_simp [hne]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
        change star (WithLp.ofLp u) ⬝ᵥ (sumOuter v Finset.univ *ᵥ WithLp.ofLp u) -
          star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp u = 0
        rw [hscale, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_dotProduct, dotProduct_smul, hquad_u₀, hdot_u₀, sub_self]
  exact sub_eq_zero.mp hsub

/-- Complement identity for an isotropic frame:
`∑_{i ∈ Sᶜ} v_i v_i^* = I_d - ∑_{i ∈ S} v_i v_i^*`. -/
theorem sumOuter_compl_eq_one_sub {d m : ℕ} {v : Fin m → EuclideanSpace ℂ (Fin d)}
    (hiso : IsIsotropicFrame v) (S : Finset (Fin m)) :
    sumOuter v Sᶜ = 1 - sumOuter v S := by
  have h := sumOuter_add_compl v S
  rw [sumOuter_univ_eq_one hiso] at h
  exact eq_sub_of_add_eq' h

/-! ### Lemma 2.2 (`lem:det_product`) -/

/-- **Lemma 2.2 (`lem:det_product`)**: Multiplicativity of determinant:
`det(A * B) = det(A) * det(B)`. -/
theorem det_mul_eq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

/-! ### Lemma 2.3 (`lem:det_vs_tr`) -/

private theorem prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- **Lemma 2.3 (`lem:det_vs_tr`)**: For any Hermitian positive definite matrix `A ∈ ℂ^{d × d}`
with `d > 0`, `det(A)^(1/d) ≤ tr(A) / d`. -/
theorem det_rpow_inv_le_trace_div {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) :
    (RCLike.re A.det) ^ ((1 : ℝ) / d) ≤ (1 / (d : ℝ)) * RCLike.re A.trace := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [re_det_eq_prod_eigenvalues hA.isHermitian, re_trace_eq_sum_eigenvalues hA.isHermitian]
  rw [prod_rpow_nonneg Finset.univ _ (fun i _ ↦ (hA.eigenvalues_pos i).le)]
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin d ↦ (1 : ℝ) / d) hA.isHermitian.eigenvalues
    (fun _ _ ↦ by positivity)
    (by simp [hd_pos.ne'])
    (fun i _ ↦ (hA.eigenvalues_pos i).le)
  simpa [Finset.mul_sum] using hamgm

/-- Power form of Lemma 2.3: `(d / tr(A))^d * det(A) ≤ 1` for Hermitian positive definite `A`. -/
theorem normalized_det_le_one {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) :
    ((d : ℝ) / RCLike.re A.trace) ^ d * RCLike.re A.det ≤ 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have htr_pos : 0 < RCLike.re A.trace := by
    rw [re_trace_eq_sum_eigenvalues hA.isHermitian]
    exact Finset.sum_pos (fun i _ ↦ hA.eigenvalues_pos i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hdet_pos : 0 < RCLike.re A.det := re_det_pos_of_posDef hA
  have h1 := det_rpow_inv_le_trace_div hd hA
  have hpow : ((RCLike.re A.det) ^ ((1 : ℝ) / d)) ^ d ≤
      ((1 / (d : ℝ)) * RCLike.re A.trace) ^ d :=
    pow_le_pow_left₀ (Real.rpow_nonneg hdet_pos.le _) h1 d
  have hlhs : ((RCLike.re A.det) ^ ((1 : ℝ) / d)) ^ d = RCLike.re A.det := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hdet_pos.le]
    simp [hd_pos.ne']
  rw [hlhs] at hpow
  have hrhs : ((1 / (d : ℝ)) * RCLike.re A.trace) ^ d = (RCLike.re A.trace / d) ^ d := by
    ring_nf
  rw [hrhs] at hpow
  have hpos_pow : 0 < (RCLike.re A.trace / d) ^ d := pow_pos (div_pos htr_pos hd_pos) d
  calc
    ((d : ℝ) / RCLike.re A.trace) ^ d * RCLike.re A.det
        ≤ ((d : ℝ) / RCLike.re A.trace) ^ d * (RCLike.re A.trace / d) ^ d :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (((d : ℝ) / RCLike.re A.trace) * (RCLike.re A.trace / d)) ^ d := (mul_pow _ _ d).symm
    _ = 1 := by
      have hcancel : ((d : ℝ) / RCLike.re A.trace) * (RCLike.re A.trace / d) = 1 := by
        field_simp [hd_pos.ne', htr_pos.ne']
      rw [hcancel, one_pow]

/-! ### Lemma 2.4 (`lem:MDL`) — Matrix Determinant Lemma -/

/-- **Lemma 2.4 (`lem:MDL`, Matrix Determinant Lemma)**: If `A` is invertible and `u, v ∈ ℂ^d`,
then `det(A + u v^*) = (1 + v^* A⁻¹ u) * det(A)`. -/
theorem matrixDeterminantLemma {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsUnit A)
    (u v : EuclideanSpace ℂ (Fin d)) :
    (A + Matrix.vecMulVec (WithLp.ofLp u) (star (WithLp.ofLp v))).det =
      (1 + star (WithLp.ofLp v) ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp u)) * A.det := by
  have hdet_unit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hrep : Matrix.replicateCol Unit (WithLp.ofLp u) *
      Matrix.replicateRow Unit (star (WithLp.ofLp v)) =
      Matrix.vecMulVec (WithLp.ofLp u) (star (WithLp.ofLp v)) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [← hrep, Matrix.det_add_replicateCol_mul_replicateRow hdet_unit, mul_comm]
  congr 1
  rw [Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateRow_apply,
    Matrix.replicateCol_apply, dotProduct, Matrix.mulVec]
  congr 1
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Rank-one subtraction form of the Matrix Determinant Lemma:
`det(A - v v^*) = (1 - v^* A⁻¹ v) * det(A)`. -/
theorem det_sub_outerProd {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsUnit A)
    (v : EuclideanSpace ℂ (Fin d)) :
    (A - outerProd v).det = (1 - star (WithLp.ofLp v) ⬝ᵥ (A⁻¹ *ᵥ WithLp.ofLp v)) * A.det := by
  have h := matrixDeterminantLemma hA (-v) v
  have hmat : A + Matrix.vecMulVec (WithLp.ofLp (-v)) (star (WithLp.ofLp v)) = A - outerProd v := by
    ext i j
    simp [outerProd_apply, Matrix.vecMulVec_apply, sub_eq_add_neg]
  rw [hmat] at h
  rw [h]
  simp [Matrix.mulVec_neg, sub_eq_add_neg]

/-! ### Lemma 2.5 (`lem:matrixlogrules`) — Matrix Logarithm Rules -/

/-- Helper: trace of `cfc f H` for a Hermitian matrix `H` equals `∑ i, f (λ_i(H))`. -/
theorem trace_cfc_eq_sum_eigenvalues {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (f : ℝ → ℝ) :
    (cfc f H).trace = ∑ i : Fin d, (f (hH.eigenvalues i) : ℂ) := by
  rw [hH.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUL : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  rw [Matrix.trace_mul_cycle, hUL, one_mul, Matrix.trace_diagonal]
  rfl

/-- **Lemma 2.5(1) (`lem:matrixlogrules`)**: For any Hermitian positive definite `A ∈ ℂ^{d × d}`,
`tr(log A) = log(det A)`. -/
theorem trace_matrixLog_eq_log_det {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    (matrixLog A).trace = (Real.log (RCLike.re A.det) : ℂ) := by
  rw [matrixLog_eq_cfc_log hA, trace_cfc_eq_sum_eigenvalues hA.isHermitian Real.log,
    re_det_eq_prod_eigenvalues hA.isHermitian,
    Real.log_prod (fun i _ ↦ (hA.eigenvalues_pos i).ne')]
  push_cast
  rfl

/-- Real-part version of Lemma 2.5(1): `Re(tr(log A)) = log(det A)`. -/
theorem re_trace_matrixLog_eq_log_det {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    RCLike.re (matrixLog A).trace = Real.log (RCLike.re A.det) := by
  rw [trace_matrixLog_eq_log_det hA]
  simp

/-- **Lemma 2.5(2) (`lem:matrixlogrules`)**: For any Hermitian positive definite `A, B ∈ ℂ^{d × d}`
(not necessarily commuting), `tr(log(A * B)) = tr(log A) + tr(log B)`. -/
theorem trace_matrixLog_mul {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (matrixLog (A * B)).trace = (matrixLog A).trace + (matrixLog B).trace := by
  obtain ⟨P, H, hP, hH, hEq⟩ := (isSimilarToPosDef_mul hA hB).exists_conj
  rw [hEq, matrixLog_conj hP hH]
  have hP_unit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_unit
  have htr : (P * cfc Real.log H * P⁻¹).trace = (cfc Real.log H).trace := by
    rw [Matrix.trace_mul_cycle, hPinv, one_mul]
  rw [htr, ← matrixLog_eq_cfc_log hH, trace_matrixLog_eq_log_det hH,
    trace_matrixLog_eq_log_det hA, trace_matrixLog_eq_log_det hB]
  have hdetH : H.det = A.det * B.det := by
    calc
      H.det = (P⁻¹ * P).det * H.det := by rw [hPinv, Matrix.det_one, one_mul]
      _ = (P⁻¹).det * P.det * H.det := by rw [Matrix.det_mul]
      _ = P.det * H.det * (P⁻¹).det := by ring
      _ = (P * H * P⁻¹).det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = (A * B).det := by rw [← hEq]
      _ = A.det * B.det := Matrix.det_mul A B
  have hreH : RCLike.re H.det = RCLike.re A.det * RCLike.re B.det := by
    have hdetA := det_eq_ofReal_re_of_isHermitian hA.isHermitian
    have hdetB := det_eq_ofReal_re_of_isHermitian hB.isHermitian
    rw [hdetH, hdetA, hdetB]
    have hmul : (RCLike.re A.det : ℂ) * (RCLike.re B.det : ℂ) =
        ((RCLike.re A.det * RCLike.re B.det : ℝ) : ℂ) := by push_cast; rfl
    rw [hmul]
    simp
  rw [hreH, Real.log_mul (re_det_pos_of_posDef hA).ne' (re_det_pos_of_posDef hB).ne']
  push_cast
  rfl

/-- **Lemma 2.5(3) (`lem:matrixlogrules`)**: If Hermitian positive definite `A, B ∈ ℂ^{d × d}`
commute, then `log(A * B) = log A + log B`. -/
theorem matrixLog_mul_of_commute {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (hcomm : Commute A B) :
    matrixLog (A * B) = matrixLog A + matrixLog B := by
  have hAB_herm : (A * B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.isHermitian.eq, hB.isHermitian.eq]
    exact hcomm.symm.eq
  have hAB_pd : (A * B).PosDef := by
    obtain ⟨P, H, hP, hH, hEq⟩ := (isSimilarToPosDef_mul hA hB).exists_conj
    rw [hAB_herm.posDef_iff_eigenvalues_pos]
    intro i
    have hspec_eq : spectrum ℂ (A * B) = spectrum ℂ H := by
      rw [hEq]
      have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
      have hPinv' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
      let e : Matrix (Fin d) (Fin d) ℂ ≃ₐ[ℂ] Matrix (Fin d) (Fin d) ℂ :=
        AlgEquiv.ofRingEquiv (f :=
          { toFun := fun X ↦ P * X * P⁻¹
            invFun := fun Y ↦ P⁻¹ * Y * P
            left_inv := fun X ↦ by
              calc
                P⁻¹ * (P * X * P⁻¹) * P = (P⁻¹ * P) * X * (P⁻¹ * P) := by simp only [mul_assoc]
                _ = X := by rw [hPinv, one_mul, mul_one]
            right_inv := fun Y ↦ by
              calc
                P * (P⁻¹ * Y * P) * P⁻¹ = (P * P⁻¹) * Y * (P * P⁻¹) := by simp only [mul_assoc]
                _ = Y := by rw [hPinv', one_mul, mul_one]
            map_mul' := fun X Y ↦ by
              calc
                P * (X * Y) * P⁻¹ = P * X * 1 * Y * P⁻¹ := by simp only [mul_assoc, mul_one]
                _ = P * X * (P⁻¹ * P) * Y * P⁻¹ := by rw [hPinv]
                _ = (P * X * P⁻¹) * (P * Y * P⁻¹) := by simp only [mul_assoc]
            map_add' := fun X Y ↦ by simp [mul_add, add_mul] })
          (fun c ↦ by simp [Algebra.algebraMap_eq_smul_one, hPinv'])
      exact (AlgEquiv.spectrum_eq e H)
    have hmem : (hAB_herm.eigenvalues i : ℂ) ∈ spectrum ℂ (A * B) := by
      rw [hAB_herm.spectrum_eq_image_range]
      exact ⟨hAB_herm.eigenvalues i, ⟨i, rfl⟩, rfl⟩
    rw [hspec_eq, hH.isHermitian.spectrum_eq_image_range] at hmem
    obtain ⟨r, ⟨j, rfl⟩, hr⟩ := hmem
    have heq : hH.isHermitian.eigenvalues j = hAB_herm.eigenvalues i :=
      Complex.ofReal_injective hr
    rw [← heq]
    exact hH.eigenvalues_pos j
  rw [matrixLog_eq_cfc_log hAB_pd, matrixLog_eq_cfc_log hA, matrixLog_eq_cfc_log hB]
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.log_mul_of_commute hcomm
    (Matrix.isStrictlyPositive_iff_posDef.mpr hA)
    (Matrix.isStrictlyPositive_iff_posDef.mpr hB)

/-- **Lemma 2.5(4) (`lem:matrixlogrules`)**: For any Hermitian positive definite `A ∈ ℂ^{d × d}`,
`log(A⁻¹) = -log A`. -/
theorem matrixLog_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosDef) :
    matrixLog A⁻¹ = -matrixLog A := by
  rw [matrixLog_eq_cfc_log hA.inv, matrixLog_eq_cfc_log hA]
  exact hA.cfc_log_inv

/-- Equation (1) (`eq:potential_rewrite`): For positive definite `u I - A`,
`Φ^u(A) = -log(det(u I - A))`. -/
theorem potential_eq_neg_log_det {d : ℕ} (u : ℝ) {A : Matrix (Fin d) (Fin d) ℂ}
    (hpd : ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).PosDef) :
    potential u A = -Real.log (RCLike.re ((u : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - A).det) := by
  rw [potential_eq, matrixLog_inv hpd, Matrix.trace_neg, map_neg, re_trace_matrixLog_eq_log_det hpd]

/-! ### Lemma 2.6 (`lem:condition`) — Merikoski–Virtanen Condition Number Bound -/

/-- **Lemma 2.6 (`lem:condition`, Merikoski–Virtanen)**: For any Hermitian positive definite matrix
`A ∈ ℂ^{d × d}` with `d > 0`,
`κ(A) ≤ (1 + x) / (1 - x)`, where `x = √(1 - (d / tr(A))^d * det(A))`. -/
theorem condNumber_le_merikoski_virtanen {d : ℕ} (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosDef) :
    let x := Real.sqrt (1 - ((d : ℝ) / RCLike.re A.trace) ^ d * RCLike.re A.det)
    condNumber A ≤ (1 + x) / (1 - x) := by
  intro x
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have htr_pos : 0 < RCLike.re A.trace := by
    rw [re_trace_eq_sum_eigenvalues hA.isHermitian]
    exact Finset.sum_pos (fun i _ ↦ hA.eigenvalues_pos i) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hdet_pos : 0 < RCLike.re A.det := re_det_pos_of_posDef hA
  set P : ℝ := ((d : ℝ) / RCLike.re A.trace) ^ d * RCLike.re A.det
  have hP_pos : 0 < P := mul_pos (pow_pos (div_pos hd_pos htr_pos) d) hdet_pos
  have hP_le : P ≤ 1 := normalized_det_le_one hd hA
  have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg _
  have hx_lt_one : x < 1 := by
    have hlt : 1 - P < 1 := by linarith
    have hsq : Real.sqrt (1 - P) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (by linarith) hlt
    simpa [x, P] using hsq
  have h1mx_pos : 0 < 1 - x := by linarith
  have hmin_pos : 0 < lambdaMin A := lambdaMin_pos_of_posDef hd hA
  have hmax_pos : 0 < lambdaMax A := lambdaMax_pos_of_posDef hd hA
  have hmin_le_max : lambdaMin A ≤ lambdaMax A := lambdaMin_le_lambdaMax hd hA.isHermitian
  by_cases heq_eig : lambdaMax A = lambdaMin A
  · rw [condNumber_eq, heq_eig, div_self hmin_pos.ne', le_div_iff₀ h1mx_pos]
    linarith
  · have hlt_eig : lambdaMin A < lambdaMax A := lt_of_le_of_ne hmin_le_max (Ne.symm heq_eig)
    obtain ⟨iMax, hiMax⟩ := exists_eigenvalue_eq_lambdaMax hd hA.isHermitian
    obtain ⟨iMin, hiMin⟩ := exists_eigenvalue_eq_lambdaMin hd hA.isHermitian
    have hne_idx : iMax ≠ iMin := by
      intro h
      subst h
      linarith
    set μ : ℝ := RCLike.re A.trace / d
    have hμ_pos : 0 < μ := div_pos htr_pos hd_pos
    set a : Fin d → ℝ := fun i ↦ hA.isHermitian.eigenvalues i / μ
    have ha_pos : ∀ i : Fin d, 0 < a i := fun i ↦ div_pos (hA.eigenvalues_pos i) hμ_pos
    have ha_sum : ∑ i : Fin d, a i = d := by
      simp only [a, ← Finset.sum_div, ← re_trace_eq_sum_eigenvalues hA.isHermitian, μ]
      field_simp [hd_pos.ne', htr_pos.ne']
    have ha_prod : ∏ i : Fin d, a i = P := by
      simp only [a, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← re_det_eq_prod_eigenvalues hA.isHermitian, P, μ]
      rw [div_pow, div_div_eq_mul_div]
      ring
    set s : ℝ := a iMax + a iMin
    have hs_pos : 0 < s := add_pos (ha_pos iMax) (ha_pos iMin)
    have hP_bound : P ≤ 4 * a iMax * a iMin / s ^ 2 := by
      rw [← ha_prod]
      set R : Finset (Fin d) := (Finset.univ.erase iMax).erase iMin
      have hiMax_mem : iMax ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ iMax
      have hiMin_mem : iMin ∈ (Finset.univ.erase iMax) :=
        Finset.mem_erase.mpr ⟨hne_idx.symm, Finset.mem_univ iMin⟩
      have hcard_R : R.card = d - 2 := by
        rw [Finset.card_erase_of_mem hiMin_mem, Finset.card_erase_of_mem hiMax_mem,
          Finset.card_univ, Fintype.card_fin]
        omega
      have hprod_split : ∏ i : Fin d, a i = a iMax * a iMin * ∏ i ∈ R, a i := by
        have h1 := Finset.mul_prod_erase (Finset.univ : Finset (Fin d)) a hiMax_mem
        have h2 := Finset.mul_prod_erase (Finset.univ.erase iMax) a hiMin_mem
        rw [← h1, ← h2]
        ring
      have hsum_split : ∑ i : Fin d, a i = s + ∑ i ∈ R, a i := by
        have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin d)) a hiMax_mem
        have h2 := Finset.add_sum_erase (Finset.univ.erase iMax) a hiMin_mem
        rw [← h1, ← h2]
        simp only [s]
        ring
      rw [hprod_split]
      by_cases hd2 : d = 2
      · have hR_empty : R = ∅ := by
          rw [← Finset.card_eq_zero, hcard_R, hd2]
        have hs2 : s = 2 := by
          rw [hR_empty, Finset.sum_empty, add_zero] at hsum_split
          rw [← hsum_split, ha_sum, hd2]
          norm_num
        rw [hR_empty, Finset.prod_empty, mul_one, hs2]
        ring_nf
        exact le_rfl
      · have hd_ge3 : 3 ≤ d := by
          have hd_ge2 : 2 ≤ d := by
            have hcard : 2 ≤ Fintype.card (Fin d) := by
              have hpair : ({iMax, iMin} : Finset (Fin d)).card = 2 := Finset.card_pair hne_idx
              calc
                2 = ({iMax, iMin} : Finset (Fin d)).card := hpair.symm
                _ ≤ Finset.univ.card := Finset.card_le_univ _
                _ = Fintype.card (Fin d) := Finset.card_univ
            simpa using hcard
          omega
        have hR_pos_nat : 0 < d - 2 := by omega
        have hR_pos : (0 : ℝ) < (d - 2 : ℕ) := Nat.cast_pos.mpr hR_pos_nat
        have hR_nonempty : R.Nonempty := Finset.card_pos.mp (by omega)
        have hsum_R : ∑ i ∈ R, a i = (d : ℝ) - s := by linarith
        have hdms_pos : 0 < (d : ℝ) - s := by
          rw [← hsum_R]
          exact Finset.sum_pos (fun i _ ↦ ha_pos i) hR_nonempty
        -- AM-GM on the remaining d - 2 eigenvalues
        have hamgm_R : ∏ i ∈ R, a i ≤ (((d : ℝ) - s) / (d - 2 : ℕ)) ^ (d - 2) := by
          have hw := Real.geom_mean_le_arith_mean_weighted R
            (fun _ ↦ (1 : ℝ) / (d - 2 : ℕ)) a
            (fun _ _ ↦ by positivity)
            (by rw [Finset.sum_const, nsmul_eq_mul, hcard_R]; field_simp [hR_pos.ne'])
            (fun i _ ↦ (ha_pos i).le)
          have hpow := pow_le_pow_left₀
            (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (ha_pos i).le _) hw (d - 2)
          rw [← prod_rpow_nonneg R a (fun i _ ↦ (ha_pos i).le), ← Real.rpow_natCast,
            ← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ (ha_pos i).le)] at hpow
          have hexp : (1 : ℝ) / (d - 2 : ℕ) * (d - 2 : ℕ) = 1 := by field_simp [hR_pos.ne']
          rw [hexp, Real.rpow_one] at hpow
          have hrhs : (∑ i ∈ R, (1 : ℝ) / (d - 2 : ℕ) * a i) = ((d : ℝ) - s) / (d - 2 : ℕ) := by
            rw [← Finset.mul_sum, hsum_R]
            ring
          rwa [hrhs] at hpow
        -- Weighted AM-GM on 2 copies of s/2 and d - 2 copies of (d - s)/(d - 2)
        have hweighted : (s / 2) ^ 2 * (((d : ℝ) - s) / (d - 2 : ℕ)) ^ (d - 2) ≤ 1 := by
          let w : Fin 2 → ℝ := ![2 / (d : ℝ), ((d - 2 : ℕ) : ℝ) / (d : ℝ)]
          let z : Fin 2 → ℝ := ![s / 2, ((d : ℝ) - s) / (d - 2 : ℕ)]
          have hw_sum : ∑ k : Fin 2, w k = 1 := by
            rw [Fin.sum_univ_two]
            simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub (by omega)
            rw [hcast]
            field_simp [hd_pos.ne']
            ring
          have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w k := by
            intro k _
            fin_cases k
            · simp only [w, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; positivity
            · simp only [w, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              positivity
          have hz_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ z k := by
            intro k _
            fin_cases k
            · simp only [z, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; positivity
            · simp only [z, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
              positivity
          have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ w z
            hw_nonneg hw_sum hz_nonneg
          have hrhs1 : ∑ k : Fin 2, w k * z k = 1 := by
            rw [Fin.sum_univ_two]
            simp only [w, z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            field_simp [hd_pos.ne', hR_pos.ne']
            ring
          rw [hrhs1] at ham
          have hpow := pow_le_pow_left₀
            (Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (hz_nonneg k (Finset.mem_univ k)) _)
            ham d
          rw [one_pow, Fin.prod_univ_two, mul_pow] at hpow
          simp only [w, z, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one] at hpow
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
          have he1 : (2 : ℝ) / d * d = ((2 : ℕ) : ℝ) := by
            push_cast
            field_simp [hd_pos.ne']
          have he2 : ((d - 2 : ℕ) : ℝ) / d * d = ((d - 2 : ℕ) : ℝ) := by field_simp [hd_pos.ne']
          rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast] at hpow
          exact hpow
        have hmid_le : (((d : ℝ) - s) / (d - 2 : ℕ)) ^ (d - 2) ≤ 4 / s ^ 2 := by
          have hs2_pos : 0 < (s / 2) ^ 2 := by positivity
          have hdiv := (le_div_iff₀' hs2_pos).mpr hweighted
          have h4 : (1 : ℝ) / (s / 2) ^ 2 = 4 / s ^ 2 := by
            field_simp [hs_pos.ne']
            ring
          exact hdiv.trans_eq h4
        calc
          a iMax * a iMin * ∏ i ∈ R, a i
              ≤ a iMax * a iMin * (((d : ℝ) - s) / (d - 2 : ℕ)) ^ (d - 2) :=
            mul_le_mul_of_nonneg_left hamgm_R (mul_pos (ha_pos iMax) (ha_pos iMin)).le
          _ ≤ a iMax * a iMin * (4 / s ^ 2) :=
            mul_le_mul_of_nonneg_left hmid_le (mul_pos (ha_pos iMax) (ha_pos iMin)).le
          _ = 4 * a iMax * a iMin / s ^ 2 := by ring
    -- Convert P ≤ 4 a_max a_min / (a_max + a_min)^2 into (κ - 1)/(κ + 1) ≤ x
    have hdiff_sq : ((a iMax - a iMin) / s) ^ 2 ≤ 1 - P := by
      have hid : 1 - 4 * a iMax * a iMin / s ^ 2 = ((a iMax - a iMin) / s) ^ 2 := by
        field_simp [hs_pos.ne']
        simp only [s]
        ring
      linarith
    have hratio_nonneg : 0 ≤ (a iMax - a iMin) / s := by
      have hle : a iMin ≤ a iMax := by
        simp only [a, hiMax, hiMin]
        exact div_le_div_of_nonneg_right hmin_le_max hμ_pos.le
      exact div_nonneg (by linarith) hs_pos.le
    have hratio_le_x : (a iMax - a iMin) / s ≤ x := by
      have hsq := Real.sqrt_le_sqrt hdiff_sq
      rwa [Real.sqrt_sq hratio_nonneg] at hsq
    have hratio_eq : (a iMax - a iMin) / s = (condNumber A - 1) / (condNumber A + 1) := by
      simp only [s, a, hiMax, hiMin, condNumber_eq]
      field_simp [hμ_pos.ne', hmin_pos.ne', (add_pos hmax_pos hmin_pos).ne']
    rw [hratio_eq] at hratio_le_x
    have hκ_pos : 0 < condNumber A + 1 := by
      have := one_le_condNumber hd hA
      linarith
    have hcross : condNumber A - 1 ≤ x * (condNumber A + 1) :=
      (div_le_iff₀ hκ_pos).mp hratio_le_x
    rw [le_div_iff₀ h1mx_pos]
    nlinarith

/-! ### Lemma 3.4 (`lem:sum_prod_decreasing_funcs`) — Chebyshev's Sum Inequality -/

/-- **Lemma 3.4 (`lem:sum_prod_decreasing_funcs`, monotone case)**: If `f, g : ℝ → ℝ` are both
monotone increasing and `S ⊆ ℝ` is finite and nonempty, then
`∑_{x ∈ S} g(x) f(x) ≥ (1 / |S|) (∑_{x ∈ S} g(x)) (∑_{x ∈ S} f(x))`. -/
theorem chebyshev_sum_ineq_monotone {f g : ℝ → ℝ} (hf : Monotone f) (hg : Monotone g)
    {S : Finset ℝ} (hS : S.Nonempty) :
    (1 / (S.card : ℝ)) * (∑ x ∈ S, g x) * (∑ x ∈ S, f x) ≤ ∑ x ∈ S, g x * f x := by
  have hmono : MonovaryOn g f (S : Set ℝ) := by
    intro a _ b _ hlt
    exact hg (hf.reflect_lt hlt).le
  have h := hmono.sum_mul_sum_le_card_mul_sum
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  rw [mul_assoc, one_div, inv_mul_le_iff₀ hcard_pos]
  exact h

/-- **Lemma 3.4 (`lem:sum_prod_decreasing_funcs`, antitone case)**: If `f, g : ℝ → ℝ` are both
monotone decreasing and `S ⊆ ℝ` is finite and nonempty, then
`∑_{x ∈ S} g(x) f(x) ≥ (1 / |S|) (∑_{x ∈ S} g(x)) (∑_{x ∈ S} f(x))`. -/
theorem chebyshev_sum_ineq_antitone {f g : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g)
    {S : Finset ℝ} (hS : S.Nonempty) :
    (1 / (S.card : ℝ)) * (∑ x ∈ S, g x) * (∑ x ∈ S, f x) ≤ ∑ x ∈ S, g x * f x := by
  have hmono : MonovaryOn g f (S : Set ℝ) := by
    intro a _ b _ hlt
    exact hg (hf.reflect_lt hlt).le
  have h := hmono.sum_mul_sum_le_card_mul_sum
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  rw [mul_assoc, one_div, inv_mul_le_iff₀ hcard_pos]
  exact h

/-- Indexed (multiset / domain-restricted) Chebyshev's sum inequality for antitone functions on a
domain `I ⊆ ℝ`, applied to the eigenvalues `λ_1(A), …, λ_d(A)` in Lemma 3.5. -/
theorem chebyshev_sum_ineq_antitoneOn_fin {d : ℕ} (hd : 0 < d) {I : Set ℝ} {f g : ℝ → ℝ}
    (hf : AntitoneOn f I) (hg : AntitoneOn g I) {a : Fin d → ℝ} (ha : ∀ i : Fin d, a i ∈ I) :
    (1 / (d : ℝ)) * (∑ i : Fin d, g (a i)) * (∑ i : Fin d, f (a i)) ≤
      ∑ i : Fin d, g (a i) * f (a i) := by
  have hmono : Monovary (fun i : Fin d ↦ g (a i)) (fun i : Fin d ↦ f (a i)) := by
    intro i j hlt
    have hab : a j ≤ a i := by
      by_contra hnot
      have hlt' : a i < a j := lt_of_not_ge hnot
      exact not_lt_of_ge (hf (ha i) (ha j) hlt'.le) hlt
    exact hg (ha j) (ha i) hab
  have h := hmono.sum_mul_sum_le_card_mul_sum
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [Fintype.card_fin] at h
  rw [mul_assoc, one_div, inv_mul_le_iff₀ hd_pos]
  exact h

/-! ### Elementary Real Log and Exp Inequalities -/

/-- For all `x < 1`, `log(1 - x) ≤ -x`. -/
theorem log_one_sub_le_neg {x : ℝ} (hx : x < 1) :
    Real.log (1 - x) ≤ -x := by
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - x)
  linarith

/-- For all `x < 1`, `-x / (1 - x) ≤ log(1 - x)`. -/
theorem neg_div_one_sub_le_log_one_sub {x : ℝ} (hx : x < 1) :
    -x / (1 - x) ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have heq : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    field_simp [hpos.ne']
    ring
  rw [heq] at h
  rw [neg_div]
  linarith

/-- Sharp numerical inequality used in Section 4 (`49 d^2` regime): `exp(2 / 49) ≤ 25 / 24`. -/
theorem exp_two_div_49_le : Real.exp ((2 : ℝ) / 49) ≤ 25 / 24 := by
  have hbound := Real.exp_bound (x := (2 : ℝ) / 49) (n := 4)
    (by norm_num) (by norm_num)
  rw [abs_le] at hbound
  have hupper := hbound.2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hupper
  norm_num [Nat.factorial] at hupper ⊢
  linarith

/-- Sharp numerical inequality for Section 4: `log(24 / 25) ≤ -2 / 49`. -/
theorem log_24_div_25_le_neg_two_div_49 : Real.log ((24 : ℝ) / 25) ≤ -(2 : ℝ) / 49 := by
  have hexp : Real.exp ((2 : ℝ) / 49) ≤ 25 / 24 := exp_two_div_49_le
  have hlog : (2 : ℝ) / 49 ≤ Real.log ((25 : ℝ) / 24) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h
  have hinv : Real.log ((24 : ℝ) / 25) = -Real.log ((25 : ℝ) / 24) := by
    rw [← Real.log_inv]
    norm_num
  linarith

/-- Sharp numerical inequality for Section 3 (`221 d^2` regime): `24 / 25 ≤ exp(-9 / 221)`. -/
theorem exp_neg_nine_div_221_ge : (24 : ℝ) / 25 ≤ Real.exp (-(9 : ℝ) / 221) := by
  have h1 : (9 : ℝ) / 221 ≤ 2 / 49 := by norm_num
  have h2 : Real.exp ((9 : ℝ) / 221) ≤ 25 / 24 :=
    (Real.exp_le_exp.mpr h1).trans exp_two_div_49_le
  rw [neg_div, Real.exp_neg]
  have hpos : 0 < Real.exp ((9 : ℝ) / 221) := Real.exp_pos _
  rw [le_inv_comm₀ (by norm_num) hpos]
  linarith

end Papers.arxiv_2402_08545
