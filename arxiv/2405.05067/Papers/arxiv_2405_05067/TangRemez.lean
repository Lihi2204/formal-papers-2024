module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Aljoscha Hübner, Olof Rubin,
   "Computing Chebyshev polynomials using the complex Remez algorithm", arXiv:2405.05067 (v1),
   https://arxiv.org/abs/2405.05067, DOI: https://doi.org/10.1080/10586458.2025.2514710.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05067.Defs

import PaperLib.Analysis.Approximation.WeightedChebyshev.Symmetry

/-!
# Tang's Complex Remez Algorithm (`arXiv:2405.05067v1`)

Formalization of the mathematical foundations and algebraic invariants of Tang's complex Remez
algorithm for best real-linear uniform approximation on compact subsets of `ℂ` under standard
Lean axioms:

1. Real-linearity of `tangFunctional` and equivalent vector/matrix representations via `tangRhs`
   and `tangMatrix` (`tangFunctional_eq_dotProduct`, `isAdmissibleTangParams_iff_mulVec`).
2. Weak duality lower bounds (`tangFunctional_sub_trialApprox_eq`,
   `tangFunctional_le_supNorm_sub_trialApprox`, `tangFunctional_le_sSup_sub_trialApprox`,
   `tangFunctional_le_bestApprox`).
3. Complementary slackness and dual coefficient recovery via `(tangMatrix φ z α)ᵀ`
   (`tang_complementary_slackness_pointwise`, `tang_transpose_mulVec_eq_rhs`).
4. Phase-flip sign inversion and single-point exchange step invariants
   (`tang_phase_flip_sign`, `tang_exchange_step_preserves_admissible`).
5. Conjugation symmetry reduction (`chebyshevPoly_has_real_coeffs_of_conj_inv`) and an
   unconditional non-vacuity witness (`tangRemez_nonvacuity_witness`).
-/

public section

namespace Papers.arxiv_2405_05067

open scoped Polynomial Matrix

section LinearAndMatrixFormulations

private lemma norm_exp_neg_I_mul_ofReal (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show (-Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma re_exp_neg_I_mul_le_norm (θ : ℝ) (w : ℂ) :
    (Complex.exp (-Complex.I * (θ : ℂ)) * w).re ≤ ‖w‖ :=
  (Complex.re_le_norm _).trans_eq (by rw [norm_mul, norm_exp_neg_I_mul_ofReal, one_mul])

/-- Additivity of `tangFunctional` in the target function. -/
theorem tangFunctional_add {n : ℕ} (r α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℂ)
    (f g : ℂ → ℂ) :
    tangFunctional r α z (fun w ↦ f w + g w) =
      tangFunctional r α z f + tangFunctional r α z g := by
  simp only [tangFunctional_def, ← Finset.sum_add_distrib, mul_add, Complex.add_re]

/-- Subtractivity of `tangFunctional` in the target function. -/
theorem tangFunctional_sub {n : ℕ} (r α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℂ)
    (f g : ℂ → ℂ) :
    tangFunctional r α z (fun w ↦ f w - g w) =
      tangFunctional r α z f - tangFunctional r α z g := by
  simp only [tangFunctional_def, ← Finset.sum_sub_distrib, mul_sub, Complex.sub_re]

/-- Real homogeneity of `tangFunctional` in the target function. -/
theorem tangFunctional_smul_ofReal {n : ℕ} (r α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℂ)
    (c : ℝ) (f : ℂ → ℂ) :
    tangFunctional r α z (fun w ↦ (c : ℂ) * f w) = c * tangFunctional r α z f := by
  simp only [tangFunctional_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, Complex.re_ofReal_mul, mul_left_comm]

/-- Evaluation of `tangFunctional` on a real-linear trial approximant `tangTrialApprox φ lam`. -/
theorem tangFunctional_trialApprox {n : ℕ} (r α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℂ)
    (φ : Fin n → ℂ → ℂ) (lam : Fin n → ℝ) :
    tangFunctional r α z (tangTrialApprox φ lam) =
      ∑ k : Fin n, lam k * tangFunctional r α z (φ k) := by
  simp only [tangFunctional_def, tangTrialApprox_def, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, Complex.re_ofReal_mul, mul_left_comm]

/-- Admissible Tang parameters annihilate every real-linear trial approximant. -/
theorem tangFunctional_trialApprox_eq_zero {n : ℕ} {E : Set ℂ} {φ : Fin n → ℂ → ℂ}
    {r α : Fin (n + 1) → ℝ} {z : Fin (n + 1) → ℂ}
    (hadm : IsAdmissibleTangParams E φ r α z) (lam : Fin n → ℝ) :
    tangFunctional r α z (tangTrialApprox φ lam) = 0 := by
  rw [tangFunctional_trialApprox]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [hadm.2.2.2 k, mul_zero]

/-- Vector inner-product representation `L_{r, α, z}(f) = c_f(z, α) ⬝ᵥ r`. -/
theorem tangFunctional_eq_dotProduct {n : ℕ} (r α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℂ)
    (f : ℂ → ℂ) :
    tangFunctional r α z f = dotProduct (tangRhs f z α) r := by
  simp only [tangFunctional_def, dotProduct, tangRhs_apply, mul_comm]

/-- Matrix-vector characterization of `IsAdmissibleTangParams`. -/
theorem isAdmissibleTangParams_iff_mulVec {n : ℕ} (E : Set ℂ) (φ : Fin n → ℂ → ℂ)
    (r α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℂ) :
    IsAdmissibleTangParams E φ r α z ↔
      (∀ j, 0 ≤ r j) ∧ (∀ j, z j ∈ E) ∧ (tangMatrix φ z α).mulVec r = Pi.single 0 1 := by
  have hmul : (tangMatrix φ z α).mulVec r = Pi.single 0 1 ↔
      (∑ j : Fin (n + 1), r j = 1) ∧ (∀ k : Fin n, tangFunctional r α z (φ k) = 0) := by
    rw [funext_iff, Fin.forall_fin_succ]
    refine and_congr ?_ (forall_congr' fun k ↦ ?_)
    · simp only [Matrix.mulVec, dotProduct, tangMatrix_apply, Pi.single_apply, ↓reduceIte,
        Fin.val_zero, ↓reduceDIte, one_mul]
    · simp only [Matrix.mulVec, dotProduct, tangMatrix_apply, tangFunctional_def,
        Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
      have hne : (k.succ : Fin (n + 1)) ≠ 0 := Fin.succ_ne_zero k
      rw [Pi.single_eq_of_ne hne]
      refine Eq.congr ?_ rfl
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ (r j)
  rw [isAdmissibleTangParams_def, hmul]
  tauto

end LinearAndMatrixFormulations

section WeakDualityLowerBounds

/-- Invariance of `tangFunctional` under subtracting any trial approximant
`tangTrialApprox φ lam` when `(r, α, z)` is admissible. -/
theorem tangFunctional_sub_trialApprox_eq {n : ℕ} {E : Set ℂ} {φ : Fin n → ℂ → ℂ}
    {r α : Fin (n + 1) → ℝ} {z : Fin (n + 1) → ℂ}
    (hadm : IsAdmissibleTangParams E φ r α z) (f : ℂ → ℂ) (lam : Fin n → ℝ) :
    tangFunctional r α z (fun w ↦ f w - tangTrialApprox φ lam w) = tangFunctional r α z f := by
  rw [tangFunctional_sub, tangFunctional_trialApprox_eq_zero hadm lam, sub_zero]

/-- Weak duality upper bound: for any admissible `(r, α, z)` and trial coefficients `lam`,
`tangFunctional r α z f` is bounded above by any uniform bound `M` on
`‖f w - tangTrialApprox φ lam w‖` over `w ∈ E`. -/
theorem tangFunctional_le_supNorm_sub_trialApprox {n : ℕ} {E : Set ℂ} {φ : Fin n → ℂ → ℂ}
    {r α : Fin (n + 1) → ℝ} {z : Fin (n + 1) → ℂ}
    (hadm : IsAdmissibleTangParams E φ r α z) (f : ℂ → ℂ) (lam : Fin n → ℝ) {M : ℝ}
    (hM : ∀ w ∈ E, ‖f w - tangTrialApprox φ lam w‖ ≤ M) :
    tangFunctional r α z f ≤ M := by
  rw [← tangFunctional_sub_trialApprox_eq hadm f lam, tangFunctional_def]
  calc ∑ j : Fin (n + 1), r j *
          (Complex.exp (-Complex.I * (α j : ℂ)) *
            (f (z j) - tangTrialApprox φ lam (z j))).re
      ≤ ∑ j : Fin (n + 1), r j * M := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hadm.1 j)
          exact (re_exp_neg_I_mul_le_norm _ _).trans (hM (z j) (hadm.2.2.1 j))
    _ = (∑ j : Fin (n + 1), r j) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hadm.2.1, one_mul]

/-- Weak duality supremum-norm inequality on nonempty bounded subsets `E ⊆ ℂ`. -/
theorem tangFunctional_le_sSup_sub_trialApprox {n : ℕ} {E : Set ℂ} {φ : Fin n → ℂ → ℂ}
    {r α : Fin (n + 1) → ℝ} {z : Fin (n + 1) → ℂ}
    (hadm : IsAdmissibleTangParams E φ r α z) (f : ℂ → ℂ) (lam : Fin n → ℝ)
    (hne : E.Nonempty)
    (hbdd : BddAbove ((fun w ↦ ‖f w - tangTrialApprox φ lam w‖) '' E)) :
    tangFunctional r α z f ≤ sSup ((fun w ↦ ‖f w - tangTrialApprox φ lam w‖) '' E) := by
  obtain ⟨_, _⟩ := hne
  exact tangFunctional_le_supNorm_sub_trialApprox hadm f lam
    fun w hw ↦ le_csSup hbdd ⟨w, hw, rfl⟩

/-- Two-sided weak duality chain `L_{r, α, z}(f) ≤ ‖f - φ*‖_E ≤ ‖f - φ‖_E` when `lamStar`
minimizes the uniform approximation error over `E`. -/
theorem tangFunctional_le_bestApprox {n : ℕ} {E : Set ℂ} {φ : Fin n → ℂ → ℂ}
    {r α : Fin (n + 1) → ℝ} {z : Fin (n + 1) → ℂ}
    (hadm : IsAdmissibleTangParams E φ r α z) (f : ℂ → ℂ) (lamStar lam : Fin n → ℝ)
    (hne : E.Nonempty)
    (hbddStar : BddAbove ((fun w ↦ ‖f w - tangTrialApprox φ lamStar w‖) '' E))
    (hmin : sSup ((fun w ↦ ‖f w - tangTrialApprox φ lamStar w‖) '' E) ≤
      sSup ((fun w ↦ ‖f w - tangTrialApprox φ lam w‖) '' E)) :
    tangFunctional r α z f ≤ sSup ((fun w ↦ ‖f w - tangTrialApprox φ lamStar w‖) '' E) ∧
      sSup ((fun w ↦ ‖f w - tangTrialApprox φ lamStar w‖) '' E) ≤
        sSup ((fun w ↦ ‖f w - tangTrialApprox φ lam w‖) '' E) :=
  ⟨tangFunctional_le_sSup_sub_trialApprox hadm f lamStar hne hbddStar, hmin⟩

/-- Nonnegativity of the relative duality gap `(‖f - φ‖_E - L_{r, α, z}(f)) / L_{r, α, z}(f)`
whenever `0 < L_{r, α, z}(f)`. -/
theorem relativeError_nonneg {n : ℕ} {E : Set ℂ} {φ : Fin n → ℂ → ℂ}
    {r α : Fin (n + 1) → ℝ} {z : Fin (n + 1) → ℂ}
    (hadm : IsAdmissibleTangParams E φ r α z) (f : ℂ → ℂ) (lam : Fin n → ℝ)
    (hne : E.Nonempty)
    (hbdd : BddAbove ((fun w ↦ ‖f w - tangTrialApprox φ lam w‖) '' E))
    (hpos : 0 < tangFunctional r α z f) :
    0 ≤ (sSup ((fun w ↦ ‖f w - tangTrialApprox φ lam w‖) '' E) - tangFunctional r α z f) /
      tangFunctional r α z f := by
  have hle := tangFunctional_le_sSup_sub_trialApprox hadm f lam hne hbdd
  exact div_nonneg (sub_nonneg.mpr hle) hpos.le

end WeakDualityLowerBounds

section ComplementarySlacknessAndDualSystem

/-- Componentwise expansion of `(tangMatrix φ z α)ᵀ.mulVec (Fin.cons h lam)`. -/
theorem transpose_tangMatrix_mulVec_cons_apply {n : ℕ} (φ : Fin n → ℂ → ℂ)
    (z : Fin (n + 1) → ℂ) (α : Fin (n + 1) → ℝ) (h : ℝ) (lam : Fin n → ℝ)
    (j : Fin (n + 1)) :
    ((tangMatrix φ z α)ᵀ.mulVec (Fin.cons h lam)) j =
      h + (Complex.exp (-Complex.I * (α j : ℂ)) * tangTrialApprox φ lam (z j)).re := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [Matrix.transpose_apply, Fin.cons_zero, Fin.cons_succ, tangMatrix_apply,
    Fin.val_zero, ↓reduceDIte, one_mul, Fin.val_succ, Nat.succ_ne_zero,
    Nat.add_sub_cancel, Fin.eta]
  congr 1
  rw [tangTrialApprox_def, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show Complex.exp (-Complex.I * (α j : ℂ)) * ((lam k : ℂ) * φ k (z j)) =
      (lam k : ℂ) * (Complex.exp (-Complex.I * (α j : ℂ)) * φ k (z j)) by ring,
    Complex.re_ofReal_mul, mul_comm]

/-- Pointwise complementary slackness: when `r_j > 0` for all `j` and `L_{r, α, z}(f) = M`
attains a uniform error bound `M` on `E`, every node `z_j` satisfies
`Re(e^{-i α_j} (f(z_j) - φ(z_j))) = M`. -/
theorem tang_complementary_slackness_pointwise {n : ℕ} {E : Set ℂ} {φ : Fin n → ℂ → ℂ}
    {r α : Fin (n + 1) → ℝ} {z : Fin (n + 1) → ℂ}
    (hadm : IsAdmissibleTangParams E φ r α z) (hpos : ∀ j, 0 < r j)
    (f : ℂ → ℂ) (lam : Fin n → ℝ) {M : ℝ}
    (hbound : ∀ w ∈ E, ‖f w - tangTrialApprox φ lam w‖ ≤ M)
    (heq : tangFunctional r α z f = M) (j : Fin (n + 1)) :
    (Complex.exp (-Complex.I * (α j : ℂ)) * (f (z j) - tangTrialApprox φ lam (z j))).re = M := by
  let g : Fin (n + 1) → ℝ := fun i ↦
    (Complex.exp (-Complex.I * (α i : ℂ)) * (f (z i) - tangTrialApprox φ lam (z i))).re
  have hg_le : ∀ i, g i ≤ M :=
    fun i ↦ (re_exp_neg_I_mul_le_norm _ _).trans (hbound (z i) (hadm.2.2.1 i))
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ r i * M - r i * g i :=
    fun i _ ↦ sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hg_le i) (hadm.1 i))
  have hsum : ∑ i : Fin (n + 1), (r i * M - r i * g i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hadm.2.1, one_mul]
    have hL : ∑ i : Fin (n + 1), r i * g i = M := by
      simpa [g, tangFunctional_def] using (tangFunctional_sub_trialApprox_eq hadm f lam).trans heq
    rw [hL, sub_self]
  have hj := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum j (Finset.mem_univ j)
  have hmul : r j * g j = r j * M := by linarith
  exact mul_left_cancel₀ (hpos j).ne' hmul

/-- Dual coefficient recovery system: under complementary slackness with strictly positive
weights `r_j > 0`, `(tangMatrix φ z α)ᵀ.mulVec (Fin.cons M lam) = tangRhs f z α`. -/
theorem tang_transpose_mulVec_eq_rhs {n : ℕ} {E : Set ℂ} {φ : Fin n → ℂ → ℂ}
    {r α : Fin (n + 1) → ℝ} {z : Fin (n + 1) → ℂ}
    (hadm : IsAdmissibleTangParams E φ r α z) (hpos : ∀ j, 0 < r j)
    (f : ℂ → ℂ) (lam : Fin n → ℝ) {M : ℝ}
    (hbound : ∀ w ∈ E, ‖f w - tangTrialApprox φ lam w‖ ≤ M)
    (heq : tangFunctional r α z f = M) :
    (tangMatrix φ z α)ᵀ.mulVec (Fin.cons M lam) = tangRhs f z α := by
  ext j
  rw [transpose_tangMatrix_mulVec_cons_apply,
    ← tang_complementary_slackness_pointwise hadm hpos f lam hbound heq j,
    tangRhs_apply, mul_sub, Complex.sub_re, sub_add_cancel]

/-- Any solution `(h, lam)` to the transposed linear system
`(tangMatrix φ z α)ᵀ.mulVec (Fin.cons h lam) = tangRhs f z α` satisfies
`Re(e^{-i α_j} (f(z_j) - φ(z_j))) = h` at every node `z_j`. -/
theorem tang_dual_residual_re_eq {n : ℕ} (φ : Fin n → ℂ → ℂ) (z : Fin (n + 1) → ℂ)
    (α : Fin (n + 1) → ℝ) (f : ℂ → ℂ) (h : ℝ) (lam : Fin n → ℝ)
    (hdual : (tangMatrix φ z α)ᵀ.mulVec (Fin.cons h lam) = tangRhs f z α)
    (j : Fin (n + 1)) :
    (Complex.exp (-Complex.I * (α j : ℂ)) * (f (z j) - tangTrialApprox φ lam (z j))).re = h := by
  have hj := congrFun hdual j
  rw [transpose_tangMatrix_mulVec_cons_apply, tangRhs_apply] at hj
  rw [mul_sub, Complex.sub_re]
  linarith

/-- If `(r, α, z)` is admissible and `(tangMatrix φ z α)ᵀ.mulVec (Fin.cons h lam) = tangRhs f z α`,
then `tangFunctional r α z f = h`. -/
theorem tangFunctional_eq_of_transpose_mulVec {n : ℕ} {E : Set ℂ} {φ : Fin n → ℂ → ℂ}
    {r α : Fin (n + 1) → ℝ} {z : Fin (n + 1) → ℂ}
    (hadm : IsAdmissibleTangParams E φ r α z) (f : ℂ → ℂ) (h : ℝ) (lam : Fin n → ℝ)
    (hdual : (tangMatrix φ z α)ᵀ.mulVec (Fin.cons h lam) = tangRhs f z α) :
    tangFunctional r α z f = h := by
  rw [← tangFunctional_sub_trialApprox_eq hadm f lam, tangFunctional_def]
  simp only [tang_dual_residual_re_eq φ z α f h lam hdual, ← Finset.sum_mul, hadm.2.1, one_mul]

end ComplementarySlacknessAndDualSystem

section AlgorithmInvariants

/-- Shifting a phase angle `α` by `π` negates `Re(e^{-i α} w)`. -/
theorem tang_phase_flip_sign (α : ℝ) (w : ℂ) :
    (Complex.exp (-Complex.I * ((α + Real.pi : ℝ) : ℂ)) * w).re =
      -(Complex.exp (-Complex.I * (α : ℂ)) * w).re := by
  have hexp : Complex.exp (-Complex.I * ((α + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (-Complex.I * (α : ℂ)) := by
    rw [show (-Complex.I * ((α + Real.pi : ℝ) : ℂ)) =
        -Complex.I * (α : ℂ) + -(Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  rw [hexp, neg_mul, Complex.neg_re]

/-- Updating `α j` to `α j + π` negates the `j`-th entry of `tangRhs f z α`. -/
theorem tangRhs_update_add_pi {n : ℕ} (f : ℂ → ℂ) (z : Fin (n + 1) → ℂ)
    (α : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    tangRhs f z (Function.update α j (α j + Real.pi)) j = -tangRhs f z α j := by
  rw [tangRhs_apply, Function.update_self, tangRhs_apply]
  exact tang_phase_flip_sign (α j) (f (z j))

/-- Updating `α j` to `α j + π` negates the `(k.succ, j)` entry of `tangMatrix φ z α`. -/
theorem tangMatrix_update_add_pi {n : ℕ} (φ : Fin n → ℂ → ℂ) (z : Fin (n + 1) → ℂ)
    (α : Fin (n + 1) → ℝ) (k : Fin n) (j : Fin (n + 1)) :
    tangMatrix φ z (Function.update α j (α j + Real.pi)) k.succ j =
      -tangMatrix φ z α k.succ j := by
  simp only [tangMatrix_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Function.update_self]
  exact tang_phase_flip_sign (α j) _

/-- Exact update identity for `tangFunctional` under the single-point exchange step of
Tang's complex Remez algorithm. -/
theorem tangFunctional_exchange_eq {n : ℕ} (r α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℂ)
    (x : ℂ) (ϑ : ℝ) (d : Fin (n + 1) → ℝ) (ρ : Fin (n + 1)) (hdρ : d ρ ≠ 0)
    (f : ℂ → ℂ) :
    let δ : ℝ := r ρ / d ρ
    let r' : Fin (n + 1) → ℝ := fun j ↦ if j = ρ then δ else r j - δ * d j
    let α' : Fin (n + 1) → ℝ := Function.update α ρ ϑ
    let z' : Fin (n + 1) → ℂ := Function.update z ρ x
    tangFunctional r' α' z' f =
      tangFunctional r α z f +
        δ * ((Complex.exp (-Complex.I * (ϑ : ℂ)) * f x).re -
          dotProduct (tangRhs f z α) d) := by
  intro δ r' α' z'
  rw [tangFunctional_def, tangFunctional_def, dotProduct]
  have hterm : ∀ j : Fin (n + 1),
      r' j * (Complex.exp (-Complex.I * (α' j : ℂ)) * f (z' j)).re =
        (if j = ρ then δ * (Complex.exp (-Complex.I * (ϑ : ℂ)) * f x).re else 0) +
          (r j * (Complex.exp (-Complex.I * (α j : ℂ)) * f (z j)).re -
            δ * (tangRhs f z α j * d j)) := by
    intro j
    by_cases hj : j = ρ
    · rw [hj]
      simp only [r', α', z', ↓reduceIte, Function.update_self, tangRhs_apply]
      dsimp only [δ]
      field_simp [hdρ]
      ring
    · simp only [r', α', z', hj, ↓reduceIte, Function.update_of_ne hj, tangRhs_apply]
      ring
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ ρ]
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  ring

/-- Tang's single-point exchange step preserves admissibility of `(r, α, z)` and increases the
objective functional `tangFunctional r α z f` by the exact step increment. -/
theorem tang_exchange_step_preserves_admissible {n : ℕ} {E : Set ℂ} {φ : Fin n → ℂ → ℂ}
    {r α : Fin (n + 1) → ℝ} {z : Fin (n + 1) → ℂ}
    (hadm : IsAdmissibleTangParams E φ r α z) {x : ℂ} (hx : x ∈ E) (ϑ : ℝ)
    (d : Fin (n + 1) → ℝ)
    (hd : (tangMatrix φ z α).mulVec d =
      Fin.cons 1 (fun k : Fin n ↦ (Complex.exp (-Complex.I * (ϑ : ℂ)) * φ k x).re))
    (ρ : Fin (n + 1)) (hdρ : 0 < d ρ)
    (hmin : ∀ j ≠ ρ, (r ρ / d ρ) * d j ≤ r j) (f : ℂ → ℂ) :
    let δ : ℝ := r ρ / d ρ
    let r' : Fin (n + 1) → ℝ := fun j ↦ if j = ρ then δ else r j - δ * d j
    let α' : Fin (n + 1) → ℝ := Function.update α ρ ϑ
    let z' : Fin (n + 1) → ℂ := Function.update z ρ x
    IsAdmissibleTangParams E φ r' α' z' ∧
      tangFunctional r' α' z' f =
        tangFunctional r α z f +
          δ * ((Complex.exp (-Complex.I * (ϑ : ℂ)) * f x).re -
            dotProduct (tangRhs f z α) d) := by
  intro δ r' α' z'
  refine ⟨⟨?_, ?_, ?_, ?_⟩, tangFunctional_exchange_eq r α z x ϑ d ρ hdρ.ne' f⟩
  · intro j
    by_cases hj : j = ρ
    · simp only [r', hj, ↓reduceIte]
      exact div_nonneg (hadm.1 ρ) hdρ.le
    · simp only [r', hj, ↓reduceIte]
      exact sub_nonneg.mpr (hmin j hj)
  · have hd_sum : ∑ j : Fin (n + 1), d j = 1 := by
      simpa [Matrix.mulVec, dotProduct, tangMatrix_apply] using congrFun hd 0
    have hterm : ∀ j : Fin (n + 1), r' j = (if j = ρ then δ else 0) + (r j - δ * d j) := by
      intro j
      by_cases hj : j = ρ
      · rw [hj]
        simp only [r', ↓reduceIte]
        have hzero : r ρ - δ * d ρ = 0 := by dsimp [δ]; rw [div_mul_cancel₀ _ hdρ.ne', sub_self]
        linarith
      · simp only [r', hj, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq' Finset.univ ρ]
    simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hadm.2.1, hd_sum]
    ring
  · intro j
    by_cases hj : j = ρ <;> simp [z', hj, hx, hadm.2.2.1]
  · intro k
    rw [tangFunctional_exchange_eq r α z x ϑ d ρ hdρ.ne' (φ k), hadm.2.2.2 k, zero_add]
    have hdk : dotProduct (tangRhs (φ k) z α) d =
        (Complex.exp (-Complex.I * (ϑ : ℂ)) * φ k x).re := by
      have hk_eq := congrFun hd k.succ
      rw [Fin.cons_succ] at hk_eq
      rw [← hk_eq, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      simp only [tangRhs_apply, tangMatrix_apply, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.eta]
    rw [hdk, sub_self, mul_zero]

/-- Dual-variable formula for the exchange step objective increment when `(h, lam)` solves
`(tangMatrix φ z α)ᵀ.mulVec (Fin.cons h lam) = tangRhs f z α`. -/
theorem tangFunctional_exchange_of_dual {n : ℕ} (r α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℂ)
    (φ : Fin n → ℂ → ℂ) (x : ℂ) (ϑ : ℝ) (d : Fin (n + 1) → ℝ)
    (hd : (tangMatrix φ z α).mulVec d =
      Fin.cons 1 (fun k : Fin n ↦ (Complex.exp (-Complex.I * (ϑ : ℂ)) * φ k x).re))
    (ρ : Fin (n + 1)) (hdρ : d ρ ≠ 0) (f : ℂ → ℂ) (h : ℝ) (lam : Fin n → ℝ)
    (hdual : (tangMatrix φ z α)ᵀ.mulVec (Fin.cons h lam) = tangRhs f z α) :
    let δ : ℝ := r ρ / d ρ
    let r' : Fin (n + 1) → ℝ := fun j ↦ if j = ρ then δ else r j - δ * d j
    let α' : Fin (n + 1) → ℝ := Function.update α ρ ϑ
    let z' : Fin (n + 1) → ℂ := Function.update z ρ x
    tangFunctional r' α' z' f =
      tangFunctional r α z f +
        δ * ((Complex.exp (-Complex.I * (ϑ : ℂ)) * (f x - tangTrialApprox φ lam x)).re - h) := by
  intro δ r' α' z'
  rw [tangFunctional_exchange_eq r α z x ϑ d ρ hdρ f]
  have hdot : dotProduct (tangRhs f z α) d =
      h + (Complex.exp (-Complex.I * (ϑ : ℂ)) * tangTrialApprox φ lam x).re := by
    rw [← hdual, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hd,
      dotProduct, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_one, tangTrialApprox_def, Finset.mul_sum,
      Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm, Complex.re_ofReal_mul]
  have hre : (Complex.exp (-Complex.I * (ϑ : ℂ)) * (f x - tangTrialApprox φ lam x)).re =
      (Complex.exp (-Complex.I * (ϑ : ℂ)) * f x).re -
        (Complex.exp (-Complex.I * (ϑ : ℂ)) * tangTrialApprox φ lam x).re := by
    rw [mul_sub, Complex.sub_re]
  rw [hdot, hre]
  dsimp only [δ]
  ring

/-- Strict increase of `tangFunctional` when `0 < r ρ`, `0 < d ρ`, and the new node/phase `(x, ϑ)`
strictly violates the dual bound. -/
theorem tangFunctional_exchange_strict_lt {n : ℕ} (r α : Fin (n + 1) → ℝ) (z : Fin (n + 1) → ℂ)
    (x : ℂ) (ϑ : ℝ) (d : Fin (n + 1) → ℝ) (ρ : Fin (n + 1)) (hrρ : 0 < r ρ) (hdρ : 0 < d ρ)
    (f : ℂ → ℂ)
    (hinc : dotProduct (tangRhs f z α) d < (Complex.exp (-Complex.I * (ϑ : ℂ)) * f x).re) :
    let δ : ℝ := r ρ / d ρ
    let r' : Fin (n + 1) → ℝ := fun j ↦ if j = ρ then δ else r j - δ * d j
    let α' : Fin (n + 1) → ℝ := Function.update α ρ ϑ
    let z' : Fin (n + 1) → ℂ := Function.update z ρ x
    tangFunctional r α z f < tangFunctional r' α' z' f := by
  intro δ r' α' z'
  rw [tangFunctional_exchange_eq r α z x ϑ d ρ hdρ.ne' f]
  linarith [mul_pos (div_pos hrρ hdρ) (sub_pos.mpr hinc)]

end AlgorithmInvariants

section ConjugationSymmetryAndNonVacuity

/-- Conjugation symmetry reduction: if `E : Set ℂ` is compact, conjugation-invariant, and
contains at least `n` distinct points, then `chebyshevPoly E n` is the embedding of a monic real
polynomial of degree `n`. -/
theorem chebyshevPoly_has_real_coeffs_of_conj_inv {E : Set ℂ} (hE : IsCompact E)
    (hconj : ∀ z ∈ E, star z ∈ E) {n : ℕ}
    (hsupp : ∃ z : Fin n → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = n ∧ q.map (algebraMap ℝ ℂ) = chebyshevPoly E n :=
  Polynomial.complexWeightedChebyshev_real_coeffs_of_conj_inv hE hconj hsupp

/-- Coefficientwise conjugation symmetry: every coefficient of `chebyshevPoly E n` is real on a
compact conjugation-invariant set `E` with at least `n` distinct points. -/
theorem coeff_chebyshevPoly_im_eq_zero_of_conj_inv {E : Set ℂ} (hE : IsCompact E)
    (hconj : ∀ z ∈ E, star z ∈ E) {n : ℕ}
    (hsupp : ∃ z : Fin n → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E) (j : ℕ) :
    (chebyshevPoly E n).coeff j = ((chebyshevPoly E n).coeff j).re :=
  Polynomial.coeff_complexWeightedChebyshev_im_eq_zero_of_conj_inv hE hconj hsupp j

/-- On a compact conjugation-invariant set `E` with at least `n` distinct points, any admissible
Tang parameters for the real monomial basis `φ_k(w) = w^k` yield a lower bound for
`chebyshevNorm E n`. -/
theorem tangFunctional_pow_le_chebyshevNorm_of_conj_inv {E : Set ℂ} (hE : IsCompact E)
    (hconj : ∀ z ∈ E, star z ∈ E) {n : ℕ}
    (hsupp : ∃ z : Fin n → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E)
    {r α : Fin (n + 1) → ℝ} {z : Fin (n + 1) → ℂ}
    (hadm : IsAdmissibleTangParams E (fun k : Fin n ↦ fun w : ℂ ↦ w ^ (k : ℕ)) r α z) :
    tangFunctional r α z (fun w ↦ w ^ n) ≤ chebyshevNorm E n := by
  obtain ⟨q, hq_mon, hq_deg, hq_map⟩ :=
    chebyshevPoly_has_real_coeffs_of_conj_inv hE hconj hsupp
  let lam : Fin n → ℝ := fun k ↦ -q.coeff k
  refine tangFunctional_le_supNorm_sub_trialApprox hadm (fun w ↦ w ^ n) lam fun w hw ↦ ?_
  have heval : w ^ n - tangTrialApprox (fun k : Fin n ↦ fun u : ℂ ↦ u ^ (k : ℕ)) lam w =
      (chebyshevPoly E n).eval w := by
    have hdeg_lt : (q.map (algebraMap ℝ ℂ)).natDegree < n + 1 := by
      rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)), hq_deg]
      exact Nat.lt_succ_self n
    rw [← hq_map, Polynomial.eval_eq_sum_range' hdeg_lt, Finset.sum_range_succ]
    simp only [Polynomial.coeff_map, Complex.coe_algebraMap, ← Fin.sum_univ_eq_sum_range,
      tangTrialApprox_def, lam, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib,
      sub_neg_eq_add]
    rw [← hq_deg, hq_mon.coeff_natDegree, Complex.ofReal_one, one_mul, add_comm]
  rw [heval]
  have hsup : |(1 : ℝ)| * ‖(chebyshevPoly E n).eval w‖ ≤ chebyshevNorm E n := by
    rw [chebyshevNorm_def, ← Polynomial.complexWeightedSupNorm_complexWeightedChebyshev
      hE continuousOn_const n, ← chebyshevPoly_def]
    exact Polynomial.le_complexWeightedSupNorm_of_continuousOn hE continuousOn_const
      (chebyshevPoly E n) hw
  simpa using hsup

/-- Unconditional non-vacuity witness: explicit admissible parameters `(r, α, z)` on the
non-degenerate two-point set `E = {-1, 1} ⊂ ℂ` for `n = 1`, `φ 0 = fun _ ↦ 1`, and `f = id`. -/
theorem tangRemez_nonvacuity_witness :
    let E : Set ℂ := {(-1 : ℂ), 1}
    let φ : Fin 1 → ℂ → ℂ := fun _ _ ↦ 1
    let r : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let α : Fin 2 → ℝ := ![Real.pi, 0]
    let z : Fin 2 → ℂ := ![(-1 : ℂ), 1]
    Function.Injective z ∧ (∀ j, 0 < r j) ∧ IsAdmissibleTangParams E φ r α z ∧
      tangFunctional r α z id = 1 := by
  intro E φ r α z
  have hexp_pi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢ <;> norm_num at hij
  · intro j; fin_cases j <;> norm_num [r]
  · intro j; fin_cases j <;> norm_num [r]
  · rw [Fin.sum_univ_two]; norm_num [r]
  · intro j; fin_cases j <;> simp [E, z]
  · intro k; fin_cases k
    rw [tangFunctional_def, Fin.sum_univ_two]
    simp only [r, α, z, φ, Matrix.cons_val_zero, Matrix.cons_val_one, hexp_pi,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.neg_re, Complex.one_re]
    norm_num
  · rw [tangFunctional_def, Fin.sum_univ_two]
    simp only [r, α, z, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, hexp_pi,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    norm_num

end ConjugationSymmetryAndNonVacuity

end Papers.arxiv_2405_05067
