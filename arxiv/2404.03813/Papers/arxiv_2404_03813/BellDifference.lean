module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Vishnu Iyer, William
   Kretschmer, Daniel Liang, "Agnostic Tomography of Stabilizer Product States",
   arXiv:2404.03813, https://arxiv.org/abs/2404.03813, DOI:
   https://doi.org/10.22331/q-2026-03-13-2027. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Papers.arxiv_2404_03813.Stabilizer
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev

/-!
# Bell Difference Sampling for Pure and Mixed States

This module formalizes Section 2.2, Lemmas 3.1 and 3.2, and Appendix A.2–A.3 (Lemmas A.1, A.2,
and A.3) of Grewal–Iyer–Kretschmer–Liang (`arXiv:2404.03813`):

* Characteristic weights `p_ρ(x) = tr(W_x ρ)^2 / 2^n` and pure-state Weyl distribution `p_ψ`.
* Pure-state Bell difference distribution `q_ψ(x) = ∑_y p_ψ(y) p_ψ(x + y)`
  (`eq:q_psi_as_convolution`).
* 4-copy tensor powers `tensorPow4` and the projective Bell difference measurement
  `Π_x = 4^{-n} ∑_a (-1)^{[x, a]} W_a^{⊗ 4}` (`bellDiffPOVM`), yielding `q_ρ(x) = tr(Π_x ρ^{⊗ 4})`.
* Agreement `q_{|ψ⟩⟨ψ|} = q_ψ` on pure states.
* Lemma 3.1 (`fact:q-psi-trivial-upper`), Lemma 3.2 (`lem:fidelity_q`),
  Lemma A.1 (`fact:sum-of-p-mixed`), Lemma A.2 (`fact:q-pho-trivial-upper-mixed`), and
  Lemma A.3 (`lem:fidelity_q_mixed`).

## Main definitions

* `Papers.arxiv_2404_03813.pauliDistMixed`
* `Papers.arxiv_2404_03813.pauliDistPure`
* `Papers.arxiv_2404_03813.bellDiffDistPure`
* `Papers.arxiv_2404_03813.tensorPow4`
* `Papers.arxiv_2404_03813.bellDiffProj`
* `Papers.arxiv_2404_03813.bellDiffPOVM`
* `Papers.arxiv_2404_03813.bellDiffDistMixed`

## Main results

* `Papers.arxiv_2404_03813.bellDiffDistMixed_pureState`
* `Papers.arxiv_2404_03813.bellDiffDistPure_le_inv_two_pow` (Lemma 3.1)
* `Papers.arxiv_2404_03813.sum_bellDiffDistPure_stab_ge` (Lemma 3.2)
* `Papers.arxiv_2404_03813.sum_pauliDistMixed_eq_purity` (Lemma A.1)
* `Papers.arxiv_2404_03813.bellDiffDistMixed_le_purity_div` (Lemma A.2)
* `Papers.arxiv_2404_03813.sum_bellDiffDistMixed_stab_ge` (Lemma A.3)

## References

* S. Grewal, V. Iyer, W. Kretschmer, D. Liang, *Agnostic Tomography of Stabilizer Product States*,
  `arXiv:2404.03813`, DOI `10.22331/q-2026-03-13-2027`, Sections 2.2, 3.1, and Appendix A.
-/

public section

namespace Papers.arxiv_2404_03813

open Finset BigOperators Matrix
open Cslib.Quantum Cslib.BitString
open scoped ComplexOrder Kronecker

/-! ### Characteristic weights `p_ρ` and Lemma A.1 -/

/-- Characteristic weight `p_ρ(x) = tr(W_x ρ)^2 / 2^n` (`main.tex:452`, `main.tex:908`). -/
noncomputable def pauliDistMixed {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : WeylIndex n) : ℝ :=
  ((weylOp x * ρ).trace.re) ^ 2 / (2 : ℝ) ^ n

lemma pauliDistMixed_nonneg {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : WeylIndex n) :
    0 ≤ pauliDistMixed ρ x := by
  dsimp only [pauliDistMixed]
  positivity

/-- **Lemma A.1 (`fact:sum-of-p-mixed`, `main.tex:915-918`)**:
For any mixed state `ρ` (indeed any Hermitian matrix), `tr(ρ^2) = ∑_{x ∈ 𝔽₂^{2n}} p_ρ(x)`. -/
theorem sum_pauliDistMixed_eq_purity {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    ((ρ * ρ).trace).re = ∑ x : WeylIndex n, pauliDistMixed ρ x := by
  have h := congrArg Complex.re (trace_mul_self_eq_sum_trace_weylOp_sq ρ)
  have h2re : (((2 : ℂ) ^ n)⁻¹ : ℂ) = (((2 : ℝ) ^ n)⁻¹ : ℝ) := by push_cast; rfl
  rw [h2re, Complex.re_ofReal_mul, Complex.re_sum] at h
  have hterm : ∀ x : WeylIndex n,
      ((weylOp x * ρ).trace ^ 2).re = ((weylOp x * ρ).trace.re) ^ 2 := fun x => by
    rw [sq, sq, Complex.mul_re, trace_weylOp_mul_hermitian_im x hρ.posSemidef.isHermitian]
    ring
  simp_rw [hterm] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only [pauliDistMixed]
  ring

/-- For any density matrix `ρ` and Weyl operator `W_x`, `|tr(W_x ρ)| ≤ 1`. -/
lemma abs_trace_weylOp_mul_le_one {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) (x : WeylIndex n) :
    |(weylOp x * ρ).trace.re| ≤ 1 := by
  have hpsd_plus : (1 + weylOp x).PosSemidef := by
    have hsq : 1 + weylOp x = (2 : ℝ)⁻¹ • ((1 + weylOp x)ᴴ * (1 + weylOp x)) := by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, (weylOp_isHermitian x).eq,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, weylOp_mul_self]
      ext u v
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Complex.real_smul]
      push_cast
      ring
    rw [hsq]
    exact (Matrix.posSemidef_conjTranspose_mul_self (1 + weylOp x)).smul (by positivity)
  have hpsd_minus : (1 - weylOp x).PosSemidef := by
    have hsq : 1 - weylOp x = (2 : ℝ)⁻¹ • ((1 - weylOp x)ᴴ * (1 - weylOp x)) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (weylOp_isHermitian x).eq,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
        Matrix.mul_one, weylOp_mul_self]
      ext u v
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Complex.real_smul]
      push_cast
      ring
    rw [hsq]
    exact (Matrix.posSemidef_conjTranspose_mul_self (1 - weylOp x)).smul (by positivity)
  have hge : 0 ≤ ((1 + weylOp x) * ρ).trace.re :=
    (Complex.nonneg_iff.mp (hpsd_plus.trace_mul_nonneg hρ.posSemidef)).1
  have hle : 0 ≤ ((1 - weylOp x) * ρ).trace.re :=
    (Complex.nonneg_iff.mp (hpsd_minus.trace_mul_nonneg hρ.posSemidef)).1
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, Complex.add_re, hρ.trace_eq_one,
    Complex.one_re] at hge
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hρ.trace_eq_one,
    Complex.one_re] at hle
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma pauliDistMixed_le_inv_two_pow {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) (x : WeylIndex n) :
    pauliDistMixed ρ x ≤ 1 / (2 : ℝ) ^ n := by
  dsimp only [pauliDistMixed]
  have habs := abs_trace_weylOp_mul_le_one hρ x
  have hsq : ((weylOp x * ρ).trace.re) ^ 2 ≤ 1 := by nlinarith [abs_le.mp habs]
  exact div_le_div_of_nonneg_right hsq (by positivity)

/-- Every density matrix has purity at most `1`: `tr(ρ^2) ≤ 1`. -/
lemma trace_mul_self_le_one {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ((ρ * ρ).trace).re ≤ 1 := by
  classical
  have h1sub_psd : (1 - ρ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_one).sub hρ.posSemidef.isHermitian, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · let vE : EuclideanSpace ℂ ι := WithLp.toLp 2 v
      have hv_pos : 0 < ‖vE‖ := norm_pos_iff.mpr fun h0 =>
        hv (by simpa [vE] using congrArg WithLp.ofLp h0)
      let u : EuclideanSpace ℂ ι := ((‖vE‖⁻¹ : ℝ) : ℂ) • vE
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
      let P : Matrix ι ι ℂ := pureState u
      have hP_herm : P.IsHermitian := (posSemidef_pureState u).isHermitian
      have hP_sq : P * P = P := by
        ext i k
        simp only [P, Matrix.mul_apply, pureState_apply]
        have hsum : ∑ j : ι, u.ofLp i * star (u.ofLp j) * (u.ofLp j * star (u.ofLp k)) =
            u.ofLp i * star (u.ofLp k) * ∑ j : ι, star (u.ofLp j) * u.ofLp j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsum]
        have h1 : ∑ j : ι, star (u.ofLp j) * u.ofLp j = 1 := by
          have := dotProduct_star_eq_inner u u
          rw [inner_self_eq_norm_sq_to_K, hu_norm] at this
          simpa [dotProduct, Pi.star_apply] using this
        rw [h1, mul_one]
      have h1P_psd : (1 - P).PosSemidef := by
        have hfac : 1 - P = (1 - P)ᴴ * (1 - P) := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm.eq,
            Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
            Matrix.mul_one, hP_sq]
          abel
        rw [hfac]
        exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
      have htr_nn : 0 ≤ ((1 - P) * ρ).trace.re :=
        (Complex.nonneg_iff.mp (h1P_psd.trace_mul_nonneg hρ.posSemidef)).1
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hρ.trace_eq_one,
        Complex.one_re, trace_pureState_mul] at htr_nn
      have hu_eq : u.ofLp = ((‖vE‖⁻¹ : ℝ) : ℂ) • v := rfl
      have hquad : star u.ofLp ⬝ᵥ (ρ *ᵥ u.ofLp) =
          (((‖vE‖ ^ 2)⁻¹ : ℝ) : ℂ) * (star v ⬝ᵥ (ρ *ᵥ v)) := by
        rw [hu_eq, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
          Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
        push_cast
        ring
      have hquad_re : (star u.ofLp ⬝ᵥ (ρ *ᵥ u.ofLp)).re =
          (‖vE‖ ^ 2)⁻¹ * (star v ⬝ᵥ (ρ *ᵥ v)).re := by
        rw [hquad, Complex.re_ofReal_mul]
      rw [hquad_re] at htr_nn
      have hle_re : (star v ⬝ᵥ (ρ *ᵥ v)).re ≤ ‖vE‖ ^ 2 := by
        have hinv_pos : 0 < (‖vE‖ ^ 2)⁻¹ := by positivity
        have h1 : (‖vE‖ ^ 2)⁻¹ * (star v ⬝ᵥ (ρ *ᵥ v)).re ≤ 1 := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖vE‖)
        rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hv_pos.ne'), one_mul, mul_one] at h2
      have hv_sq : star v ⬝ᵥ v = ((‖vE‖ ^ 2 : ℝ) : ℂ) := by
        have := dotProduct_star_eq_inner vE vE
        rw [inner_self_eq_norm_sq_to_K] at this
        simpa [vE] using this
      have hρ_im : (star v ⬝ᵥ (ρ *ᵥ v)).im = 0 :=
        (Complex.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg v)).2.symm
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.nonneg_iff]
      refine ⟨?_, ?_⟩
      · rw [Complex.sub_re, hv_sq, Complex.ofReal_re]
        linarith
      · rw [Complex.sub_im, hv_sq, Complex.ofReal_im, hρ_im, sub_self]
  have htr_nn : 0 ≤ ((1 - ρ) * ρ).trace.re :=
    (Complex.nonneg_iff.mp (h1sub_psd.trace_mul_nonneg hρ.posSemidef)).1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hρ.trace_eq_one,
    Complex.one_re] at htr_nn
  linarith

/-! ### Pure-state Weyl distribution `p_ψ` and Bell difference convolution `q_ψ` -/

/-- The pure-state Weyl distribution `p_ψ(x) = ⟨ψ|W_x|ψ⟩^2 / 2^n` (`main.tex:452`). -/
noncomputable def pauliDistPure {n : ℕ}
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) (hψ : ‖ψ‖ = 1) : PMF (WeylIndex n) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (pauliDistMixed (pureState ψ) x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => pauliDistMixed_nonneg (pureState ψ) x,
      ← sum_pauliDistMixed_eq_purity (isDensityMatrix_pureState hψ),
      trace_pureState_mul_pureState_re, inner_self_eq_norm_sq_to_K]
    simp [hψ]

lemma pauliDistPure_apply_toReal {n : ℕ}
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) (hψ : ‖ψ‖ = 1) (x : WeylIndex n) :
    (pauliDistPure ψ hψ x).toReal = pauliDistMixed (pureState ψ) x := by
  simp [pauliDistPure, ENNReal.toReal_ofReal (pauliDistMixed_nonneg (pureState ψ) x)]

/-- The pure-state Bell difference sampling distribution as the convolution of `p_ψ` with itself
(`eq:q_psi_as_convolution`, `main.tex:456`): `q_ψ(x) = ∑_y p_ψ(y) p_ψ(x + y)`. -/
noncomputable def bellDiffDistPure {n : ℕ}
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) (hψ : ‖ψ‖ = 1) : PMF (WeylIndex n) :=
  PMF.ofFintype (fun x => ENNReal.ofReal
    (∑ y : WeylIndex n,
      pauliDistMixed (pureState ψ) y * pauliDistMixed (pureState ψ) (x + y))) <| by
    have hnn : ∀ x : WeylIndex n,
        0 ≤ ∑ y : WeylIndex n,
          pauliDistMixed (pureState ψ) y * pauliDistMixed (pureState ψ) (x + y) := fun x =>
      Finset.sum_nonneg fun y _ =>
        mul_nonneg (pauliDistMixed_nonneg _ y) (pauliDistMixed_nonneg _ (x + y))
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => hnn x]
    have hsum1 : ∑ y : WeylIndex n, pauliDistMixed (pureState ψ) y = 1 := by
      rw [← sum_pauliDistMixed_eq_purity (isDensityMatrix_pureState hψ),
        trace_pureState_mul_pureState_re, inner_self_eq_norm_sq_to_K]
      simp [hψ]
    have htot : ∑ x : WeylIndex n, ∑ y : WeylIndex n,
        pauliDistMixed (pureState ψ) y * pauliDistMixed (pureState ψ) (x + y) = 1 := by
      rw [Finset.sum_comm]
      have hinner : ∀ y : WeylIndex n,
          ∑ x : WeylIndex n, pauliDistMixed (pureState ψ) (x + y) = 1 := fun y => by
        rw [← hsum1]
        refine Finset.sum_bij (fun x _ => x + y) (fun _ _ => Finset.mem_univ _) ?_ ?_
          (fun _ _ => rfl)
        · intro x₁ _ x₂ _ hEq
          calc x₁ = x₁ + y + y := (weylIndex_add_cancel_right x₁ y).symm
            _ = x₂ + y + y := by rw [hEq]
            _ = x₂ := weylIndex_add_cancel_right x₂ y
        · intro z _
          exact ⟨z + y, Finset.mem_univ _, weylIndex_add_cancel_right z y⟩
      simp_rw [← Finset.mul_sum, hinner, mul_one]
      exact hsum1
    rw [htot, ENNReal.ofReal_one]

lemma bellDiffDistPure_apply_toReal {n : ℕ}
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) (hψ : ‖ψ‖ = 1) (x : WeylIndex n) :
    (bellDiffDistPure ψ hψ x).toReal =
      ∑ y : WeylIndex n, pauliDistMixed (pureState ψ) y * pauliDistMixed (pureState ψ) (x + y) := by
  have hnn : 0 ≤ ∑ y : WeylIndex n,
      pauliDistMixed (pureState ψ) y * pauliDistMixed (pureState ψ) (x + y) :=
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (pauliDistMixed_nonneg _ y) (pauliDistMixed_nonneg _ (x + y))
  simp [bellDiffDistPure, ENNReal.toReal_ofReal hnn]

/-! ### Lemma 3.1 and Lemma 3.2 (pure-state Bell difference bounds) -/

/-- **Lemma 3.1 (`fact:q-psi-trivial-upper`, `main.tex:623-633`)**:
For every `n`-qubit pure state `|ψ⟩` and `x ∈ 𝒫_n`, `q_ψ(x) ≤ 1 / 2^n`. -/
theorem bellDiffDistPure_le_inv_two_pow {n : ℕ}
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) (hψ : ‖ψ‖ = 1) (x : WeylIndex n) :
    (bellDiffDistPure ψ hψ x).toReal ≤ 1 / (2 : ℝ) ^ n := by
  rw [bellDiffDistPure_apply_toReal]
  have hsum1 : ∑ y : WeylIndex n, pauliDistMixed (pureState ψ) y = 1 := by
    rw [← sum_pauliDistMixed_eq_purity (isDensityMatrix_pureState hψ),
      trace_pureState_mul_pureState_re, inner_self_eq_norm_sq_to_K]
    simp [hψ]
  calc ∑ y : WeylIndex n, pauliDistMixed (pureState ψ) y * pauliDistMixed (pureState ψ) (x + y)
      ≤ ∑ y : WeylIndex n, pauliDistMixed (pureState ψ) y * (1 / (2 : ℝ) ^ n) := by
        refine Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left
            (pauliDistMixed_le_inv_two_pow (isDensityMatrix_pureState hψ) (x + y))
            (pauliDistMixed_nonneg _ y)
    _ = (∑ y : WeylIndex n, pauliDistMixed (pureState ψ) y) * (1 / (2 : ℝ) ^ n) := by
        rw [← Finset.sum_mul]
    _ = 1 / (2 : ℝ) ^ n := by rw [hsum1, one_mul]

/-- Auxiliary bound (Grewal–Iyer–Kretschmer–Liang 2023, Lemma 5.2, proved inline):
`∑_{x ∈ Stab_±(|φ⟩)} p_ψ(x) ≥ |⟨φ|ψ⟩|^4` for any stabilizer state `|φ⟩`. -/
lemma sum_pauliDistPure_stab_ge {n : ℕ}
    {ψ φ : EuclideanSpace ℂ (Fin n → Bool)} (hφ : IsStabilizerState φ) :
    (‖inner ℂ φ ψ‖ ^ 2) ^ 2 ≤ ∑ x ∈ unsignedStabGroup φ, pauliDistMixed (pureState ψ) x := by
  let S := unsignedStabGroup φ
  have hfid_eq : ‖inner ℂ φ ψ‖ ^ 2 =
      ((2 : ℝ) ^ n)⁻¹ * ∑ x ∈ S,
        (weylOp x * pureState φ).trace.re * (weylOp x * pureState ψ).trace.re := by
    have htr := congrArg (fun M => (M * pureState ψ).trace) (pureState_eq_avg_signed_stab hφ)
    rw [trace_pureState_mul_pureState, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      Matrix.sum_mul, Matrix.trace_sum] at htr
    simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at htr
    have hre := congrArg Complex.re htr
    have h2re : (((2 : ℂ) ^ n)⁻¹ : ℂ) = (((2 : ℝ) ^ n)⁻¹ : ℝ) := by push_cast; rfl
    rw [Complex.ofReal_re, h2re, Complex.re_ofReal_mul, Complex.re_sum] at hre
    rw [hre]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.mul_re, trace_weylOp_mul_pureState_im x φ, trace_weylOp_mul_pureState_im x ψ]
    ring
  have hle_abs : (2 : ℝ) ^ n * (‖inner ℂ φ ψ‖ ^ 2) ≤
      ∑ x ∈ S, |(weylOp x * pureState ψ).trace.re| := by
    have hmul : (2 : ℝ) ^ n * (‖inner ℂ φ ψ‖ ^ 2) =
        ∑ x ∈ S, (weylOp x * pureState φ).trace.re * (weylOp x * pureState ψ).trace.re := by
      rw [hfid_eq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [hmul]
    refine Finset.sum_le_sum fun x hx => ?_
    rcases trace_weylOp_mul_pureState_mem_pm_one hφ.1 hx with h | h
    · rw [h, Complex.one_re, one_mul]; exact le_abs_self _
    · rw [h, Complex.neg_re, Complex.one_re, neg_one_mul]; exact neg_le_abs _
  have hcs : (∑ x ∈ S, |(weylOp x * pureState ψ).trace.re|) ^ 2 ≤
      (#S : ℝ) * ∑ x ∈ S, ((weylOp x * pureState ψ).trace.re) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := S)
      (f := fun x => |(weylOp x * pureState ψ).trace.re|)
    simpa [sq_abs] using h
  have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ n * (‖inner ℂ φ ψ‖ ^ 2) := by positivity
  have hsq : ((2 : ℝ) ^ n * (‖inner ℂ φ ψ‖ ^ 2)) ^ 2 ≤
      (2 : ℝ) ^ n * ∑ x ∈ S, ((weylOp x * pureState ψ).trace.re) ^ 2 := by
    have h1 := pow_le_pow_left₀ h2nn hle_abs 2
    have hcard : (#S : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hφ.2
    rw [hcard] at hcs
    exact h1.trans hcs
  have hsum_eq : ∑ x ∈ S, pauliDistMixed (pureState ψ) x =
      (∑ x ∈ S, ((weylOp x * pureState ψ).trace.re) ^ 2) / (2 : ℝ) ^ n := by
    simp only [pauliDistMixed, Finset.sum_div]
  rw [hsum_eq, le_div_iff₀ (by positivity)]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  nlinarith [hsq, h2pos]

/-- **Lemma 3.2 (`lem:fidelity_q`, `main.tex:637-661`)**:
If `|ψ⟩` has fidelity `τ = |⟨φ|ψ⟩|^2` with a stabilizer state `|φ⟩`, then
`∑_{x ∈ Stab_±(|φ⟩)} q_ψ(x) ≥ τ^4`. -/
theorem sum_bellDiffDistPure_stab_ge {n : ℕ}
    {ψ φ : EuclideanSpace ℂ (Fin n → Bool)} (hψ : ‖ψ‖ = 1) (hφ : IsStabilizerState φ) :
    (‖inner ℂ φ ψ‖ ^ 2) ^ 4 ≤
      ∑ x ∈ unsignedStabGroup φ, (bellDiffDistPure ψ hψ x).toReal := by
  let S := unsignedStabGroup φ
  have hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S :=
    fun _ hx _ hy => unsignedStabGroup_add_mem hφ.1 hx hy
  have hsub :
      (∑ x ∈ S, pauliDistMixed (pureState ψ) x) ^ 2 ≤
      ∑ x ∈ S, (bellDiffDistPure ψ hψ x).toReal := by
    have hsq_eq : (∑ x ∈ S, pauliDistMixed (pureState ψ) x) ^ 2 =
        ∑ x ∈ S, ∑ y ∈ S,
          pauliDistMixed (pureState ψ) y * pauliDistMixed (pureState ψ) (x + y) := by
      rw [sq, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun x _ => x + y) (fun x hx => hS_add x hx y hy) ?_ ?_ ?_
      · intro x₁ _ x₂ _ hEq
        calc x₁ = x₁ + y + y := (weylIndex_add_cancel_right x₁ y).symm
          _ = x₂ + y + y := by rw [hEq]
          _ = x₂ := weylIndex_add_cancel_right x₂ y
      · intro z hz
        exact ⟨z + y, hS_add z hz y hy, weylIndex_add_cancel_right z y⟩
      · intro x _
        rw [weylIndex_add_cancel_right, mul_comm]
    rw [hsq_eq]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [bellDiffDistPure_apply_toReal]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun y _ _ =>
      mul_nonneg (pauliDistMixed_nonneg _ y) (pauliDistMixed_nonneg _ (x + y))
  have h52 := sum_pauliDistPure_stab_ge (ψ := ψ) hφ
  have h4 : (‖inner ℂ φ ψ‖ ^ 2) ^ 4 ≤ (∑ x ∈ S, pauliDistMixed (pureState ψ) x) ^ 2 := by
    have hnn : 0 ≤ (‖inner ℂ φ ψ‖ ^ 2) ^ 2 := sq_nonneg _
    have := pow_le_pow_left₀ hnn h52 2
    simpa [← pow_mul] using this
  exact h4.trans hsub

/-! ### 4-copy tensor power and projective Bell difference POVM (`main.tex:901-909`) -/

/-- The 4-fold tensor power `A^{⊗ 4}` on `(Fin 4 → Fin n → Bool)`. -/
def tensorPow4 {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin 4 → Fin n → Bool) (Fin 4 → Fin n → Bool) ℂ :=
  fun u v => ∏ k : Fin 4, A (u k) (v k)

lemma tensorPow4_apply {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (u v : Fin 4 → Fin n → Bool) :
    tensorPow4 A u v = ∏ k : Fin 4, A (u k) (v k) := by rfl

lemma tensorPow4_one {n : ℕ} :
    tensorPow4 (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = 1 := by
  ext u v
  simp only [tensorPow4_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]
    have hex : ∃ k : Fin 4, u k ≠ v k := by
      by_contra hall; push Not at hall; exact huv (funext hall)
    obtain ⟨k, hk⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

lemma tensorPow4_mul {n : ℕ} (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    tensorPow4 A * tensorPow4 B = tensorPow4 (A * B) := by
  ext u v
  simp only [Matrix.mul_apply, tensorPow4_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k w => A (u k) w * B w (v k))).symm

lemma tensorPow4_conjTranspose {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (tensorPow4 A)ᴴ = tensorPow4 Aᴴ := by
  ext u v
  simp only [Matrix.conjTranspose_apply, tensorPow4_apply, star_prod]

lemma tensorPow4_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    tensorPow4 (c • A) = c ^ 4 • tensorPow4 A := by
  ext u v
  simp [tensorPow4_apply, Finset.prod_mul_distrib]

lemma trace_tensorPow4 {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (tensorPow4 A).trace = A.trace ^ 4 := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorPow4_apply]
  rw [← Fintype.prod_sum (fun (_ : Fin 4) (u : Fin n → Bool) => A u u)]
  simp

lemma posSemidef_tensorPow4 {n : ℕ} {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hA : A.PosSemidef) : (tensorPow4 A).PosSemidef := by
  let e : (Fin 4 → Fin n → Bool) →
      ((Fin n → Bool) × (Fin n → Bool)) × ((Fin n → Bool) × (Fin n → Bool)) :=
    fun u => ((u 0, u 1), (u 2, u 3))
  have hsub : tensorPow4 A = ((A ⊗ₖ A) ⊗ₖ (A ⊗ₖ A)).submatrix e e := by
    ext u v
    simp only [tensorPow4_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e,
      Fin.prod_univ_four]
    ring
  rw [hsub]
  exact ((hA.kronecker hA).kronecker (hA.kronecker hA)).submatrix e

lemma isDensityMatrix_tensorPow4 {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (tensorPow4 ρ) :=
  ⟨posSemidef_tensorPow4 hρ.posSemidef, by rw [trace_tensorPow4, hρ.trace_eq_one, one_pow]⟩

lemma tensorPow4_weylOp_mul {n : ℕ} (a b : WeylIndex n) :
    tensorPow4 (weylOp a) * tensorPow4 (weylOp b) = tensorPow4 (weylOp (a + b)) := by
  rw [tensorPow4_mul]
  obtain ⟨α, hα, hmul⟩ := weylOp_mul_eq_phase_mul a b
  rw [hmul, tensorPow4_smul, hα, one_smul]

/-- Symplectic Fourier orthogonality over all of `𝔽₂^{2n}`. -/
private lemma sum_signVal_symplecticInner_univ {n : ℕ} (z : WeylIndex n) :
    ∑ a : WeylIndex n, (signVal (symplecticInner z a) : ℂ) =
      if z = 0 then (4 : ℂ) ^ n else 0 := by
  rw [← Complex.ofReal_sum, sum_signVal_symplecticInner z]
  split_ifs <;> simp

/-- The Bell difference measurement projector (`main.tex:905`, Gross–Nezami–Walter Eq. 3.7):
`Π_x = 4^{-n} ∑_{a ∈ 𝔽₂^{2n}} (-1)^{[x, a]} W_a^{⊗ 4}`. -/
noncomputable def bellDiffProj {n : ℕ} (x : WeylIndex n) :
    Matrix (Fin 4 → Fin n → Bool) (Fin 4 → Fin n → Bool) ℂ :=
  ((4 : ℂ) ^ n)⁻¹ • ∑ a : WeylIndex n,
    (signVal (symplecticInner x a) : ℂ) • tensorPow4 (weylOp a)

lemma bellDiffProj_isHermitian {n : ℕ} (x : WeylIndex n) :
    (bellDiffProj x).IsHermitian := by
  dsimp only [Matrix.IsHermitian, bellDiffProj]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have h4 : star (((4 : ℂ) ^ n)⁻¹) = ((4 : ℂ) ^ n)⁻¹ := by
    rw [star_inv₀, star_pow, show star (4 : ℂ) = 4 by simp]
  rw [h4]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.conjTranspose_smul, tensorPow4_conjTranspose, (weylOp_isHermitian a).eq,
    Complex.star_def, Complex.conj_ofReal]

lemma bellDiffProj_mul {n : ℕ} (x y : WeylIndex n) :
    bellDiffProj x * bellDiffProj y = if x = y then bellDiffProj x else 0 := by
  dsimp only [bellDiffProj]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, tensorPow4_weylOp_mul]
  have hreidx : ∀ a : WeylIndex n,
      ∑ b : WeylIndex n,
        ((signVal (symplecticInner x a) : ℂ) * (signVal (symplecticInner y b) : ℂ)) •
          tensorPow4 (weylOp (a + b)) =
      ∑ c : WeylIndex n,
        ((signVal (symplecticInner (x + y) a) : ℂ) * (signVal (symplecticInner y c) : ℂ)) •
          tensorPow4 (weylOp c) := fun a => by
    refine Finset.sum_bij (fun b _ => a + b) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro b₁ _ b₂ _ hEq
      calc b₁ = a + (a + b₁) := (weylIndex_add_cancel_left a b₁).symm
        _ = a + (a + b₂) := by rw [hEq]
        _ = b₂ := weylIndex_add_cancel_left a b₂
    · intro c _
      exact ⟨a + c, Finset.mem_univ _, weylIndex_add_cancel_left a c⟩
    · intro b _
      congr 1
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      rw [symplecticInner_add_left, symplecticInner_add_right, signVal_add, signVal_add]
      have hsq := signVal_mul_self (symplecticInner y a)
      calc signVal (symplecticInner x a) * signVal (symplecticInner y b)
          = signVal (symplecticInner x a) *
              (signVal (symplecticInner y a) * signVal (symplecticInner y a)) *
              signVal (symplecticInner y b) := by rw [hsq, mul_one]
        _ = signVal (symplecticInner x a) * signVal (symplecticInner y a) *
              (signVal (symplecticInner y a) * signVal (symplecticInner y b)) := by ring
  simp_rw [hreidx]
  rw [Finset.sum_comm]
  have hfactor : ∀ c : WeylIndex n,
      ∑ a : WeylIndex n,
        ((signVal (symplecticInner (x + y) a) : ℂ) * (signVal (symplecticInner y c) : ℂ)) •
          tensorPow4 (weylOp c) =
      ((∑ a : WeylIndex n, (signVal (symplecticInner (x + y) a) : ℂ)) *
        (signVal (symplecticInner y c) : ℂ)) • tensorPow4 (weylOp c) := fun c => by
    rw [← Finset.sum_smul, ← Finset.sum_mul]
  simp_rw [hfactor, sum_signVal_symplecticInner_univ]
  have hxy_iff : x + y = 0 ↔ x = y := by
    constructor
    · intro h0
      have h1 : x = x + y + y := (weylIndex_add_cancel_right x y).symm
      rw [h0, zero_add] at h1
      exact h1
    · rintro rfl
      exact weylIndex_add_self x
  have h4ne : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  by_cases hxy : x = y
  · subst hxy
    simp only [hxy_iff.mpr rfl, ↓reduceIte]
    simp_rw [← smul_smul, ← Finset.smul_sum, smul_smul]
    congr 1
    field_simp [h4ne]
  · have hne : x + y ≠ 0 := fun h => hxy (hxy_iff.mp h)
    simp [hxy, hne]

lemma bellDiffProj_posSemidef {n : ℕ} (x : WeylIndex n) :
    (bellDiffProj x).PosSemidef := by
  have hfac : bellDiffProj x = (bellDiffProj x)ᴴ * bellDiffProj x := by
    rw [(bellDiffProj_isHermitian x).eq, bellDiffProj_mul]
    simp
  rw [hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self (bellDiffProj x)

lemma sum_bellDiffProj {n : ℕ} : ∑ x : WeylIndex n, bellDiffProj x = 1 := by
  simp only [bellDiffProj, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ a : WeylIndex n,
      ∑ x : WeylIndex n, (signVal (symplecticInner x a) : ℂ) • tensorPow4 (weylOp a) =
      (if a = 0 then (4 : ℂ) ^ n else 0) • tensorPow4 (weylOp a) := fun a => by
    rw [← Finset.sum_smul]
    congr 1
    have hcomm : ∀ x : WeylIndex n,
        (signVal (symplecticInner x a) : ℂ) = (signVal (symplecticInner a x) : ℂ) :=
      fun x => by rw [symplecticInner_comm]
    simp_rw [hcomm]
    exact sum_signVal_symplecticInner_univ a
  simp_rw [hinner]
  rw [Finset.sum_eq_single (0 : WeylIndex n)]
  · simp [smul_smul, weylOp_zero, tensorPow4_one]
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The projective 4-copy **Bell difference measurement** POVM (`main.tex:905`). -/
noncomputable def bellDiffPOVM {n : ℕ} : POVM (WeylIndex n) (Fin 4 → Fin n → Bool) where
  effect := bellDiffProj
  posSemidef := bellDiffProj_posSemidef
  sum_effect := sum_bellDiffProj

/-- The mixed-state Bell difference sampling distribution `q_ρ(x) = tr(Π_x ρ^{⊗ 4})`
(`main.tex:907`). -/
noncomputable def bellDiffDistMixed {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hρ : IsDensityMatrix ρ) : PMF (WeylIndex n) :=
  bellDiffPOVM.measureDensity (tensorPow4 ρ) (isDensityMatrix_tensorPow4 hρ)

/-- Closed-form symplectic Fourier formula for `q_ρ` (`main.tex:962`, `993`):
`q_ρ(x) = ∑_a (-1)^{[x, a]} p_ρ(a)^2`. -/
theorem bellDiffDistMixed_apply_toReal {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) (x : WeylIndex n) :
    (bellDiffDistMixed ρ hρ x).toReal =
      ∑ a : WeylIndex n, signVal (symplecticInner x a) * (pauliDistMixed ρ a) ^ 2 := by
  dsimp only [bellDiffDistMixed]
  rw [POVM.measureDensity_apply, ENNReal.toReal_ofReal
    (bellDiffPOVM.densityProb_nonneg (isDensityMatrix_tensorPow4 hρ).posSemidef x)]
  dsimp only [POVM.densityProb, bellDiffPOVM, bellDiffProj]
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum]
  simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, tensorPow4_mul, trace_tensorPow4]
  have h4re : (((4 : ℂ) ^ n)⁻¹ : ℂ) = (((4 : ℝ) ^ n)⁻¹ : ℝ) := by push_cast; rfl
  rw [h4re, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_ofReal_mul]
  have htr_re : ((weylOp a * ρ).trace ^ 4).re = ((weylOp a * ρ).trace.re) ^ 4 := by
    have him := trace_weylOp_mul_hermitian_im a hρ.posSemidef.isHermitian
    have hEq : (weylOp a * ρ).trace = (((weylOp a * ρ).trace.re : ℝ) : ℂ) :=
      Complex.ext rfl (by simp [him])
    conv_lhs => rw [hEq, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr_re]
  dsimp only [pauliDistMixed]
  have h4eq : ((4 : ℝ) ^ n) = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4eq]
  ring

/-- Consistency of mixed-state and pure-state Bell difference sampling (`main.tex:456`, `907`):
`q_{|ψ⟩⟨ψ|} = q_ψ`. -/
theorem bellDiffDistMixed_pureState {n : ℕ}
    (ψ : EuclideanSpace ℂ (Fin n → Bool)) (hψ : ‖ψ‖ = 1) :
    bellDiffDistMixed (pureState ψ) (isDensityMatrix_pureState hψ) = bellDiffDistPure ψ hψ := by
  ext x
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (bellDiffDistMixed (pureState ψ)
        (isDensityMatrix_pureState hψ)) x),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (bellDiffDistPure ψ hψ) x)]
  congr 1
  rw [bellDiffDistMixed_apply_toReal, bellDiffDistPure_apply_toReal]
  -- Self-duality of pure-state characteristic weights: p_ψ(a) = 2^{-n} ∑_y (-1)^{[a, y]} p_ψ(y)
  have hself_dual : ∀ a : WeylIndex n,
      pauliDistMixed (pureState ψ) a =
      ((2 : ℝ) ^ n)⁻¹ * ∑ y : WeylIndex n,
        signVal (symplecticInner a y) * pauliDistMixed (pureState ψ) y := by
    intro a
    have hconj : weylOp a * pureState ψ * weylOp a =
        ((2 : ℂ) ^ n)⁻¹ • ∑ y : WeylIndex n,
          ((signVal (symplecticInner a y) : ℂ) * (weylOp y * pureState ψ).trace) • weylOp y := by
      conv_lhs => rw [matrix_eq_sum_trace_weylOp (pureState ψ)]
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul,
        weylOp_mul_comm_sign a y, Matrix.smul_mul, Matrix.mul_assoc (weylOp y),
        weylOp_mul_self, Matrix.mul_one, smul_smul, mul_comm]
    have htr_lhs : (weylOp a * pureState ψ * weylOp a * pureState ψ).trace =
        (weylOp a * pureState ψ).trace ^ 2 := by
      have hvv : pureState ψ * (weylOp a * pureState ψ) =
          (star ψ.ofLp ⬝ᵥ (weylOp a *ᵥ ψ.ofLp)) • pureState ψ := by
        ext i j
        have hmul : (weylOp a * pureState ψ) =
            Matrix.vecMulVec (weylOp a *ᵥ ψ.ofLp) (star ψ.ofLp) := by
          ext u v
          simp only [Matrix.mul_apply, pureState_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
            dotProduct, Finset.sum_mul, Pi.star_apply]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hmul]
        simp only [Matrix.mul_apply, pureState_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
          smul_eq_mul, dotProduct, Finset.sum_mul, Pi.star_apply]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [Matrix.mul_assoc (weylOp a), Matrix.mul_assoc (weylOp a),
        Matrix.mul_assoc (pureState ψ), hvv, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, trace_mul_pureState, sq]
    have htr_rhs : (weylOp a * pureState ψ * weylOp a * pureState ψ).trace =
        ((2 : ℂ) ^ n)⁻¹ * ∑ y : WeylIndex n,
          (signVal (symplecticInner a y) : ℂ) * (weylOp y * pureState ψ).trace ^ 2 := by
      rw [hconj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc, sq]
    have hre := congrArg Complex.re (htr_lhs.symm.trans htr_rhs)
    have h2re : (((2 : ℂ) ^ n)⁻¹ : ℂ) = (((2 : ℝ) ^ n)⁻¹ : ℝ) := by push_cast; rfl
    rw [h2re, Complex.re_ofReal_mul, Complex.re_sum] at hre
    have hsq_re : ∀ y : WeylIndex n,
        ((weylOp y * pureState ψ).trace ^ 2).re = ((weylOp y * pureState ψ).trace.re) ^ 2 :=
      fun y => by
        rw [sq, sq, Complex.mul_re, trace_weylOp_mul_pureState_im y ψ]; ring
    simp_rw [Complex.re_ofReal_mul, hsq_re] at hre
    dsimp only [pauliDistMixed]
    rw [hre, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  -- Square `hself_dual` and apply symplectic Fourier inversion
  have hstep0 : ∀ a : WeylIndex n,
      signVal (symplecticInner x a) * (pauliDistMixed (pureState ψ) a) ^ 2 =
      signVal (symplecticInner x a) *
        (((2 : ℝ) ^ n)⁻¹ ^ 2 *
          (∑ y : WeylIndex n,
            signVal (symplecticInner a y) * pauliDistMixed (pureState ψ) y) ^ 2) := fun a => by
    rw [hself_dual a, mul_pow]
  simp_rw [hstep0]
  have hsq_sum : ∀ a : WeylIndex n,
      (∑ y : WeylIndex n, signVal (symplecticInner a y) * pauliDistMixed (pureState ψ) y) ^ 2 =
      ∑ y : WeylIndex n, ∑ z : WeylIndex n,
        signVal (symplecticInner a (y + z)) *
          (pauliDistMixed (pureState ψ) y * pauliDistMixed (pureState ψ) z) := fun a => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [symplecticInner_add_right, signVal_add]
    ring
  have h1 :
      ∑ a : WeylIndex n,
        signVal (symplecticInner x a) *
          (((2 : ℝ) ^ n)⁻¹ ^ 2 *
            (∑ y : WeylIndex n,
              signVal (symplecticInner a y) * pauliDistMixed (pureState ψ) y) ^ 2) =
      ((4 : ℝ) ^ n)⁻¹ *
        ∑ y : WeylIndex n, ∑ z : WeylIndex n,
          (pauliDistMixed (pureState ψ) y * pauliDistMixed (pureState ψ) z) *
            ∑ a : WeylIndex n, signVal (symplecticInner (x + (y + z)) a) := by
    have h4eq : (((2 : ℝ) ^ n)⁻¹) ^ 2 = ((4 : ℝ) ^ n)⁻¹ := by
      rw [inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
    simp_rw [hsq_sum, h4eq]
    have hmove : ∀ a : WeylIndex n,
        signVal (symplecticInner x a) *
          (((4 : ℝ) ^ n)⁻¹ *
            ∑ y : WeylIndex n, ∑ z : WeylIndex n,
              signVal (symplecticInner a (y + z)) *
                (pauliDistMixed (pureState ψ) y * pauliDistMixed (pureState ψ) z)) =
        ((4 : ℝ) ^ n)⁻¹ *
          ∑ y : WeylIndex n, ∑ z : WeylIndex n,
            (pauliDistMixed (pureState ψ) y * pauliDistMixed (pureState ψ) z) *
              signVal (symplecticInner (x + (y + z)) a) := fun a => by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [symplecticInner_add_left, signVal_add, symplecticInner_comm a (y + z)]
      ring
    simp_rw [hmove, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
  rw [h1]
  have hsum_real : ∀ w : WeylIndex n,
      ∑ a : WeylIndex n, signVal (symplecticInner w a) = if w = 0 then (4 : ℝ) ^ n else 0 := by
    intro w
    have h := congrArg Complex.re (sum_signVal_symplecticInner_univ w)
    rw [Complex.re_sum] at h
    simp only [Complex.ofReal_re] at h
    rw [h]
    split_ifs
    · have h4c : ((4 : ℂ) ^ n) = (((4 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [h4c, Complex.ofReal_re]
    · simp only [Complex.zero_re]
  simp_rw [hsum_real]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (x + y)]
  · have h0 : x + (y + (x + y)) = 0 := by
      rw [add_comm x y, weylIndex_add_cancel_left, weylIndex_add_self]
    simp only [h0, ↓reduceIte]
    have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h4ne]
  · intro z _ hzne
    have hne0 : x + (y + z) ≠ 0 := by
      intro h0
      apply hzne
      have h1 : y + z = x := by
        calc y + z = x + (x + (y + z)) := (weylIndex_add_cancel_left x (y + z)).symm
          _ = x := by rw [h0, add_zero]
      calc z = y + (y + z) := (weylIndex_add_cancel_left y z).symm
        _ = y + x := by rw [h1]
        _ = x + y := add_comm y x
    simp only [hne0, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Lemma A.2 and Lemma A.3 (mixed-state Bell difference bounds) -/

/-- **Lemma A.2 (`fact:q-pho-trivial-upper-mixed`, `main.tex:952-969`)**:
For every `n`-qubit mixed state `ρ` and every `x ∈ 𝔽₂^{2n}`,
`q_ρ(x) ≤ tr(ρ^2) / 2^n ≤ 1 / 2^n`. -/
theorem bellDiffDistMixed_le_purity_div {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) (x : WeylIndex n) :
    (bellDiffDistMixed ρ hρ x).toReal ≤ ((ρ * ρ).trace).re / (2 : ℝ) ^ n ∧
      ((ρ * ρ).trace).re / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ n := by
  constructor
  · rw [bellDiffDistMixed_apply_toReal, sum_pauliDistMixed_eq_purity hρ, Finset.sum_div]
    refine Finset.sum_le_sum fun a _ => ?_
    have hs : signVal (symplecticInner x a) ≤ 1 := by
      cases symplecticInner x a <;> norm_num [signVal]
    have hp := pauliDistMixed_le_inv_two_pow hρ a
    have hnn := pauliDistMixed_nonneg ρ a
    calc signVal (symplecticInner x a) * (pauliDistMixed ρ a) ^ 2
        ≤ 1 * (pauliDistMixed ρ a) ^ 2 :=
          mul_le_mul_of_nonneg_right hs (sq_nonneg _)
      _ = pauliDistMixed ρ a * pauliDistMixed ρ a := by ring
      _ ≤ pauliDistMixed ρ a * (1 / (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hp hnn
      _ = pauliDistMixed ρ a / (2 : ℝ) ^ n := by ring
  · exact div_le_div_of_nonneg_right (trace_mul_self_le_one hρ) (by positivity)

/-- **Lemma A.3 (`lem:fidelity_q_mixed`, `main.tex:978-1025`)**:
Let `ρ` be an `n`-qubit mixed state and `|φ⟩` a stabilizer state with fidelity
`τ = ⟨φ|ρ|φ⟩ = tr(|φ⟩⟨φ| ρ)`. Then `∑_{x ∈ Stab_±(|φ⟩)} q_ρ(x) ≥ τ^4`. -/
theorem sum_bellDiffDistMixed_stab_ge {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {φ : EuclideanSpace ℂ (Fin n → Bool)} (hφ : IsStabilizerState φ) :
    (((pureState φ * ρ).trace).re) ^ 4 ≤
      ∑ x ∈ unsignedStabGroup φ, (bellDiffDistMixed ρ hρ x).toReal := by
  let S := unsignedStabGroup φ
  have hsum_q : ∑ x ∈ S, (bellDiffDistMixed ρ hρ x).toReal =
      ((2 : ℝ) ^ n)⁻¹ * ∑ a ∈ S, ((weylOp a * ρ).trace.re) ^ 4 := by
    simp_rw [bellDiffDistMixed_apply_toReal]
    rw [Finset.sum_comm]
    have hinner : ∀ a : WeylIndex n,
        ∑ x ∈ S, signVal (symplecticInner x a) * (pauliDistMixed ρ a) ^ 2 =
        if a ∈ S then (2 : ℝ) ^ n * (pauliDistMixed ρ a) ^ 2 else 0 := fun a => by
      rw [← Finset.sum_mul, sum_signVal_symplecticInner_stab hφ a]
      split_ifs <;> simp
    simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : Finset.univ.filter (fun a => a ∈ S) = S := by ext a; simp
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [pauliDistMixed]
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2ne]
  rw [hsum_q]
  -- Twice Cauchy–Schwarz on `S` (size `2^n`) gives `(∑ |c_a|)^4 ≤ (2^n)^3 ∑ c_a^4`
  have hcard : (#S : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hφ.2
  have hcs1 : (∑ a ∈ S, |(weylOp a * ρ).trace.re|) ^ 2 ≤
      (2 : ℝ) ^ n * ∑ a ∈ S, ((weylOp a * ρ).trace.re) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := S)
      (f := fun a => |(weylOp a * ρ).trace.re|)
    simpa [hcard, sq_abs] using h
  have hcs2 : (∑ a ∈ S, ((weylOp a * ρ).trace.re) ^ 2) ^ 2 ≤
      (2 : ℝ) ^ n * ∑ a ∈ S, ((weylOp a * ρ).trace.re) ^ 4 := by
    have h := sq_sum_le_card_mul_sum_sq (s := S)
      (f := fun a => ((weylOp a * ρ).trace.re) ^ 2)
    have hpow4 : ∀ a : WeylIndex n, (((weylOp a * ρ).trace.re) ^ 2) ^ 2 =
        ((weylOp a * ρ).trace.re) ^ 4 := fun _ => by ring
    simpa [hcard, hpow4] using h
  have hpow4_cs : (∑ a ∈ S, |(weylOp a * ρ).trace.re|) ^ 4 ≤
      ((2 : ℝ) ^ n) ^ 3 * ∑ a ∈ S, ((weylOp a * ρ).trace.re) ^ 4 := by
    have h1 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have h2 : ((2 : ℝ) ^ n * ∑ a ∈ S, ((weylOp a * ρ).trace.re) ^ 2) ^ 2 =
        ((2 : ℝ) ^ n) ^ 2 * (∑ a ∈ S, ((weylOp a * ρ).trace.re) ^ 2) ^ 2 := by ring
    have h3 : ((2 : ℝ) ^ n) ^ 2 * (∑ a ∈ S, ((weylOp a * ρ).trace.re) ^ 2) ^ 2 ≤
        ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ n * ∑ a ∈ S, ((weylOp a * ρ).trace.re) ^ 4) :=
      mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    calc (∑ a ∈ S, |(weylOp a * ρ).trace.re|) ^ 4
        = ((∑ a ∈ S, |(weylOp a * ρ).trace.re|) ^ 2) ^ 2 := by ring
      _ ≤ ((2 : ℝ) ^ n) ^ 2 * ((2 : ℝ) ^ n * ∑ a ∈ S, ((weylOp a * ρ).trace.re) ^ 4) :=
          h1.trans (h2 ▸ h3)
      _ = ((2 : ℝ) ^ n) ^ 3 * ∑ a ∈ S, ((weylOp a * ρ).trace.re) ^ 4 := by ring
  -- Expand `τ = tr(|φ⟩⟨φ| ρ).re` using `pureState_eq_avg_signed_stab` (`eq:stabilizer_sum`)
  have hτ_nn : 0 ≤ ((pureState φ * ρ).trace).re :=
    (Complex.nonneg_iff.mp ((posSemidef_pureState φ).trace_mul_nonneg hρ.posSemidef)).1
  have hτ_eq : (2 : ℝ) ^ n * ((pureState φ * ρ).trace).re =
      ∑ a ∈ S, (weylOp a * pureState φ).trace.re * (weylOp a * ρ).trace.re := by
    have htr := congrArg (fun M => (M * ρ).trace) (pureState_eq_avg_signed_stab hφ)
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum] at htr
    simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at htr
    have hre := congrArg Complex.re htr
    have h2re : (((2 : ℂ) ^ n)⁻¹ : ℂ) = (((2 : ℝ) ^ n)⁻¹ : ℝ) := by push_cast; rfl
    rw [h2re, Complex.re_ofReal_mul, Complex.re_sum] at hre
    have hterm : ∀ a : WeylIndex n,
        ((weylOp a * pureState φ).trace * (weylOp a * ρ).trace).re =
        (weylOp a * pureState φ).trace.re * (weylOp a * ρ).trace.re := fun a => by
      rw [Complex.mul_re, trace_weylOp_mul_pureState_im a φ,
        trace_weylOp_mul_hermitian_im a hρ.posSemidef.isHermitian]
      ring
    simp_rw [hterm] at hre
    rw [hre, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hτ_le_sum : (2 : ℝ) ^ n * ((pureState φ * ρ).trace).re ≤
      ∑ a ∈ S, |(weylOp a * ρ).trace.re| := by
    rw [hτ_eq]
    refine Finset.sum_le_sum fun a ha => ?_
    rcases trace_weylOp_mul_pureState_mem_pm_one hφ.1 ha with h | h
    · rw [h, Complex.one_re, one_mul]; exact le_abs_self _
    · rw [h, Complex.neg_re, Complex.one_re, neg_one_mul]; exact neg_le_abs _
  have hτ4 : ((2 : ℝ) ^ n * ((pureState φ * ρ).trace).re) ^ 4 ≤
      ((2 : ℝ) ^ n) ^ 3 * ∑ a ∈ S, ((weylOp a * ρ).trace.re) ^ 4 :=
    (pow_le_pow_left₀ (mul_nonneg (by positivity) hτ_nn) hτ_le_sum 4).trans hpow4_cs
  have h2pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 4 := by positivity
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  have hscale : ((2 : ℝ) ^ n) ^ 4 * (((pureState φ * ρ).trace).re) ^ 4 ≤
      ((2 : ℝ) ^ n) ^ 3 * ∑ a ∈ S, ((weylOp a * ρ).trace.re) ^ 4 := by
    simpa [mul_pow] using hτ4
  have hdiv : ((2 : ℝ) ^ n) ^ 3 * ((((pureState φ * ρ).trace).re) ^ 4 * (2 : ℝ) ^ n) ≤
      ((2 : ℝ) ^ n) ^ 3 * ∑ a ∈ S, ((weylOp a * ρ).trace.re) ^ 4 := by
    linarith [show ((2 : ℝ) ^ n) ^ 3 * ((((pureState φ * ρ).trace).re) ^ 4 * (2 : ℝ) ^ n) =
      ((2 : ℝ) ^ n) ^ 4 * (((pureState φ * ρ).trace).re) ^ 4 by ring]
  exact le_of_mul_le_mul_left hdiv (by positivity)

end Papers.arxiv_2404_03813
