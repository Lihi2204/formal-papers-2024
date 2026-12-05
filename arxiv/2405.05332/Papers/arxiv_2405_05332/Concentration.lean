module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita A. Nemkov, Evgeniy O. Kiktenko,
   Aleksey K. Fedorov, "Barren plateaus are swamped with traps", arXiv:2405.05332,
   https://arxiv.org/abs/2405.05332, DOI: https://doi.org/10.1103/PhysRevA.111.012441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05332.CliffordVQA
public import Papers.arxiv_2405_05332.PauliClifford
public import Papers.arxiv_2405_05332.TrigPoly
public import Papers.arxiv_2405_05332.VariationalCalculus
public import Mathlib.Probability.Moments.Variance
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration at Clifford Points and Random Pauli Variance

This module formalizes **Theorem 1** (`\label{thm zero}`, Section 2.2), its sharp multi-term
repairs, and the random-Pauli second-moment and variance bounds (Section 3.4, Eq. (12)
`\label{expvar}`, and Appendix B.3 `\label{app random}`) from *Barren plateaus are swamped with
traps* (`arXiv:2405.05332`).

## Main results

* `singlePauli_clifford_nonzero_prob_eq_variance`,
  `singlePauli_clifford_grad_nonzero_prob_le`,
  `singlePauli_clifford_hessian_nonzero_prob_le`: exact **Theorem 1** for a single unweighted
  Pauli observable (`Pr(|L - E[L]| > 0) = Var[L]`, gradient `≤ 2 Var[L]`, Hessian `≤ 4 Var[L]`).
* `thm_zero_sum_variance_bound`, `thm_zero_sum_variance_asymptotic`: sharp multi-term repair of
  Theorem 1 via per-term unweighted Pauli variances `∑_j Var[L_{P_j}]`.
* `thm_zero_gap_bound`: sharp multi-term repair of Theorem 1 under a uniform nonzero Clifford gap
  `δ > 0` (including integer-weighted observables with zero mean).
* `pauli_basis_expansion`, `sum_sq_expectVal_hermitianPauli_eq_two_pow`,
  `avg_second_moment_pauli_eq_two_pow_neg`, `avg_variance_pauli_le_two_pow_neg`,
  `random_pauli_second_moment_markov`: Section 3.4 (Eq. (12)) and Appendix B.3.
-/

public section

namespace Papers.arxiv_2405_05332

open Matrix MeasureTheory ProbabilityTheory Finset
open Cslib.BitString Cslib.Quantum
open scoped ComplexOrder

/-! ### Clifford-grid shift lemmas for degree-1 trigonometric polynomials -/

/-- Shifting a Clifford point in coordinate `k` by `+π/2` preserves the value of any coordinatewise
degree-1 trigonometric polynomial as a shift `a k ↦ a k + 1` on `Fin 4`. -/
theorem IsTrigPolyDegOne.cliffordPoint_add_single_pi_div_two {ι : Type*} [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (a : ι → Fin 4) (k : ι) :
    F (cliffordPoint a + Pi.single k (Real.pi / 2)) =
      F (cliffordPoint (Function.update a k (a k + 1))) := by
  have h1 : cliffordPoint a + Pi.single k (Real.pi / 2) =
      Function.update (cliffordPoint a) k (cliffordAngle (a k) + Real.pi / 2) := by
    ext j
    by_cases hj : j = k
    · subst hj; simp [cliffordPoint_apply]
    · simp [hj]
  have h2 : cliffordPoint (Function.update a k (a k + 1)) =
      Function.update (cliffordPoint a) k (cliffordAngle (a k + 1)) := by
    rw [cliffordPoint_update]
  rcases cliffordAngle_add_one (a k) with ⟨z, hz⟩
  rw [h1, h2, hz]
  exact ((hF.slice (cliffordPoint a) k).toDegTwo.add_int_mul_two_pi
    (cliffordAngle (a k) + Real.pi / 2) z).symm

/-- Shifting a Clifford point in coordinate `k` by `-π/2` preserves the value of any coordinatewise
degree-1 trigonometric polynomial as a shift `a k ↦ a k - 1` on `Fin 4`. -/
theorem IsTrigPolyDegOne.cliffordPoint_sub_single_pi_div_two {ι : Type*} [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (a : ι → Fin 4) (k : ι) :
    F (cliffordPoint a - Pi.single k (Real.pi / 2)) =
      F (cliffordPoint (Function.update a k (a k - 1))) := by
  have h1 : cliffordPoint a - Pi.single k (Real.pi / 2) =
      Function.update (cliffordPoint a) k (cliffordAngle (a k) - Real.pi / 2) := by
    ext j
    by_cases hj : j = k
    · subst hj; simp [cliffordPoint_apply]
    · simp [hj]
  have h2 : cliffordPoint (Function.update a k (a k - 1)) =
      Function.update (cliffordPoint a) k (cliffordAngle (a k - 1)) := by
    rw [cliffordPoint_update]
  rcases cliffordAngle_sub_one (a k) with ⟨z, hz⟩
  rw [h1, h2, hz]
  exact ((hF.slice (cliffordPoint a) k).toDegTwo.add_int_mul_two_pi
    (cliffordAngle (a k) - Real.pi / 2) z).symm

private def shiftCliffordCoord {ι : Type*} [DecidableEq ι] (k : ι) (d : Fin 4) :
    (ι → Fin 4) ≃ (ι → Fin 4) where
  toFun a := Function.update a k (a k + d)
  invFun a := Function.update a k (a k - d)
  left_inv a := by
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  right_inv a := by
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]

/-- General Clifford-point gradient concentration bound: for any degree-1 trigonometric polynomial
`F` and any reference constant `c`, the Clifford probability that `∂_k F ≠ 0` is at most twice the
Clifford probability that `F ≠ c` (Theorem 1, Eq. (6)). -/
theorem IsTrigPolyDegOne.cliffordProb_partialDeriv_ne_zero_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (k : ι) (c : ℝ) :
    cliffordProb (fun a : ι → Fin 4 ↦ 0 < |partialDeriv k F (cliffordPoint a)|) ≤
      2 * cliffordProb (fun a : ι → Fin 4 ↦ 0 < |F (cliffordPoint a) - c|) := by
  let P : (ι → Fin 4) → Prop := fun a ↦ 0 < |F (cliffordPoint a) - c|
  have himp : ∀ a : ι → Fin 4,
      0 < |partialDeriv k F (cliffordPoint a)| →
        P (shiftCliffordCoord k 1 a) ∨ P (shiftCliffordCoord k (-1) a) := by
    intro a ha
    rw [partialDeriv_eq_paramShift hF, hF.cliffordPoint_add_single_pi_div_two,
      hF.cliffordPoint_sub_single_pi_div_two] at ha
    by_contra h
    dsimp only [P] at h
    push Not at h
    have h1 : F (cliffordPoint (Function.update a k (a k + 1))) = c :=
      sub_eq_zero.mp (abs_nonpos_iff.mp h.1)
    have h2 : F (cliffordPoint (Function.update a k (a k - 1))) = c := by
      have hsub : Function.update a k (a k + (-1 : Fin 4)) =
          Function.update a k (a k - 1) := by
        congr 1; exact (sub_eq_add_neg _ _).symm
      have h2' : |F (cliffordPoint (Function.update a k (a k + (-1 : Fin 4)))) - c| ≤ 0 := h.2
      rw [hsub] at h2'
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h2')
    rw [h1, h2, sub_self, mul_zero, abs_zero] at ha
    exact lt_irrefl 0 ha
  calc
    cliffordProb (fun a : ι → Fin 4 ↦ 0 < |partialDeriv k F (cliffordPoint a)|)
      ≤ cliffordProb (fun a : ι → Fin 4 ↦
          P (shiftCliffordCoord k 1 a) ∨ P (shiftCliffordCoord k (-1) a)) :=
        cliffordProb_mono himp
    _ ≤ cliffordProb (fun a : ι → Fin 4 ↦ P (shiftCliffordCoord k 1 a)) +
        cliffordProb (fun a : ι → Fin 4 ↦ P (shiftCliffordCoord k (-1) a)) :=
        cliffordProb_or_le _ _
    _ = cliffordProb P + cliffordProb P := by
        rw [cliffordProb_equiv (shiftCliffordCoord k 1) P,
          cliffordProb_equiv (shiftCliffordCoord k (-1)) P]
    _ = 2 * cliffordProb P := by ring

/-- General Clifford-point Hessian concentration bound: for any degree-1 trigonometric polynomial
`F` and any reference constant `c`, the Clifford probability that `∂_k ∂_l F ≠ 0` is at most four
times the Clifford probability that `F ≠ c` (Theorem 1). -/
theorem IsTrigPolyDegOne.cliffordProb_hessian_ne_zero_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (k l : ι) (c : ℝ) :
    cliffordProb (fun a : ι → Fin 4 ↦ 0 < |hessianMatrix F (cliffordPoint a) k l|) ≤
      4 * cliffordProb (fun a : ι → Fin 4 ↦ 0 < |F (cliffordPoint a) - c|) := by
  let P : (ι → Fin 4) → Prop := fun a ↦ 0 < |F (cliffordPoint a) - c|
  let e1 : (ι → Fin 4) ≃ (ι → Fin 4) :=
    (shiftCliffordCoord k 1).trans (shiftCliffordCoord l 1)
  let e2 : (ι → Fin 4) ≃ (ι → Fin 4) :=
    (shiftCliffordCoord k 1).trans (shiftCliffordCoord l (-1))
  let e3 : (ι → Fin 4) ≃ (ι → Fin 4) :=
    (shiftCliffordCoord k (-1)).trans (shiftCliffordCoord l 1)
  let e4 : (ι → Fin 4) ≃ (ι → Fin 4) :=
    (shiftCliffordCoord k (-1)).trans (shiftCliffordCoord l (-1))
  have hsub_shift : ∀ (r : ι) (b : ι → Fin 4),
      Function.update b r (b r - 1) = shiftCliffordCoord r (-1) b := fun r b ↦ by
    ext j; by_cases hj : j = r <;> simp [hj, shiftCliffordCoord, sub_eq_add_neg]
  have hshift_pp : ∀ a : ι → Fin 4,
      F (cliffordPoint a + Pi.single k (Real.pi / 2) + Pi.single l (Real.pi / 2)) =
        F (cliffordPoint (e1 a)) := fun a ↦ by
    have hshift : IsTrigPolyDegOne (fun ψ ↦ F (ψ + Pi.single l (Real.pi / 2))) :=
      hF.shift (Pi.single l (Real.pi / 2))
    rw [hshift.cliffordPoint_add_single_pi_div_two a k,
      hF.cliffordPoint_add_single_pi_div_two]
    rfl
  have hshift_pm : ∀ a : ι → Fin 4,
      F (cliffordPoint a + Pi.single k (Real.pi / 2) - Pi.single l (Real.pi / 2)) =
        F (cliffordPoint (e2 a)) := fun a ↦ by
    have hshift : IsTrigPolyDegOne (fun ψ ↦ F (ψ - Pi.single l (Real.pi / 2))) := by
      simpa [sub_eq_add_neg] using hF.shift (-Pi.single l (Real.pi / 2))
    rw [hshift.cliffordPoint_add_single_pi_div_two a k,
      hF.cliffordPoint_sub_single_pi_div_two, hsub_shift]
    rfl
  have hshift_mp : ∀ a : ι → Fin 4,
      F (cliffordPoint a - Pi.single k (Real.pi / 2) + Pi.single l (Real.pi / 2)) =
        F (cliffordPoint (e3 a)) := fun a ↦ by
    have hshift : IsTrigPolyDegOne (fun ψ ↦ F (ψ + Pi.single l (Real.pi / 2))) :=
      hF.shift (Pi.single l (Real.pi / 2))
    rw [hshift.cliffordPoint_sub_single_pi_div_two a k,
      hF.cliffordPoint_add_single_pi_div_two, hsub_shift]
    rfl
  have hshift_mm : ∀ a : ι → Fin 4,
      F (cliffordPoint a - Pi.single k (Real.pi / 2) - Pi.single l (Real.pi / 2)) =
        F (cliffordPoint (e4 a)) := fun a ↦ by
    have hshift : IsTrigPolyDegOne (fun ψ ↦ F (ψ - Pi.single l (Real.pi / 2))) := by
      simpa [sub_eq_add_neg] using hF.shift (-Pi.single l (Real.pi / 2))
    rw [hshift.cliffordPoint_sub_single_pi_div_two a k,
      hF.cliffordPoint_sub_single_pi_div_two, hsub_shift, hsub_shift]
    rfl
  have himp : ∀ a : ι → Fin 4,
      0 < |hessianMatrix F (cliffordPoint a) k l| →
        (P (e1 a) ∨ P (e2 a)) ∨ (P (e3 a) ∨ P (e4 a)) := by
    intro a ha
    rw [hessianMatrix_eq_paramShift hF, hshift_pp, hshift_pm, hshift_mp, hshift_mm] at ha
    by_contra h
    dsimp only [P] at h
    push Not at h
    have h1 : F (cliffordPoint (e1 a)) = c := sub_eq_zero.mp (abs_nonpos_iff.mp h.1.1)
    have h2 : F (cliffordPoint (e2 a)) = c := sub_eq_zero.mp (abs_nonpos_iff.mp h.1.2)
    have h3 : F (cliffordPoint (e3 a)) = c := sub_eq_zero.mp (abs_nonpos_iff.mp h.2.1)
    have h4 : F (cliffordPoint (e4 a)) = c := sub_eq_zero.mp (abs_nonpos_iff.mp h.2.2)
    rw [h1, h2, h3, h4] at ha
    norm_num at ha
  calc
    cliffordProb (fun a : ι → Fin 4 ↦ 0 < |hessianMatrix F (cliffordPoint a) k l|)
      ≤ cliffordProb (fun a : ι → Fin 4 ↦ (P (e1 a) ∨ P (e2 a)) ∨ (P (e3 a) ∨ P (e4 a))) :=
        cliffordProb_mono himp
    _ ≤ cliffordProb (fun a : ι → Fin 4 ↦ P (e1 a) ∨ P (e2 a)) +
        cliffordProb (fun a : ι → Fin 4 ↦ P (e3 a) ∨ P (e4 a)) :=
        cliffordProb_or_le _ _
    _ ≤ (cliffordProb (fun a : ι → Fin 4 ↦ P (e1 a)) +
          cliffordProb (fun a : ι → Fin 4 ↦ P (e2 a))) +
        (cliffordProb (fun a : ι → Fin 4 ↦ P (e3 a)) +
          cliffordProb (fun a : ι → Fin 4 ↦ P (e4 a))) :=
        add_le_add (cliffordProb_or_le _ _) (cliffordProb_or_le _ _)
    _ = 4 * cliffordProb P := by
        rw [cliffordProb_equiv e1 P, cliffordProb_equiv e2 P,
          cliffordProb_equiv e3 P, cliffordProb_equiv e4 P]
        ring

/-! ### Theorem 1: Single-Pauli exact concentration and sharp repairs -/

/-- **Theorem 1 (Single Pauli):** for any stabilizer initial state `ρ`,
Clifford circuit `c`, and unweighted Hermitian Pauli string `p`, the Clifford probability that
`L_p(φ_c) ≠ E[L_p]` equals the variance `Var[L_p]` identically. -/
theorem singlePauli_clifford_nonzero_prob_eq_variance {n m : ℕ} (c : CliffordCircuit n m)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsStabilizerState ρ) (p : PauliLabel n) :
    cliffordProb (fun a : Fin m → Fin 4 ↦
      0 < |expectVal ρ (c.unitary (cliffordPoint a)) (hermitianPauli p) -
        ∫ φ, expectVal ρ (c.unitary φ) (hermitianPauli p) ∂uniformAnglePiMeasure (Fin m)|) =
      variance (fun φ : Fin m → ℝ ↦ expectVal ρ (c.unitary φ) (hermitianPauli p))
        (uniformAnglePiMeasure (Fin m)) := by
  let F : (Fin m → ℝ) → ℝ := fun φ ↦ expectVal ρ (c.unitary φ) (hermitianPauli p)
  have hF : IsTrigPolyDegOne F := c.expectVal_isTrigPolyDegOne ρ (hermitianPauli p)
  rw [variance_eq_clifford_avg hF, cliffordProb_eq_sum_ite]
  congr 1
  rcases singlePauli_const_or_mean_zero c ρ p with hconst | hmean
  · have hint : ∫ φ, F φ ∂uniformAnglePiMeasure (Fin m) = F 0 := by
      have heq : F = fun _ ↦ F 0 := funext fun φ ↦ hconst φ 0
      rw [heq, integral_const]
      simp
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hca : F (cliffordPoint a) = F 0 := hconst (cliffordPoint a) 0
    change (if 0 < |F (cliffordPoint a) - ∫ φ, F φ ∂uniformAnglePiMeasure (Fin m)| then (1 : ℝ)
        else 0) = (F (cliffordPoint a) - ∫ φ, F φ ∂uniformAnglePiMeasure (Fin m)) ^ 2
    rw [hint, hca, sub_self, abs_zero]
    norm_num
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    change (if 0 < |F (cliffordPoint a) - ∫ φ, F φ ∂uniformAnglePiMeasure (Fin m)| then (1 : ℝ)
        else 0) = (F (cliffordPoint a) - ∫ φ, F φ ∂uniformAnglePiMeasure (Fin m)) ^ 2
    rw [hmean, sub_zero]
    rcases hρ.expectVal_clifford_values (c.unitary_isClifford_at_cliffordPoint a) p with
      h0 | h1 | hm1
    · have h0' : F (cliffordPoint a) = 0 := h0
      rw [h0']; norm_num
    · have h1' : F (cliffordPoint a) = 1 := h1
      rw [h1']; norm_num
    · have hm1' : F (cliffordPoint a) = -1 := hm1
      rw [hm1']; norm_num

/-- **Theorem 1 (Single Pauli gradient):** the Clifford probability that
`∂_k L_p(φ_c) ≠ 0` is at most `2 * Var[L_p]`. -/
theorem singlePauli_clifford_grad_nonzero_prob_le {n m : ℕ} (c : CliffordCircuit n m)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsStabilizerState ρ) (p : PauliLabel n)
    (k : Fin m) :
    cliffordProb (fun a : Fin m → Fin 4 ↦
      0 < |partialDeriv k (fun φ ↦ expectVal ρ (c.unitary φ) (hermitianPauli p))
        (cliffordPoint a)|) ≤
      2 * variance (fun φ : Fin m → ℝ ↦ expectVal ρ (c.unitary φ) (hermitianPauli p))
        (uniformAnglePiMeasure (Fin m)) := by
  rw [← singlePauli_clifford_nonzero_prob_eq_variance c hρ p]
  exact (c.expectVal_isTrigPolyDegOne ρ (hermitianPauli p)).cliffordProb_partialDeriv_ne_zero_le
    k _

/-- **Theorem 1 (Single Pauli Hessian):** the Clifford probability that
`∂_k ∂_l L_p(φ_c) ≠ 0` is at most `4 * Var[L_p]`. -/
theorem singlePauli_clifford_hessian_nonzero_prob_le {n m : ℕ} (c : CliffordCircuit n m)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsStabilizerState ρ) (p : PauliLabel n)
    (k l : Fin m) :
    cliffordProb (fun a : Fin m → Fin 4 ↦
      0 < |hessianMatrix (fun φ ↦ expectVal ρ (c.unitary φ) (hermitianPauli p))
        (cliffordPoint a) k l|) ≤
      4 * variance (fun φ : Fin m → ℝ ↦ expectVal ρ (c.unitary φ) (hermitianPauli p))
        (uniformAnglePiMeasure (Fin m)) := by
  rw [← singlePauli_clifford_nonzero_prob_eq_variance c hρ p]
  exact (c.expectVal_isTrigPolyDegOne ρ (hermitianPauli p)).cliffordProb_hessian_ne_zero_le k l _

/-- **Theorem 1 (Sharp Multi-Term Repair (a), per-term variance union bound):** for any `M`-term
`CliffordVQA`, the Clifford probabilities that `L ≠ E[L]`, `∂_k L ≠ 0`, and `∂_k ∂_l L ≠ 0` are
bounded by `1`, `2`, and `4` times `∑_j Var[L_{P_j}]` (the sum of the unweighted Pauli term
variances), respectively. -/
theorem thm_zero_sum_variance_bound {n m M : ℕ} (vqa : CliffordVQA n m M) :
    cliffordProb (fun a : Fin m → Fin 4 ↦
      0 < |vqa.loss (cliffordPoint a) - ∫ φ, vqa.loss φ ∂uniformAnglePiMeasure (Fin m)|) ≤
      ∑ j : Fin M, variance (vqa.unweightedTermLoss j) (uniformAnglePiMeasure (Fin m)) ∧
    (∀ k : Fin m,
      cliffordProb (fun a : Fin m → Fin 4 ↦
        0 < |partialDeriv k vqa.loss (cliffordPoint a)|) ≤
        2 * ∑ j : Fin M, variance (vqa.unweightedTermLoss j) (uniformAnglePiMeasure (Fin m))) ∧
    (∀ k l : Fin m,
      cliffordProb (fun a : Fin m → Fin 4 ↦
        0 < |hessianMatrix vqa.loss (cliffordPoint a) k l|) ≤
        4 * ∑ j : Fin M, variance (vqa.unweightedTermLoss j) (uniformAnglePiMeasure (Fin m))) := by
  have hmean :
      ∫ φ, vqa.loss φ ∂uniformAnglePiMeasure (Fin m) =
        ∑ j : Fin M, vqa.observable.coeff j *
          ∫ φ, vqa.unweightedTermLoss j φ ∂uniformAnglePiMeasure (Fin m) := by
    have hfun : vqa.loss = fun φ ↦ ∑ j : Fin M, vqa.observable.coeff j *
        vqa.unweightedTermLoss j φ := by
      ext φ
      rw [vqa.loss_eq_sum_termLoss]
      exact Finset.sum_congr rfl fun j _ ↦ vqa.termLoss_eq_mul j φ
    rw [hfun, integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    · intro j _
      exact ((vqa.unweightedTermLoss_isTrigPolyDegOne j).const_mul _).toDegTwo.integrable _
  have hval :
      cliffordProb (fun a : Fin m → Fin 4 ↦
        0 < |vqa.loss (cliffordPoint a) - ∫ φ, vqa.loss φ ∂uniformAnglePiMeasure (Fin m)|) ≤
        ∑ j : Fin M, variance (vqa.unweightedTermLoss j) (uniformAnglePiMeasure (Fin m)) := by
    have himp : ∀ a : Fin m → Fin 4,
        0 < |vqa.loss (cliffordPoint a) - ∫ φ, vqa.loss φ ∂uniformAnglePiMeasure (Fin m)| →
          ∃ j ∈ (Finset.univ : Finset (Fin M)),
            0 < |vqa.unweightedTermLoss j (cliffordPoint a) -
              ∫ φ, vqa.unweightedTermLoss j φ ∂uniformAnglePiMeasure (Fin m)| := by
      intro a ha
      by_contra h
      push Not at h
      have hdiff : vqa.loss (cliffordPoint a) - ∫ φ, vqa.loss φ ∂uniformAnglePiMeasure (Fin m) =
          0 := by
        rw [vqa.loss_eq_sum_termLoss, hmean, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hj : vqa.unweightedTermLoss j (cliffordPoint a) =
            ∫ φ, vqa.unweightedTermLoss j φ ∂uniformAnglePiMeasure (Fin m) :=
          sub_eq_zero.mp (abs_nonpos_iff.mp (h j (Finset.mem_univ j)))
        rw [vqa.termLoss_eq_mul, hj, sub_self]
      rw [hdiff, abs_zero] at ha
      exact lt_irrefl 0 ha
    calc
      cliffordProb (fun a : Fin m → Fin 4 ↦
        0 < |vqa.loss (cliffordPoint a) - ∫ φ, vqa.loss φ ∂uniformAnglePiMeasure (Fin m)|)
        ≤ cliffordProb (fun a : Fin m → Fin 4 ↦ ∃ j ∈ (Finset.univ : Finset (Fin M)),
            0 < |vqa.unweightedTermLoss j (cliffordPoint a) -
              ∫ φ, vqa.unweightedTermLoss j φ ∂uniformAnglePiMeasure (Fin m)|) :=
          cliffordProb_mono himp
      _ ≤ ∑ j : Fin M, cliffordProb (fun a : Fin m → Fin 4 ↦
            0 < |vqa.unweightedTermLoss j (cliffordPoint a) -
              ∫ φ, vqa.unweightedTermLoss j φ ∂uniformAnglePiMeasure (Fin m)|) :=
          cliffordProb_exists_le_sum Finset.univ _
      _ = ∑ j : Fin M, variance (vqa.unweightedTermLoss j) (uniformAnglePiMeasure (Fin m)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hfn : vqa.unweightedTermLoss j =
              fun φ ↦ expectVal vqa.initState (vqa.circuit.unitary φ)
                (hermitianPauli (vqa.observable.pauli j)) :=
            funext fun φ ↦ vqa.unweightedTermLoss_eq j φ
          rw [hfn]
          exact singlePauli_clifford_nonzero_prob_eq_variance vqa.circuit vqa.initState_stabilizer
            (vqa.observable.pauli j)
  refine ⟨hval, fun k ↦ ?_, fun k l ↦ ?_⟩
  · exact (vqa.loss_isTrigPolyDegOne.cliffordProb_partialDeriv_ne_zero_le k _).trans
      (mul_le_mul_of_nonneg_left hval (by norm_num))
  · exact (vqa.loss_isTrigPolyDegOne.cliffordProb_hessian_ne_zero_le k l _).trans
      (mul_le_mul_of_nonneg_left hval (by norm_num))

/-- Polynomial-vs-exponential absorption helper: for any `d : ℕ` and `1 < b' < b`, there exists
`C > 0` such that `(n + 1)^d * b⁻¹^n ≤ C * (b')⁻¹^n` for all `n : ℕ`. -/
theorem exists_const_poly_mul_inv_pow_le {d : ℕ} {b b' : ℝ} (hb' : 1 < b') (hbb' : b' < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n + 1 : ℝ) ^ d) * (b⁻¹ ^ n) ≤ C * (b'⁻¹ ^ n) := by
  have hb : 0 < b := lt_trans (lt_trans zero_lt_one hb') hbb'
  have hb'_pos : 0 < b' := lt_trans zero_lt_one hb'
  have hr : 1 < b / b' := (one_lt_div hb'_pos).mpr hbb'
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ d) / (b / b') ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt d hr
  have hshift : Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ d) / (b / b') ^ (n + 1))
      Filter.atTop (nhds 0) :=
    htend.comp (Filter.tendsto_add_atTop_nat 1)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (((n + 1 : ℕ) : ℝ) ^ d) / (b / b') ^ (n + 1) < 1 :=
    hshift.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  let f : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) ^ d) / (b / b') ^ n
  let C : ℝ := max (b / b') ((Finset.range (N + 1)).sup' (by simp) f + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun n ↦ ?_⟩
  have hratio : ((n + 1 : ℝ) ^ d) * (b⁻¹ ^ n) = f n * (b'⁻¹ ^ n) := by
    simp only [f, div_pow, inv_pow]
    have hbp : b ^ n ≠ 0 := pow_ne_zero n hb.ne'
    have hbp' : b' ^ n ≠ 0 := pow_ne_zero n hb'_pos.ne'
    field_simp [hbp, hbp']
  rw [hratio]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  by_cases hn : n ≤ N
  · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    have hle : f n ≤ (Finset.range (N + 1)).sup' (by simp) f := Finset.le_sup' f hmem
    linarith [le_max_right (b / b') ((Finset.range (N + 1)).sup' (by simp) f + 1)]
  · push Not at hn
    have hlt := hN n (le_of_lt hn)
    have hfn : f n ≤ b / b' := by
      have hpos : 0 < (b / b') ^ (n + 1) := by positivity
      have h1 : ((n + 1 : ℝ) ^ d) < (b / b') ^ (n + 1) := by
        have hlt' : ((n + 1 : ℝ) ^ d) / (b / b') ^ (n + 1) < 1 := by
          simpa [Nat.cast_add, Nat.cast_one] using hlt
        exact (div_lt_one hpos).mp hlt'
      have h2 : f n < b / b' := by
        simp only [f]
        rw [div_lt_iff₀ (by positivity)]
        simpa [pow_succ'] using h1
      exact le_of_lt h2
    exact hfn.trans (le_max_left _ _)

/-- **Theorem 1 (Asymptotic Multi-Term Repair (a)):** for a family of `CliffordVQA` instances with
polynomially many Pauli terms `M(n) ≤ C_M (n + 1)^d` and uniformly exponentially decaying
unweighted Pauli variances `Var[L_{P_j}] ≤ C_v b^{-n}` (`b > 1`), for every `1 < b' < b` there
exists `C > 0` such that the Clifford nonzero probabilities of `L - E[L]`, `∂_k L`, and `∂_k ∂_l L`
are `≤ C (b')^{-n}`, `≤ 2 C (b')^{-n}`, and `≤ 4 C (b')^{-n}` respectively. -/
theorem thm_zero_sum_variance_asymptotic
    {m M : ℕ → ℕ} (vqa : ∀ n : ℕ, CliffordVQA n (m n) (M n))
    {C_M C_v b b' : ℝ} {d : ℕ} (hCM : 0 ≤ C_M) (hCv : 0 ≤ C_v)
    (hb' : 1 < b') (hbb' : b' < b)
    (hM : ∀ n : ℕ, (M n : ℝ) ≤ C_M * (n + 1 : ℝ) ^ d)
    (hvar : ∀ n (j : Fin (M n)),
      variance ((vqa n).unweightedTermLoss j) (uniformAnglePiMeasure (Fin (m n))) ≤
        C_v * (b⁻¹ ^ n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      cliffordProb (fun a : Fin (m n) → Fin 4 ↦
        0 < |(vqa n).loss (cliffordPoint a) -
          ∫ φ, (vqa n).loss φ ∂uniformAnglePiMeasure (Fin (m n))|) ≤ C * (b'⁻¹ ^ n) ∧
      (∀ k : Fin (m n),
        cliffordProb (fun a : Fin (m n) → Fin 4 ↦
          0 < |partialDeriv k (vqa n).loss (cliffordPoint a)|) ≤ 2 * C * (b'⁻¹ ^ n)) ∧
      (∀ k l : Fin (m n),
        cliffordProb (fun a : Fin (m n) → Fin 4 ↦
          0 < |hessianMatrix (vqa n).loss (cliffordPoint a) k l|) ≤ 4 * C * (b'⁻¹ ^ n)) := by
  rcases exists_const_poly_mul_inv_pow_le (d := d) hb' hbb' with ⟨C₀, hC₀, hpoly⟩
  refine ⟨C_M * C_v * C₀ + 1, by positivity, fun n ↦ ?_⟩
  have hsum :
      ∑ j : Fin (M n), variance ((vqa n).unweightedTermLoss j)
          (uniformAnglePiMeasure (Fin (m n))) ≤ (C_M * C_v * C₀ + 1) * (b'⁻¹ ^ n) := by
    have hb_pos : 0 < b := lt_trans (lt_trans zero_lt_one hb') hbb'
    have hb'_pos : 0 < b' := lt_trans zero_lt_one hb'
    calc
      ∑ j : Fin (M n), variance ((vqa n).unweightedTermLoss j)
          (uniformAnglePiMeasure (Fin (m n)))
        ≤ ∑ _j : Fin (M n), C_v * (b⁻¹ ^ n) := Finset.sum_le_sum fun j _ ↦ hvar n j
      _ = (M n : ℝ) * (C_v * (b⁻¹ ^ n)) := by simp
      _ ≤ (C_M * (n + 1 : ℝ) ^ d) * (C_v * (b⁻¹ ^ n)) :=
          mul_le_mul_of_nonneg_right (hM n) (by positivity)
      _ = (C_M * C_v) * (((n + 1 : ℝ) ^ d) * (b⁻¹ ^ n)) := by ring
      _ ≤ (C_M * C_v) * (C₀ * (b'⁻¹ ^ n)) :=
          mul_le_mul_of_nonneg_left (hpoly n) (mul_nonneg hCM hCv)
      _ ≤ (C_M * C_v * C₀ + 1) * (b'⁻¹ ^ n) := by
          have : 0 ≤ b'⁻¹ ^ n := by positivity
          nlinarith
  have hthm := thm_zero_sum_variance_bound (vqa n)
  refine ⟨hthm.1.trans hsum, fun k ↦ ?_, fun k l ↦ ?_⟩
  · calc
      cliffordProb (fun a ↦ 0 < |partialDeriv k (vqa n).loss (cliffordPoint a)|)
        ≤ 2 * ∑ j : Fin (M n), variance ((vqa n).unweightedTermLoss j)
            (uniformAnglePiMeasure (Fin (m n))) := hthm.2.1 k
      _ ≤ 2 * ((C_M * C_v * C₀ + 1) * (b'⁻¹ ^ n)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = 2 * (C_M * C_v * C₀ + 1) * (b'⁻¹ ^ n) := by ring
  · calc
      cliffordProb (fun a ↦ 0 < |hessianMatrix (vqa n).loss (cliffordPoint a) k l|)
        ≤ 4 * ∑ j : Fin (M n), variance ((vqa n).unweightedTermLoss j)
            (uniformAnglePiMeasure (Fin (m n))) := hthm.2.2 k l
      _ ≤ 4 * ((C_M * C_v * C₀ + 1) * (b'⁻¹ ^ n)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = 4 * (C_M * C_v * C₀ + 1) * (b'⁻¹ ^ n) := by ring

/-- **Theorem 1 (Sharp Multi-Term Repair (b), uniform nonzero Clifford gap):** if a degree-1
trigonometric polynomial `F` has a uniform nonzero Clifford gap `δ > 0` (meaning every nonzero
deviation `|F(φ_c) - E[F]|` is at least `δ`), then using ONLY total variance `Var[F]`, the
Clifford nonzero probabilities of `F - E[F]`, `∂_k F`, and `∂_k ∂_l F` are bounded by
`Var[F] / δ^2`, `2 Var[F] / δ^2`, and `4 Var[F] / δ^2`. -/
theorem thm_zero_gap_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ a : ι → Fin 4,
      F (cliffordPoint a) = ∫ φ, F φ ∂uniformAnglePiMeasure ι ∨
        δ ≤ |F (cliffordPoint a) - ∫ φ, F φ ∂uniformAnglePiMeasure ι|) :
    cliffordProb (fun a : ι → Fin 4 ↦
      0 < |F (cliffordPoint a) - ∫ φ, F φ ∂uniformAnglePiMeasure ι|) ≤
      variance F (uniformAnglePiMeasure ι) / δ ^ 2 ∧
    (∀ k : ι,
      cliffordProb (fun a : ι → Fin 4 ↦
        0 < |partialDeriv k F (cliffordPoint a)|) ≤
        2 * variance F (uniformAnglePiMeasure ι) / δ ^ 2) ∧
    (∀ k l : ι,
      cliffordProb (fun a : ι → Fin 4 ↦
        0 < |hessianMatrix F (cliffordPoint a) k l|) ≤
        4 * variance F (uniformAnglePiMeasure ι) / δ ^ 2) := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hval :
      cliffordProb (fun a : ι → Fin 4 ↦
        0 < |F (cliffordPoint a) - ∫ φ, F φ ∂uniformAnglePiMeasure ι|) ≤
        variance F (uniformAnglePiMeasure ι) / δ ^ 2 := by
    rw [le_div_iff₀ hδ2, variance_eq_clifford_avg hF, cliffordProb_eq_sum_ite, mul_comm,
      ← mul_assoc, mul_comm (δ ^ 2), mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (by positivity)
    split_ifs with h
    · rw [mul_one]
      rcases hgap a with heq | hge
      · rw [heq, sub_self, abs_zero] at h
        exact (lt_irrefl 0 h).elim
      · have hsq : δ ^ 2 ≤ |F (cliffordPoint a) - ∫ φ, F φ ∂uniformAnglePiMeasure ι| ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (F (cliffordPoint a) -
            ∫ φ, F φ ∂uniformAnglePiMeasure ι)]) hge
        simpa [sq_abs] using hsq
    · rw [mul_zero]
      exact sq_nonneg _
  refine ⟨hval, fun k ↦ ?_, fun k l ↦ ?_⟩
  · calc
      cliffordProb (fun a ↦ 0 < |partialDeriv k F (cliffordPoint a)|)
        ≤ 2 * cliffordProb (fun a ↦
            0 < |F (cliffordPoint a) - ∫ φ, F φ ∂uniformAnglePiMeasure ι|) :=
          hF.cliffordProb_partialDeriv_ne_zero_le k _
      _ ≤ 2 * (variance F (uniformAnglePiMeasure ι) / δ ^ 2) :=
          mul_le_mul_of_nonneg_left hval (by norm_num)
      _ = 2 * variance F (uniformAnglePiMeasure ι) / δ ^ 2 := by ring
  · calc
      cliffordProb (fun a ↦ 0 < |hessianMatrix F (cliffordPoint a) k l|)
        ≤ 4 * cliffordProb (fun a ↦
            0 < |F (cliffordPoint a) - ∫ φ, F φ ∂uniformAnglePiMeasure ι|) :=
          hF.cliffordProb_hessian_ne_zero_le k l _
      _ ≤ 4 * (variance F (uniformAnglePiMeasure ι) / δ ^ 2) :=
          mul_le_mul_of_nonneg_left hval (by norm_num)
      _ = 4 * variance F (uniformAnglePiMeasure ι) / δ ^ 2 := by ring

/-! ### Section 3.4 & Appendix B.3: Pauli basis completeness and random Pauli variance -/

/-- **Pauli basis completeness:** every `2^n × 2^n` complex matrix `σ` expands in the Hermitian
Pauli basis as `∑_P Tr[σ P] P = 2^n σ`. -/
theorem pauli_basis_expansion {n : ℕ} (σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ∑ p : PauliLabel n, (σ * hermitianPauli p).trace • hermitianPauli p =
      (2 ^ n : ℂ) • σ := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ p : PauliLabel n,
      (σ * hermitianPauli p).trace * hermitianPauli p x y =
        (σ * pauliString p.1 p.2).trace * (pauliString p.1 p.2)ᴴ x y := by
    intro p
    have hconj : hermitianPauli p x y = (hermitianPauli p)ᴴ x y := by
      rw [(hermitianPauli_isHermitian p).eq]
    rw [hconj, hermitianPauli_eq_smul, Matrix.mul_smul, Matrix.trace_smul, conjTranspose_smul,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have hI : Complex.I ^ overlapWeight p.1 p.2 * star (Complex.I ^ overlapWeight p.1 p.2) = 1 := by
      rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I,
        neg_neg, one_pow]
    linear_combination ((σ * pauliString p.1 p.2).trace * (pauliString p.1 p.2)ᴴ x y) * hI
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  have hxor_iff : ∀ u v a : Fin n → Bool, (u = v + a) ↔ (v = u + a) := fun u v a ↦ by
    constructor <;> intro h <;> funext i <;>
      have hi := congrFun h i <;>
      change _ = xor _ _ at hi ⊢ <;>
      cases hu : u i <;> cases hv : v i <;> cases ha : a i <;>
        rw [hu, hv, ha] at hi <;> first | rfl | exact absurd hi (by decide)
  have htr : ∀ (a b : Fin n → Bool),
      (σ * pauliString a b).trace =
        ∑ z : Fin n → Bool, σ z (z + a) * (signVal (b ⬝ᵥ z) : ℂ) := fun a b ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pauliString_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_eq_single (z + a)]
    · have hz : (z + a) + a = z := (hxor_iff (z + a) z a).mp rfl |>.symm
      simp only [hz, ↓reduceIte]
    · intro w _ hw
      have hne : z ≠ w + a := fun h ↦ hw ((hxor_iff z w a).mp h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hinner : ∀ (a : Fin n → Bool),
      ∑ b : Fin n → Bool, (σ * pauliString a b).trace * (pauliString a b)ᴴ x y =
        if y = x + a then (2 ^ n : ℂ) * σ x (x + a) else 0 := fun a ↦ by
    simp_rw [htr, conjTranspose_pauliString_apply]
    by_cases hxy : y = x + a
    · have hxy' : x = y + a := (hxor_iff y x a).mp hxy
      have hite : ∀ b : Fin n → Bool,
          (if x = y + a then (signVal (b ⬝ᵥ x) : ℂ) else 0) = (signVal (b ⬝ᵥ x) : ℂ) := fun b ↦ by
        simp only [hxy', ↓reduceIte]
      have hite2 : (if y = x + a then (2 ^ n : ℂ) * σ x (x + a) else 0) =
          (2 ^ n : ℂ) * σ x (x + a) := by simp only [hxy, ↓reduceIte]
      simp_rw [hite]
      rw [hite2]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      calc
        ∑ z : Fin n → Bool, ∑ b : Fin n → Bool,
            σ z (z + a) * (signVal (b ⬝ᵥ z) : ℂ) * (signVal (b ⬝ᵥ x) : ℂ)
          = ∑ z : Fin n → Bool, σ z (z + a) *
              ((∑ b : Fin n → Bool, signVal (z ⬝ᵥ b) * signVal (x ⬝ᵥ b) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            push_cast
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [dotProduct_comm b z, dotProduct_comm b x]
            ring
        _ = ∑ z : Fin n → Bool, σ z (z + a) * (if z = x then (2 ^ n : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [sum_signVal_dotProduct_mul_signVal_dotProduct]
            split_ifs <;> simp [Fintype.card_fin]
        _ = (2 ^ n : ℂ) * σ x (x + a) := by
            rw [Finset.sum_eq_single x]
            · simp [mul_comm]
            · intro z _ hzx; simp [hzx]
            · intro h; exact (h (Finset.mem_univ x)).elim
    · have hxy' : x ≠ y + a := fun h ↦ hxy ((hxor_iff x y a).mp h)
      have hite : ∀ b : Fin n → Bool,
          (if x = y + a then (signVal (b ⬝ᵥ x) : ℂ) else 0) = 0 := fun b ↦ by
        simp only [hxy', ↓reduceIte]
      have hite2 : (if y = x + a then (2 ^ n : ℂ) * σ x (x + a) else 0) = 0 := by
        simp only [hxy, ↓reduceIte]
      simp_rw [hite, mul_zero, Finset.sum_const_zero]
      exact hite2.symm
  simp_rw [hinner]
  rw [Finset.sum_eq_single (x + y)]
  · have hxy : x + (x + y) = y := by
      funext i; change xor (x i) (xor (x i) (y i)) = y i
      cases x i <;> cases y i <;> rfl
    simp only [hxy, ↓reduceIte]
  · intro a _ ha
    have hne : y ≠ x + a := by
      intro h; apply ha
      funext i
      have hi := congrFun h i
      change y i = xor (x i) (a i) at hi
      change a i = xor (x i) (y i)
      cases hxi : x i <;> cases hai : a i <;> cases hyi : y i <;>
        rw [hxi, hai, hyi] at hi <;> first | rfl | exact absurd hi (by decide)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Purity Parseval identity (Section 3.4, Eq. (12)):** for any stabilizer state `ρ` and any
unitary matrix `U`, the sum of squared Pauli expectation values equals `2^n` identically. -/
theorem sum_sq_expectVal_hermitianPauli_eq_two_pow {n : ℕ}
    {ρ U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsStabilizerState ρ) (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    ∑ p : PauliLabel n, expectVal ρ U (hermitianPauli p) ^ 2 = (2 : ℝ) ^ n := by
  let σ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U * ρ * Uᴴ
  have hσ_dm : IsDensityMatrix σ := hρ.isDensityMatrix.conj_unitary hU
  have hσ_idem : σ * σ = σ := by
    have hρ_idem : ρ * ρ = ρ := hρ.mul_self
    have hU' : Uᴴ * U = 1 := by
      simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    calc
      σ * σ = U * ρ * (Uᴴ * U) * ρ * Uᴴ := by simp only [σ, Matrix.mul_assoc]
      _ = U * (ρ * ρ) * Uᴴ := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = σ := by rw [hρ_idem]
  have hexp := congrArg (fun M ↦ (σ * M).trace) (pauli_basis_expansion σ)
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    hσ_idem, hσ_dm.trace_eq_one, mul_one] at hexp
  have htr_eq : ∀ p : PauliLabel n,
      (σ * hermitianPauli p).trace = (expectVal ρ U (hermitianPauli p) : ℂ) := fun p ↦ by
    have hcyc : (σ * hermitianPauli p).trace = (ρ * Uᴴ * hermitianPauli p * U).trace := by
      calc
        (σ * hermitianPauli p).trace
          = (U * (ρ * Uᴴ * hermitianPauli p)).trace := by simp only [σ, Matrix.mul_assoc]
        _ = (ρ * Uᴴ * hermitianPauli p * U).trace := Matrix.trace_mul_comm _ _
    rw [hcyc, trace_eq_ofReal_expectVal hρ.isDensityMatrix.posSemidef.isHermitian
      (hermitianPauli_isHermitian p)]
  simp_rw [htr_eq] at hexp
  have hre := congrArg Complex.re hexp
  have h2re : ((2 : ℂ) ^ n).re = (2 : ℝ) ^ n := by
    have hcast : ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.ofReal_re]
  rw [h2re] at hre
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero] at hre
  simpa only [sq] using hre

/-- **Section 3.4 (Eq. (12)) and Appendix B.3:** for any stabilizer initial
state `ρ`, any `CliffordCircuit`, and any fixed/free parameter split `(free, θ)`, the uniform
average over all `4^n` Pauli strings `P` of the second moment `E_φ[L_P(θ, φ)^2]` equals `2^{-n}`
identically. -/
theorem avg_second_moment_pauli_eq_two_pow_neg {n m : ℕ} (c : CliffordCircuit n m)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsStabilizerState ρ)
    (free : Finset (Fin m)) (θ : {k : Fin m // k ∉ free} → ℝ) :
    (4 ^ n : ℝ)⁻¹ * ∑ p : PauliLabel n,
      ∫ φ, expectVal ρ (c.unitary (mergeSplit free θ φ)) (hermitianPauli p) ^ 2
        ∂uniformAnglePiMeasure {k : Fin m // k ∈ free} = (2 : ℝ)⁻¹ ^ n := by
  have hint : ∀ p : PauliLabel n,
      Integrable (fun φ : {k : Fin m // k ∈ free} → ℝ ↦
        expectVal ρ (c.unitary (mergeSplit free θ φ)) (hermitianPauli p) ^ 2)
        (uniformAnglePiMeasure {k : Fin m // k ∈ free}) := fun p ↦
    (((c.expectVal_isTrigPolyDegOne ρ (hermitianPauli p)).restrictFree free θ).sq).integrable _
  rw [← integral_finsetSum _ fun p _ ↦ hint p]
  have hsum : ∀ φ : {k : Fin m // k ∈ free} → ℝ,
      ∑ p : PauliLabel n,
        expectVal ρ (c.unitary (mergeSplit free θ φ)) (hermitianPauli p) ^ 2 = (2 : ℝ) ^ n :=
    fun φ ↦ sum_sq_expectVal_hermitianPauli_eq_two_pow hρ (c.unitary_mem_unitaryGroup _)
  simp_rw [hsum, integral_const]
  simp only [probReal_univ, one_smul, inv_pow]
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [h4]
  field_simp [h2n]

/-- **Section 3.4 (Eq. (12)):** the average variance over all `4^n` Pauli strings
is bounded above by `2^{-n}` for every Clifford circuit and stabilizer initial state. -/
theorem avg_variance_pauli_le_two_pow_neg {n m : ℕ} (c : CliffordCircuit n m)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsStabilizerState ρ) :
    (4 ^ n : ℝ)⁻¹ * ∑ p : PauliLabel n,
      variance (fun φ : Fin m → ℝ ↦ expectVal ρ (c.unitary φ) (hermitianPauli p))
        (uniformAnglePiMeasure (Fin m)) ≤ (2 : ℝ)⁻¹ ^ n := by
  have hle : ∀ p : PauliLabel n,
      variance (fun φ : Fin m → ℝ ↦ expectVal ρ (c.unitary φ) (hermitianPauli p))
          (uniformAnglePiMeasure (Fin m)) ≤
        ∫ φ, expectVal ρ (c.unitary φ) (hermitianPauli p) ^ 2
          ∂uniformAnglePiMeasure (Fin m) := fun p ↦ by
    have hdeg := c.expectVal_isTrigPolyDegOne ρ (hermitianPauli p)
    rw [variance_eq_sub (hdeg.toDegTwo.memLp_two _)]
    simp only [Pi.pow_apply]
    linarith [sq_nonneg (∫ φ, expectVal ρ (c.unitary φ) (hermitianPauli p)
      ∂uniformAnglePiMeasure (Fin m))]
  calc
    (4 ^ n : ℝ)⁻¹ * ∑ p : PauliLabel n,
        variance (fun φ : Fin m → ℝ ↦ expectVal ρ (c.unitary φ) (hermitianPauli p))
          (uniformAnglePiMeasure (Fin m))
      ≤ (4 ^ n : ℝ)⁻¹ * ∑ p : PauliLabel n,
          ∫ φ, expectVal ρ (c.unitary φ) (hermitianPauli p) ^ 2
            ∂uniformAnglePiMeasure (Fin m) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hle p) (by positivity)
    _ = (2 : ℝ)⁻¹ ^ n := by
        have hint : ∀ p : PauliLabel n,
            Integrable (fun φ : Fin m → ℝ ↦
              expectVal ρ (c.unitary φ) (hermitianPauli p) ^ 2)
              (uniformAnglePiMeasure (Fin m)) := fun p ↦
          ((c.expectVal_isTrigPolyDegOne ρ (hermitianPauli p)).sq).integrable _
        rw [← integral_finsetSum _ fun p _ ↦ hint p]
        have hsum : ∀ φ : Fin m → ℝ,
            ∑ p : PauliLabel n, expectVal ρ (c.unitary φ) (hermitianPauli p) ^ 2 = (2 : ℝ) ^ n :=
          fun φ ↦ sum_sq_expectVal_hermitianPauli_eq_two_pow hρ (c.unitary_mem_unitaryGroup φ)
        simp_rw [hsum, integral_const]
        simp only [probReal_univ, one_smul, inv_pow]
        have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
        rw [h4]
        field_simp [h2n]

/-- **Markov tail bound over random Pauli strings (Appendix B.3):** for any threshold `t > 0`,
the fraction of Pauli strings `p : PauliLabel n` whose restricted second moment `E_φ[L_p(θ, φ)^2]`
is at least `t` is at most `2^{-n} / t`. -/
theorem random_pauli_second_moment_markov {n m : ℕ} (c : CliffordCircuit n m)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsStabilizerState ρ)
    (free : Finset (Fin m)) (θ : {k : Fin m // k ∉ free} → ℝ) {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter fun p : PauliLabel n ↦
        t ≤ ∫ φ, expectVal ρ (c.unitary (mergeSplit free θ φ)) (hermitianPauli p) ^ 2
          ∂uniformAnglePiMeasure {k : Fin m // k ∈ free}).card : ℝ) / (4 ^ n : ℝ) ≤
      (2 : ℝ)⁻¹ ^ n / t := by
  classical
  let f : PauliLabel n → ℝ := fun p ↦
    ∫ φ, expectVal ρ (c.unitary (mergeSplit free θ φ)) (hermitianPauli p) ^ 2
      ∂uniformAnglePiMeasure {k : Fin m // k ∈ free}
  let S : Finset (PauliLabel n) := Finset.univ.filter fun p ↦ t ≤ f p
  have hf_nn : ∀ p, 0 ≤ f p := fun p ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hsum_le : (S.card : ℝ) * t ≤ ∑ p : PauliLabel n, f p := by
    calc
      (S.card : ℝ) * t = ∑ _p ∈ S, t := by simp
      _ ≤ ∑ p ∈ S, f p := Finset.sum_le_sum fun p hp ↦ (Finset.mem_filter.mp hp).2
      _ ≤ ∑ p : PauliLabel n, f p :=
        Finset.sum_le_univ_sum_of_nonneg hf_nn
  have havg := avg_second_moment_pauli_eq_two_pow_neg c hρ free θ
  change (4 ^ n : ℝ)⁻¹ * ∑ p : PauliLabel n, f p = (2 : ℝ)⁻¹ ^ n at havg
  rw [div_le_div_iff₀ (by positivity) ht]
  have h4pos : (0 : ℝ) < 4 ^ n := by positivity
  have htot : ∑ p : PauliLabel n, f p = (4 ^ n : ℝ) * (2 : ℝ)⁻¹ ^ n := by
    rw [← havg]; field_simp [h4pos.ne']
  linarith

end Papers.arxiv_2405_05332
