module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Green, Jonathan Lindbloom, Anne Gelb,
   "Complex-Valued Signal Recovery using the Bayesian LASSO", arXiv:2403.16992,
   https://arxiv.org/abs/2403.16992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.VonMises.Angle

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.ExpCos

/-!
# Complex-Valued Bayesian LASSO: Phase Conditionals and Best–Fisher Sampler

This module formalizes the single-coordinate von Mises phase conditional (`thm:cond_vonmises`),
the unitary joint von Mises phase factorization (`thm:vonmises`), and the Best–Fisher wrapped-Cauchy
rejection-sampling parameter bounds and squeeze inequality (`alg:rejAccCauchy`) for the
complex-valued Bayesian LASSO (CVBL) from Green, Lindbloom, and Gelb (`arXiv:2403.16992v1`) under
standard Lean axioms.

## Main declarations

- Conditional phase posterior: `phaseVec`, `condVonMisesU`, `condVonMisesV`, `condVonMisesKappa`,
  `condVonMisesMu`, `condVonMisesMu_eq_piecewise`, `condVonMisesMu_coe_addCircle_of_neg`,
  `linear_comb_cos_sin_eq_sqrt_cos`, `quadForm_phase_eq_cos_sum`, `cond_phase_exponent_eq`,
  `cond_phase_density_eq_vonMises`.
- Joint phase posterior for unitary forward operators: `phase_normSq_of_unitary`,
  `integral_phase_kernel_Ico`, `joint_phase_density_of_unitary_eq_prod_vonMises`,
  `tilted_phase_of_unitary_eq_pi_vonMisesAngleMeasure`.
- Best–Fisher von Mises rejection sampler: `bestFisherTau`, `bestFisherRho`, `bestFisherR`,
  `two_lt_bestFisherTau`, `bestFisherRho_pos`, `bestFisherRho_lt_one`, `one_lt_bestFisherR`,
  `bestFisherR_eq_tau_div_two_mul`, `bestFisher_f_mem_Icc`, `bestFisher_c_pos`,
  `bestFisher_acceptance_ratio_le_one`, `bestFisher_squeeze_ineq`.

## Source correspondence

- `3_proposed_methods.tex`:
  - `thm:cond_vonmises` (`appendix_proofs.tex`): `phaseVec`, `condVonMisesU`, `condVonMisesV`,
    `condVonMisesKappa`, `condVonMisesMu`, `condVonMisesMu_eq_piecewise`,
    `linear_comb_cos_sin_eq_sqrt_cos`, `quadForm_phase_eq_cos_sum`, `cond_phase_exponent_eq`,
    `cond_phase_density_eq_vonMises`.
  - `thm:vonmises` (`appendix_proofs.tex`): `phase_normSq_of_unitary`,
    `integral_phase_kernel_Ico`, `joint_phase_density_of_unitary_eq_prod_vonMises`,
    `tilted_phase_of_unitary_eq_pi_vonMisesAngleMeasure`.
  - `alg:rejAccCauchy` (Best–Fisher 1979): `bestFisherTau`, `bestFisherRho`, `bestFisherR`,
    `two_lt_bestFisherTau`, `bestFisherRho_pos`, `bestFisherRho_lt_one`, `one_lt_bestFisherR`,
    `bestFisherR_eq_tau_div_two_mul`, `bestFisher_f_mem_Icc`, `bestFisher_c_pos`,
    `bestFisher_acceptance_ratio_le_one`, `bestFisher_squeeze_ineq`.

## Formalization notes

- In `thm:cond_vonmises` (`3_proposed_methods.tex`), the phase parameters are formalized in
  repaired form: `condVonMisesU` and `condVonMisesV` use $\alpha_{i,k}$ directly for all
  $k \neq i$ rather than $\mathrm{sgn}(k - i)\alpha_{i,k}$ (since $A_{k,i} = \overline{A_{i,k}}$
  cancels the sign flip in the conjugate pair), and `condVonMisesMu` is
  $\mathrm{Complex.arg}(u_i + i v_i)$ rather than the source formula with $\arctan(-v_i/u_i)$
  and $\pi/2$ at $u_i = 0$ (which omitted the sign on $v_i/u_i$ and the $v_i < 0$ branch).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Matrix
open scoped ComplexConjugate ENNReal

namespace Papers.arxiv_2403_16992

/-! ### Conditional phase posterior: von Mises characterization (`thm:cond_vonmises`) -/

section ConditionalPhase

variable {m n : Type*}

/-- Complex phase vector `j ↦ exp(i ϕ j)`. -/
def phaseVec (ϕ : n → ℝ) : n → ℂ :=
  fun j ↦ Complex.exp ((ϕ j : ℂ) * Complex.I)

/-- Unfolding equation for `phaseVec`. -/
theorem phaseVec_def (ϕ : n → ℝ) :
    phaseVec ϕ = fun j ↦ Complex.exp ((ϕ j : ℂ) * Complex.I) := rfl

/-- Coordinatewise evaluation of `phaseVec`. -/
@[simp, grind =]
theorem phaseVec_apply (ϕ : n → ℝ) (j : n) :
    phaseVec ϕ j = Complex.exp ((ϕ j : ℂ) * Complex.I) := rfl

/-- Cosine coefficient `u_i` in the single-coordinate conditional von Mises potential (using
`α i k` uniformly for all `k ≠ i`). -/
def condVonMisesU [Fintype n] [DecidableEq n] (σ : ℝ) (a α : n → n → ℝ) (q φ ϕ : n → ℝ)
    (i : n) : ℝ :=
  2 * q i / σ ^ 2 * Real.cos (φ i) -
    ∑ k ∈ Finset.univ.erase i, 2 * a i k / σ ^ 2 * Real.cos (α i k + ϕ k)

/-- Unfolding equation for `condVonMisesU`. -/
theorem condVonMisesU_def [Fintype n] [DecidableEq n] (σ : ℝ) (a α : n → n → ℝ)
    (q φ ϕ : n → ℝ) (i : n) :
    condVonMisesU σ a α q φ ϕ i =
      2 * q i / σ ^ 2 * Real.cos (φ i) -
        ∑ k ∈ Finset.univ.erase i, 2 * a i k / σ ^ 2 * Real.cos (α i k + ϕ k) := rfl

/-- Sine coefficient `v_i` in the single-coordinate conditional von Mises potential (using
`α i k` uniformly for all `k ≠ i`). -/
def condVonMisesV [Fintype n] [DecidableEq n] (σ : ℝ) (a α : n → n → ℝ) (q φ ϕ : n → ℝ)
    (i : n) : ℝ :=
  2 * q i / σ ^ 2 * Real.sin (φ i) -
    ∑ k ∈ Finset.univ.erase i, 2 * a i k / σ ^ 2 * Real.sin (α i k + ϕ k)

/-- Unfolding equation for `condVonMisesV`. -/
theorem condVonMisesV_def [Fintype n] [DecidableEq n] (σ : ℝ) (a α : n → n → ℝ)
    (q φ ϕ : n → ℝ) (i : n) :
    condVonMisesV σ a α q φ ϕ i =
      2 * q i / σ ^ 2 * Real.sin (φ i) -
        ∑ k ∈ Finset.univ.erase i, 2 * a i k / σ ^ 2 * Real.sin (α i k + ϕ k) := rfl

/-- Concentration parameter `κ = √(u² + v²)` of the conditional von Mises law. -/
def condVonMisesKappa (u v : ℝ) : ℝ :=
  Real.sqrt (u ^ 2 + v ^ 2)

/-- Unfolding equation for `condVonMisesKappa`. -/
theorem condVonMisesKappa_def (u v : ℝ) :
    condVonMisesKappa u v = Real.sqrt (u ^ 2 + v ^ 2) := rfl

/-- `condVonMisesKappa` is always nonnegative. -/
theorem condVonMisesKappa_nonneg (u v : ℝ) : 0 ≤ condVonMisesKappa u v :=
  Real.sqrt_nonneg _

/-- Mean direction `μ = Complex.arg (u + v i)` in `(-π, π]` for `u cos x + v sin x`. -/
def condVonMisesMu (u v : ℝ) : ℝ :=
  Complex.arg ((u : ℂ) + (v : ℂ) * Complex.I)

/-- Unfolding equation for `condVonMisesMu`. -/
theorem condVonMisesMu_def (u v : ℝ) :
    condVonMisesMu u v = Complex.arg ((u : ℂ) + (v : ℂ) * Complex.I) := rfl

/-- Explicit piecewise `arctan(v / u)` characterization of `condVonMisesMu u v` across all four
quadrants and coordinate axes. -/
theorem condVonMisesMu_eq_piecewise (u v : ℝ) :
    condVonMisesMu u v =
      if 0 < u then Real.arctan (v / u)
      else if u = 0 then
        if 0 < v then Real.pi / 2 else if v < 0 then -(Real.pi / 2) else 0
      else if 0 ≤ v then Real.arctan (v / u) + Real.pi
      else Real.arctan (v / u) - Real.pi := by
  rw [condVonMisesMu_def]
  set z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  have hzre : z.re = u := by simp [z]
  have hzim : z.im = v := by simp [z]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hu_not_pos : ¬ (0 < u) := not_lt.mpr hu.le
    have hu_ne : u ≠ 0 := hu.ne
    rw [ite_eq_right hu_not_pos, ite_eq_right hu_ne]
    have hre_neg : (-z).re = -u := by simp [z]
    have him_neg : (-z).im = -v := by simp [z]
    have htan_neg : Real.tan (Complex.arg (-z)) = v / u := by
      rw [Complex.tan_arg, him_neg, hre_neg, neg_div_neg_eq]
    have harg_neg : Complex.arg (-z) = Real.arctan (v / u) := by
      refine (Real.arctan_eq_of_tan_eq htan_neg ?_).symm
      exact _root_.abs_lt.mp <| Complex.abs_arg_lt_pi_div_two_iff.mpr <|
        Or.inl (by simpa [hre_neg] using neg_pos.mpr hu)
    rcases le_or_gt 0 v with hv | hv
    · rw [ite_eq_left hv]
      rcases hv.eq_or_lt with rfl | hv_pos
      · have hzreal : z = (u : ℂ) := by simp [z]
        rw [hzreal, Complex.arg_ofReal_of_neg hu, zero_div, Real.arctan_zero, zero_add]
      · have harg_add := (Complex.arg_neg_eq_arg_add_pi_iff (x := -z)).mpr
          (Or.inl (by simpa [him_neg] using hv_pos))
        simpa [neg_neg, harg_neg] using harg_add
    · rw [ite_eq_right hv.not_ge]
      have harg_sub := (Complex.arg_neg_eq_arg_sub_pi_iff (x := -z)).mpr
        (Or.inl (by simpa [him_neg] using hv))
      simpa [neg_neg, harg_neg] using harg_sub
  · rw [ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_left rfl]
    have hz_zero : z = (v : ℂ) * Complex.I := by simp [z]
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · rw [ite_eq_right hv.not_gt, ite_eq_left hv, Complex.arg_eq_neg_pi_div_two_iff]
      exact ⟨hzre, hzim ▸ hv⟩
    · rw [ite_eq_right (lt_irrefl (0 : ℝ)), ite_eq_right (lt_irrefl (0 : ℝ))]
      simp [hz_zero]
    · rw [ite_eq_left hv, Complex.arg_eq_pi_div_two_iff]
      exact ⟨hzre, hzim ▸ hv⟩
  · rw [ite_eq_left hu]
    have htan : Real.tan (Complex.arg z) = v / u := by
      rw [Complex.tan_arg, hzre, hzim]
    refine (Real.arctan_eq_of_tan_eq htan ?_).symm
    exact _root_.abs_lt.mp
      (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa [hzre] using hu)))

/-- On `AddCircle (2 * π)`, the negative-half-plane branch `u < 0` agrees with
`arctan (v / u) + π` regardless of the sign of `v`. -/
theorem condVonMisesMu_coe_addCircle_of_neg {u : ℝ} (hu : u < 0) (v : ℝ) :
    (condVonMisesMu u v : AddCircle (2 * Real.pi)) =
      ((Real.arctan (v / u) + Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
  rw [condVonMisesMu_eq_piecewise, ite_eq_right hu.not_gt, ite_eq_right hu.ne]
  split_ifs with hv
  · rfl
  · have h : Real.arctan (v / u) - Real.pi =
        (Real.arctan (v / u) + Real.pi) + (-1 : ℤ) • (2 * Real.pi) := by
      simp
      ring
    rw [h, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- Fundamental harmonic addition identity:
`u cos x + v sin x = √(u² + v²) cos(x - condVonMisesMu u v)`. -/
theorem linear_comb_cos_sin_eq_sqrt_cos (u v x : ℝ) :
    u * Real.cos x + v * Real.sin x =
      Real.sqrt (u ^ 2 + v ^ 2) * Real.cos (x - condVonMisesMu u v) := by
  set z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  have hnorm : ‖z‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [z]
  have hcos : ‖z‖ * Real.cos z.arg = u := by simp [z]
  have hsin : ‖z‖ * Real.sin z.arg = v := by simp [z]
  rw [condVonMisesMu_def, ← hnorm, Real.cos_sub, mul_add, mul_left_comm ‖z‖ (Real.cos x),
    mul_left_comm ‖z‖ (Real.sin x), hcos, hsin, mul_comm (Real.cos x) u, mul_comm (Real.sin x) v]

/-- Expansion of a Hermitian quadratic form `e^{-iϕ}ᵀ A e^{iϕ}` over `Fin k` as the diagonal
sum plus upper-triangular cosine interactions. -/
theorem quadForm_phase_eq_cos_sum {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.IsHermitian)
    (a α : Fin k → Fin k → ℝ)
    (hA_polar : ∀ i j, A i j = (a i j : ℂ) * Complex.exp ((α i j : ℂ) * Complex.I))
    (ϕ : Fin k → ℝ) :
    (star (phaseVec ϕ) ⬝ᵥ (A *ᵥ phaseVec ϕ)).re =
      (∑ i, (A i i).re) +
        ∑ i, ∑ j ∈ Finset.Ioi i, 2 * a i j * Real.cos (α i j - ϕ i + ϕ j) := by
  let f : Fin k → Fin k → ℝ := fun i j ↦ (star (phaseVec ϕ i) * A i j * phaseVec ϕ j).re
  have hf_symm : ∀ i j, f j i = f i j := fun i j ↦ by
    have hij : A j i = star (A i j) := (congr_fun₂ hA.eq j i).symm
    have hconj : star (phaseVec ϕ j) * A j i * phaseVec ϕ i =
        star (star (phaseVec ϕ i) * A i j * phaseVec ϕ j) := by
      rw [hij]
      simp [star_mul, mul_comm, mul_left_comm]
    change (star (phaseVec ϕ j) * A j i * phaseVec ϕ i).re =
      (star (phaseVec ϕ i) * A i j * phaseVec ϕ j).re
    rw [hconj, Complex.star_def, Complex.conj_re]
  have hf_re : ∀ i j, f i j = a i j * Real.cos (α i j - ϕ i + ϕ j) := fun i j ↦ by
    change (star (phaseVec ϕ i) * A i j * phaseVec ϕ j).re = a i j * Real.cos (α i j - ϕ i + ϕ j)
    rw [hA_polar i j, phaseVec_apply, phaseVec_apply]
    have hconj : star (Complex.exp ((ϕ i : ℂ) * Complex.I)) =
        Complex.exp (-((ϕ i : ℂ) * Complex.I)) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg]
    have hexp :
        star (Complex.exp ((ϕ i : ℂ) * Complex.I)) *
            ((a i j : ℂ) * Complex.exp ((α i j : ℂ) * Complex.I)) *
            Complex.exp ((ϕ j : ℂ) * Complex.I) =
          (a i j : ℂ) * Complex.exp (((α i j - ϕ i + ϕ j : ℝ) : ℂ) * Complex.I) := by
      rw [hconj]
      calc
        Complex.exp (-((ϕ i : ℂ) * Complex.I)) *
            ((a i j : ℂ) * Complex.exp ((α i j : ℂ) * Complex.I)) *
            Complex.exp ((ϕ j : ℂ) * Complex.I) =
          (a i j : ℂ) *
            (Complex.exp (-((ϕ i : ℂ) * Complex.I)) *
              Complex.exp ((α i j : ℂ) * Complex.I) *
              Complex.exp ((ϕ j : ℂ) * Complex.I)) := by ring
        _ = (a i j : ℂ) * Complex.exp (((α i j - ϕ i + ϕ j : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 2
          push_cast
          ring
    rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hsum_split : (∑ i : Fin k, ∑ j : Fin k, f i j) =
      (∑ i : Fin k, f i i) + 2 * ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, f i j := by
    have hlt_gt : (∑ i : Fin k, ∑ j : Fin k, f i j) =
        (∑ i : Fin k, f i i) +
          (∑ i : Fin k, ∑ j ∈ Finset.Iio i, f i j) +
          (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, f i j) := by
      have hrow (i : Fin k) : (∑ j : Fin k, f i j) =
          f i i + (∑ j ∈ Finset.Iio i, f i j) + ∑ j ∈ Finset.Ioi i, f i j := by
        have hpart : (Finset.univ : Finset (Fin k)) =
            insert i (Finset.Iio i ∪ Finset.Ioi i) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
            Finset.mem_Ioi, true_iff]
          rcases lt_trichotomy j i with h | rfl | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        rw [hpart, Finset.sum_insert (by simp), Finset.sum_union (by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_Iio] at hx1
          simp only [Finset.mem_Ioi] at hx2
          exact lt_asymm hx1 hx2)]
        ring
      simp_rw [hrow, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin k, ∑ j ∈ Finset.Iio i, f i j) =
        ∑ i : Fin k, ∑ j ∈ Finset.Ioi i, f i j := by
      have hl : ∀ i : Fin k, (∑ j ∈ Finset.Iio i, f i j) =
          ∑ j : Fin k, if j < i then f i j else 0 := fun i ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
      have hr : ∀ j : Fin k, (∑ i ∈ Finset.Ioi j, f j i) =
          ∑ i : Fin k, if j < i then f j i else 0 := fun j ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
      simp_rw [hl, hr]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · exact hf_symm j i
      · rfl
    linarith
  have hdiag : (∑ i : Fin k, f i i) = ∑ i : Fin k, (A i i).re := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (star (phaseVec ϕ i) * A i i * phaseVec ϕ i).re = (A i i).re
    have hmul : star (phaseVec ϕ i) * A i i * phaseVec ϕ i =
        A i i * (star (phaseVec ϕ i) * phaseVec ϕ i) := by ring
    have hnorm : star (phaseVec ϕ i) * phaseVec ϕ i = 1 := by
      rw [phaseVec_apply, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [hmul, hnorm, mul_one]
  have hdot : (star (phaseVec ϕ) ⬝ᵥ (A *ᵥ phaseVec ϕ)).re = ∑ i : Fin k, ∑ j : Fin k, f i j := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum, f]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc]
  rw [hdot, hsum_split, hdiag, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hf_re, mul_assoc]

/-- Coordinate-split identity for a Hermitian quadratic form evaluated at `Function.update ϕ i t`.
-/
private lemma quadForm_phase_update_eq [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (a α : n → n → ℝ)
    (hA_polar : ∀ j k, A j k = (a j k : ℂ) * Complex.exp ((α j k : ℂ) * Complex.I))
    (ϕ : n → ℝ) (i : n) (t : ℝ) :
    (star (phaseVec (Function.update ϕ i t)) ⬝ᵥ (A *ᵥ phaseVec (Function.update ϕ i t))).re =
      (A i i).re +
        (∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
          (star (phaseVec ϕ j) * A j k * phaseVec ϕ k).re) +
        ∑ k ∈ Finset.univ.erase i, 2 * a i k * Real.cos (α i k + ϕ k - t) := by
  let θ := phaseVec (Function.update ϕ i t)
  have hθ_apply_self : θ i = Complex.exp ((t : ℂ) * Complex.I) := by simp [θ]
  have hθ_apply_ne : ∀ k ∈ Finset.univ.erase i, θ k = phaseVec ϕ k := fun k hk ↦ by
    simp [θ, (Finset.mem_erase.mp hk).1]
  let f : n → n → ℝ := fun j k ↦ (star (θ j) * A j k * θ k).re
  have hf_symm : ∀ k, f k i = f i k := fun k ↦ by
    have hij : A k i = star (A i k) := (congr_fun₂ hA.eq k i).symm
    have hconj : star (θ k) * A k i * θ i = star (star (θ i) * A i k * θ k) := by
      rw [hij]
      simp [star_mul, mul_comm, mul_left_comm]
    change (star (θ k) * A k i * θ i).re = (star (θ i) * A i k * θ k).re
    rw [hconj, Complex.star_def, Complex.conj_re]
  have hdot : (star θ ⬝ᵥ (A *ᵥ θ)).re = ∑ j : n, ∑ k : n, f j k := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum, f]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc]
  have hrow_split : ∀ j : n, (∑ k : n, f j k) = f j i + ∑ k ∈ Finset.univ.erase i, f j k :=
    fun j ↦ (Finset.add_sum_erase Finset.univ (f j) (Finset.mem_univ i)).symm
  have hsum_split : (∑ j : n, ∑ k : n, f j k) =
      f i i + (∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, f j k) +
        2 * ∑ k ∈ Finset.univ.erase i, f i k := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ∑ k : n, f j k) (Finset.mem_univ i)]
    conv_lhs =>
      lhs; rw [hrow_split i]
    conv_lhs =>
      rhs; arg 2; ext j; rw [hrow_split j]
    rw [Finset.sum_add_distrib]
    have hcol : (∑ j ∈ Finset.univ.erase i, f j i) = ∑ k ∈ Finset.univ.erase i, f i k :=
      Finset.sum_congr rfl fun k _ ↦ hf_symm k
    rw [hcol]
    ring
  have hfii : f i i = (A i i).re := by
    change (star (θ i) * A i i * θ i).re = (A i i).re
    have hmul : star (θ i) * A i i * θ i = A i i * (star (θ i) * θ i) := by ring
    have hnorm : star (θ i) * θ i = 1 := by
      rw [hθ_apply_self, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [hmul, hnorm, mul_one]
  have hrest : (∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, f j k) =
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
        (star (phaseVec ϕ j) * A j k * phaseVec ϕ k).re := by
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    change (star (θ j) * A j k * θ k).re = (star (phaseVec ϕ j) * A j k * phaseVec ϕ k).re
    rw [hθ_apply_ne j hj, hθ_apply_ne k hk]
  have hfik : ∀ k ∈ Finset.univ.erase i, f i k = a i k * Real.cos (α i k + ϕ k - t) :=
    fun k hk ↦ by
      change (star (θ i) * A i k * θ k).re = a i k * Real.cos (α i k + ϕ k - t)
      rw [hθ_apply_self, hθ_apply_ne k hk, hA_polar i k, phaseVec_apply]
      have hconj : star (Complex.exp ((t : ℂ) * Complex.I)) =
          Complex.exp (-((t : ℂ) * Complex.I)) := by
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          mul_neg]
      have hexp :
          star (Complex.exp ((t : ℂ) * Complex.I)) *
              ((a i k : ℂ) * Complex.exp ((α i k : ℂ) * Complex.I)) *
              Complex.exp ((ϕ k : ℂ) * Complex.I) =
            (a i k : ℂ) * Complex.exp (((α i k + ϕ k - t : ℝ) : ℂ) * Complex.I) := by
        rw [hconj]
        calc
          Complex.exp (-((t : ℂ) * Complex.I)) *
              ((a i k : ℂ) * Complex.exp ((α i k : ℂ) * Complex.I)) *
              Complex.exp ((ϕ k : ℂ) * Complex.I) =
            (a i k : ℂ) *
              (Complex.exp (-((t : ℂ) * Complex.I)) *
                Complex.exp ((α i k : ℂ) * Complex.I) *
                Complex.exp ((ϕ k : ℂ) * Complex.I)) := by ring
          _ = (a i k : ℂ) * Complex.exp (((α i k + ϕ k - t : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 2
            push_cast
            ring
      rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hdot, hsum_split, hfii, hrest, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hfik k hk, ← mul_assoc]

/-- Exact single-coordinate conditional exponent for the phase vector `ϕ` in the sparse-transform
CVBL model: separating `ϕ_i = t` gives `c₀ + κ_i cos(t - μ_i)` with `c₀` independent of `t`. -/
theorem cond_phase_exponent_eq [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix m n ℂ) (g : n → ℝ) (y : m → ℂ) (σ : ℝ) (a α : n → n → ℝ) (q φ : n → ℝ)
    (hA_polar : ∀ j k, ((F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *
        (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))) j k =
      (a j k : ℂ) * Complex.exp ((α j k : ℂ) * Complex.I))
    (hq_polar : (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I))
    (ϕ : n → ℝ) (i : n) :
    ∃ c₀ : ℝ, ∀ t : ℝ,
      -‖WithLp.toLp 2 (y - (F * Matrix.diagonal (fun r ↦ (g r : ℂ))) *ᵥ
            phaseVec (Function.update ϕ i t))‖ ^ 2 / σ ^ 2 =
        c₀ +
          condVonMisesKappa (condVonMisesU σ a α q φ ϕ i) (condVonMisesV σ a α q φ ϕ i) *
            Real.cos (t -
              condVonMisesMu (condVonMisesU σ a α q φ ϕ i) (condVonMisesV σ a α q φ ϕ i)) := by
  set F₂ := F * Matrix.diagonal (fun r ↦ (g r : ℂ))
  set A := F₂ᴴ * F₂
  have hA : A.IsHermitian := isHermitian_conjTranspose_mul_self F₂
  set R_quad := (A i i).re +
    ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
      (star (phaseVec ϕ j) * A j k * phaseVec ϕ k).re
  set R_lin := ∑ k ∈ Finset.univ.erase i, 2 * q k * Real.cos (ϕ k - φ k)
  set y_norm := ∑ j : m, ‖y j‖ ^ 2
  refine ⟨-(y_norm + R_quad - R_lin) / σ ^ 2, fun t ↦ ?_⟩
  set θ := phaseVec (Function.update ϕ i t)
  have hnorm_expand :
      ‖WithLp.toLp 2 (y - F₂ *ᵥ θ)‖ ^ 2 =
        y_norm - 2 * (star y ⬝ᵥ (F₂ *ᵥ θ)).re + (star θ ⬝ᵥ (A *ᵥ θ)).re := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hquad : (star θ ⬝ᵥ (A *ᵥ θ)).re = ∑ j : m, ‖(F₂ *ᵥ θ) j‖ ^ 2 := by
      have hAθ : star θ ⬝ᵥ (A *ᵥ θ) = star (F₂ *ᵥ θ) ⬝ᵥ (F₂ *ᵥ θ) := by
        dsimp [A]
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
      rw [hAθ, dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.star_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.sq_norm, Complex.normSq_apply]
      ring
    have hcross : 2 * (star y ⬝ᵥ (F₂ *ᵥ θ)).re =
        ∑ j : m, 2 * ((y j).re * ((F₂ *ᵥ θ) j).re + (y j).im * ((F₂ *ᵥ θ) j).im) := by
      rw [dotProduct, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Complex.mul_re]
    rw [hquad, hcross]
    dsimp [y_norm]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hlin_expand : 2 * (star y ⬝ᵥ (F₂ *ᵥ θ)).re =
      2 * q i * Real.cos (t - φ i) + R_lin := by
    have hstar : star y ⬝ᵥ (F₂ *ᵥ θ) = star (F₂ᴴ *ᵥ y) ⬝ᵥ θ := by
      simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
        conjTranspose_apply, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hstar, hq_polar]
    have hsum : (star (fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I)) ⬝ᵥ θ).re =
        ∑ k : n, q k * Real.cos ((Function.update ϕ i t k) - φ k) := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_I, mul_neg, θ, phaseVec_apply]
      calc
        ((q k : ℂ) * Complex.exp (-((φ k : ℂ) * Complex.I)) *
              Complex.exp (((Function.update ϕ i t k : ℂ)) * Complex.I)).re =
            ((q k : ℂ) *
              (Complex.exp (-((φ k : ℂ) * Complex.I)) *
                Complex.exp (((Function.update ϕ i t k : ℂ)) * Complex.I))).re := by
          congr 1
          ring
        _ = ((q k : ℂ) *
              Complex.exp (((Function.update ϕ i t k - φ k : ℝ) : ℂ) * Complex.I)).re := by
          rw [← Complex.exp_add]
          congr 3
          push_cast
          ring
        _ = q k * Real.cos ((Function.update ϕ i t k) - φ k) := by
          rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    rw [hsum, Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self, ← mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  have hquad_expand := quadForm_phase_update_eq A hA a α hA_polar ϕ i t
  have hcos_sum :
      2 * q i / σ ^ 2 * Real.cos (t - φ i) -
          ∑ k ∈ Finset.univ.erase i, 2 * a i k / σ ^ 2 * Real.cos (α i k + ϕ k - t) =
        condVonMisesU σ a α q φ ϕ i * Real.cos t +
          condVonMisesV σ a α q φ ϕ i * Real.sin t := by
    have hsplit_q : 2 * q i / σ ^ 2 * Real.cos (t - φ i) =
        (2 * q i / σ ^ 2 * Real.cos (φ i)) * Real.cos t +
          (2 * q i / σ ^ 2 * Real.sin (φ i)) * Real.sin t := by
      rw [Real.cos_sub]
      ring
    have hsplit_a :
        ∑ k ∈ Finset.univ.erase i, 2 * a i k / σ ^ 2 * Real.cos (α i k + ϕ k - t) =
          (∑ k ∈ Finset.univ.erase i,
              2 * a i k / σ ^ 2 * Real.cos (α i k + ϕ k)) * Real.cos t +
            (∑ k ∈ Finset.univ.erase i,
              2 * a i k / σ ^ 2 * Real.sin (α i k + ϕ k)) * Real.sin t := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.cos_sub]
      ring
    rw [hsplit_q, hsplit_a, condVonMisesU_def, condVonMisesV_def]
    ring
  have hharm := linear_comb_cos_sin_eq_sqrt_cos
    (condVonMisesU σ a α q φ ϕ i) (condVonMisesV σ a α q φ ϕ i) t
  rw [← condVonMisesKappa_def] at hharm
  rw [← hharm, ← hcos_sum, hnorm_expand, hlin_expand, hquad_expand]
  have hdiv :
      (∑ k ∈ Finset.univ.erase i, 2 * a i k * Real.cos (α i k + ϕ k - t)) / σ ^ 2 =
        ∑ k ∈ Finset.univ.erase i, 2 * a i k / σ ^ 2 * Real.cos (α i k + ϕ k - t) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  change -(y_norm - (2 * q i * Real.cos (t - φ i) + R_lin) +
        ((A i i).re +
            ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
              (star (phaseVec ϕ j) * A j k * phaseVec ϕ k).re +
          ∑ k ∈ Finset.univ.erase i, 2 * a i k * Real.cos (α i k + ϕ k - t))) / σ ^ 2 =
      -(y_norm + R_quad - R_lin) / σ ^ 2 +
        (2 * q i / σ ^ 2 * Real.cos (t - φ i) -
          ∑ k ∈ Finset.univ.erase i, 2 * a i k / σ ^ 2 * Real.cos (α i k + ϕ k - t))
  rw [← hdiv]
  dsimp [R_quad]
  ring

/-- The single-period integral of `exp (κ cos (t - μ))` on `[-π, π)` equals `2π I₀(κ)`. -/
private lemma integral_Ico_exp_mul_cos_sub (μ κ : ℝ) :
    ∫ t in Set.Ico (-Real.pi) Real.pi, Real.exp (κ * Real.cos (t - μ)) =
      2 * Real.pi * Real.besselI 0 κ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hle]
  have hper : ∀ t : ℝ, Real.exp (κ * Real.cos (t - μ)) =
      Real.exp (κ * Real.cos_periodic.lift ((t : AddCircle (2 * Real.pi)) - μ)) := fun t ↦ by
    rw [← AddCircle.coe_sub, Function.Periodic.lift_coe]
  simp_rw [hper]
  have hpi : Real.pi = -Real.pi + 2 * Real.pi := by ring
  rw [show ∫ t in (-Real.pi)..Real.pi,
      Real.exp (κ * Real.cos_periodic.lift ((t : AddCircle (2 * Real.pi)) - μ)) =
      ∫ t in (-Real.pi)..(-Real.pi + 2 * Real.pi),
        Real.exp (κ * Real.cos_periodic.lift ((t : AddCircle (2 * Real.pi)) - μ)) by rw [← hpi]]
  rw [AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)
      (fun θ ↦ Real.exp (κ * Real.cos_periodic.lift (θ - μ)))]
  have hhaar := Real.integral_exp_mul_cos_sub (μ : AddCircle (2 * Real.pi)) κ
  rw [AddCircle.integral_haarAddCircle, smul_eq_mul, inv_mul_eq_div] at hhaar
  field_simp [Real.two_pi_pos.ne'] at hhaar ⊢
  linarith

/-- Single-coordinate conditional phase distribution: the conditional kernel on `[-π, π)` is
proportional to, and when normalized equals, the von Mises density
`vonMisesPDFReal (μ_i : AddCircle (2π)) κ_i / (2π)`, and the corresponding tilted measure equals
`TauCeti.Probability.vonMisesAngleMeasure`. -/
theorem cond_phase_density_eq_vonMises [Fintype m] [Fintype n] [DecidableEq n]
    (F : Matrix m n ℂ) (g : n → ℝ) (y : m → ℂ) (σ : ℝ) (a α : n → n → ℝ) (q φ : n → ℝ)
    (hA_polar : ∀ j k, ((F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *
        (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))) j k =
      (a j k : ℂ) * Complex.exp ((α j k : ℂ) * Complex.I))
    (hq_polar : (F * Matrix.diagonal (fun r ↦ (g r : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I))
    (ϕ : n → ℝ) (i : n) :
    let u := condVonMisesU σ a α q φ ϕ i
    let v := condVonMisesV σ a α q φ ϕ i
    let κ := condVonMisesKappa u v
    let μ := condVonMisesMu u v
    let K : ℝ → ℝ := fun t ↦
      Real.exp (-‖WithLp.toLp 2 (y - (F * Matrix.diagonal (fun r ↦ (g r : ℂ))) *ᵥ
        phaseVec (Function.update ϕ i t))‖ ^ 2 / σ ^ 2)
    (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
        K t = C * (TauCeti.Probability.vonMisesPDFReal
          (μ : AddCircle (2 * Real.pi)) κ t / (2 * Real.pi))) ∧
      (∀ t : ℝ, K t / (∫ s in Set.Ico (-Real.pi) Real.pi, K s) =
        TauCeti.Probability.vonMisesPDFReal (μ : AddCircle (2 * Real.pi)) κ t / (2 * Real.pi)) ∧
      (volume.restrict (Set.Ico (-Real.pi) Real.pi)).tilted
          (fun t ↦ -‖WithLp.toLp 2 (y - (F * Matrix.diagonal (fun r ↦ (g r : ℂ))) *ᵥ
            phaseVec (Function.update ϕ i t))‖ ^ 2 / σ ^ 2) =
        TauCeti.Probability.vonMisesAngleMeasure (μ : AddCircle (2 * Real.pi)) κ := by
  intro u v κ μ K
  obtain ⟨c₀, hc₀⟩ := cond_phase_exponent_eq F g y σ a α q φ hA_polar hq_polar ϕ i
  let C : ℝ := Real.exp c₀ * (2 * Real.pi * Real.besselI 0 κ)
  have hI0 : 0 < Real.besselI 0 κ := Real.besselI_zero_left_pos κ
  have hCpos : 0 < C := mul_pos (Real.exp_pos c₀) (mul_pos Real.two_pi_pos hI0)
  have hK_eq : ∀ t : ℝ, K t = Real.exp c₀ * Real.exp (κ * Real.cos (t - μ)) := fun t ↦ by
    change Real.exp (-‖WithLp.toLp 2 (y - (F * Matrix.diagonal (fun r ↦ (g r : ℂ))) *ᵥ
      phaseVec (Function.update ϕ i t))‖ ^ 2 / σ ^ 2) =
      Real.exp c₀ * Real.exp (κ * Real.cos (t - μ))
    rw [hc₀ t, Real.exp_add]
  have hprop : ∀ t : ℝ, K t = C * (TauCeti.Probability.vonMisesPDFReal
      (μ : AddCircle (2 * Real.pi)) κ t / (2 * Real.pi)) := fun t ↦ by
    rw [hK_eq t, TauCeti.Probability.vonMisesPDFReal_coe_coe]
    dsimp [C]
    field_simp [Real.two_pi_pos.ne', hI0.ne']
  have hZ : ∫ s in Set.Ico (-Real.pi) Real.pi, K s = C := by
    simp_rw [hK_eq, integral_const_mul, integral_Ico_exp_mul_cos_sub]
    rfl
  refine ⟨⟨C, hCpos, hprop⟩, fun t ↦ ?_, ?_⟩
  · rw [hZ, hprop t, mul_div_cancel_left₀ _ hCpos.ne']
  · have hnorm_fn :
        (fun t : ℝ ↦
            ENNReal.ofReal (K t / ∫ s in Set.Ico (-Real.pi) Real.pi, K s)) =
          fun t : ℝ ↦ ENNReal.ofReal (TauCeti.Probability.vonMisesPDFReal
            (μ : AddCircle (2 * Real.pi)) κ t / (2 * Real.pi)) := by
      funext t
      rw [hZ, hprop t, mul_div_cancel_left₀ _ hCpos.ne']
    rw [Measure.tilted, TauCeti.Probability.vonMisesAngleMeasure_eq_withDensity
      (condVonMisesKappa_nonneg u v)]
    exact congrArg (volume.restrict (Set.Ico (-Real.pi) Real.pi)).withDensity hnorm_fn

end ConditionalPhase

/-! ### Joint phase posterior for unitary forward operators (`thm:vonmises`) -/

section JointPhase

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Norm-squared expansion of `y - F₂ *ᵥ e^{iϕ}` when `F` is unitary (`Fᴴ * F = 1`),
`F₂ = F * diag(g)`, and `F₂ᴴ *ᵥ y = q * e^{iφ}`. -/
theorem phase_normSq_of_unitary (F : Matrix ι ι ℂ) (hF : Fᴴ * F = 1) (g : ι → ℝ) (y : ι → ℂ)
    (q φ : ι → ℝ)
    (hq : (F * Matrix.diagonal (fun j ↦ (g j : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I))
    (ϕ : ι → ℝ) :
    ∑ j, ‖y j - ((F * Matrix.diagonal (fun k ↦ (g k : ℂ))) *ᵥ
          fun k ↦ Complex.exp ((ϕ k : ℂ) * Complex.I)) j‖ ^ 2 =
      (∑ j, g j ^ 2) - 2 * ∑ j, q j * Real.cos (ϕ j - φ j) + ∑ j, ‖y j‖ ^ 2 := by
  set F₂ := F * Matrix.diagonal (fun k ↦ (g k : ℂ))
  set θ : ι → ℂ := fun k ↦ Complex.exp ((ϕ k : ℂ) * Complex.I)
  have hA : F₂ᴴ * F₂ = Matrix.diagonal (fun k ↦ ((g k : ℂ) ^ 2)) := by
    dsimp [F₂]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ F, hF, Matrix.one_mul,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext k
    simp [sq]
  have hquad : (star θ ⬝ᵥ ((F₂ᴴ * F₂) *ᵥ θ)).re = ∑ j, g j ^ 2 := by
    rw [hA]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum, θ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnorm : star (Complex.exp ((ϕ j : ℂ) * Complex.I)) *
        Complex.exp ((ϕ j : ℂ) * Complex.I) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hmul : star (Complex.exp ((ϕ j : ℂ) * Complex.I)) *
        ((g j : ℂ) ^ 2 * Complex.exp ((ϕ j : ℂ) * Complex.I)) = (g j : ℂ) ^ 2 := by
      calc
        star (Complex.exp ((ϕ j : ℂ) * Complex.I)) *
            ((g j : ℂ) ^ 2 * Complex.exp ((ϕ j : ℂ) * Complex.I)) =
          (g j : ℂ) ^ 2 * (star (Complex.exp ((ϕ j : ℂ) * Complex.I)) *
            Complex.exp ((ϕ j : ℂ) * Complex.I)) := by ring
        _ = (g j : ℂ) ^ 2 := by rw [hnorm, mul_one]
    rw [hmul]
    norm_cast
  have hquad_norm : ∑ j, ‖(F₂ *ᵥ θ) j‖ ^ 2 = (star θ ⬝ᵥ ((F₂ᴴ * F₂) *ᵥ θ)).re := by
    have h1 : star θ ⬝ᵥ ((F₂ᴴ * F₂) *ᵥ θ) = star (F₂ *ᵥ θ) ⬝ᵥ (F₂ *ᵥ θ) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
    rw [h1, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.star_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  have hcross : (star y ⬝ᵥ (F₂ *ᵥ θ)).re = ∑ j, q j * Real.cos (ϕ j - φ j) := by
    have hstar : star y ⬝ᵥ (F₂ *ᵥ θ) = star (F₂ᴴ *ᵥ y) ⬝ᵥ θ := by
      simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
        conjTranspose_apply, star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hstar, hq, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_I, mul_neg, θ]
    calc
      ((q j : ℂ) * Complex.exp (-((φ j : ℂ) * Complex.I)) *
            Complex.exp ((ϕ j : ℂ) * Complex.I)).re =
          ((q j : ℂ) *
            (Complex.exp (-((φ j : ℂ) * Complex.I)) *
              Complex.exp ((ϕ j : ℂ) * Complex.I))).re := by
        congr 1
        ring
      _ = ((q j : ℂ) * Complex.exp (((ϕ j - φ j : ℝ) : ℂ) * Complex.I)).re := by
        rw [← Complex.exp_add]
        congr 3
        push_cast
        ring
      _ = q j * Real.cos (ϕ j - φ j) := by
        rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hcross_sum : 2 * (star y ⬝ᵥ (F₂ *ᵥ θ)).re =
      ∑ j, 2 * ((y j).re * ((F₂ *ᵥ θ) j).re + (y j).im * ((F₂ *ᵥ θ) j).im) := by
    rw [dotProduct, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Complex.mul_re]
  rw [← hquad, ← hquad_norm, ← hcross, hcross_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- Factorization of the joint phase unnormalized density over `[-π, π)^n` for unitary `F`. -/
private lemma phase_kernel_eq_prod_of_unitary (F : Matrix ι ι ℂ) (hF : Fᴴ * F = 1) (g : ι → ℝ)
    (y : ι → ℂ) (q φ : ι → ℝ)
    (hq : (F * Matrix.diagonal (fun j ↦ (g j : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I))
    (σ : ℝ) (ϕ : ι → ℝ) :
    Real.exp (-(∑ j, ‖y j - ((F * Matrix.diagonal (fun k ↦ (g k : ℂ))) *ᵥ
          fun k ↦ Complex.exp ((ϕ k : ℂ) * Complex.I)) j‖ ^ 2) / σ ^ 2) =
      Real.exp (-(∑ j, g j ^ 2 + ∑ j, ‖y j‖ ^ 2) / σ ^ 2) *
        ∏ j, Real.exp ((2 / σ ^ 2 * q j) * Real.cos (ϕ j - φ j)) := by
  rw [phase_normSq_of_unitary F hF g y q φ hq ϕ]
  have hsum : (2 * ∑ j, q j * Real.cos (ϕ j - φ j)) / σ ^ 2 =
      ∑ j, (2 / σ ^ 2 * q j) * Real.cos (ϕ j - φ j) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hexp :
      -(((∑ j, g j ^ 2) - 2 * ∑ j, q j * Real.cos (ϕ j - φ j) + ∑ j, ‖y j‖ ^ 2)) / σ ^ 2 =
        -(∑ j, g j ^ 2 + ∑ j, ‖y j‖ ^ 2) / σ ^ 2 +
          ∑ j, (2 / σ ^ 2 * q j) * Real.cos (ϕ j - φ j) := by
    rw [← hsum]
    ring
  rw [hexp, Real.exp_add, Real.exp_sum]

/-- Exact integral over `[-π, π)^n` of the unnormalized joint phase kernel for unitary `F`. -/
theorem integral_phase_kernel_Ico (F : Matrix ι ι ℂ) (hF : Fᴴ * F = 1) (g : ι → ℝ) (y : ι → ℂ)
    (q φ : ι → ℝ)
    (hq : (F * Matrix.diagonal (fun j ↦ (g j : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I))
    (σ : ℝ) :
    ∫ ϕ in Set.univ.pi (fun _ : ι ↦ Set.Ico (-Real.pi) Real.pi),
        Real.exp (-(∑ j, ‖y j - ((F * Matrix.diagonal (fun k ↦ (g k : ℂ))) *ᵥ
          fun k ↦ Complex.exp ((ϕ k : ℂ) * Complex.I)) j‖ ^ 2) / σ ^ 2) =
      Real.exp (-(∑ j, g j ^ 2 + ∑ j, ‖y j‖ ^ 2) / σ ^ 2) *
        ∏ j, (2 * Real.pi * Real.besselI 0 (2 / σ ^ 2 * q j)) := by
  have hpi :
      (volume : Measure (ι → ℝ)).restrict (Set.univ.pi fun _ : ι ↦ Set.Ico (-Real.pi) Real.pi) =
      Measure.pi (fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Ico (-Real.pi) Real.pi)) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hfac : ∀ ϕ : ι → ℝ,
      Real.exp (-(∑ j, ‖y j - ((F * Matrix.diagonal (fun k ↦ (g k : ℂ))) *ᵥ
          fun k ↦ Complex.exp ((ϕ k : ℂ) * Complex.I)) j‖ ^ 2) / σ ^ 2) =
        Real.exp (-(∑ j, g j ^ 2 + ∑ j, ‖y j‖ ^ 2) / σ ^ 2) *
          ∏ j, Real.exp ((2 / σ ^ 2 * q j) * Real.cos (ϕ j - φ j)) :=
    fun ϕ ↦ phase_kernel_eq_prod_of_unitary F hF g y q φ hq σ ϕ
  simp_rw [hfac, integral_const_mul, hpi]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun j t ↦ Real.exp ((2 / σ ^ 2 * q j) * Real.cos (t - φ j)))]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact integral_Ico_exp_mul_cos_sub (φ j) (2 / σ ^ 2 * q j)

/-- Joint phase conditional density for unitary `F`: dividing the unnormalized kernel on `[-π, π)^n`
by its integral gives the product of independent von Mises densities
`∏ i, vonMisesPDFReal (φ i : AddCircle (2π)) (2 / σ² * q i) (ϕ i) / (2π)`. -/
theorem joint_phase_density_of_unitary_eq_prod_vonMises (F : Matrix ι ι ℂ) (hF : Fᴴ * F = 1)
    (g : ι → ℝ) (y : ι → ℂ) (q φ : ι → ℝ)
    (hq : (F * Matrix.diagonal (fun j ↦ (g j : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I))
    (σ : ℝ) (ϕ : ι → ℝ) :
    let K : (ι → ℝ) → ℝ := fun ψ ↦
      Real.exp (-(∑ j, ‖y j - ((F * Matrix.diagonal (fun k ↦ (g k : ℂ))) *ᵥ
        fun k ↦ Complex.exp ((ψ k : ℂ) * Complex.I)) j‖ ^ 2) / σ ^ 2)
    K ϕ / (∫ ψ in Set.univ.pi (fun _ : ι ↦ Set.Ico (-Real.pi) Real.pi), K ψ) =
      ∏ i, (TauCeti.Probability.vonMisesPDFReal
        (φ i : AddCircle (2 * Real.pi)) (2 / σ ^ 2 * q i) (ϕ i) / (2 * Real.pi)) := by
  intro K
  have hI_pos : ∀ j, 0 < 2 * Real.pi * Real.besselI 0 (2 / σ ^ 2 * q j) :=
    fun j ↦ mul_pos Real.two_pi_pos (Real.besselI_zero_left_pos _)
  have hprod_ne : (∏ j, (2 * Real.pi * Real.besselI 0 (2 / σ ^ 2 * q j))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hI_pos j).ne'
  have hc_pos : 0 < Real.exp (-(∑ j, g j ^ 2 + ∑ j, ‖y j‖ ^ 2) / σ ^ 2) := Real.exp_pos _
  have hZ := integral_phase_kernel_Ico F hF g y q φ hq σ
  have hK := phase_kernel_eq_prod_of_unitary F hF g y q φ hq σ ϕ
  dsimp [K] at hZ ⊢
  rw [hZ, hK, mul_div_mul_left _ _ hc_pos.ne', ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.vonMisesPDFReal_coe_coe]
  field_simp [Real.two_pi_pos.ne', (Real.besselI_zero_left_pos _).ne']

/-- Measure-level factorization of the joint phase conditional for unitary `F` and `0 ≤ q`:
the exponentially tilted Lebesgue measure on `[-π, π)^n` equals the product of independent
fixed-chart von Mises laws `Measure.pi (fun i ↦ vonMisesAngleMeasure ...)`. -/
theorem tilted_phase_of_unitary_eq_pi_vonMisesAngleMeasure (F : Matrix ι ι ℂ) (hF : Fᴴ * F = 1)
    (g : ι → ℝ) (y : ι → ℂ) (q φ : ι → ℝ) (hq_nonneg : ∀ i, 0 ≤ q i)
    (hq : (F * Matrix.diagonal (fun j ↦ (g j : ℂ)))ᴴ *ᵥ y =
      fun j ↦ (q j : ℂ) * Complex.exp ((φ j : ℂ) * Complex.I))
    (σ : ℝ) :
    (volume.restrict (Set.univ.pi (fun _ : ι ↦ Set.Ico (-Real.pi) Real.pi))).tilted
        (fun ψ ↦ -(∑ j, ‖y j - ((F * Matrix.diagonal (fun k ↦ (g k : ℂ))) *ᵥ
          fun k ↦ Complex.exp ((ψ k : ℂ) * Complex.I)) j‖ ^ 2) / σ ^ 2) =
      Measure.pi (fun i ↦
        TauCeti.Probability.vonMisesAngleMeasure
          (φ i : AddCircle (2 * Real.pi)) (2 / σ ^ 2 * q i)) := by
  have : ∀ i : ι,
      IsProbabilityMeasure (TauCeti.Probability.vonMisesAngleMeasure
        (φ i : AddCircle (2 * Real.pi)) (2 / σ ^ 2 * q i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_vonMisesAngleMeasure _
      (mul_nonneg (div_nonneg zero_le_two (sq_nonneg σ)) (hq_nonneg i))
  set S : Set (ι → ℝ) := Set.univ.pi (fun _ : ι ↦ Set.Ico (-Real.pi) Real.pi)
  have hpi : (volume : Measure (ι → ℝ)).restrict S =
      Measure.pi (fun _ : ι ↦ (volume : Measure ℝ).restrict (Set.Ico (-Real.pi) Real.pi)) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  let f : ι → ℝ → ℝ := fun i t ↦
    TauCeti.Probability.vonMisesPDFReal (φ i : AddCircle (2 * Real.pi)) (2 / σ ^ 2 * q i) t /
      (2 * Real.pi)
  have hf_meas : ∀ i, Measurable (f i) := fun i ↦ by
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    exact ((TauCeti.Probability.continuous_vonMisesPDFReal _ _).comp
      (AddCircle.continuous_mk' _)).measurable.div_const _
  have hf_nonneg : ∀ i t, 0 ≤ f i t := fun i t ↦
    div_nonneg (TauCeti.Probability.vonMisesPDFReal_pos _ _ _).le Real.two_pi_pos.le
  have hdens := fun ψ ↦
    joint_phase_density_of_unitary_eq_prod_vonMises F hF g y q φ hq σ ψ
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.tilted, withDensity_apply _ (.univ_pi hs)]
  have hprod_dens :
      (fun ψ : ι → ℝ ↦ ENNReal.ofReal (Real.exp
            (-(∑ j, ‖y j - ((F * Matrix.diagonal (fun k ↦ (g k : ℂ))) *ᵥ
              fun k ↦ Complex.exp ((ψ k : ℂ) * Complex.I)) j‖ ^ 2) / σ ^ 2) /
          ∫ x in S, Real.exp
            (-(∑ j, ‖y j - ((F * Matrix.diagonal (fun k ↦ (g k : ℂ))) *ᵥ
              fun k ↦ Complex.exp ((x k : ℂ) * Complex.I)) j‖ ^ 2) / σ ^ 2))) =
        fun ψ : ι → ℝ ↦ ENNReal.ofReal (∏ i, f i (ψ i)) := by
    funext ψ
    exact congrArg ENNReal.ofReal (hdens ψ)
  rw [hprod_dens, hpi, Measure.restrict_pi_pi]
  let μ : ι → Measure ℝ := fun i ↦
    ((volume : Measure ℝ).restrict (Set.Ico (-Real.pi) Real.pi)).restrict (s i)
  have hμ_fin : ∀ i, IsFiniteMeasure (μ i) := fun i ↦ by
    dsimp [μ]
    rw [Measure.restrict_restrict (hs i)]
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    calc
      (volume : Measure ℝ) (s i ∩ Set.Ico (-Real.pi) Real.pi)
          ≤ (volume : Measure ℝ) (Set.Ico (-Real.pi) Real.pi) :=
        measure_mono Set.inter_subset_right
      _ < ⊤ := by
        rw [Real.volume_Ico]
        exact ENNReal.ofReal_lt_top
  have hint_coord : ∀ i, Integrable (f i) (μ i) := fun i ↦ by
    dsimp [μ]
    rw [Measure.restrict_restrict (hs i)]
    have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    have hcont : Continuous (f i) :=
      ((TauCeti.Probability.continuous_vonMisesPDFReal _ _).comp
        (AddCircle.continuous_mk' _)).div_const _
    exact (hcont.integrableOn_Icc.mono_set
      (Set.inter_subset_right.trans Set.Ico_subset_Icc_self)).integrable
  have hint_prod : Integrable (fun ψ : ι → ℝ ↦ ∏ i, f i (ψ i)) (Measure.pi μ) :=
    Integrable.fintype_prod hint_coord
  have hnn_prod : 0 ≤ᵐ[Measure.pi μ] fun ψ : ι → ℝ ↦ ∏ i, f i (ψ i) :=
    ae_of_all _ fun ψ ↦ Finset.prod_nonneg fun i _ ↦ hf_nonneg i (ψ i)
  change ∫⁻ ψ, ENNReal.ofReal (∏ i, f i (ψ i)) ∂Measure.pi μ =
    ∏ i, TauCeti.Probability.vonMisesAngleMeasure
      (φ i : AddCircle (2 * Real.pi)) (2 / σ ^ 2 * q i) (s i)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod hnn_prod, integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg fun t ↦ hf_nonneg i t)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hint_coord i) (ae_of_all _ fun t ↦ hf_nonneg i t),
    TauCeti.Probability.vonMisesAngleMeasure_eq_withDensity
      (mul_nonneg (div_nonneg zero_le_two (sq_nonneg σ)) (hq_nonneg i)),
    withDensity_apply _ (hs i)]

end JointPhase

/-! ### Best–Fisher (1979) wrapped-Cauchy rejection sampler parameters (`alg:rejAccCauchy`) -/

section BestFisher

/-- Auxiliary parameter `τ = 1 + √(1 + 4κ²)` in the Best–Fisher wrapped-Cauchy rejection
sampler for the von Mises distribution. -/
def bestFisherTau (κ : ℝ) : ℝ :=
  1 + Real.sqrt (1 + 4 * κ ^ 2)

/-- Unfolding equation for `bestFisherTau`. -/
theorem bestFisherTau_def (κ : ℝ) :
    bestFisherTau κ = 1 + Real.sqrt (1 + 4 * κ ^ 2) := rfl

/-- Wrapped-Cauchy envelope parameter `ρ = (τ - √(2τ)) / (2κ)` in the Best–Fisher sampler. -/
def bestFisherRho (κ : ℝ) : ℝ :=
  (bestFisherTau κ - Real.sqrt (2 * bestFisherTau κ)) / (2 * κ)

/-- Unfolding equation for `bestFisherRho`. -/
theorem bestFisherRho_def (κ : ℝ) :
    bestFisherRho κ = (bestFisherTau κ - Real.sqrt (2 * bestFisherTau κ)) / (2 * κ) := rfl

/-- Auxiliary ratio `r = (1 + ρ²) / (2ρ)` in the Best–Fisher sampler. -/
def bestFisherR (κ : ℝ) : ℝ :=
  (1 + bestFisherRho κ ^ 2) / (2 * bestFisherRho κ)

/-- Unfolding equation for `bestFisherR`. -/
theorem bestFisherR_def (κ : ℝ) :
    bestFisherR κ = (1 + bestFisherRho κ ^ 2) / (2 * bestFisherRho κ) := rfl

/-- Quadratic identity satisfied by `τ = bestFisherTau κ`: `τ² - 2τ = 4κ²`. -/
private lemma bestFisherTau_sq_sub_two_mul (κ : ℝ) :
    bestFisherTau κ ^ 2 - 2 * bestFisherTau κ = 4 * κ ^ 2 := by
  rw [bestFisherTau_def]
  have hsq : Real.sqrt (1 + 4 * κ ^ 2) ^ 2 = 1 + 4 * κ ^ 2 :=
    Real.sq_sqrt (by positivity)
  nlinarith [hsq]

/-- For `κ > 0`, `bestFisherTau κ > 2`. -/
theorem two_lt_bestFisherTau {κ : ℝ} (hκ : 0 < κ) : 2 < bestFisherTau κ := by
  rw [bestFisherTau_def]
  have h1 : 1 < Real.sqrt (1 + 4 * κ ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [sq_pos_of_pos hκ]
  linarith

/-- For `κ > 0`, `bestFisherRho κ > 0`. -/
theorem bestFisherRho_pos {κ : ℝ} (hκ : 0 < κ) : 0 < bestFisherRho κ := by
  have hτ : 2 < bestFisherTau κ := two_lt_bestFisherTau hκ
  have hsqrt : Real.sqrt (2 * bestFisherTau κ) < bestFisherTau κ := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  rw [bestFisherRho_def]
  exact div_pos (sub_pos.mpr hsqrt) (by positivity)

/-- For `κ > 0`, `bestFisherRho κ < 1`. -/
theorem bestFisherRho_lt_one {κ : ℝ} (hκ : 0 < κ) : bestFisherRho κ < 1 := by
  have hτ_gt : 2 * κ < bestFisherTau κ := by
    rw [bestFisherTau_def]
    have h4 : 2 * κ < Real.sqrt (1 + 4 * κ ^ 2) := by
      rw [Real.lt_sqrt (by positivity)]
      linarith
    linarith
  have hsq : (bestFisherTau κ - 2 * κ) ^ 2 < 2 * bestFisherTau κ := by
    have hid := bestFisherTau_sq_sub_two_mul κ
    nlinarith
  have hlt : bestFisherTau κ - 2 * κ < Real.sqrt (2 * bestFisherTau κ) := by
    have hnonneg : 0 ≤ bestFisherTau κ - 2 * κ := by linarith
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rw [bestFisherRho_def, div_lt_one (by positivity)]
  linarith

/-- For `κ > 0`, `bestFisherRho κ ∈ (0, 1)`. -/
theorem bestFisherRho_mem_Ioo {κ : ℝ} (hκ : 0 < κ) : bestFisherRho κ ∈ Set.Ioo 0 1 :=
  ⟨bestFisherRho_pos hκ, bestFisherRho_lt_one hκ⟩

/-- For `κ > 0`, `bestFisherR κ > 1`. -/
theorem one_lt_bestFisherR {κ : ℝ} (hκ : 0 < κ) : 1 < bestFisherR κ := by
  have hρ0 : 0 < bestFisherRho κ := bestFisherRho_pos hκ
  have hρ1 : bestFisherRho κ < 1 := bestFisherRho_lt_one hκ
  rw [bestFisherR_def, one_lt_div (by positivity)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hρ1)]

/-- Closed form `bestFisherR κ = bestFisherTau κ / (2κ)` for `κ > 0`. -/
theorem bestFisherR_eq_tau_div_two_mul {κ : ℝ} (hκ : 0 < κ) :
    bestFisherR κ = bestFisherTau κ / (2 * κ) := by
  have hρpos : bestFisherRho κ ≠ 0 := (bestFisherRho_pos hκ).ne'
  have hid := bestFisherTau_sq_sub_two_mul κ
  have h2τ : Real.sqrt (2 * bestFisherTau κ) ^ 2 = 2 * bestFisherTau κ :=
    Real.sq_sqrt (by linarith [two_lt_bestFisherTau hκ])
  rw [bestFisherR_def, bestFisherRho_def]
  have hsub_ne : bestFisherTau κ - Real.sqrt (2 * bestFisherTau κ) ≠ 0 := by
    intro h0
    rw [bestFisherRho_def, h0, zero_div] at hρpos
    exact hρpos rfl
  field_simp [hκ.ne', hsub_ne]
  have hkey :
      (2 * κ) ^ 2 + (bestFisherTau κ - Real.sqrt (2 * bestFisherTau κ)) ^ 2 =
        bestFisherTau κ * (bestFisherTau κ - Real.sqrt (2 * bestFisherTau κ)) * 2 := by
    calc
      (2 * κ) ^ 2 + (bestFisherTau κ - Real.sqrt (2 * bestFisherTau κ)) ^ 2 =
          4 * κ ^ 2 + bestFisherTau κ ^ 2 - 2 * bestFisherTau κ * Real.sqrt (2 * bestFisherTau κ) +
            Real.sqrt (2 * bestFisherTau κ) ^ 2 := by ring
      _ = (bestFisherTau κ ^ 2 - 2 * bestFisherTau κ) + bestFisherTau κ ^ 2 -
            2 * bestFisherTau κ * Real.sqrt (2 * bestFisherTau κ) + 2 * bestFisherTau κ := by
          rw [hid, h2τ]
      _ = bestFisherTau κ * (bestFisherTau κ - Real.sqrt (2 * bestFisherTau κ)) * 2 := by ring
  have hkey' :
      2 ^ 2 * κ ^ 2 + (bestFisherTau κ - Real.sqrt (bestFisherTau κ * 2)) ^ 2 =
        bestFisherTau κ * 2 * (bestFisherTau κ - Real.sqrt (bestFisherTau κ * 2)) := by
    have := hkey
    simp only [mul_pow, mul_comm 2 (bestFisherTau κ)] at this
    nlinarith [this]
  have hsub_ne' : bestFisherTau κ - Real.sqrt (bestFisherTau κ * 2) ≠ 0 := by
    simpa only [mul_comm (bestFisherTau κ) 2] using hsub_ne
  rw [hkey', mul_div_cancel_right₀ _ hsub_ne']

/-- For `r > 1` and `z ∈ [-1, 1]`, the proposal cosine `f = (1 + r z) / (r + z)` lies in
`[-1, 1]`. -/
theorem bestFisher_f_mem_Icc {r z : ℝ} (hr : 1 < r) (hz : z ∈ Set.Icc (-1) 1) :
    (1 + r * z) / (r + z) ∈ Set.Icc (-1) 1 := by
  have hden : 0 < r + z := by linarith [hz.1]
  refine ⟨(le_div_iff₀ hden).mpr ?_, (div_le_iff₀ hden).mpr ?_⟩
  · nlinarith [hz.1]
  · nlinarith [hz.2]

/-- For `κ > 0`, `r > 1`, and `z ∈ [-1, 1]`, the envelope quantity `c = κ (r - f)` is strictly
positive. -/
theorem bestFisher_c_pos {κ r z : ℝ} (hκ : 0 < κ) (hr : 1 < r) (hz : z ∈ Set.Icc (-1) 1) :
    0 < κ * (r - (1 + r * z) / (r + z)) := by
  have hden : 0 < r + z := by linarith [hz.1]
  have hf : (1 + r * z) / (r + z) < r := by
    rw [div_lt_iff₀ hden]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr)]
  exact mul_pos hκ (sub_pos.mpr hf)

/-- The Best–Fisher rejection ratio `c exp(1 - c)` never exceeds `1` for any `c : ℝ`. -/
theorem bestFisher_acceptance_ratio_le_one (c : ℝ) : c * Real.exp (1 - c) ≤ 1 := by
  have h := Real.add_one_le_exp (c - 1)
  have hexp : c ≤ Real.exp (c - 1) := by linarith
  have hmul : c * Real.exp (1 - c) ≤ Real.exp (c - 1) * Real.exp (1 - c) :=
    mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
  rwa [← Real.exp_add, show (c - 1) + (1 - c) = 0 by ring, Real.exp_zero] at hmul

/-- Fast-acceptance squeeze inequality for Best–Fisher wrapped-Cauchy rejection sampling: whenever
`c > 0`, `u₂ > 0`, and `u₂ < c (2 - c)`, the exact log-acceptance test `0 < ln(c / u₂) + 1 - c`
holds. -/
theorem bestFisher_squeeze_ineq {c u₂ : ℝ} (hc : 0 < c) (hu₂ : 0 < u₂) (hlt : u₂ < c * (2 - c)) :
    0 < Real.log (c / u₂) + 1 - c := by
  have h2c : 0 < 2 - c := by nlinarith
  have hratio : (2 - c)⁻¹ < c / u₂ := by
    rw [lt_div_iff₀ hu₂]
    calc
      (2 - c)⁻¹ * u₂ < (2 - c)⁻¹ * (c * (2 - c)) :=
        mul_lt_mul_of_pos_left hlt (inv_pos.mpr h2c)
      _ = c := by field_simp [h2c.ne']
  have hlog_lt : Real.log (2 - c)⁻¹ < Real.log (c / u₂) :=
    Real.log_lt_log (inv_pos.mpr h2c) hratio
  have hlog_le : Real.log (2 - c) ≤ 1 - c := by
    linarith [Real.log_le_sub_one_of_pos h2c]
  rw [Real.log_inv] at hlog_lt
  linarith

end BestFisher

end Papers.arxiv_2403_16992

end
