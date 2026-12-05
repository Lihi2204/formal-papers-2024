module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mikhail Moklyachuk, "Prediction
   problem for continuous time stochastic processes with periodically correlated increments
   observed with noise", arXiv:2401.08642v1, https://arxiv.org/abs/2401.08642. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Shared Carriers and Operator Primitives for Periodically Correlated Increments

Shared foundations for the formalization of Maksym Luz and Mikhail Moklyachuk,
*Prediction problem for continuous time stochastic processes with periodically correlated
increments observed with noise*, `arXiv:2401.08642v1` (`main.tex`).

## Main declarations

- **Gladyshev frequency enumeration**: `gladyshevFreq`, `gladyshevFreqEquiv`, `gladyshevSwap`,
  `gladyshevSwapEquiv`, `gladyshevFreq_gladyshevSwap`, `gladyshevFreq_add_eq_zero_iff`.
- **Backward increment operator & scalar spectral factors**: `nthIncrement`,
  `continuous_nthIncrement`, `continuous_nthIncrement_left`, `incWeight`, `incFactor`,
  `invIncFactor`, `norm_sq_incFactor_eq`, `incFactor_mul_star_self`.
- **Sequence Hilbert space & conjugation/transpose**: `HVec`, `HOp`, `stdBasis`, `conjVec`,
  `conjOp`, `transposeOp`, `vecPairing`, `spectralPairing`.
- **Spectral trace & Loewner order**: `opEntry`, `diagOp`, `HasFiniteTrace`, `opTrace`,
  `opInner`, `LoewnerLe`, `opInner_nonneg_of_isPositive`, `opInner_le_opInner_of_loewnerLe`,
  `opInner_eq_of_comp_eq_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08642

open Complex Filter InnerProductSpace
open scoped ComplexConjugate ComplexOrder Topology InnerProductSpace ENNReal

/-! ### 1. Gladyshev Frequency Enumeration and Conjugate Swap -/

/-- Zero-indexed Gladyshev frequency `k ↦ (-1)^(k+1) * ⌊(k+1)/2⌋` (`0, 1, -1, 2, -2, ...`). -/
def gladyshevFreq (k : ℕ) : ℤ := ((-1 : ℤ) ^ (k + 1)) * (((k + 1) / 2 : ℕ) : ℤ)

theorem gladyshevFreq_def (k : ℕ) :
    gladyshevFreq k = ((-1 : ℤ) ^ (k + 1)) * (((k + 1) / 2 : ℕ) : ℤ) := by rfl

@[simp] theorem gladyshevFreq_zero : gladyshevFreq 0 = 0 := by simp [gladyshevFreq]

theorem gladyshevFreq_two_mul_add_one (m : ℕ) : gladyshevFreq (2 * m + 1) = (m : ℤ) + 1 := by
  rw [gladyshevFreq, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow,
    one_mul, Nat.mul_div_right _ two_pos]
  omega

theorem gladyshevFreq_two_mul_add_two (m : ℕ) : gladyshevFreq (2 * m + 2) = -((m : ℤ) + 1) := by
  rw [gladyshevFreq, show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul,
    neg_one_sq, one_pow, one_mul, show (2 * (m + 1) + 1) / 2 = m + 1 by omega]
  omega

/-- Explicit bijection `ℕ ≃ ℤ` induced by the Gladyshev frequency enumeration. -/
def gladyshevFreqEquiv : ℕ ≃ ℤ where
  toFun := gladyshevFreq
  invFun z := if 0 < z then 2 * z.natAbs - 1 else 2 * z.natAbs
  left_inv k := by
    rcases k with _ | k; · simp
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m + 1 = 2 * m + 1 by omega, gladyshevFreq_two_mul_add_one]
      dsimp only; split_ifs <;> omega
    · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, gladyshevFreq_two_mul_add_two]
      dsimp only; split_ifs <;> omega
  right_inv z := by
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, z.natAbs = m + 1 := ⟨z.natAbs - 1, by omega⟩
      dsimp only; split_ifs <;> [omega;
        (rw [hm, show 2 * (m + 1) = 2 * m + 2 by omega, gladyshevFreq_two_mul_add_two]; omega)]
    · simp
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, z.natAbs = m + 1 := ⟨z.natAbs - 1, by omega⟩
      dsimp only; split_ifs <;>
        [(rw [hm, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, gladyshevFreq_two_mul_add_one]; omega);
          omega]

@[simp] theorem gladyshevFreqEquiv_apply (k : ℕ) : gladyshevFreqEquiv k = gladyshevFreq k := by rfl

@[simp] theorem gladyshevFreqEquiv_symm_zero : gladyshevFreqEquiv.symm 0 = 0 := by
  simp [gladyshevFreqEquiv]

theorem gladyshevFreq_bijective : Function.Bijective gladyshevFreq := gladyshevFreqEquiv.bijective

theorem gladyshevFreq_injective : Function.Injective gladyshevFreq := gladyshevFreqEquiv.injective

theorem gladyshevFreq_surjective : Function.Surjective gladyshevFreq :=
  gladyshevFreqEquiv.surjective

/-- Conjugate-mode involution on `ℕ` (`0 ↦ 0`, `2m+1 ↦ 2m+2`, `2m+2 ↦ 2m+1`). -/
def gladyshevSwap : ℕ → ℕ
  | 0 => 0
  | k + 1 => if k % 2 = 0 then k + 2 else k

@[simp] theorem gladyshevSwap_zero : gladyshevSwap 0 = 0 := by rfl

theorem gladyshevSwap_two_mul_add_one (m : ℕ) : gladyshevSwap (2 * m + 1) = 2 * m + 2 := by
  simp [gladyshevSwap]

theorem gladyshevSwap_two_mul_add_two (m : ℕ) : gladyshevSwap (2 * m + 2) = 2 * m + 1 := by
  simp [gladyshevSwap]

/-- `gladyshevSwap` is an involution on `ℕ`. -/
theorem gladyshevSwap_involutive : Function.Involutive gladyshevSwap := fun k ↦ by
  rcases k with _ | k; · simp
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp [show m + m + 1 = 2 * m + 1 by omega, gladyshevSwap_two_mul_add_one,
      gladyshevSwap_two_mul_add_two]
  · simp [show 2 * m + 1 + 1 = 2 * m + 2 by omega, gladyshevSwap_two_mul_add_two,
      gladyshevSwap_two_mul_add_one]

@[simp] theorem gladyshevSwap_gladyshevSwap (k : ℕ) : gladyshevSwap (gladyshevSwap k) = k :=
  gladyshevSwap_involutive k

/-- Self-inverse permutation of `ℕ` induced by `gladyshevSwap`. -/
def gladyshevSwapEquiv : ℕ ≃ ℕ := gladyshevSwap_involutive.toPerm

@[simp] theorem gladyshevSwapEquiv_apply (k : ℕ) : gladyshevSwapEquiv k = gladyshevSwap k := by rfl

@[simp] theorem gladyshevSwapEquiv_symm : gladyshevSwapEquiv.symm = gladyshevSwapEquiv := by
  ext k; simp [gladyshevSwapEquiv]

/-- Applying `gladyshevSwap` negates the Gladyshev frequency. -/
theorem gladyshevFreq_gladyshevSwap (k : ℕ) :
    gladyshevFreq (gladyshevSwap k) = -gladyshevFreq k := by
  rcases k with _ | k; · simp
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m + 1 = 2 * m + 1 by omega, gladyshevSwap_two_mul_add_one,
      gladyshevFreq_two_mul_add_two, gladyshevFreq_two_mul_add_one]
  · rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, gladyshevSwap_two_mul_add_two,
      gladyshevFreq_two_mul_add_one, gladyshevFreq_two_mul_add_two, neg_neg]

/-- Two Gladyshev frequencies sum to zero iff their indices are swapped by `gladyshevSwap`. -/
theorem gladyshevFreq_add_eq_zero_iff (k m : ℕ) :
    gladyshevFreq k + gladyshevFreq m = 0 ↔ m = gladyshevSwap k := by
  rw [add_comm, add_eq_zero_iff_eq_neg, ← gladyshevFreq_gladyshevSwap]
  exact gladyshevFreq_injective.eq_iff

/-! ### 2. Stochastic `d`-th Backward Increment Operator and Scalar Spectral Factors -/

section Increments

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Stochastic `d`-th backward increment `ξ^{(d)}(t, s) = ∑_{l=0}^d (-1)^l C(d, l) ξ(t - l s)`. -/
def nthIncrement (d : ℕ) (ξ : ℝ → E) (t s : ℝ) : E :=
  ∑ l ∈ Finset.range (d + 1), ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) • ξ (t - l * s)

theorem nthIncrement_def (d : ℕ) (ξ : ℝ → E) (t s : ℝ) :
    nthIncrement d ξ t s =
      ∑ l ∈ Finset.range (d + 1), ((-1 : ℂ) ^ l * (Nat.choose d l : ℂ)) • ξ (t - l * s) := by rfl

@[simp] theorem nthIncrement_zero (ξ : ℝ → E) (t s : ℝ) : nthIncrement 0 ξ t s = ξ t := by
  simp [nthIncrement]

theorem nthIncrement_one (ξ : ℝ → E) (t s : ℝ) : nthIncrement 1 ξ t s = ξ t - ξ (t - s) := by
  simp [nthIncrement, Finset.sum_range_succ, sub_eq_add_neg]

theorem nthIncrement_succ (d : ℕ) (ξ : ℝ → E) (t s : ℝ) :
    nthIncrement (d + 1) ξ t s = nthIncrement d ξ t s - nthIncrement d ξ (t - s) s := by
  let c : ℕ → ℕ → ℂ := fun n l ↦ (-1 : ℂ) ^ l * (Nat.choose n l : ℂ)
  change ∑ l ∈ Finset.range (d + 1 + 1), c (d + 1) l • ξ (t - l * s) =
    (∑ l ∈ Finset.range (d + 1), c d l • ξ (t - l * s)) -
      ∑ l ∈ Finset.range (d + 1), c d l • ξ (t - s - l * s)
  rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ _ d,
    Finset.sum_range_succ' _ d, Finset.sum_range_succ _ d]
  have h1 : ∀ x, c (d + 1) (x + 1) = c d (x + 1) - c d x := fun x ↦ by
    simp [c, Nat.choose_succ_succ', pow_succ']; ring
  have h2 : c (d + 1) (d + 1) = -c d d := by simp [c, pow_succ']
  have h3 : c (d + 1) 0 = c d 0 := by simp [c]
  have hsh : ∀ l : ℕ, t - s - (l : ℝ) * s = t - ((l + 1 : ℕ) : ℝ) * s := fun l ↦ by push_cast; ring
  simp_rw [h2, h1, sub_smul, Finset.sum_sub_distrib, h3, hsh, neg_smul]; abel

theorem nthIncrement_add (d : ℕ) (ξ₁ ξ₂ : ℝ → E) (t s : ℝ) :
    nthIncrement d (ξ₁ + ξ₂) t s = nthIncrement d ξ₁ t s + nthIncrement d ξ₂ t s := by
  simp only [nthIncrement, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem nthIncrement_sub (d : ℕ) (ξ₁ ξ₂ : ℝ → E) (t s : ℝ) :
    nthIncrement d (ξ₁ - ξ₂) t s = nthIncrement d ξ₁ t s - nthIncrement d ξ₂ t s := by
  simp only [nthIncrement, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem nthIncrement_smul (d : ℕ) (c : ℂ) (ξ : ℝ → E) (t s : ℝ) :
    nthIncrement d (c • ξ) t s = c • nthIncrement d ξ t s := by
  simp only [nthIncrement, Pi.smul_apply, Finset.smul_sum, smul_comm c]

end Increments

/-- Joint continuity of `(t, s) ↦ nthIncrement d ξ t s` for a continuous process `ξ`. -/
theorem continuous_nthIncrement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ξ : ℝ → E} (hξ : Continuous ξ) (d : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ nthIncrement d ξ p.1 p.2) := by
  induction d with
  | zero => simp only [nthIncrement_zero]; exact hξ.comp continuous_fst
  | succ d ih =>
    simp_rw [nthIncrement_succ]
    exact ih.sub (ih.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd))

/-- Continuity in time `t ↦ nthIncrement d ξ t s` for fixed step `s`. -/
theorem continuous_nthIncrement_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ξ : ℝ → E} (hξ : Continuous ξ) (d : ℕ) (s : ℝ) :
    Continuous (fun t ↦ nthIncrement d ξ t s) :=
  (continuous_nthIncrement hξ d).comp (continuous_id.prodMk continuous_const)

/-- Real increment spectral weight `|1 - e^{i ω τ}|^{2d} / ω^{2d}`. -/
def incWeight (d τ : ℕ) (ω : ℝ) : ℝ :=
  ‖(1 : ℂ) - cexp (I * ω * τ)‖ ^ (2 * d) / ω ^ (2 * d)

theorem incWeight_def (d τ : ℕ) (ω : ℝ) :
    incWeight d τ ω = ‖(1 : ℂ) - cexp (I * ω * τ)‖ ^ (2 * d) / ω ^ (2 * d) := by rfl

theorem incWeight_nonneg (d τ : ℕ) (ω : ℝ) : 0 ≤ incWeight d τ ω :=
  div_nonneg (pow_nonneg (norm_nonneg _) _) (by rw [pow_mul]; positivity)

/-- Complex increment forward factor `(1 - e^{-i ω τ})^d / (i ω)^d`. -/
def incFactor (d τ : ℕ) (ω : ℝ) : ℂ :=
  (1 - cexp (-I * ω * τ)) ^ d / (I * ω) ^ d

theorem incFactor_def (d τ : ℕ) (ω : ℝ) :
    incFactor d τ ω = (1 - cexp (-I * ω * τ)) ^ d / (I * ω) ^ d := by rfl

/-- Complex increment inverse-adjoint factor `(-i ω)^d / (1 - e^{i ω τ})^d`. -/
def invIncFactor (d τ : ℕ) (ω : ℝ) : ℂ :=
  (-I * ω) ^ d / (1 - cexp (I * ω * τ)) ^ d

theorem invIncFactor_def (d τ : ℕ) (ω : ℝ) :
    invIncFactor d τ ω = (-I * ω) ^ d / (1 - cexp (I * ω * τ)) ^ d := by rfl

theorem norm_sq_incFactor_eq (d τ : ℕ) (ω : ℝ) :
    ‖incFactor d τ ω‖ ^ 2 = incWeight d τ ω := by
  have habs : |ω| ^ (2 * d) = ω ^ (2 * d) := by rw [pow_mul, sq_abs, ← pow_mul]
  have hstar : star ((1 : ℂ) - cexp (I * ω * τ)) = 1 - cexp (-I * ω * τ) := by
    rw [star_sub, star_one, star_def, ← exp_conj]; simp [conj_ofReal]
  rw [incFactor, incWeight, norm_div, norm_pow, norm_pow, norm_mul, norm_I, one_mul,
    Complex.norm_real, div_pow, ← pow_mul, ← pow_mul, mul_comm d 2, Real.norm_eq_abs, habs,
    ← hstar, norm_star]

theorem incFactor_mul_star_self (d τ : ℕ) (ω : ℝ) :
    incFactor d τ ω * star (incFactor d τ ω) = (incWeight d τ ω : ℂ) := by
  rw [star_def, mul_conj, normSq_eq_norm_sq, norm_sq_incFactor_eq]

/-! ### 3. Sequence Hilbert Space `HVec`, Conjugation, Transpose, and Spectral Pairings -/

/-- Complex sequence Hilbert space `ℓ²(ι, ℂ)`, covering `ι = ℕ` and `ι = Fin n`. -/
abbrev HVec (ι : Type*) := lp (fun _ : ι ↦ ℂ) 2

/-- Bounded linear operators on `HVec ι`. -/
abbrev HOp (ι : Type*) := HVec ι →L[ℂ] HVec ι

section VectorOperators

variable {ι : Type*}

/-- Standard orthonormal basis vector `e_i ∈ HVec ι`. -/
def stdBasis (i : ι) : HVec ι := by
  classical exact lp.single 2 i (1 : ℂ)

theorem stdBasis_eq_single [DecidableEq ι] (i : ι) :
    stdBasis i = lp.single 2 i (1 : ℂ) := by
  refine lp.ext (funext fun j ↦ ?_)
  classical
  simp only [stdBasis, lp.coeFn_single, Pi.single_apply]
  by_cases h : j = i <;> simp [h]

@[simp] theorem stdBasis_self (i : ι) : stdBasis i i = 1 := by
  classical rw [stdBasis_eq_single, lp.coeFn_single, Pi.single_eq_same]

theorem stdBasis_ne {i j : ι} (h : j ≠ i) : stdBasis i j = 0 := by
  classical rw [stdBasis_eq_single, lp.coeFn_single, Pi.single_eq_of_ne h]

@[simp] theorem inner_stdBasis_left (i : ι) (x : HVec ι) :
    inner ℂ (stdBasis i) x = x i := by
  classical rw [stdBasis_eq_single, lp.inner_single_left]; simp

@[simp] theorem inner_stdBasis_right (i : ι) (x : HVec ι) :
    inner ℂ x (stdBasis i) = star (x i) := by
  classical rw [stdBasis_eq_single, lp.inner_single_right]; simp

theorem inner_stdBasis_stdBasis [DecidableEq ι] (i j : ι) :
    inner ℂ (stdBasis i) (stdBasis j) = if i = j then 1 else 0 := by
  rw [inner_stdBasis_left, stdBasis_eq_single, lp.coeFn_single, Pi.single_apply]

@[simp] theorem norm_stdBasis (i : ι) : ‖stdBasis i‖ = 1 := by
  have h : ‖stdBasis i‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (stdBasis i), inner_stdBasis_left, stdBasis_self]
    simp
  nlinarith [norm_nonneg (stdBasis i)]

/-- Entrywise complex conjugation on `HVec ι`. -/
def conjVec (v : HVec ι) : HVec ι :=
  ⟨fun i ↦ star (v i), memℓp_norm_iff.mp (by simpa using (lp.memℓp v).norm)⟩

@[simp] theorem conjVec_apply (v : HVec ι) (i : ι) : conjVec v i = star (v i) := by rfl

@[simp] theorem conjVec_conjVec (v : HVec ι) : conjVec (conjVec v) = v := by ext i; simp

@[simp] theorem conjVec_zero : conjVec (0 : HVec ι) = 0 := by ext i; simp

@[simp] theorem conjVec_add (u v : HVec ι) : conjVec (u + v) = conjVec u + conjVec v := by
  ext i; simp

@[simp] theorem conjVec_sub (u v : HVec ι) : conjVec (u - v) = conjVec u - conjVec v := by
  ext i; simp

@[simp] theorem conjVec_neg (v : HVec ι) : conjVec (-v) = -conjVec v := by ext i; simp

@[simp] theorem conjVec_smul (c : ℂ) (v : HVec ι) : conjVec (c • v) = star c • conjVec v := by
  ext i; simp

@[simp] theorem conjVec_stdBasis (i : ι) : conjVec (stdBasis i) = stdBasis i := by
  classical
  ext j
  rw [conjVec_apply, stdBasis_eq_single, lp.coeFn_single]
  by_cases h : j = i <;> simp [h]

/-- Inner product of entrywise conjugated vectors equals the swapped inner product. -/
@[simp] theorem inner_conjVec_conjVec (u v : HVec ι) :
    inner ℂ (conjVec u) (conjVec v) = inner ℂ v u := by
  simp only [lp.inner_eq_tsum, conjVec_apply]
  exact tsum_congr fun _ ↦ by simp [mul_comm]

theorem inner_conjVec (u v : HVec ι) :
    inner ℂ (conjVec u) (conjVec v) = star (inner ℂ u v) := by
  rw [inner_conjVec_conjVec, star_def, inner_conj_symm]

@[simp] theorem norm_conjVec (v : HVec ι) : ‖conjVec v‖ = ‖v‖ := by
  have hsq : ‖conjVec v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (conjVec v), ← inner_self_eq_norm_sq (𝕜 := ℂ) v,
      inner_conjVec_conjVec]
  nlinarith [norm_nonneg (conjVec v), norm_nonneg v]

theorem continuous_conjVec : Continuous (conjVec (ι := ι)) :=
  (isometry_iff_dist_eq.mpr fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← conjVec_sub, norm_conjVec]).continuous

private def conjVecAddHom : HVec ι →+ HVec ι := ⟨⟨conjVec, conjVec_zero⟩, conjVec_add⟩

theorem summable_conjVec {α : Type*} {f : α → HVec ι} (hf : Summable f) :
    Summable fun a ↦ conjVec (f a) :=
  (hf.hasSum.map conjVecAddHom continuous_conjVec).summable

theorem conjVec_tsum {α : Type*} {f : α → HVec ι} (hf : Summable f) :
    conjVec (∑' a, f a) = ∑' a, conjVec (f a) :=
  (hf.hasSum.map conjVecAddHom continuous_conjVec).tsum_eq.symm

/-- Entrywise operator conjugation `M ↦ conjVec ∘ M ∘ conjVec` on `HVec ι`. -/
def conjOp (M : HOp ι) : HOp ι where
  toFun v := conjVec (M (conjVec v))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  cont := continuous_conjVec.comp (M.continuous.comp continuous_conjVec)

@[simp] theorem conjOp_apply (M : HOp ι) (v : HVec ι) :
    conjOp M v = conjVec (M (conjVec v)) := by rfl

@[simp] theorem conjOp_conjOp (M : HOp ι) : conjOp (conjOp M) = M := by ext1 v; simp

@[simp] theorem conjOp_zero : conjOp (0 : HOp ι) = 0 := by ext1 v; simp

@[simp] theorem conjOp_one : conjOp (1 : HOp ι) = 1 := by ext1 v; simp

@[simp] theorem conjOp_id :
    conjOp (ContinuousLinearMap.id ℂ (HVec ι)) = ContinuousLinearMap.id ℂ (HVec ι) := by
  ext1 v; simp

@[simp] theorem conjOp_add (M₁ M₂ : HOp ι) : conjOp (M₁ + M₂) = conjOp M₁ + conjOp M₂ := by
  ext1 v; simp

@[simp] theorem conjOp_sub (M₁ M₂ : HOp ι) : conjOp (M₁ - M₂) = conjOp M₁ - conjOp M₂ := by
  ext1 v; simp

@[simp] theorem conjOp_neg (M : HOp ι) : conjOp (-M) = -conjOp M := by ext1 v; simp

@[simp] theorem conjOp_smul (c : ℂ) (M : HOp ι) : conjOp (c • M) = star c • conjOp M := by
  ext1 v; simp

@[simp] theorem conjOp_comp (M₁ M₂ : HOp ι) :
    conjOp (M₁ ∘L M₂) = conjOp M₁ ∘L conjOp M₂ := by ext1 v; simp

@[simp] theorem conjOp_adjoint (M : HOp ι) : conjOp M.adjoint = (conjOp M).adjoint := by
  ext1 x; refine ext_inner_left ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, conjOp_apply, conjOp_apply]
  calc inner ℂ y (conjVec (M.adjoint (conjVec x)))
      = inner ℂ (conjVec (conjVec y)) (conjVec (M.adjoint (conjVec x))) := by simp
    _ = inner ℂ (M.adjoint (conjVec x)) (conjVec y) := inner_conjVec_conjVec _ _
    _ = inner ℂ (conjVec x) (M (conjVec y)) := ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = inner ℂ (conjVec (M (conjVec y))) x := by rw [← inner_conjVec_conjVec]; simp

@[simp] theorem norm_conjOp (M : HOp ι) : ‖conjOp M‖ = ‖M‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun v ↦ by
    simpa [conjOp_apply] using M.le_opNorm (conjVec v)) ?_
  conv_lhs => rw [← conjOp_conjOp M]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (conjOp M)) fun v ↦ by
    simpa [conjOp_apply] using (conjOp M).le_opNorm (conjVec v)

private def conjOpAddHom : HOp ι →+ HOp ι := ⟨⟨conjOp, conjOp_zero⟩, conjOp_add⟩

theorem continuous_conjOp : Continuous (conjOp (ι := ι)) :=
  (isometry_iff_dist_eq.mpr fun A B ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← conjOp_sub, norm_conjOp]).continuous

theorem summable_conjOp {α : Type*} {f : α → HOp ι} (hf : Summable f) :
    Summable fun a ↦ conjOp (f a) :=
  (hf.hasSum.map conjOpAddHom continuous_conjOp).summable

theorem conjOp_tsum {α : Type*} {f : α → HOp ι} (hf : Summable f) :
    conjOp (∑' a, f a) = ∑' a, conjOp (f a) :=
  (hf.hasSum.map conjOpAddHom continuous_conjOp).tsum_eq.symm

/-- Operator transpose `Mᵀ := conjOp M†` on `HVec ι`. -/
def transposeOp (M : HOp ι) : HOp ι := conjOp M.adjoint

theorem transposeOp_def (M : HOp ι) : transposeOp M = conjOp M.adjoint := by rfl

@[simp] theorem transposeOp_apply (M : HOp ι) (v : HVec ι) :
    transposeOp M v = conjVec (M.adjoint (conjVec v)) := by rfl

@[simp] theorem transposeOp_transposeOp (M : HOp ι) : transposeOp (transposeOp M) = M := by
  rw [transposeOp, transposeOp, ← conjOp_adjoint, ContinuousLinearMap.adjoint_adjoint,
    conjOp_conjOp]

@[simp] theorem transposeOp_zero : transposeOp (0 : HOp ι) = 0 := by simp [transposeOp]

@[simp] theorem transposeOp_one : transposeOp (1 : HOp ι) = 1 := by
  rw [transposeOp, ContinuousLinearMap.adjoint_one, conjOp_one]

@[simp] theorem transposeOp_id :
    transposeOp (ContinuousLinearMap.id ℂ (HVec ι)) = ContinuousLinearMap.id ℂ (HVec ι) :=
  transposeOp_one

@[simp] theorem transposeOp_add (M₁ M₂ : HOp ι) :
    transposeOp (M₁ + M₂) = transposeOp M₁ + transposeOp M₂ := by
  rw [transposeOp, map_add, conjOp_add, transposeOp, transposeOp]

@[simp] theorem transposeOp_sub (M₁ M₂ : HOp ι) :
    transposeOp (M₁ - M₂) = transposeOp M₁ - transposeOp M₂ := by
  rw [transposeOp, map_sub, conjOp_sub, transposeOp, transposeOp]

@[simp] theorem transposeOp_neg (M : HOp ι) : transposeOp (-M) = -transposeOp M := by
  rw [transposeOp, map_neg, conjOp_neg, transposeOp]

@[simp] theorem transposeOp_smul (c : ℂ) (M : HOp ι) :
    transposeOp (c • M) = c • transposeOp M := by
  rw [transposeOp, map_smulₛₗ, conjOp_smul, starRingEnd_apply, star_star, transposeOp]

@[simp] theorem transposeOp_comp (M₁ M₂ : HOp ι) :
    transposeOp (M₁ ∘L M₂) = transposeOp M₂ ∘L transposeOp M₁ := by
  rw [transposeOp, ContinuousLinearMap.adjoint_comp, conjOp_comp, transposeOp, transposeOp]

@[simp] theorem transposeOp_adjoint (M : HOp ι) : transposeOp M.adjoint = conjOp M := by
  rw [transposeOp, ContinuousLinearMap.adjoint_adjoint]

theorem adjoint_transposeOp (M : HOp ι) : (transposeOp M).adjoint = conjOp M := by
  rw [transposeOp, conjOp_adjoint, ContinuousLinearMap.adjoint_adjoint]

theorem transposeOp_eq_conjOp_of_isSelfAdjoint {M : HOp ι} (hM : IsSelfAdjoint M) :
    transposeOp M = conjOp M := by
  rw [transposeOp, ContinuousLinearMap.isSelfAdjoint_iff'.mp hM]

@[simp] theorem norm_transposeOp (M : HOp ι) : ‖transposeOp M‖ = ‖M‖ := by
  rw [transposeOp, norm_conjOp, ContinuousLinearMap.adjoint.norm_map]

/-- Continuous linear endomorphism `M ↦ transposeOp M` on `HOp ι`. -/
def transposeOpCLM : HOp ι →L[ℂ] HOp ι :=
  LinearMap.mkContinuous
    { toFun := transposeOp, map_add' := transposeOp_add, map_smul' := transposeOp_smul }
    1 fun M ↦ by simp [norm_transposeOp]

@[simp] theorem transposeOpCLM_apply (M : HOp ι) : transposeOpCLM M = transposeOp M := by rfl

theorem continuous_transposeOp : Continuous (transposeOp (ι := ι)) := transposeOpCLM.continuous

theorem summable_transposeOp {α : Type*} {f : α → HOp ι} (hf : Summable f) :
    Summable fun a ↦ transposeOp (f a) :=
  transposeOpCLM.summable hf

theorem transposeOp_tsum {α : Type*} {f : α → HOp ι} (hf : Summable f) :
    transposeOp (∑' a, f a) = ∑' a, transposeOp (f a) :=
  transposeOpCLM.map_tsum hf

theorem inner_transposeOp (M : HOp ι) (x y : HVec ι) :
    inner ℂ x (transposeOp M y) = inner ℂ (conjVec y) (M (conjVec x)) := by
  rw [transposeOp_apply, ← conjVec_conjVec x, inner_conjVec_conjVec,
    ContinuousLinearMap.adjoint_inner_left, conjVec_conjVec]

theorem inner_transposeOp_left (M : HOp ι) (x y : HVec ι) :
    inner ℂ (transposeOp M x) y = inner ℂ (M (conjVec y)) (conjVec x) := by
  rw [transposeOp_apply, ← conjVec_conjVec y, inner_conjVec_conjVec,
    ContinuousLinearMap.adjoint_inner_right, conjVec_conjVec]

theorem transposeOp_rankOne_conjVec (u : HVec ι) :
    transposeOp (rankOne ℂ (conjVec u) (conjVec u)) = rankOne ℂ u u := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  rw [inner_transposeOp, rankOne_apply, rankOne_apply, inner_smul_right, inner_smul_right,
    inner_conjVec_conjVec, inner_conjVec_conjVec, mul_comm]

theorem transposeOp_isSelfAdjoint_iff (M : HOp ι) :
    IsSelfAdjoint (transposeOp M) ↔ IsSelfAdjoint M := by
  simp only [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [adjoint_transposeOp] at h
    have h1 := congrArg conjOp h
    rw [conjOp_conjOp, transposeOp_def, conjOp_conjOp] at h1
    exact h1.symm
  · rw [adjoint_transposeOp, transposeOp_def, h]

theorem transposeOp_isPositive_iff (M : HOp ι) :
    (transposeOp M).IsPositive ↔ M.IsPositive := by
  simp only [ContinuousLinearMap.isPositive_iff_complex]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hid : inner ℂ (transposeOp M (conjVec x)) (conjVec x) = inner ℂ (M x) x := by
      rw [inner_transposeOp_left, conjVec_conjVec]
    have hx := h (conjVec x)
    rwa [hid] at hx
  · have hid := inner_transposeOp_left M x x
    have hx := h (conjVec x)
    rwa [← hid] at hx

/-- Bilinear vector pairing `uᵀ v = ⟪conjVec u, v⟫ = ∑' i, u i * v i` on `HVec ι`. -/
def vecPairing (u v : HVec ι) : ℂ := inner ℂ (conjVec u) v

theorem vecPairing_def (u v : HVec ι) : vecPairing u v = inner ℂ (conjVec u) v := by rfl

@[simp] theorem vecPairing_zero_left (v : HVec ι) : vecPairing 0 v = 0 := by
  simp [vecPairing]

@[simp] theorem vecPairing_zero_right (u : HVec ι) : vecPairing u 0 = 0 := by
  simp [vecPairing]

@[simp] theorem vecPairing_add_left (u₁ u₂ v : HVec ι) :
    vecPairing (u₁ + u₂) v = vecPairing u₁ v + vecPairing u₂ v := by
  simp [vecPairing, inner_add_left]

@[simp] theorem vecPairing_add_right (u v₁ v₂ : HVec ι) :
    vecPairing u (v₁ + v₂) = vecPairing u v₁ + vecPairing u v₂ := by
  simp [vecPairing, inner_add_right]

@[simp] theorem vecPairing_sub_left (u₁ u₂ v : HVec ι) :
    vecPairing (u₁ - u₂) v = vecPairing u₁ v - vecPairing u₂ v := by
  simp [vecPairing, inner_sub_left]

@[simp] theorem vecPairing_sub_right (u v₁ v₂ : HVec ι) :
    vecPairing u (v₁ - v₂) = vecPairing u v₁ - vecPairing u v₂ := by
  simp [vecPairing, inner_sub_right]

@[simp] theorem vecPairing_smul_left (c : ℂ) (u v : HVec ι) :
    vecPairing (c • u) v = c * vecPairing u v := by
  simp [vecPairing, inner_smul_left]

@[simp] theorem vecPairing_smul_right (c : ℂ) (u v : HVec ι) :
    vecPairing u (c • v) = c * vecPairing u v := by
  simp [vecPairing, inner_smul_right]

@[simp] theorem vecPairing_conjVec_right (u v : HVec ι) :
    vecPairing u (conjVec v) = inner ℂ v u := by
  simp [vecPairing]

theorem vecPairing_comm (u v : HVec ι) : vecPairing u v = vecPairing v u := by
  rw [vecPairing, vecPairing, ← inner_conjVec_conjVec v (conjVec u), conjVec_conjVec]

theorem vecPairing_comp_right (A : HOp ι) (u v : HVec ι) :
    vecPairing u (A v) = vecPairing (transposeOp A u) v := by
  simp only [vecPairing, transposeOp_apply, conjVec_conjVec]
  exact (ContinuousLinearMap.adjoint_inner_left A v (conjVec u)).symm

theorem vecPairing_comp_adjoint_conjVec (A : HOp ι) (u v : HVec ι) :
    vecPairing u ((A ∘L A.adjoint) (conjVec v)) =
      inner ℂ (transposeOp A v) (transposeOp A u) := by
  simp only [vecPairing, ContinuousLinearMap.comp_apply, transposeOp_apply, inner_conjVec_conjVec]
  rw [← ContinuousLinearMap.adjoint_inner_left]

/-- Sesquilinear spectral pairing `uᵀ M \overline{v} = ⟪conjVec u, M (conjVec v)⟫` on `HVec ι`. -/
def spectralPairing (M : HOp ι) (u v : HVec ι) : ℂ :=
  inner ℂ (conjVec u) (M (conjVec v))

theorem spectralPairing_def (M : HOp ι) (u v : HVec ι) :
    spectralPairing M u v = inner ℂ (conjVec u) (M (conjVec v)) := by rfl

theorem spectralPairing_eq_vecPairing (M : HOp ι) (u v : HVec ι) :
    spectralPairing M u v = vecPairing u (M (conjVec v)) := by rfl

theorem inner_transposeOp_right (M : HOp ι) (u v : HVec ι) :
    inner ℂ v (transposeOp M u) = spectralPairing M u v :=
  inner_transposeOp M v u

theorem spectralPairing_transposeOp_left (M₁ M₂ : HOp ι) (u v : HVec ι) :
    spectralPairing M₂ (transposeOp M₁ u) v = spectralPairing (M₁ ∘L M₂) u v := by
  rw [spectralPairing, transposeOp_apply, conjVec_conjVec,
    ContinuousLinearMap.adjoint_inner_left, spectralPairing, ContinuousLinearMap.comp_apply]

theorem spectralPairing_transposeOp_right_of_isSelfAdjoint {M₁ : HOp ι}
    (hM₁ : IsSelfAdjoint M₁) (M₂ : HOp ι) (u v : HVec ι) :
    spectralPairing M₂ u (transposeOp M₁ v) = spectralPairing (M₂ ∘L M₁) u v := by
  rw [transposeOp_eq_conjOp_of_isSelfAdjoint hM₁]; simp [spectralPairing]

theorem spectralPairing_nonneg_of_isPositive {M : HOp ι} (hM : M.IsPositive) (u : HVec ι) :
    0 ≤ (spectralPairing M u u).re := by
  simpa [spectralPairing] using hM.re_inner_nonneg_right (conjVec u)

theorem spectralPairing_one (u v : HVec ι) :
    spectralPairing (1 : HOp ι) u v = inner ℂ v u := by
  rw [spectralPairing, one_apply_eq_self, inner_conjVec_conjVec]

@[simp] theorem spectralPairing_zero_op (u v : HVec ι) :
    spectralPairing (0 : HOp ι) u v = 0 := by simp [spectralPairing]

@[simp] theorem spectralPairing_zero_left (M : HOp ι) (v : HVec ι) :
    spectralPairing M 0 v = 0 := by simp [spectralPairing]

@[simp] theorem spectralPairing_zero_right (M : HOp ι) (u : HVec ι) :
    spectralPairing M u 0 = 0 := by simp [spectralPairing]

theorem spectralPairing_add_left (M : HOp ι) (u₁ u₂ v : HVec ι) :
    spectralPairing M (u₁ + u₂) v = spectralPairing M u₁ v + spectralPairing M u₂ v := by
  simp [spectralPairing, inner_add_left]

theorem spectralPairing_sub_left (M : HOp ι) (u₁ u₂ v : HVec ι) :
    spectralPairing M (u₁ - u₂) v = spectralPairing M u₁ v - spectralPairing M u₂ v := by
  simp [spectralPairing, inner_sub_left]

theorem spectralPairing_add_right (M : HOp ι) (u v₁ v₂ : HVec ι) :
    spectralPairing M u (v₁ + v₂) = spectralPairing M u v₁ + spectralPairing M u v₂ := by
  simp [spectralPairing, inner_add_right]

theorem spectralPairing_sub_right (M : HOp ι) (u v₁ v₂ : HVec ι) :
    spectralPairing M u (v₁ - v₂) = spectralPairing M u v₁ - spectralPairing M u v₂ := by
  simp [spectralPairing, inner_sub_right]

theorem spectralPairing_smul_left (M : HOp ι) (c : ℂ) (u v : HVec ι) :
    spectralPairing M (c • u) v = c * spectralPairing M u v := by
  simp [spectralPairing, inner_smul_left]

theorem spectralPairing_smul_right (M : HOp ι) (c : ℂ) (u v : HVec ι) :
    spectralPairing M u (c • v) = star c * spectralPairing M u v := by
  simp [spectralPairing, inner_smul_right]

theorem spectralPairing_op_add (M₁ M₂ : HOp ι) (u v : HVec ι) :
    spectralPairing (M₁ + M₂) u v = spectralPairing M₁ u v + spectralPairing M₂ u v := by
  simp [spectralPairing, inner_add_right]

theorem spectralPairing_op_sub (M₁ M₂ : HOp ι) (u v : HVec ι) :
    spectralPairing (M₁ - M₂) u v = spectralPairing M₁ u v - spectralPairing M₂ u v := by
  simp [spectralPairing, inner_sub_right]

theorem spectralPairing_op_smul (c : ℂ) (M : HOp ι) (u v : HVec ι) :
    spectralPairing (c • M) u v = c * spectralPairing M u v := by
  simp [spectralPairing, inner_smul_right]

theorem spectralPairing_sub_self_re {M : HOp ι} (hM : (M : HVec ι →ₗ[ℂ] HVec ι).IsSymmetric)
    (u v : HVec ι) :
    (spectralPairing M (u - v) (u - v)).re = (spectralPairing M u u).re -
      2 * (spectralPairing M u v).re + (spectralPairing M v v).re := by
  have hsym : spectralPairing M v u = star (spectralPairing M u v) := by
    rw [spectralPairing, spectralPairing, star_def, inner_conj_symm]
    exact (hM (conjVec v) (conjVec u)).symm
  rw [spectralPairing_sub_left, spectralPairing_sub_right, spectralPairing_sub_right, hsym]
  simp only [sub_re, star_def, conj_re]; ring

/-! ### 4. Matrix Entries, Diagonal Operators, Trace Pairing, and Loewner Order -/

/-- Matrix entry `⟪e_i, M e_j⟫_ℂ` of a bounded operator `M` on `HVec ι`. -/
def opEntry (M : HOp ι) (i j : ι) : ℂ :=
  inner ℂ (stdBasis i) (M (stdBasis j))

theorem opEntry_def (M : HOp ι) (i j : ι) :
    opEntry M i j = inner ℂ (stdBasis i) (M (stdBasis j)) := by rfl

@[simp] theorem opEntry_zero (i j : ι) : opEntry (0 : HOp ι) i j = 0 := by simp [opEntry]

theorem opEntry_add (A B : HOp ι) (i j : ι) :
    opEntry (A + B) i j = opEntry A i j + opEntry B i j := by
  simp [opEntry, inner_add_right]

theorem opEntry_sub (A B : HOp ι) (i j : ι) :
    opEntry (A - B) i j = opEntry A i j - opEntry B i j := by
  simp [opEntry, inner_sub_right]

theorem opEntry_smul (c : ℂ) (M : HOp ι) (i j : ι) :
    opEntry (c • M) i j = c * opEntry M i j := by
  simp [opEntry, inner_smul_right]

theorem opEntry_one [DecidableEq ι] (i j : ι) :
    opEntry (1 : HOp ι) i j = if i = j then 1 else 0 := by
  rw [opEntry, one_apply_eq_self, inner_stdBasis_stdBasis]

@[simp] theorem opEntry_one_diag (i : ι) : opEntry (1 : HOp ι) i i = 1 := by
  classical simp [opEntry_one]

theorem opEntry_transposeOp (M : HOp ι) (i j : ι) :
    opEntry (transposeOp M) i j = opEntry M j i := by
  rw [opEntry, inner_transposeOp, conjVec_stdBasis, conjVec_stdBasis, opEntry]

theorem opEntry_adjoint (M : HOp ι) (i j : ι) :
    opEntry M.adjoint i j = star (opEntry M j i) := by
  rw [opEntry, ContinuousLinearMap.adjoint_inner_right, star_def, ← inner_conj_symm, opEntry]

theorem opEntry_conjOp (M : HOp ι) (i j : ι) :
    opEntry (conjOp M) i j = star (opEntry M i j) := by
  rw [← transposeOp_adjoint, opEntry_transposeOp, opEntry_adjoint]

/-- Bounded diagonal multiplication operator on `HVec ι` (zero when `μ` is unbounded). -/
def diagOp (μ : ι → ℝ) : HOp ι := by
  classical
  exact if h : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |μ k| ≤ C then
    let L : HVec ι →ₗ[ℂ] HVec ι :=
      { toFun := fun x ↦ ⟨fun k ↦ (μ k : ℂ) * x k,
          (lp.memℓp (h.choose • x)).mono' fun k ↦ by
            simpa [lp.coeFn_smul, abs_of_nonneg h.choose_spec.1] using
              mul_le_mul_of_nonneg_right (h.choose_spec.2 k) (norm_nonneg (x k))⟩
        map_add' := fun x y ↦ lp.ext (funext fun k ↦ by
          change (μ k : ℂ) * (x + y) k = (μ k : ℂ) * x k + (μ k : ℂ) * y k
          simp [mul_add])
        map_smul' := fun c x ↦ lp.ext (funext fun k ↦ by
          change (μ k : ℂ) * (c • x) k = c * ((μ k : ℂ) * x k)
          simp; ring) }
    L.mkContinuous h.choose fun x ↦ by
      have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
      have hsq : ‖L x‖ ^ 2 ≤ (h.choose * ‖x‖) ^ 2 := by
        have h1 : ‖L x‖ ^ 2 = ∑' k, ‖(μ k : ℂ) * x k‖ ^ 2 := by
          simpa [L, ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp (L x)
        have h2 : ‖x‖ ^ 2 = ∑' k, ‖x k‖ ^ 2 := by
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp x
        have hs1 : Summable fun k ↦ ‖(μ k : ℂ) * x k‖ ^ 2 := by
          simpa [L, ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp (L x)).summable hp
        have hs2 : Summable fun k ↦ ‖x k‖ ^ 2 := by
          simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp x).summable hp
        rw [h1, mul_pow, h2, ← tsum_mul_left]
        refine hs1.tsum_le_tsum (fun k ↦ ?_) (hs2.mul_left _)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg h.choose_spec.1]; exact h.choose_spec.2 k))
          (sq_nonneg _)
      exact le_of_sq_le_sq (by simpa [sq] using hsq) (mul_nonneg h.choose_spec.1 (norm_nonneg _))
  else 0

theorem diagOp_apply {μ : ι → ℝ} (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |μ k| ≤ C)
    (x : HVec ι) (k : ι) : (diagOp μ x) k = (μ k : ℂ) * x k := by
  classical
  change (if h : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |μ k| ≤ C then _ else (0 : HOp ι)) x k = _
  rw [dite_eq_left hbd]; rfl

theorem diagOp_isSymmetric (μ : ι → ℝ) : (diagOp μ : HVec ι →ₗ[ℂ] HVec ι).IsSymmetric := by
  by_cases hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |μ k| ≤ C
  · intro x y; rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr fun k ↦ by simp [diagOp_apply hbd]; ring
  · classical
    have h0 : diagOp μ = 0 := by unfold diagOp; rw [dite_eq_right hbd]
    rw [h0]; exact LinearMap.IsSymmetric.zero

theorem diagOp_isSelfAdjoint (μ : ι → ℝ) : IsSelfAdjoint (diagOp μ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (diagOp_isSymmetric μ)

private lemma re_inner_ofReal_mul (r : ℝ) (z : ℂ) :
    (inner ℂ ((r : ℂ) * z) z).re = r * ‖z‖ ^ 2 := by
  rw [RCLike.inner_apply, map_mul, conj_ofReal,
    show z * ((r : ℂ) * (starRingEnd ℂ) z) = (r : ℂ) * (z * (starRingEnd ℂ) z) by ring,
    mul_conj, normSq_eq_norm_sq, re_ofReal_mul, ofReal_re]

theorem diagOp_isPositive_of_nonneg {μ : ι → ℝ} (hnn : ∀ k, 0 ≤ μ k) :
    (diagOp μ).IsPositive := by
  by_cases hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |μ k| ≤ C
  · refine ⟨diagOp_isSymmetric μ, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, lp.inner_eq_tsum]
    have hre := Complex.reCLM.map_tsum (lp.summable_inner (diagOp μ x) x)
    rw [reCLM_apply] at hre
    rw [hre]
    refine tsum_nonneg fun k ↦ ?_
    rw [reCLM_apply, diagOp_apply hbd, re_inner_ofReal_mul]
    exact mul_nonneg (hnn k) (sq_nonneg _)
  · classical
    have h0 : diagOp μ = 0 := by unfold diagOp; rw [dite_eq_right hbd]
    rw [h0]; exact ContinuousLinearMap.isPositive_zero

@[simp] theorem transposeOp_diagOp (μ : ι → ℝ) : transposeOp (diagOp μ) = diagOp μ := by
  rw [transposeOp_eq_conjOp_of_isSelfAdjoint (diagOp_isSelfAdjoint μ)]
  by_cases hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |μ k| ≤ C
  · ext1 x; ext k; simp [diagOp_apply hbd]
  · classical
    have h0 : diagOp μ = 0 := by unfold diagOp; rw [dite_eq_right hbd]
    simp [h0]

theorem opEntry_diagOp_diag {μ : ι → ℝ} (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |μ k| ≤ C) (k : ι) :
    opEntry (diagOp μ) k k = μ k := by
  rw [opEntry, inner_stdBasis_left, diagOp_apply hbd, stdBasis_self, mul_one]

private lemma adjoint_eq_of_isSymmetric {M : HOp ι}
    (hM : (M : HVec ι →ₗ[ℂ] HVec ι).IsSymmetric) : M.adjoint = M :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hM).star_eq

/-- Trace finiteness predicate for bounded operators on `HVec ι`. -/
def HasFiniteTrace (M : HOp ι) : Prop :=
  Summable fun k : ι ↦ (opEntry M k k).re

theorem hasFiniteTrace_iff (M : HOp ι) :
    HasFiniteTrace M ↔ Summable fun k : ι ↦ (opEntry M k k).re := by rfl

theorem hasFiniteTrace_of_finite [Finite ι] (M : HOp ι) : HasFiniteTrace M :=
  Summable.of_finite

/-- Real part of the operator trace `∑' k, (opEntry M k k).re`. -/
def opTrace (M : HOp ι) : ℝ :=
  ∑' k : ι, (opEntry M k k).re

theorem opTrace_def (M : HOp ι) : opTrace M = ∑' k : ι, (opEntry M k k).re := by rfl

@[simp] theorem opTrace_zero : opTrace (0 : HOp ι) = 0 := by simp [opTrace]

@[simp] theorem opTrace_transposeOp (M : HOp ι) : opTrace (transposeOp M) = opTrace M := by
  simp only [opTrace, opEntry_transposeOp]

/-- Real trace pairing `opTrace (B ∘L M)` of bounded operators on `HVec ι`. -/
def opInner (B M : HOp ι) : ℝ :=
  opTrace (B ∘L M)

theorem opInner_def (B M : HOp ι) : opInner B M = opTrace (B ∘L M) := by rfl

@[simp] theorem opInner_zero_left (M : HOp ι) : opInner 0 M = 0 := by simp [opInner]

@[simp] theorem opInner_zero_right (B : HOp ι) : opInner B 0 = 0 := by simp [opInner]

@[simp] theorem opInner_one (M : HOp ι) : opInner 1 M = opTrace M := by
  have h1 : (1 : HOp ι) ∘L M = M := by ext1 x; simp
  rw [opInner, h1]

theorem opInner_smul_left (c : ℝ) (A M : HOp ι) :
    opInner ((c : ℂ) • A) M = c * opInner A M := by
  simp only [opInner, opTrace]
  have hpt : ∀ k, (opEntry (((c : ℂ) • A) ∘L M) k k).re = c * (opEntry (A ∘L M) k k).re :=
    fun k ↦ by
      rw [opEntry, ContinuousLinearMap.comp_apply, smul_apply,
        inner_smul_right, re_ofReal_mul, opEntry, ContinuousLinearMap.comp_apply]
  simp_rw [hpt, tsum_mul_left]

theorem opInner_smul_right (c : ℝ) (A M : HOp ι) :
    opInner A ((c : ℂ) • M) = c * opInner A M := by
  simp only [opInner, opTrace]
  have hpt : ∀ k, (opEntry (A ∘L ((c : ℂ) • M)) k k).re = c * (opEntry (A ∘L M) k k).re :=
    fun k ↦ by
      rw [opEntry, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        inner_smul_right, re_ofReal_mul, opEntry, ContinuousLinearMap.comp_apply]
  simp_rw [hpt, tsum_mul_left]

theorem opInner_diagOp {μ : ι → ℝ} (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |μ k| ≤ C) (M : HOp ι) :
    opInner (diagOp μ) M = ∑' k, μ k * (opEntry M k k).re := by
  refine tsum_congr fun k ↦ ?_
  have hdk : diagOp μ (stdBasis k) = (μ k : ℂ) • stdBasis k := by
    classical
    ext j
    rw [diagOp_apply hbd, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, stdBasis_eq_single,
      lp.coeFn_single]
    by_cases hj : j = k <;> simp [hj]
  have hadj : (diagOp μ).adjoint = diagOp μ := adjoint_eq_of_isSymmetric (diagOp_isSymmetric μ)
  have he : opEntry (diagOp μ ∘L M) k k = (μ k : ℂ) * opEntry M k k := by
    rw [opEntry, ContinuousLinearMap.comp_apply, ← hadj, ContinuousLinearMap.adjoint_inner_right,
      hdk, inner_smul_left, conj_ofReal, opEntry]
  rw [he, re_ofReal_mul]

theorem opInner_rankOne (u : HVec ι) {M : HOp ι} (hM : IsSelfAdjoint M) :
    opInner (rankOne ℂ u u) M = (inner ℂ u (M u)).re := by
  have hadj : M.adjoint = M := hM.star_eq
  have heq : ∀ k : ι,
      opEntry (rankOne ℂ u u ∘L M) k k = star (inner ℂ (u k) ((M u) k)) := fun k ↦ by
    rw [opEntry, ContinuousLinearMap.comp_apply, rankOne_apply, inner_smul_right,
      ← hadj, ContinuousLinearMap.adjoint_inner_right, hadj, inner_stdBasis_right,
      inner_stdBasis_left, RCLike.inner_apply, star_def, map_mul, starRingEnd_self_apply]
  have hsum : Summable fun k ↦ inner ℂ (u k) ((M u) k) := lp.summable_inner u (M u)
  rw [opInner, opTrace]
  calc ∑' k, (opEntry (rankOne ℂ u u ∘L M) k k).re
      = ∑' k, (inner ℂ (u k) ((M u) k)).re := tsum_congr fun k ↦ by rw [heq, star_def, conj_re]
    _ = (∑' k, inner ℂ (u k) ((M u) k)).re := (Complex.reCLM.map_tsum hsum).symm
    _ = (inner ℂ u (M u)).re := by rw [← lp.inner_eq_tsum]

theorem opInner_rankOne_conjVec (u : HVec ι) {M : HOp ι} (hM : IsSelfAdjoint M) :
    opInner (rankOne ℂ (conjVec u) (conjVec u)) M = (spectralPairing M u u).re :=
  opInner_rankOne (conjVec u) hM

private lemma opInner_eq_tsum_sqrt (T : HOp ι) {M : HOp ι} (hM : M.IsPositive)
    (hTr : HasFiniteTrace M) :
    Summable (fun k : ι ↦ (opEntry (T ∘L M) k k).re) ∧
      ∃ S : HOp ι, opInner T M =
        ∑' j : ι, (inner ℂ (S (stdBasis j)) (T (S (stdBasis j)))).re := by
  have hM0 : (0 : HOp ι) ≤ M := ContinuousLinearMap.nonneg_iff_isPositive.mpr hM
  have hqspec : QuasispectrumRestricts M ContinuousMap.realToNNReal :=
    QuasispectrumRestricts.nnreal_of_nonneg hM0
  have instCFC : NonUnitalContinuousFunctionalCalculus ℝ (HOp ι) IsSelfAdjoint :=
    (IsSelfAdjoint.instNonUnitalIsometricContinuousFunctionalCalculus
      (A := HOp ι)).toNonUnitalContinuousFunctionalCalculus
  obtain ⟨S, hSsa, -, hSS⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hM.isSelfAdjoint hqspec
  have hSadj : S.adjoint = S := hSsa.star_eq
  have hScomp : S ∘L S = M := hSS
  have hS2 : Summable fun j : ι ↦ ‖S (stdBasis j)‖ ^ 2 := by
    have hterm : ∀ j, ‖S (stdBasis j)‖ ^ 2 = (opEntry M j j).re := fun j ↦ by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hSadj, ContinuousLinearMap.adjoint_inner_right,
        hSadj, ← ContinuousLinearMap.comp_apply, hScomp, RCLike.re_to_complex,
        ← inner_conj_symm, conj_re, opEntry]
    exact hTr.congr fun j ↦ (hterm j).symm
  let a : ι → ι → ℂ := fun k j ↦
    inner ℂ (stdBasis k) (T (S (stdBasis j))) * inner ℂ (S (stdBasis j)) (stdBasis k)
  have hrow_norm : ∀ j, Summable fun k ↦ ‖a k j‖ := fun j ↦ by
    have h1 : Summable fun k ↦ ‖inner ℂ (stdBasis k) (T (S (stdBasis j)))‖ ^ 2 := by
      have hm := (lp.memℓp (T (S (stdBasis j)))).summable (by norm_num)
      simpa only [inner_stdBasis_left, ENNReal.toReal_ofNat, Real.rpow_two] using hm
    have h2 : Summable fun k ↦ ‖inner ℂ (S (stdBasis j)) (stdBasis k)‖ ^ 2 := by
      have hm := (lp.memℓp (S (stdBasis j))).summable (by norm_num)
      simpa only [inner_stdBasis_right, star_def, norm_conj, ENNReal.toReal_ofNat,
        Real.rpow_two] using hm
    refine ((h1.add h2).mul_left (1 / 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [norm_mul]
    nlinarith [sq_nonneg (‖inner ℂ (stdBasis k) (T (S (stdBasis j)))‖ -
      ‖inner ℂ (S (stdBasis j)) (stdBasis k)‖)]
  have hrow_tsum : ∀ j, (∑' k, ‖a k j‖) ≤ ‖T‖ * ‖S (stdBasis j)‖ ^ 2 := fun j ↦ by
    refine (hrow_norm j).tsum_le_of_sum_le fun s ↦ ?_
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have hs1 : ∑ k ∈ s, ‖T (S (stdBasis j)) k‖ ^ 2 ≤ ‖T (S (stdBasis j))‖ ^ 2 := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.sum_rpow_le_norm_rpow hp (T (S (stdBasis j))) s
    have hs2 : ∑ k ∈ s, ‖(S (stdBasis j)) k‖ ^ 2 ≤ ‖S (stdBasis j)‖ ^ 2 := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.sum_rpow_le_norm_rpow hp (S (stdBasis j)) s
    have hcs : ∑ k ∈ s, ‖a k j‖ ≤
        Real.sqrt (∑ k ∈ s, ‖T (S (stdBasis j)) k‖ ^ 2) *
          Real.sqrt (∑ k ∈ s, ‖(S (stdBasis j)) k‖ ^ 2) := by
      simpa [a, inner_stdBasis_left, inner_stdBasis_right] using
        Real.sum_mul_le_sqrt_mul_sqrt s
          (fun k ↦ ‖T (S (stdBasis j)) k‖) (fun k ↦ ‖(S (stdBasis j)) k‖)
    calc ∑ k ∈ s, ‖a k j‖
        ≤ Real.sqrt (‖T (S (stdBasis j))‖ ^ 2) * Real.sqrt (‖S (stdBasis j)‖ ^ 2) :=
          hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hs1) (Real.sqrt_le_sqrt hs2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = ‖T (S (stdBasis j))‖ * ‖S (stdBasis j)‖ := by
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      _ ≤ (‖T‖ * ‖S (stdBasis j)‖) * ‖S (stdBasis j)‖ :=
          mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)
      _ = ‖T‖ * ‖S (stdBasis j)‖ ^ 2 := by ring
  have hprod : Summable (Function.uncurry fun j k ↦ a k j) := by
    refine .of_norm ?_
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨hrow_norm, (hS2.mul_left ‖T‖).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hrow_tsum⟩
  have hcol_eq : ∀ k, (∑' j, a k j) = opEntry (T ∘L M) k k := fun k ↦ by
    have hc : ∀ j, a k j = inner ℂ (((S ∘L T.adjoint) (stdBasis k)) j) ((S (stdBasis k)) j) :=
      fun j ↦ by
        rw [RCLike.inner_apply, ← inner_stdBasis_left j (S (stdBasis k)),
          ← star_def, ← inner_stdBasis_right j ((S ∘L T.adjoint) (stdBasis k))]
        simp only [a, ContinuousLinearMap.comp_apply]
        have h1 : inner ℂ (S (T.adjoint (stdBasis k))) (stdBasis j) =
            inner ℂ (stdBasis k) (T (S (stdBasis j))) := by
          rw [← hSadj, ContinuousLinearMap.adjoint_inner_left, hSadj,
            ContinuousLinearMap.adjoint_inner_left]
        have h2 : inner ℂ (stdBasis j) (S (stdBasis k)) =
            inner ℂ (S (stdBasis j)) (stdBasis k) := by
          rw [← hSadj, ContinuousLinearMap.adjoint_inner_right, hSadj]
        rw [h1, h2, mul_comm]
    simp_rw [hc]
    rw [← lp.inner_eq_tsum, ContinuousLinearMap.comp_apply, ← hSadj,
      ContinuousLinearMap.adjoint_inner_left, hSadj, ContinuousLinearMap.adjoint_inner_left]
    simp only [opEntry, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.comp_apply S S, hScomp]
  have hrow_eq : ∀ j, (∑' k, a k j) = inner ℂ (S (stdBasis j)) (T (S (stdBasis j))) := fun j ↦ by
    have hr : ∀ k, a k j = inner ℂ ((S (stdBasis j)) k) ((T (S (stdBasis j))) k) := fun k ↦ by
      rw [RCLike.inner_apply, ← inner_stdBasis_left, ← star_def, ← inner_stdBasis_right]
    simp_rw [hr]; exact (lp.inner_eq_tsum _ _).symm
  have hsum_k : Summable fun k ↦ opEntry (T ∘L M) k k :=
    (hprod.prod_symm.prod).congr fun k ↦ hcol_eq k
  refine ⟨Complex.reCLM.summable hsum_k, S, ?_⟩
  have hswap : (∑' k, opEntry (T ∘L M) k k) =
      ∑' j, inner ℂ (S (stdBasis j)) (T (S (stdBasis j))) := by
    simp_rw [← hcol_eq, ← hrow_eq]
    exact hprod.tsum_comm
  calc opInner T M = ∑' k, (opEntry (T ∘L M) k k).re := rfl
    _ = (∑' k, opEntry (T ∘L M) k k).re := (Complex.reCLM.map_tsum hsum_k).symm
    _ = (∑' j, inner ℂ (S (stdBasis j)) (T (S (stdBasis j)))).re := congrArg Complex.re hswap
    _ = ∑' j, (inner ℂ (S (stdBasis j)) (T (S (stdBasis j)))).re :=
        Complex.reCLM.map_tsum ((hprod.prod).congr fun j ↦ hrow_eq j)

/-- Positivity of trace pairing on `HVec ι`: `T ≥ 0`, `M ≥ 0`, and `HasFiniteTrace M` imply
`0 ≤ opInner T M`. -/
theorem opInner_nonneg_of_isPositive {T M : HOp ι} (hT : T.IsPositive) (hM : M.IsPositive)
    (hTr : HasFiniteTrace M) : 0 ≤ opInner T M := by
  obtain ⟨_, S, hS⟩ := opInner_eq_tsum_sqrt T hM hTr
  rw [hS]
  exact tsum_nonneg fun j ↦ by simpa using hT.re_inner_nonneg_right (S (stdBasis j))

theorem opInner_add_left (A B : HOp ι) {M : HOp ι} (hM : M.IsPositive) (hTr : HasFiniteTrace M) :
    opInner (A + B) M = opInner A M + opInner B M := by
  have hA := (opInner_eq_tsum_sqrt A hM hTr).1
  have hB := (opInner_eq_tsum_sqrt B hM hTr).1
  simp only [opInner, opTrace, ContinuousLinearMap.add_comp]
  simpa [opEntry, inner_add_right] using hA.tsum_add hB

theorem opInner_sub_left (A B : HOp ι) {M : HOp ι} (hM : M.IsPositive) (hTr : HasFiniteTrace M) :
    opInner (A - B) M = opInner A M - opInner B M := by
  have hA := (opInner_eq_tsum_sqrt A hM hTr).1
  have hB := (opInner_eq_tsum_sqrt B hM hTr).1
  simp only [opInner, opTrace, ContinuousLinearMap.sub_comp]
  simpa [opEntry, inner_sub_right] using hA.tsum_sub hB

theorem opInner_add_right (T : HOp ι) {M N : HOp ι} (hM : M.IsPositive) (hTrM : HasFiniteTrace M)
    (hN : N.IsPositive) (hTrN : HasFiniteTrace N) :
    opInner T (M + N) = opInner T M + opInner T N := by
  have hA := (opInner_eq_tsum_sqrt T hM hTrM).1
  have hB := (opInner_eq_tsum_sqrt T hN hTrN).1
  simp only [opInner, opTrace, ContinuousLinearMap.comp_add]
  simpa [opEntry, inner_add_right] using hA.tsum_add hB

theorem opInner_sub_right (T : HOp ι) {M N : HOp ι} (hM : M.IsPositive) (hTrM : HasFiniteTrace M)
    (hN : N.IsPositive) (hTrN : HasFiniteTrace N) :
    opInner T (M - N) = opInner T M - opInner T N := by
  have hA := (opInner_eq_tsum_sqrt T hM hTrM).1
  have hB := (opInner_eq_tsum_sqrt T hN hTrN).1
  simp only [opInner, opTrace, ContinuousLinearMap.comp_sub]
  simpa [opEntry, inner_sub_right] using hA.tsum_sub hB

theorem hasFiniteTrace_add {M N : HOp ι} (hM : HasFiniteTrace M) (hN : HasFiniteTrace N) :
    HasFiniteTrace (M + N) := by
  simpa [HasFiniteTrace, opEntry_add] using hM.add hN

theorem hasFiniteTrace_sub {M N : HOp ι} (hM : HasFiniteTrace M) (hN : HasFiniteTrace N) :
    HasFiniteTrace (M - N) := by
  simpa [HasFiniteTrace, opEntry_sub] using hM.sub hN

/-- Operator Loewner partial order `A ≤ B`, i.e., `(B - A).IsPositive`. -/
def LoewnerLe (A B : HOp ι) : Prop := A ≤ B

theorem loewnerLe_iff {A B : HOp ι} : LoewnerLe A B ↔ (B - A).IsPositive := by rfl

theorem loewnerLe_refl (A : HOp ι) : LoewnerLe A A := by
  rw [loewnerLe_iff, sub_self]; exact ContinuousLinearMap.isPositive_zero

theorem loewnerLe_trans {A B C : HOp ι} (hAB : LoewnerLe A B) (hBC : LoewnerLe B C) :
    LoewnerLe A C := by
  rw [loewnerLe_iff] at hAB hBC ⊢
  rw [show C - A = (C - B) + (B - A) by abel]
  exact hBC.add hAB

theorem loewnerLe_transposeOp_iff {A B : HOp ι} :
    LoewnerLe (transposeOp A) (transposeOp B) ↔ LoewnerLe A B := by
  rw [loewnerLe_iff, loewnerLe_iff, ← transposeOp_sub, transposeOp_isPositive_iff]

theorem opInner_le_opInner_of_loewnerLe {A B M : HOp ι} (hAB : LoewnerLe A B)
    (hM : M.IsPositive) (hTr : HasFiniteTrace M) :
    opInner A M ≤ opInner B M := by
  have hpos := opInner_nonneg_of_isPositive hAB hM hTr
  rw [opInner_sub_left B A hM hTr] at hpos; linarith

theorem opInner_le_opInner_right_of_loewnerLe {T M N : HOp ι} (hT : T.IsPositive)
    (hMN : LoewnerLe M N) (hM : M.IsPositive) (hTrM : HasFiniteTrace M)
    (hTrN : HasFiniteTrace N) :
    opInner T M ≤ opInner T N := by
  have hN : N.IsPositive := by
    rw [← add_sub_cancel M N]
    exact hM.add hMN
  have hpos := opInner_nonneg_of_isPositive hT hMN (hasFiniteTrace_sub hTrN hTrM)
  rw [opInner_sub_right T hN hTrN hM hTrM] at hpos; linarith

/-- Complementary slackness: if `(B - A) ∘L M = 0`, then `opInner A M = opInner B M`. -/
theorem opInner_eq_of_comp_eq_zero {A B M : HOp ι} (hM : M.IsPositive) (hTr : HasFiniteTrace M)
    (hcs : (B - A) ∘L M = 0) : opInner A M = opInner B M := by
  have h0 : opInner (B - A) M = 0 := by rw [opInner, hcs, opTrace_zero]
  rw [opInner_sub_left B A hM hTr] at h0; linarith

end VectorOperators

end Papers.arxiv_2401_08642
