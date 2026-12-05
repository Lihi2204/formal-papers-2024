module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Donoho-Stark-Elad-Bruckstein-Ricaud-Torr\'{e}sani Uncertainty Principle", arXiv:2406.08504,
   https://arxiv.org/abs/2406.08504v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Papers.arxiv_2406_08504.FiniteUncertainty

import PaperLib.Analysis.Fourier.PrimeUncertainty
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Prime-Order Uncertainty Principle and Noncommutative Tao Conjecture

Formalization of Terence Tao's prime-order uncertainty principle and an unconditional proof of
the noncommutative prime-order Fourier uncertainty conjecture posed at the end of K. Mahesh
Krishna, *Noncommutative Donoho-Stark-Elad-Bruckstein-Ricaud-Torrésani Uncertainty Principle*
(`arXiv:2406.08504v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Applying continuous complex linear functionals furnished by the Hahn–Banach separation theorem
(`exists_dual_vector`) intertwines the C*-algebra-valued discrete Fourier transform on
`Fin p → A` with the scalar discrete Fourier transform on `Fin p → ℂ` without increasing either
support cardinality. Combining this reduction with Chebotarev's theorem on roots of unity and
Tao's prime-order uncertainty principle (`ZMod.tao_uncertainty_prime`) establishes
`p + 1 ≤ ‖x‖₀ + ‖x̂‖₀` for every prime `p`, every unital C*-algebra `A` (both with
`[InvariantBasisNumber A]` as stated in `arXiv:2406.08504v1` and unconditionally without
`[InvariantBasisNumber A]`), and every nonzero vector `x : Fin p → A`.

## Source correspondence (`UNCERTAINTY.tex`, lines 217–235)

* Tao's prime-order uncertainty principle (`\label{T}`, lines 217–224):
  `tao_uncertainty_principle`, `tao_uncertainty_principle_euclidean`,
  `tao_strictly_improves_donoho_stark`, `tao_uncertainty_saturation_single`.
* Noncommutative discrete Fourier transform and Fourier inversion (lines 227–230):
  `noncommFourierTransform`, `noncommFourierTransform_def`, `noncommFourierTransform_apply`,
  `noncommFourierTransform_apply_eq_smul`, `noncommFourierTransform_zero`,
  `noncommFourierTransform_add`, `noncommFourierTransform_smul`,
  `noncommFourierTransform_mul_left`, `noncommFourierTransform_mul_right`,
  `noncommFourierTransform_complex_eq`, `linearMap_noncommFourierTransform`,
  `continuousLinearMap_noncommFourierTransform`, `noncommFourierTransform_eq_zmod_dft`,
  `l0Norm_noncommFourierTransform_eq_ncard_zmod_dft`, `noncommInvFourierTransform`,
  `noncommInvFourierTransform_def`, `noncommInvFourierTransform_apply`,
  `noncommInvFourierTransform_noncommFourierTransform`,
  `noncommFourierTransform_noncommInvFourierTransform`, `noncommFourierTransform_bijective`,
  `noncommFourierTransform_eq_zero_iff`.
* Unconditional proof of the noncommutative prime-order uncertainty conjecture (lines 226–235):
  `l0Norm_comp_le_of_map_zero`, `noncommutative_tao_uncertainty_of_linearMap`,
  `noncommutative_tao_uncertainty_cstar`, `noncommutative_tao_uncertainty`,
  `noncommFourierTransform_single_saturation`.
* Concrete noncommutative `M₂(ℂ)` witnesses at prime dimension:
  `matrixFinTwo_prime_saturation`, `matTwoNoncommSignal`, `matTwoNoncommSignal_def`,
  `matTwoNoncommSignal_apply`, `matTwoNoncommSignal_entries_not_commute`,
  `matTwoNoncommSignal_ne_zero`, `matTwoNoncommSignal_tao_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_08504

/-! ### Tao's Prime-Order Uncertainty Principle -/

section TaoPrimeUncertainty

/-- Tao's prime-order uncertainty principle: for every prime `p` and every nonzero vector
`h : Fin p → ℂ`, `p + 1 ≤ l0Norm h + l0Norm (discreteFourierTransform h)`. -/
theorem tao_uncertainty_principle {p : ℕ} (hp : Nat.Prime p) {h : Fin p → ℂ} (hh : h ≠ 0) :
    p + 1 ≤ l0Norm h + l0Norm (discreteFourierTransform h) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hf : h ∘ (ZMod.finEquiv p).symm ≠ 0 := fun h0 ↦
    hh (funext fun j ↦ by simpa using congrFun h0 (ZMod.finEquiv p j))
  rw [l0Norm_eq_ncard_comp_finEquiv_symm h, l0Norm_discreteFourierTransform_eq_ncard_zmod_dft h]
  exact ZMod.tao_uncertainty_prime hf

/-- Tao's prime-order uncertainty principle on `EuclideanSpace ℂ (Fin p)` for prime `p` and
nonzero `h`. -/
theorem tao_uncertainty_principle_euclidean {p : ℕ} (hp : Nat.Prime p)
    {h : EuclideanSpace ℂ (Fin p)} (hh : h ≠ 0) :
    p + 1 ≤ l0Norm h + l0Norm (euclideanDFT p h) := by
  have hh' : WithLp.ofLp h ≠ 0 := fun h0 ↦ hh (WithLp.ofLp_injective 2 h0)
  simpa only [ofLp_euclideanDFT] using tao_uncertainty_principle hp hh'

/-- For every prime `p` and nonzero `h : Fin p → ℂ`, Tao's additive bound strictly improves the
additive consequence `p ≤ ((‖h‖₀ + ‖ĥ‖₀) / 2) ^ 2` of the Donoho–Stark uncertainty principle. -/
theorem tao_strictly_improves_donoho_stark {p : ℕ} (hp : Nat.Prime p)
    {h : Fin p → ℂ} (hh : h ≠ 0) :
    (p : ℝ) < (((p : ℝ) + 1) / 2) ^ 2 ∧
      (((p : ℝ) + 1) / 2) ^ 2 ≤
        (((l0Norm h : ℝ) + (l0Norm (discreteFourierTransform h) : ℝ)) / 2) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have htao : (p : ℝ) + 1 ≤ (l0Norm h : ℝ) + (l0Norm (discreteFourierTransform h) : ℝ) := by
    exact_mod_cast tao_uncertainty_principle hp hh
  refine ⟨by nlinarith [sq_pos_of_pos (show (0 : ℝ) < (p : ℝ) - 1 by linarith)], ?_⟩
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

end TaoPrimeUncertainty

/-! ### Noncommutative Discrete Fourier Transform and Fourier Inversion -/

section NoncommutativeFourierTransform

/-- Noncommutative discrete Fourier transform on `Fin d → A` for a unital C*-algebra `A`,
sending `a` to `k ↦ d⁻¹/² • ∑ j : Fin d, a j * algebraMap ℂ A (exp(-2π i j k / d))`. -/
noncomputable def noncommFourierTransform {d : ℕ} {A : Type*} [CStarAlgebra A]
    (a : Fin d → A) : Fin d → A :=
  fun k : Fin d ↦ (Real.sqrt d : ℂ)⁻¹ • ∑ j : Fin d,
    a j * algebraMap ℂ A (Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ)))

/-- Function-level definitional equation for `noncommFourierTransform`. -/
theorem noncommFourierTransform_def {d : ℕ} {A : Type*} [CStarAlgebra A] (a : Fin d → A) :
    noncommFourierTransform a = fun k : Fin d ↦ (Real.sqrt d : ℂ)⁻¹ • ∑ j : Fin d, a j *
      algebraMap ℂ A (Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ))) := by
  rfl

/-- Pointwise evaluation formula for `noncommFourierTransform`. -/
@[simp, grind =]
theorem noncommFourierTransform_apply {d : ℕ} {A : Type*} [CStarAlgebra A]
    (a : Fin d → A) (k : Fin d) :
    noncommFourierTransform a k = (Real.sqrt d : ℂ)⁻¹ • ∑ j : Fin d, a j *
      algebraMap ℂ A (Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ))) := by
  rfl

private lemma mul_algebraMap_eq_smul {A : Type*} [CStarAlgebra A] (x : A) (c : ℂ) :
    x * algebraMap ℂ A c = c • x := by
  rw [← Algebra.commutes c x, ← Algebra.smul_def]

/-- Equivalent scalar-action formula for `noncommFourierTransform` using centrality of
`algebraMap ℂ A`. -/
theorem noncommFourierTransform_apply_eq_smul {d : ℕ} {A : Type*} [CStarAlgebra A]
    (a : Fin d → A) (k : Fin d) :
    noncommFourierTransform a k = (Real.sqrt d : ℂ)⁻¹ • ∑ j : Fin d,
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ)) • a j := by
  rw [noncommFourierTransform_apply]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_algebraMap_eq_smul (a j) _

/-- `noncommFourierTransform` maps `0` to `0`. -/
@[simp]
theorem noncommFourierTransform_zero {d : ℕ} {A : Type*} [CStarAlgebra A] :
    noncommFourierTransform (0 : Fin d → A) = 0 := by
  ext k; simp [noncommFourierTransform_apply]

/-- Additivity of `noncommFourierTransform`. -/
theorem noncommFourierTransform_add {d : ℕ} {A : Type*} [CStarAlgebra A] (a b : Fin d → A) :
    noncommFourierTransform (a + b) = noncommFourierTransform a + noncommFourierTransform b := by
  ext k; simp only [Pi.add_apply, noncommFourierTransform_apply_eq_smul, smul_add,
    Finset.sum_add_distrib]

/-- Complex scalar homogeneity of `noncommFourierTransform`. -/
theorem noncommFourierTransform_smul {d : ℕ} {A : Type*} [CStarAlgebra A]
    (c : ℂ) (a : Fin d → A) :
    noncommFourierTransform (c • a) = c • noncommFourierTransform a := by
  ext k
  simp only [Pi.smul_apply, noncommFourierTransform_apply_eq_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_comm c, smul_comm c]

/-- Left `A`-module equivariance of `noncommFourierTransform`. -/
theorem noncommFourierTransform_mul_left {d : ℕ} {A : Type*} [CStarAlgebra A]
    (b : A) (a : Fin d → A) (k : Fin d) :
    noncommFourierTransform (fun j ↦ b * a j) k = b * noncommFourierTransform a k := by
  simp only [noncommFourierTransform_apply, mul_assoc, ← Finset.mul_sum, mul_smul_comm]

/-- Right `A`-module equivariance of `noncommFourierTransform`. -/
theorem noncommFourierTransform_mul_right {d : ℕ} {A : Type*} [CStarAlgebra A]
    (a : Fin d → A) (b : A) (k : Fin d) :
    noncommFourierTransform (fun j ↦ a j * b) k = noncommFourierTransform a k * b := by
  rw [noncommFourierTransform_apply_eq_smul, noncommFourierTransform_apply_eq_smul,
    smul_mul_assoc, Finset.sum_mul]
  simp_rw [smul_mul_assoc]

/-- On `A = ℂ`, `noncommFourierTransform` coincides with `discreteFourierTransform`. -/
@[simp]
theorem noncommFourierTransform_complex_eq {d : ℕ} (a : Fin d → ℂ) :
    noncommFourierTransform a = discreteFourierTransform a := by
  ext k; simp [noncommFourierTransform_apply, discreteFourierTransform_apply, smul_eq_mul]

/-- Every `ℂ`-linear functional `φ : A →ₗ[ℂ] ℂ` intertwines `noncommFourierTransform` with
`discreteFourierTransform`. -/
theorem linearMap_noncommFourierTransform {d : ℕ} {A : Type*} [CStarAlgebra A]
    (φ : A →ₗ[ℂ] ℂ) (a : Fin d → A) (k : Fin d) :
    φ (noncommFourierTransform a k) = discreteFourierTransform (fun j ↦ φ (a j)) k := by
  rw [noncommFourierTransform_apply_eq_smul, discreteFourierTransform_apply, map_smul, map_sum,
    smul_eq_mul]; congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Every continuous `ℂ`-linear functional `φ : A →L[ℂ] ℂ` intertwines `noncommFourierTransform`
with `discreteFourierTransform`. -/
theorem continuousLinearMap_noncommFourierTransform {d : ℕ} {A : Type*} [CStarAlgebra A]
    (φ : A →L[ℂ] ℂ) (a : Fin d → A) (k : Fin d) :
    φ (noncommFourierTransform a k) = discreteFourierTransform (fun j ↦ φ (a j)) k :=
  linearMap_noncommFourierTransform φ.toLinearMap a k

private lemma finEquiv_eq_natCast {d : ℕ} [NeZero d] (j : Fin d) :
    ZMod.finEquiv d j = ((j : ℕ) : ZMod d) := by
  rcases d with _ | n
  · exact absurd rfl (NeZero.ne 0)
  · exact (ZMod.natCast_zmod_val (ZMod.finEquiv (n + 1) j)).symm

private lemma stdAddChar_finEquiv_mul {d : ℕ} [NeZero d] (j k : Fin d) :
    ZMod.stdAddChar (ZMod.finEquiv d j * ZMod.finEquiv d k) =
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ)) := by
  rw [finEquiv_eq_natCast, finEquiv_eq_natCast]
  have hcast : ((((j : ℕ) : ZMod d) * ((k : ℕ) : ZMod d)) : ZMod d) =
      ((((j : ℕ) * (k : ℕ) : ℤ)) : ZMod d) := by push_cast; ring
  rw [hcast, ZMod.stdAddChar_apply, ZMod.toCircle_intCast]; push_cast; congr 1; ring

private lemma stdAddChar_neg_finEquiv_mul' {d : ℕ} [NeZero d] (j k : Fin d) :
    ZMod.stdAddChar (-(ZMod.finEquiv d j * ZMod.finEquiv d k)) =
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ)) := by
  rw [AddChar.map_neg_eq_inv, stdAddChar_finEquiv_mul, ← Complex.exp_neg]; congr 1; ring

/-- Bridge from `noncommFourierTransform` on `Fin d → A` (`[NeZero d]`) to `ZMod.dft` on
`ZMod d → A`. -/
theorem noncommFourierTransform_eq_zmod_dft {d : ℕ} [NeZero d] {A : Type*} [CStarAlgebra A]
    (a : Fin d → A) (k : Fin d) :
    noncommFourierTransform a k =
      (Real.sqrt d : ℂ)⁻¹ • ZMod.dft (a ∘ (ZMod.finEquiv d).symm) (ZMod.finEquiv d k) := by
  rw [noncommFourierTransform_apply_eq_smul, ZMod.dft_apply]; congr 1
  refine Fintype.sum_equiv (ZMod.finEquiv d).toEquiv _ _ fun j ↦ ?_
  change Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ)) • a j =
    ZMod.stdAddChar (-(ZMod.finEquiv d j * ZMod.finEquiv d k)) •
      a ((ZMod.finEquiv d).symm (ZMod.finEquiv d j))
  rw [RingEquiv.symm_apply_apply, stdAddChar_neg_finEquiv_mul']

/-- Equality of Fourier support counts between `noncommFourierTransform a` and `ZMod.dft`. -/
theorem l0Norm_noncommFourierTransform_eq_ncard_zmod_dft {d : ℕ} [NeZero d]
    {A : Type*} [CStarAlgebra A] (a : Fin d → A) :
    l0Norm (noncommFourierTransform a) =
      (Function.support (ZMod.dft (a ∘ (ZMod.finEquiv d).symm))).ncard := by
  have hsqrt : (Real.sqrt d : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne')
  have hsupp : Function.support (noncommFourierTransform a) =
      Function.support (ZMod.dft (a ∘ (ZMod.finEquiv d).symm) ∘ (ZMod.finEquiv d).toEquiv) := by
    ext k
    simp only [Function.mem_support, noncommFourierTransform_eq_zmod_dft, Function.comp_apply]
    exact smul_ne_zero_iff.trans (and_iff_right hsqrt)
  rw [l0Norm_eq_ncard_support, hsupp, ← l0Norm_eq_ncard_support,
    l0Norm_comp_equiv (ZMod.finEquiv d).toEquiv, l0Norm_eq_ncard_support]

/-- Inverse noncommutative discrete Fourier transform on `Fin d → A`, sending `b` to
`j ↦ d⁻¹/² • ∑ k : Fin d, b k * algebraMap ℂ A (exp(2π i j k / d))`. -/
noncomputable def noncommInvFourierTransform {d : ℕ} {A : Type*} [CStarAlgebra A]
    (b : Fin d → A) : Fin d → A :=
  fun j : Fin d ↦ (Real.sqrt d : ℂ)⁻¹ • ∑ k : Fin d,
    b k * algebraMap ℂ A (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ)))

/-- Function-level definitional equation for `noncommInvFourierTransform`. -/
theorem noncommInvFourierTransform_def {d : ℕ} {A : Type*} [CStarAlgebra A] (b : Fin d → A) :
    noncommInvFourierTransform b = fun j : Fin d ↦ (Real.sqrt d : ℂ)⁻¹ • ∑ k : Fin d, b k *
      algebraMap ℂ A (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ))) := by
  rfl

/-- Pointwise evaluation formula for `noncommInvFourierTransform`. -/
@[simp, grind =]
theorem noncommInvFourierTransform_apply {d : ℕ} {A : Type*} [CStarAlgebra A]
    (b : Fin d → A) (j : Fin d) :
    noncommInvFourierTransform b j = (Real.sqrt d : ℂ)⁻¹ • ∑ k : Fin d, b k *
      algebraMap ℂ A (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ))) := by
  rfl

private lemma noncommInvFourierTransform_eq_zmod_invDFT {d : ℕ} [NeZero d]
    {A : Type*} [CStarAlgebra A] (b : Fin d → A) (j : Fin d) :
    noncommInvFourierTransform b j =
      (Real.sqrt d : ℂ) • (ZMod.dft).symm (b ∘ (ZMod.finEquiv d).symm) (ZMod.finEquiv d j) := by
  have hsqrt_ne : (Real.sqrt d : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne'
  have hsq : (Real.sqrt d : ℂ) * (d : ℂ)⁻¹ = (Real.sqrt d : ℂ)⁻¹ := by
    have hd : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg d)
    rw [← hd, mul_inv, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
  rw [noncommInvFourierTransform_apply, ZMod.invDFT_apply, smul_smul, hsq]; congr 1
  refine Fintype.sum_equiv (ZMod.finEquiv d).toEquiv _ _ fun k ↦ ?_
  change b k * algebraMap ℂ A
      (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (d : ℂ))) =
    ZMod.stdAddChar (ZMod.finEquiv d k * ZMod.finEquiv d j) •
      b ((ZMod.finEquiv d).symm (ZMod.finEquiv d k))
  rw [mul_algebraMap_eq_smul, RingEquiv.symm_apply_apply, mul_comm (ZMod.finEquiv d k),
    stdAddChar_finEquiv_mul]

/-- Left Fourier inversion for `noncommFourierTransform` (`[NeZero d]`). -/
@[simp]
theorem noncommInvFourierTransform_noncommFourierTransform {d : ℕ} [NeZero d]
    {A : Type*} [CStarAlgebra A] (a : Fin d → A) :
    noncommInvFourierTransform (noncommFourierTransform a) = a := by
  have hsqrt_ne : (Real.sqrt d : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne'
  ext j; rw [noncommInvFourierTransform_eq_zmod_invDFT]
  have hcomp : noncommFourierTransform a ∘ (ZMod.finEquiv d).symm =
      (Real.sqrt d : ℂ)⁻¹ • ZMod.dft (a ∘ (ZMod.finEquiv d).symm) := by
    ext x; simpa [noncommFourierTransform_eq_zmod_dft] using
      noncommFourierTransform_eq_zmod_dft a ((ZMod.finEquiv d).symm x)
  rw [hcomp, map_smul, Pi.smul_apply, LinearEquiv.symm_apply_apply, smul_smul,
    mul_inv_cancel₀ hsqrt_ne, one_smul, Function.comp_apply, RingEquiv.symm_apply_apply]

/-- Right Fourier inversion for `noncommFourierTransform` (`[NeZero d]`). -/
@[simp]
theorem noncommFourierTransform_noncommInvFourierTransform {d : ℕ} [NeZero d]
    {A : Type*} [CStarAlgebra A] (b : Fin d → A) :
    noncommFourierTransform (noncommInvFourierTransform b) = b := by
  have hsqrt_ne : (Real.sqrt d : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne'
  ext k; rw [noncommFourierTransform_eq_zmod_dft]
  have hcomp : noncommInvFourierTransform b ∘ (ZMod.finEquiv d).symm =
      (Real.sqrt d : ℂ) • (ZMod.dft).symm (b ∘ (ZMod.finEquiv d).symm) := by
    ext x; simpa [noncommInvFourierTransform_eq_zmod_invDFT] using
      noncommInvFourierTransform_eq_zmod_invDFT b ((ZMod.finEquiv d).symm x)
  rw [hcomp, map_smul, Pi.smul_apply, LinearEquiv.apply_symm_apply, smul_smul,
    inv_mul_cancel₀ hsqrt_ne, one_smul, Function.comp_apply, RingEquiv.symm_apply_apply]

/-- `noncommFourierTransform` is bijective for every dimension `d : ℕ`. -/
theorem noncommFourierTransform_bijective {d : ℕ} {A : Type*} [CStarAlgebra A] :
    Function.Bijective (noncommFourierTransform (d := d) (A := A)) := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun b ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · have : NeZero d := ⟨hd⟩
    exact Function.bijective_iff_has_inverse.mpr ⟨noncommInvFourierTransform,
      noncommInvFourierTransform_noncommFourierTransform,
      noncommFourierTransform_noncommInvFourierTransform⟩

/-- `noncommFourierTransform a = 0` if and only if `a = 0`. -/
@[simp]
theorem noncommFourierTransform_eq_zero_iff {d : ℕ} {A : Type*} [CStarAlgebra A]
    {a : Fin d → A} : noncommFourierTransform a = 0 ↔ a = 0 :=
  ⟨fun h ↦ noncommFourierTransform_bijective.1 (h.trans noncommFourierTransform_zero.symm),
    by rintro rfl; exact noncommFourierTransform_zero⟩

end NoncommutativeFourierTransform

/-! ### Unconditional Proof of the Noncommutative Tao Uncertainty Conjecture -/

section NoncommutativeTaoUncertainty

/-- Post-composition by any zero-preserving map `f` cannot increase `l0Norm`. -/
theorem l0Norm_comp_le_of_map_zero {ι α β : Type*} [Fintype ι] [Zero α] [Zero β]
    (f : α → β) (hf : f 0 = 0) (v : ι → α) :
    l0Norm (fun i ↦ f (v i)) ≤ l0Norm v := by
  rw [l0Norm_eq_ncard_support, l0Norm_eq_ncard_support]
  refine Set.ncard_le_ncard (fun i hi hvi ↦ hi ?_) (Set.toFinite _); simp [hvi, hf]

/-- Any `ℂ`-linear functional `φ : A →ₗ[ℂ] ℂ` that does not vanish at some coordinate `x j₀` of
`x : Fin p → A` (`p` prime) transfers Tao's prime-order uncertainty principle from `Fin p → ℂ`
to `Fin p → A`. -/
theorem noncommutative_tao_uncertainty_of_linearMap {p : ℕ} (hp : Nat.Prime p)
    {A : Type*} [CStarAlgebra A] {x : Fin p → A} (φ : A →ₗ[ℂ] ℂ)
    (j₀ : Fin p) (hφ : φ (x j₀) ≠ 0) :
    p + 1 ≤ l0Norm x + l0Norm (noncommFourierTransform x) := by
  let h : Fin p → ℂ := fun j ↦ φ (x j)
  have hh : h ≠ 0 := fun h0 ↦ hφ (congrFun h0 j₀)
  have hl0_x : l0Norm h ≤ l0Norm x := l0Norm_comp_le_of_map_zero φ (map_zero φ) x
  have hdft_eq : discreteFourierTransform h = fun k ↦ φ (noncommFourierTransform x k) :=
    funext fun k ↦ (linearMap_noncommFourierTransform φ x k).symm
  have hl0_dft : l0Norm (discreteFourierTransform h) ≤ l0Norm (noncommFourierTransform x) := by
    rw [hdft_eq]; exact l0Norm_comp_le_of_map_zero φ (map_zero φ) (noncommFourierTransform x)
  exact (tao_uncertainty_principle hp hh).trans (Nat.add_le_add hl0_x hl0_dft)

/-- Noncommutative Tao prime-order uncertainty principle for arbitrary unital C*-algebras (without
requiring `[InvariantBasisNumber A]`): for every prime `p`, every unital C*-algebra `A`, and every
nonzero `x : Fin p → A`, `p + 1 ≤ l0Norm x + l0Norm (noncommFourierTransform x)`. -/
theorem noncommutative_tao_uncertainty_cstar {p : ℕ} (hp : Nat.Prime p)
    {A : Type*} [CStarAlgebra A] {x : Fin p → A} (hx : x ≠ 0) :
    p + 1 ≤ l0Norm x + l0Norm (noncommFourierTransform x) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  obtain ⟨φ, _, hφ_apply⟩ := exists_dual_vector (𝕜 := ℂ) (x j₀) (norm_ne_zero_iff.mpr hj₀)
  refine noncommutative_tao_uncertainty_of_linearMap hp φ.toLinearMap j₀ fun h0 ↦ hj₀ ?_
  change φ (x j₀) = 0 at h0
  rwa [hφ_apply, map_eq_zero, norm_eq_zero] at h0

/-- Noncommutative Tao prime-order uncertainty principle with the exact hypotheses posed in the
source conjecture: for every prime `p`, every unital C*-algebra `A` with the invariant basis
number property, and every nonzero `x : Fin p → A`,
`p + 1 ≤ l0Norm x + l0Norm (noncommFourierTransform x)`. -/
theorem noncommutative_tao_uncertainty {p : ℕ} (hp : Nat.Prime p)
    {A : Type*} [CStarAlgebra A] [InvariantBasisNumber A]
    {x : Fin p → A} (hx : x ≠ 0) :
    p + 1 ≤ l0Norm x + l0Norm (noncommFourierTransform x) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  obtain ⟨φ, _, hφ_apply⟩ := exists_dual_vector' (𝕜 := ℂ) (x j₀)
  refine noncommutative_tao_uncertainty_of_linearMap hp φ.toLinearMap j₀ fun h0 ↦ hj₀ ?_
  change φ (x j₀) = 0 at h0
  rwa [hφ_apply, map_eq_zero, norm_eq_zero] at h0

/-- Every single-coordinate impulse `Pi.single j₀ a₀` with `a₀ ≠ 0` in a unital C*-algebra `A`
achieves `l0Norm x = 1` and `l0Norm (noncommFourierTransform x) = d`, saturating the `p + 1`
lower bound whenever `d = p` is prime. -/
theorem noncommFourierTransform_single_saturation {d : ℕ} [NeZero d]
    {A : Type*} [CStarAlgebra A] (j₀ : Fin d) {a₀ : A} (ha₀ : a₀ ≠ 0) :
    l0Norm (Pi.single j₀ a₀) = 1 ∧
      l0Norm (noncommFourierTransform (Pi.single j₀ a₀)) = d ∧
      l0Norm (Pi.single j₀ a₀) + l0Norm (noncommFourierTransform (Pi.single j₀ a₀)) = d + 1 := by
  have hsupp₁ : Function.support (Pi.single j₀ a₀) = {j₀} := by
    ext j; by_cases hj : j = j₀ <;> simp [hj, ha₀]
  have hl₁ : l0Norm (Pi.single j₀ a₀) = 1 := by
    rw [l0Norm_eq_ncard_support, hsupp₁, Set.ncard_singleton]
  have hsqrt : (Real.sqrt d : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))).ne')
  have hdft : ∀ k : Fin d, noncommFourierTransform (Pi.single j₀ a₀) k ≠ 0 := fun k ↦ by
    rw [noncommFourierTransform_apply_eq_smul, Finset.sum_eq_single j₀]
    · simp only [Pi.single_eq_same]
      exact smul_ne_zero hsqrt (smul_ne_zero (Complex.exp_ne_zero _) ha₀)
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
  have hsupp₂ : Function.support (noncommFourierTransform (Pi.single j₀ a₀)) = Set.univ := by
    ext k; exact iff_of_true (hdft k) trivial
  have hl₂ : l0Norm (noncommFourierTransform (Pi.single j₀ a₀)) = d := by
    rw [l0Norm_eq_ncard_support, hsupp₂, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  exact ⟨hl₁, hl₂, by omega⟩

/-- Every nonzero scalar coordinate impulse `Pi.single j₀ c` on `Fin p → ℂ` (`p > 0`) saturates
`l0Norm h + l0Norm (discreteFourierTransform h) = p + 1`. -/
theorem tao_uncertainty_saturation_single {p : ℕ} [NeZero p] (j₀ : Fin p) {c : ℂ} (hc : c ≠ 0) :
    l0Norm (Pi.single j₀ c) = 1 ∧
      l0Norm (discreteFourierTransform (Pi.single j₀ c)) = p ∧
      l0Norm (Pi.single j₀ c) + l0Norm (discreteFourierTransform (Pi.single j₀ c)) = p + 1 := by
  simpa only [noncommFourierTransform_complex_eq] using
    noncommFourierTransform_single_saturation j₀ hc

end NoncommutativeTaoUncertainty

/-! ### Concrete Noncommutative `M₂(ℂ)` Witnesses at Prime Dimension -/

section MatrixTwoWitnesses

open scoped Matrix.Norms.L2Operator

private lemma matrixFinTwo_single_zero_one_ne_zero :
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) ≠ 0 := fun h0 ↦ by
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h0; simp at h01

private lemma matrixFinTwo_single_one_zero_ne_zero :
    (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ)) ≠ 0 := fun h0 ↦ by
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h0; simp at h10

private lemma matrixFinTwo_mul_ne_comm :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℂ, a * b ≠ b * a := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun hcomm ↦ ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hcomm; simp at h00

/-- Saturation of `noncommutative_tao_uncertainty` on `Matrix (Fin 2) (Fin 2) ℂ` for every prime
`p` via the nilpotent off-diagonal matrix unit `E₀₁ = Matrix.single 0 1 1`. -/
theorem matrixFinTwo_prime_saturation {p : ℕ} (hp : Nat.Prime p) :
    let j₀ : Fin p := ⟨0, hp.pos⟩
    let x : Fin p → Matrix (Fin 2) (Fin 2) ℂ :=
      Pi.single j₀ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))
    x ≠ 0 ∧
      l0Norm x = 1 ∧
      l0Norm (noncommFourierTransform x) = p ∧
      l0Norm x + l0Norm (noncommFourierTransform x) = p + 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  intro j₀ x
  have hx : x ≠ 0 := fun h0 ↦
    matrixFinTwo_single_zero_one_ne_zero (by simpa [x] using congrFun h0 j₀)
  obtain ⟨hl₁, hl₂, hsum⟩ :=
    noncommFourierTransform_single_saturation j₀ matrixFinTwo_single_zero_one_ne_zero
  exact ⟨hx, hl₁, hl₂, hsum⟩

/-- Two-point noncommuting matrix signal on `Fin 5 → Matrix (Fin 2) (Fin 2) ℂ` placing `E₀₁` at
coordinate `0` and `E₁₀` at coordinate `1`. -/
def matTwoNoncommSignal : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ :=
  (Pi.single 0 (Matrix.single 0 1 1) : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) +
    (Pi.single 1 (Matrix.single 1 0 1) : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ)

/-- Function-level definitional equation for `matTwoNoncommSignal`. -/
theorem matTwoNoncommSignal_def :
    matTwoNoncommSignal =
      (Pi.single 0 (Matrix.single 0 1 1) : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) +
        (Pi.single 1 (Matrix.single 1 0 1) : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- Pointwise evaluation formula for `matTwoNoncommSignal`. -/
@[simp, grind =]
theorem matTwoNoncommSignal_apply (j : Fin 5) :
    matTwoNoncommSignal j =
      if j = 0 then Matrix.single 0 1 1
      else if j = 1 then Matrix.single 1 0 1
      else 0 := by
  rw [matTwoNoncommSignal_def]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · rcases eq_or_ne j 1 with rfl | hj1
    · simp
    · simp [hj0, hj1]

/-- The two nonzero entries `matTwoNoncommSignal 0` and `matTwoNoncommSignal 1` do not commute. -/
theorem matTwoNoncommSignal_entries_not_commute :
    matTwoNoncommSignal 0 * matTwoNoncommSignal 1 ≠
      matTwoNoncommSignal 1 * matTwoNoncommSignal 0 := fun hcomm ↦ by
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hcomm; simp at h00

/-- `matTwoNoncommSignal` is nonzero. -/
theorem matTwoNoncommSignal_ne_zero : matTwoNoncommSignal ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) (congrFun h0 0); simp at h

/-- Joint non-vacuity and strictness witness for `noncommutative_tao_uncertainty` on
`Matrix (Fin 2) (Fin 2) ℂ` at `p = 5`, verifying `InvariantBasisNumber`, `CStarAlgebra`,
noncommutativity of entries, `l0Norm = 2`, Fourier `l0Norm = 5`, and `5 + 1 ≤ 2 + 5`. -/
theorem matTwoNoncommSignal_tao_witness :
    InvariantBasisNumber (Matrix (Fin 2) (Fin 2) ℂ) ∧
      matTwoNoncommSignal 0 * matTwoNoncommSignal 1 ≠
        matTwoNoncommSignal 1 * matTwoNoncommSignal 0 ∧
      l0Norm matTwoNoncommSignal = 2 ∧
      l0Norm (noncommFourierTransform matTwoNoncommSignal) = 5 ∧
      5 + 1 ≤ l0Norm matTwoNoncommSignal +
        l0Norm (noncommFourierTransform matTwoNoncommSignal) := by
  have hibn : InvariantBasisNumber (Matrix (Fin 2) (Fin 2) ℂ) := inferInstance
  have hsupp₁ : Function.support matTwoNoncommSignal = {0, 1} := by
    ext j; simp only [Function.mem_support, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases eq_or_ne j 0 with rfl | hj0
    · exact iff_of_true (fun h0 ↦ matrixFinTwo_single_zero_one_ne_zero (by simpa using h0))
        (Or.inl rfl)
    · rcases eq_or_ne j 1 with rfl | hj1
      · exact iff_of_true (fun h1 ↦ matrixFinTwo_single_one_zero_ne_zero (by simpa using h1))
          (Or.inr rfl)
      · simp [hj0, hj1]
  have hl₁ : l0Norm matTwoNoncommSignal = 2 := by
    rw [l0Norm_eq_ncard_support, hsupp₁, Set.ncard_pair (by decide)]
  have hsqrt : (Real.sqrt 5 : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne')
  have hdft_ne : ∀ k : Fin 5, noncommFourierTransform matTwoNoncommSignal k ≠ 0 := fun k hk0 ↦ by
    have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hk0
    rw [noncommFourierTransform_apply_eq_smul, Fin.sum_univ_five] at hentry
    simp [hsqrt] at hentry
  have hsupp₂ : Function.support (noncommFourierTransform matTwoNoncommSignal) = Set.univ := by
    ext k; exact iff_of_true (hdft_ne k) trivial
  have hl₂ : l0Norm (noncommFourierTransform matTwoNoncommSignal) = 5 := by
    rw [l0Norm_eq_ncard_support, hsupp₂, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  exact ⟨hibn, matTwoNoncommSignal_entries_not_commute, hl₁, hl₂,
    noncommutative_tao_uncertainty (by decide) matTwoNoncommSignal_ne_zero⟩

end MatrixTwoWitnesses

end Papers.arxiv_2406_08504
