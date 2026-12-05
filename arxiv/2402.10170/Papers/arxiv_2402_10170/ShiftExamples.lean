module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis Aponte, Lourival Lima, José Sanabria,
   "The property $(E_A)$ and local spectral theory", arXiv:2402.10170 (v1),
   https://arxiv.org/abs/2402.10170v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.RingTheory.Algebraic.Defs
public import Papers.arxiv_2402_10170.SpectraAndDuality

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.Analysis.Normed.Operator.ClosedRange

/-!
# Shift Operators, Direct Sums, Algebraic Operators, and Spectral Witnesses

This module formalizes under standard Lean axioms the concrete bounded linear operators and
spectral calculations on $\ell^2(\mathbb{N}, \mathbb{C})$ and infinite-dimensional complex normed
and Banach spaces studied in `arXiv:2402.10170v1`:

- **Zero and identity operators**: full spectral tables of $0$ and $I$ on infinite-dimensional
  complex normed spaces, plus infinite-dimensionality of $\ell^2(\mathbb{N}, \mathbb{C})$.
- **Unilateral shifts and duality**: `leftShift`, `rightShift`, Hilbert adjointness, the
  $\mathbb{C}$-linear isometric identification `l2StrongDualEquiv` intertwining `dualOp` with the
  opposite shift, full spectral tables, and connectedness of
  $\sigma(L) \setminus \sigma_{\mathrm{uf}}(L) = B(0, 1)$.
- **Projections and direct sums**: `tailProj` ($R \circ L$), $I \oplus S$ for injective
  quasinilpotent $S$ instantiated by `weightedRightShift`, and `shiftDirectSum` ($L \oplus R$).
- **Algebraic operators and weighted backward shift**: algebraicity from a finite-rank power,
  finiteness and empty derived set of algebraic spectra, and `harmonicLeftShift`.

## Main declarations

- `not_finiteDimensional_l2_nat`, `spectrum_zero_of_not_finiteDimensional`,
  `upperSemiBFredholmSpectrum_zero`, `upperSemiBWeylSpectrum_zero`,
  `approximatePointSpectrum_one_of_not_finiteDimensional`,
  `upperSemiFredholmSpectrum_one_of_not_finiteDimensional`
- `leftShift`, `rightShift`, `l2StrongDualEquiv`, `spectrum_leftShift`,
  `upperSemiFredholmSpectrum_leftShift`, `upperSemiWeylSpectrum_leftShift`,
  `upperSemiBrowderSpectrum_leftShift`, `upperSemiBFredholmSpectrum_leftShift`,
  `isConnected_spectrum_diff_upperSemiFredholmSpectrum_leftShift`, `spectrum_rightShift`,
  `approximatePointSpectrum_rightShift`, `upperSemiFredholmSpectrum_rightShift`
- `tailProj`, `weightedRightShift`, `shiftDirectSum`, `isAlgebraic_of_hasFiniteRange_pow`,
  `finite_spectrum_of_isAlgebraic`, `harmonicLeftShift`

## Source correspondence

- `main.tex`: Example 3.1 (lines 324--331), Example 3.2
  (lines 333--336), Example 3.6 (lines 384--388), Example 3.10 (lines 428--430), Example 3.11
  (lines 432--434), Section 4 Theorem 4.1 counterexample ingredients (lines 444--455), Example 4.3
  (lines 460--463), Example 4.6 (lines 494--496), and Example 4.11 (line 530).

## Formalization Notes

- Under the compiled definition $\rho_{\mathrm{uf}}(T) := \mathfrak{S}(T) \setminus
  \mathfrak{S}_{\mathrm{uf}}(T)$ (line 316), `leftShift` has connected $\rho_{\mathrm{uf}}(L) =
  B(0, 1)$ (`isConnected_spectrum_diff_upperSemiFredholmSpectrum_leftShift`) while failing
  properties $(bz)$ and $(E_A)$ (Theorem 4.1, lines 444--455; see
  `README.md#formalization-notes`).
-/

public section
noncomputable section

open Filter Module Polynomial Set Submodule Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProduct ComplexConjugate

namespace Papers.arxiv_2402_10170

private abbrev H2 : Type := lp (fun _ : ℕ ↦ ℂ) 2

private lemma mem_approximatePointSpectrum_of_apply_eq {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (T : X →L[ℂ] X) {μ : ℂ} {v : X} (hv : v ≠ 0) (hTv : T v = μ • v) :
    μ ∈ T.approximatePointSpectrum :=
  T.mem_approximatePointSpectrum_of_hasEigenvalue <|
    Module.End.hasEigenvalue_iff.mpr fun hbot ↦ hv <| by
      have hmem : v ∈ Module.End.eigenspace T.toLinearMap μ := Module.End.mem_eigenspace_iff.mpr hTv
      rwa [hbot, Submodule.mem_bot] at hmem

/-! ### 1. Zero and Identity Operators on Infinite-Dimensional Normed Spaces -/

section ZeroAndIdentity

private lemma linearIndependent_l2_single :
    LinearIndependent ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) := by
  rw [linearIndependent_iff]; intro l hl; ext n
  have heval := congrArg (fun f : H2 ↦ f n) hl
  simp only [Finsupp.linearCombination_apply, lp.coeFn_zero, Pi.zero_apply, Finsupp.sum] at heval
  have hsum : (∑ i ∈ l.support, (l i • lp.single (E := fun _ : ℕ ↦ ℂ) 2 i (1 : ℂ))) n = l n := by
    rw [lp.coeFn_sum, Finset.sum_apply]; simp [lp.coeFn_smul, Pi.single_apply, eq_comm]
  rwa [hsum] at heval

/-- The complex sequence space $\ell^2(\mathbb{N}, \mathbb{C})$ is infinite-dimensional. -/
theorem not_finiteDimensional_l2_nat : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  fun _ ↦ Infinite.not_finite linearIndependent_l2_single.finite

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma nontrivial_of_not_finiteDimensional (hX : ¬ FiniteDimensional ℂ X) : Nontrivial X :=
  by by_contra h; rw [not_nontrivial_iff_subsingleton] at h; exact hX inferInstance

private def smulOneEquivL {c : ℂ} (hc : c ≠ 0) : X ≃L[ℂ] X where
  toLinearEquiv :=
    { toFun := fun x ↦ c • x, invFun := fun x ↦ c⁻¹ • x
      left_inv := fun x ↦ inv_smul_smul₀ hc x, right_inv := fun x ↦ smul_inv_smul₀ hc x
      map_add' := fun x y ↦ smul_add c x y, map_smul' := fun a x ↦ smul_comm c a x }
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹
private lemma isInvertible_smul_one {c : ℂ} (hc : c ≠ 0) : (c • (1 : X →L[ℂ] X)).IsInvertible :=
  ⟨smulOneEquivL hc, ContinuousLinearMap.ext fun _ ↦ rfl⟩
private lemma isUnit_smul_one {c : ℂ} (hc : c ≠ 0) : IsUnit (c • (1 : X →L[ℂ] X)) :=
  Algebra.algebraMap_eq_smul_one (A := X →L[ℂ] X) c ▸
    (Units.mk0 c hc).isUnit.map (algebraMap ℂ (X →L[ℂ] X))
private lemma not_isUpperSemiFredholm_zero (hX : ¬ FiniteDimensional ℂ X) :
    ¬ (0 : X →L[ℂ] X).IsUpperSemiFredholm := fun h0 ↦ by
  have : FiniteDimensional ℂ (⊤ : Submodule ℂ X) :=
    (LinearMap.ker_zero : (0 : X →L[ℂ] X).ker = ⊤) ▸ h0.finite_ker
  exact hX (LinearEquiv.ofTop (⊤ : Submodule ℂ X) rfl).finiteDimensional

/-- On an infinite-dimensional complex normed space, $\sigma(0) = \{0\}$. -/
theorem spectrum_zero_of_not_finiteDimensional (hX : ¬ FiniteDimensional ℂ X) :
    spectrum ℂ (0 : X →L[ℂ] X) = {0} := by
  have : Nontrivial X := nontrivial_of_not_finiteDimensional hX
  ext μ; simp only [Set.mem_singleton_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    sub_zero]
  exact ⟨fun hnu ↦ by_contra fun hμ ↦ hnu (isUnit_smul_one hμ),
    fun h ↦ h ▸ (zero_smul ℂ (1 : X →L[ℂ] X)).symm ▸ not_isUnit_zero⟩
/-- On an infinite-dimensional complex normed space, $\sigma_{\mathrm{uf}}(0) = \{0\}$. -/
theorem upperSemiFredholmSpectrum_zero_of_not_finiteDimensional (hX : ¬ FiniteDimensional ℂ X) :
    (0 : X →L[ℂ] X).upperSemiFredholmSpectrum ℂ = {0} := by
  ext μ; simp only [mem_upperSemiFredholmSpectrum_iff, zero_sub, isUpperSemiFredholm_neg_iff,
    Set.mem_singleton_iff]
  refine ⟨fun hnot ↦ by_contra fun hμ ↦
    hnot (isInvertible_smul_one hμ).isWeyl.isFredholm.isUpperSemiFredholm, ?_⟩
  rintro rfl; simpa only [zero_smul] using not_isUpperSemiFredholm_zero hX
/-- On an infinite-dimensional complex normed space, $\sigma_{\mathrm{uw}}(0) = \{0\}$. -/
theorem upperSemiWeylSpectrum_zero_of_not_finiteDimensional (hX : ¬ FiniteDimensional ℂ X) :
    (0 : X →L[ℂ] X).upperSemiWeylSpectrum ℂ = {0} := by
  refine Subset.antisymm (fun μ hμ ↦ by_contra fun hne ↦ ?_)
    (upperSemiFredholmSpectrum_zero_of_not_finiteDimensional hX ▸
      upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum _)
  rw [mem_upperSemiWeylSpectrum_iff_smul_one_sub, sub_zero] at hμ
  exact hμ (isInvertible_smul_one (Set.mem_singleton_iff.not.mp hne)).isWeyl.isUpperSemiWeyl
/-- On an infinite-dimensional complex normed space, $\sigma_w(0) = \{0\}$. -/
theorem weylSpectrum_zero_of_not_finiteDimensional (hX : ¬ FiniteDimensional ℂ X) :
    (0 : X →L[ℂ] X).weylSpectrum ℂ = {0} := by
  refine Subset.antisymm (fun μ hμ ↦ by_contra fun hne ↦ ?_) ?_
  · rw [mem_weylSpectrum_iff_smul_one_sub, sub_zero] at hμ
    exact hμ (isInvertible_smul_one (Set.mem_singleton_iff.not.mp hne)).isWeyl
  · rw [← upperSemiWeylSpectrum_zero_of_not_finiteDimensional hX]
    intro μ hμ; rw [mem_weylSpectrum_iff]; rw [mem_upperSemiWeylSpectrum_iff] at hμ
    exact fun hW ↦ hμ hW.isUpperSemiWeyl
/-- On an infinite-dimensional complex normed space, $\sigma_a(0) = \{0\}$. -/
theorem approximatePointSpectrum_zero_of_not_finiteDimensional (hX : ¬ FiniteDimensional ℂ X) :
    (0 : X →L[ℂ] X).approximatePointSpectrum = {0} := by
  have : Nontrivial X := nontrivial_of_not_finiteDimensional hX
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  exact Subset.antisymm
    (spectrum_zero_of_not_finiteDimensional hX ▸ approximatePointSpectrum_subset_spectrum _)
    (Set.singleton_subset_iff.mpr <|
      mem_approximatePointSpectrum_of_apply_eq (0 : X →L[ℂ] X) hv (by simp))
/-- The upper semi B-Weyl spectrum of the zero operator vanishes on every complex normed space. -/
@[simp, grind =] theorem upperSemiBWeylSpectrum_zero :
    upperSemiBWeylSpectrum (0 : X →L[ℂ] X) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro μ
  rw [mem_upperSemiBWeylSpectrum_iff, not_not, sub_zero]
  by_cases hμ : μ = 0
  · subst hμ; rw [zero_smul]
    let Y := LinearMap.range (((0 : X →L[ℂ] X) : Module.End ℂ X) ^ 1)
    have hY_set : (Y : Set X) = {0} := by ext x; simp [Y, pow_one]
    have hY_sub : Subsingleton Y := ⟨fun a b ↦ Subtype.ext <| by
      have ha : (a : X) ∈ (Y : Set X) := a.2; have hb : (b : X) ∈ (Y : Set X) := b.2
      rw [hY_set] at ha hb; exact ha.trans hb.symm⟩
    have hinv : (rangePowRestrict (0 : X →L[ℂ] X) 1).IsInvertible :=
      ⟨ContinuousLinearEquiv.refl ℂ Y, ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
    exact ⟨1, hY_set ▸ isClosed_singleton, hinv.isWeyl.isUpperSemiWeyl⟩
  · exact IsUpperSemiWeyl.isUpperSemiBWeyl (isInvertible_smul_one hμ).isWeyl.isUpperSemiWeyl
/-- The upper semi B-Fredholm spectrum of the zero operator vanishes on every complex normed
space. -/
@[simp, grind =] theorem upperSemiBFredholmSpectrum_zero :
    upperSemiBFredholmSpectrum (0 : X →L[ℂ] X) = ∅ :=
  Set.eq_empty_of_subset (upperSemiBFredholmSpectrum_subset_upperSemiBWeylSpectrum _)
    upperSemiBWeylSpectrum_zero
/-- On an infinite-dimensional complex normed space, $\sigma_a(I) = \{1\}$. -/
theorem approximatePointSpectrum_one_of_not_finiteDimensional (hX : ¬ FiniteDimensional ℂ X) :
    (1 : X →L[ℂ] X).approximatePointSpectrum = {1} := by
  have : Nontrivial X := nontrivial_of_not_finiteDimensional hX
  ext μ; rw [Set.mem_singleton_iff]; refine ⟨fun hμ ↦ by_contra fun hne ↦ ?_, ?_⟩
  · refine ((notMem_approximatePointSpectrum_iff_smul_one_sub (1 : X →L[ℂ] X) μ).mpr
      ⟨‖μ - 1‖, norm_pos_iff.mpr (sub_ne_zero.mpr hne), fun x ↦ ?_⟩) hμ
    rw [sub_apply, smul_apply, one_apply_eq_self, show μ • x - x = (μ - 1) • x by
      rw [sub_smul, one_smul], norm_smul]
  · rintro rfl; obtain ⟨v, hv⟩ := exists_ne (0 : X)
    exact mem_approximatePointSpectrum_of_apply_eq (1 : X →L[ℂ] X) hv (by simp)
/-- On an infinite-dimensional complex normed space, $\sigma_{\mathrm{uf}}(I) = \{1\}$. -/
theorem upperSemiFredholmSpectrum_one_of_not_finiteDimensional (hX : ¬ FiniteDimensional ℂ X) :
    (1 : X →L[ℂ] X).upperSemiFredholmSpectrum ℂ = {1} := by
  ext μ; rw [mem_upperSemiFredholmSpectrum_iff_smul_one_sub, Set.mem_singleton_iff]
  refine ⟨fun hnot ↦ by_contra fun hne ↦ ?_, ?_⟩
  · have heq : μ • (1 : X →L[ℂ] X) - 1 = (μ - 1) • (1 : X →L[ℂ] X) := by rw [sub_smul, one_smul]
    have hW := (isInvertible_smul_one (X := X) (sub_ne_zero.mpr hne)).isWeyl
    exact hnot (heq ▸ hW.isFredholm.isUpperSemiFredholm)
  · rintro rfl; simpa only [one_smul, sub_self] using not_isUpperSemiFredholm_zero hX
end ZeroAndIdentity

/-! ### 2. Unilateral Left and Right Shifts on $\ell^2(\mathbb{N}, \mathbb{C})$ and Duality -/
section ShiftsAndDuality
private lemma two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
private lemma two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num
private lemma l2_e0_ne_zero : lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) ≠ 0 := fun h0 ↦ by
  have := congrArg (fun z : H2 ↦ z 0) h0; simp at this
private lemma norm_lp2_le_of_forall_norm_le {x y : H2} {C : ℝ} (hC : 0 ≤ C)
    (hxy : ∀ n : ℕ, ‖x n‖ ≤ C * ‖y n‖) : ‖x‖ ≤ C * ‖y‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := two_toReal_pos
  have hle : ‖x‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖(C : ℂ) • y‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum hp x, lp.norm_rpow_eq_tsum hp ((C : ℂ) • y)]
    refine ((lp.memℓp x).summable hp).tsum_le_tsum (fun n ↦ ?_)
      ((lp.memℓp ((C : ℂ) • y)).summable hp)
    rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact Real.rpow_le_rpow (norm_nonneg _) (hxy n) hp.le
  have hx_le := (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp hle
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC] at hx_le
private def mkLp2DominatedCLM (T₀ : H2 →L[ℂ] H2) (hT₀ : ∀ x : H2, ‖T₀ x‖ ≤ ‖x‖)
    (f : H2 → ℕ → ℂ) (hadd : ∀ x y n, f (x + y) n = f x n + f y n)
    (hsmul : ∀ (c : ℂ) x n, f (c • x) n = c * f x n)
    (hdom : ∀ x n, ‖f x n‖ ≤ 1 * ‖T₀ x n‖) : H2 →L[ℂ] H2 :=
  let vec (x : H2) : H2 := ⟨f x, Memℓp.mono' (lp.memℓp (T₀ x)) fun n ↦ by simpa using hdom x n⟩
  have hvec (x : H2) (n : ℕ) : vec x n = f x n := rfl
  let lin : H2 →ₗ[ℂ] H2 :=
    { toFun := vec
      map_add' := fun x y ↦ lp.ext <| funext fun n ↦ by
        rw [lp.coeFn_add, Pi.add_apply, hvec, hvec, hvec, hadd]
      map_smul' := fun c x ↦ lp.ext <| funext fun n ↦ by
        rw [lp.coeFn_smul, Pi.smul_apply, hvec, hvec, RingHom.id_apply, smul_eq_mul, hsmul] }
  lin.mkContinuous 1 fun x ↦ by
    have hle : ‖lin x‖ ≤ 1 * ‖T₀ x‖ := norm_lp2_le_of_forall_norm_le zero_le_one (hdom x)
    rw [one_mul] at hle ⊢; exact hle.trans (hT₀ x)
private def leftShiftVec (x : H2) : H2 :=
  ⟨fun n ↦ x (n + 1), memℓp_gen (((lp.memℓp x).summable two_toReal_pos).comp_injective
    Nat.succ_injective)⟩
private lemma leftShiftVec_apply (x : H2) (n : ℕ) : leftShiftVec x n = x (n + 1) := rfl
private def leftShiftLinear : H2 →ₗ[ℂ] H2 where
  toFun := leftShiftVec
  map_add' x y := lp.ext <| funext fun n ↦ by
    rw [lp.coeFn_add, Pi.add_apply, leftShiftVec_apply, leftShiftVec_apply, leftShiftVec_apply,
      lp.coeFn_add, Pi.add_apply]
  map_smul' c x := lp.ext <| funext fun n ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, leftShiftVec_apply, leftShiftVec_apply, RingHom.id_apply,
      lp.coeFn_smul, Pi.smul_apply]
private lemma norm_leftShiftLinear_le (x : H2) : ‖leftShiftLinear x‖ ≤ 1 * ‖x‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := two_toReal_pos
  have hsum := (hasSum_nat_add_iff' 1).mpr (lp.hasSum_norm hp x)
  have heq : ‖leftShiftLinear x‖ ^ (2 : ℝ≥0∞).toReal =
      ‖x‖ ^ (2 : ℝ≥0∞).toReal - ‖x 0‖ ^ (2 : ℝ≥0∞).toReal := by
    simpa [Finset.sum_range_one] using (lp.hasSum_norm hp (leftShiftLinear x)).unique hsum
  have h0 : 0 ≤ ‖x 0‖ ^ (2 : ℝ≥0∞).toReal := Real.rpow_nonneg (norm_nonneg _) _
  rw [one_mul]; exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp (by linarith)
/-- The unilateral left shift $L(x_0, x_1, x_2, \dots) = (x_1, x_2, \dots)$ on
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
def leftShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  leftShiftLinear.mkContinuous 1 norm_leftShiftLinear_le
/-- Coordinate formula defining `leftShift`. -/
theorem leftShift_def (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : leftShift x n = x (n + 1) := by rfl
/-- Coordinate action of `leftShift`: $(L x)_n = x_{n+1}$. -/
@[simp, grind =] theorem leftShift_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    leftShift x n = x (n + 1) := by rfl
private lemma norm_leftShift_le : ‖leftShift‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le leftShiftLinear zero_le_one norm_leftShiftLinear_le
private lemma norm_leftShift_apply_le (x : H2) : ‖leftShift x‖ ≤ ‖x‖ :=
  (leftShift.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) norm_leftShift_le)
private lemma norm_leftShift_pow_apply_le : ∀ (k : ℕ) (x : H2), ‖(leftShift ^ k) x‖ ≤ ‖x‖
  | 0, x => by simp
  | k + 1, x => by
      rw [pow_succ, _root_.mul_apply_eq_comp]
      exact (norm_leftShift_pow_apply_le k (leftShift x)).trans (norm_leftShift_apply_le x)
@[simp, grind =] private lemma leftShift_pow_apply :
    ∀ (k : ℕ) (x : H2) (n : ℕ), (leftShift ^ k) x n = x (n + k)
  | 0, x, n => by simp
  | k + 1, x, n => by
      rw [pow_succ, _root_.mul_apply_eq_comp, leftShift_pow_apply k (leftShift x) n,
        leftShift_apply, Nat.add_assoc]
private def rightShiftRaw (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => x n
private lemma hasSum_rightShiftRaw (x : H2) :
    HasSum (fun n : ℕ ↦ ‖rightShiftRaw x n‖ ^ (2 : ℝ≥0∞).toReal) (‖x‖ ^ (2 : ℝ≥0∞).toReal) := by
  refine (Nat.succ_injective.hasSum_iff ?_).1 (lp.hasSum_norm two_toReal_pos x)
  rintro (_ | n) h; · simp [rightShiftRaw]
  · exfalso; exact h ⟨n, rfl⟩
private def rightShiftVec (x : H2) : H2 :=
  ⟨rightShiftRaw x, memℓp_gen ⟨_, hasSum_rightShiftRaw x⟩⟩
private lemma rightShiftVec_apply (x : H2) (n : ℕ) : rightShiftVec x n = rightShiftRaw x n := rfl
private def rightShiftIsometry : H2 →ₗᵢ[ℂ] H2 where
  toFun := rightShiftVec
  map_add' x y := lp.ext <| funext fun n ↦ by
    rw [lp.coeFn_add, Pi.add_apply, rightShiftVec_apply, rightShiftVec_apply, rightShiftVec_apply]
    cases n <;> simp [rightShiftRaw]
  map_smul' c x := lp.ext <| funext fun n ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, rightShiftVec_apply, rightShiftVec_apply, RingHom.id_apply]
    cases n <;> simp [rightShiftRaw, lp.coeFn_smul, Pi.smul_apply]
  norm_map' x := (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) two_toReal_pos.ne').mp
    ((lp.hasSum_norm two_toReal_pos (rightShiftVec x)).unique (hasSum_rightShiftRaw x))
/-- The unilateral right shift $R(x_0, x_1, x_2, \dots) = (0, x_0, x_1, \dots)$ on
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
def rightShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  rightShiftIsometry.toContinuousLinearMap
/-- Coordinate formula defining `rightShift`. -/
theorem rightShift_def (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    rightShift x n = match n with | 0 => 0 | k + 1 => x k := by rfl
/-- Initial coordinate of `rightShift`: $(R x)_0 = 0$. -/
@[simp, grind =] theorem rightShift_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    rightShift x 0 = 0 := by rfl
/-- Shifted coordinate of `rightShift`: $(R x)_{n+1} = x_n$. -/
@[simp, grind =] theorem rightShift_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    rightShift x (n + 1) = x n := by rfl
/-- `rightShift` is an isometry on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
@[simp, grind =] theorem norm_rightShift_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖rightShift x‖ = ‖x‖ := rightShiftIsometry.norm_map x
private lemma norm_rightShift_le : ‖rightShift‖ ≤ 1 :=
  opNorm_le_bound rightShift zero_le_one fun x ↦ by rw [norm_rightShift_apply, one_mul]
private lemma norm_rightShift_pow_apply : ∀ (k : ℕ) (x : H2), ‖(rightShift ^ k) x‖ = ‖x‖
  | 0, x => by simp
  | k + 1, x => by
      rw [pow_succ', _root_.mul_apply_eq_comp, norm_rightShift_apply, norm_rightShift_pow_apply k x]
/-- `rightShift` is injective on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem injective_rightShift : Function.Injective rightShift := rightShiftIsometry.injective
/-- Right-inverse identity $L \circ R = I$ on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem leftShift_comp_rightShift : leftShift.comp rightShift = 1 :=
  ContinuousLinearMap.ext fun _ ↦ lp.ext <| funext fun _ ↦ by simp
/-- Pointwise right-inverse identity $L(R x) = x$ on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
@[simp, grind =] theorem leftShift_rightShift (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    leftShift (rightShift x) = x := DFunLike.congr_fun leftShift_comp_rightShift x
/-- The Hilbert-space adjoint of `leftShift` is `rightShift`. -/
@[simp, grind =] theorem adjoint_leftShift :
    ContinuousLinearMap.adjoint leftShift = rightShift := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [adjoint_inner_left]
  refine (lp.hasSum_inner x (leftShift y)).unique
    ((Nat.succ_injective.hasSum_iff ?_).2 (lp.hasSum_inner (rightShift x) y))
  rintro (_ | n) h; · simp
  · exfalso; exact h ⟨n, rfl⟩
/-- The Hilbert-space adjoint of `rightShift` is `leftShift`. -/
@[simp, grind =] theorem adjoint_rightShift :
    ContinuousLinearMap.adjoint rightShift = leftShift := by
  rw [← adjoint_leftShift, adjoint_adjoint]
private def l2ConjVec (x : H2) : H2 :=
  ⟨fun n ↦ star (x n), Memℓp.mono' (lp.memℓp x) fun _ ↦ by simp⟩
private lemma l2ConjVec_apply (x : H2) (n : ℕ) : l2ConjVec x n = star (x n) := rfl
private def l2ConjEquiv : H2 ≃ₗᵢ⋆[ℂ] H2 where
  toFun := l2ConjVec
  invFun := l2ConjVec
  left_inv x := lp.ext <| funext fun n ↦ star_star (x n)
  right_inv x := lp.ext <| funext fun n ↦ star_star (x n)
  map_add' x y := lp.ext <| funext fun n ↦ by
    rw [lp.coeFn_add, Pi.add_apply, l2ConjVec_apply, l2ConjVec_apply, l2ConjVec_apply,
      lp.coeFn_add, Pi.add_apply, star_add]
  map_smul' c x := lp.ext <| funext fun n ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, l2ConjVec_apply, l2ConjVec_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul, mul_comm, starRingEnd_apply]
  norm_map' x := by
    change ‖l2ConjVec x‖ = ‖x‖
    have hp : 0 < (2 : ℝ≥0∞).toReal := two_toReal_pos
    refine (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne').mp ?_
    rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
    congr 1; ext n; rw [l2ConjVec_apply, norm_star]
private lemma l2ConjEquiv_apply (x : H2) (n : ℕ) : l2ConjEquiv x n = star (x n) := rfl
private def l2StrongDualLinearIsometryEquiv : H2 ≃ₗᵢ[ℂ] StrongDual ℂ H2 :=
  l2ConjEquiv.trans (InnerProductSpace.toDual ℂ H2)

/-- The explicit $\mathbb{C}$-linear isometric equivalence identifying $\ell^2(\mathbb{N},
\mathbb{C})$ with its strong Banach dual via coordinatewise conjugation composed with the
Fréchet--Riesz map `InnerProductSpace.toDual`. -/
def l2StrongDualEquiv : lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  l2StrongDualLinearIsometryEquiv.toContinuousLinearEquiv

private lemma l2StrongDualEquiv_eq_inner (x y : H2) :
    l2StrongDualEquiv x y = inner ℂ (l2ConjEquiv x) y := rfl

/-- Bilinear pairing formula $(\Phi x)(y) = \sum_{n=0}^\infty x_n y_n$ defining
`l2StrongDualEquiv`. -/
theorem l2StrongDualEquiv_def (x y : lp (fun _ : ℕ ↦ ℂ) 2) :
    l2StrongDualEquiv x y = ∑' n : ℕ, x n * y n := by
  rw [l2StrongDualEquiv_eq_inner, lp.inner_eq_tsum]
  congr 1; ext n; rw [l2ConjEquiv_apply]; simp [mul_comm]
/-- Evaluation formula $(\Phi x)(y) = \sum_{n=0}^\infty x_n y_n$ for `l2StrongDualEquiv`. -/
@[simp, grind =] theorem l2StrongDualEquiv_apply (x y : lp (fun _ : ℕ ↦ ℂ) 2) :
    l2StrongDualEquiv x y = ∑' n : ℕ, x n * y n := l2StrongDualEquiv_def x y
/-- `l2StrongDualEquiv` preserves norms isometrically. -/
@[simp, grind =] theorem norm_l2StrongDualEquiv_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖l2StrongDualEquiv x‖ = ‖x‖ := l2StrongDualLinearIsometryEquiv.norm_map x
private lemma l2ConjEquiv_leftShift (x : H2) :
    l2ConjEquiv (leftShift x) = leftShift (l2ConjEquiv x) := lp.ext <| funext fun _ ↦ rfl
private lemma l2ConjEquiv_rightShift (x : H2) :
    l2ConjEquiv (rightShift x) = rightShift (l2ConjEquiv x) :=
  lp.ext <| funext fun n ↦ by
    cases n <;> simp [l2ConjEquiv_apply, rightShift_apply_zero, rightShift_apply_succ]
/-- `l2StrongDualEquiv` intertwines `dualOp leftShift` with `rightShift`. -/
theorem dualOp_leftShift_comp_l2StrongDualEquiv :
    (dualOp leftShift).comp
        (l2StrongDualEquiv : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) =
      (l2StrongDualEquiv : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).comp
        rightShift := by
  refine ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ ?_
  change dualOp leftShift (l2StrongDualEquiv x) y = l2StrongDualEquiv (rightShift x) y
  rw [dualOp_apply, l2StrongDualEquiv_eq_inner, l2StrongDualEquiv_eq_inner, ← adjoint_inner_left,
    adjoint_leftShift, l2ConjEquiv_rightShift]
/-- `l2StrongDualEquiv` intertwines `dualOp rightShift` with `leftShift`. -/
theorem dualOp_rightShift_comp_l2StrongDualEquiv :
    (dualOp rightShift).comp
        (l2StrongDualEquiv : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) =
      (l2StrongDualEquiv : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).comp
        leftShift := by
  refine ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ ?_
  change dualOp rightShift (l2StrongDualEquiv x) y = l2StrongDualEquiv (leftShift x) y
  rw [dualOp_apply, l2StrongDualEquiv_eq_inner, l2StrongDualEquiv_eq_inner, ← adjoint_inner_left,
    adjoint_rightShift, l2ConjEquiv_leftShift]
end ShiftsAndDuality

/-! ### 3. Full Spectral Tables of `leftShift` and `rightShift` -/
section ShiftSpectra
private lemma notMem_spectrum_of_one_lt_norm {T : H2 →L[ℂ] H2} (hT : ‖T‖ ≤ 1) {μ : ℂ}
    (hμ : 1 < ‖μ‖) : μ ∉ spectrum ℂ T :=
  spectrum.notMem_iff.mpr <| spectrum.mem_resolventSet_of_norm_lt_mul <|
    (mul_le_mul hT norm_id_le (norm_nonneg _) zero_le_one).trans_lt (by simpa using hμ)
private lemma isUnit_sub_smul_one_of_notMem_spectrum {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} {μ : ℂ} (hμ : μ ∉ spectrum ℂ T) :
    IsUnit (T - μ • (1 : X →L[ℂ] X)) := by
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  exact (show T - μ • (1 : X →L[ℂ] X) = -(μ • (1 : X →L[ℂ] X) - T) by abel) ▸ hμ.neg
private lemma memℓp_geom {μ : ℂ} (hμ : ‖μ‖ < 1) : Memℓp (fun n : ℕ ↦ μ ^ n) 2 := by
  refine memℓp_gen ?_
  have hr : ‖μ‖ ^ (2 : ℝ≥0∞).toReal < 1 := by
    rw [two_toReal, Real.rpow_two]; exact (sq_lt_one_iff₀ (norm_nonneg μ)).mpr hμ
  convert summable_geometric_of_lt_one (Real.rpow_nonneg (norm_nonneg μ) _) hr using 1
  ext n; rw [norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg μ), mul_comm,
    Real.rpow_mul (norm_nonneg μ), Real.rpow_natCast]
private def geomVec (μ : ℂ) (hμ : ‖μ‖ < 1) : H2 := ⟨fun n ↦ μ ^ n, memℓp_geom hμ⟩
@[simp] private lemma geomVec_apply (μ : ℂ) (hμ : ‖μ‖ < 1) (n : ℕ) :
    geomVec μ hμ n = μ ^ n := rfl
private lemma geomVec_ne_zero (μ : ℂ) (hμ : ‖μ‖ < 1) : geomVec μ hμ ≠ 0 := fun h0 ↦ by
  have heval := congrArg (fun x : H2 ↦ x 0) h0; simp at heval
private lemma leftShift_geomVec (μ : ℂ) (hμ : ‖μ‖ < 1) :
    leftShift (geomVec μ hμ) = μ • geomVec μ hμ :=
  lp.ext <| funext fun n ↦ by
    rw [leftShift_apply, lp.coeFn_smul, Pi.smul_apply, geomVec_apply, geomVec_apply, smul_eq_mul,
      pow_succ']
private lemma ker_leftShift_sub_smul_eq_span {μ : ℂ} (hμ : ‖μ‖ < 1) :
    (leftShift - μ • (1 : H2 →L[ℂ] H2)).ker = Submodule.span ℂ {geomVec μ hμ} := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rw [LinearMap.mem_ker] at hx; change (leftShift - μ • (1 : H2 →L[ℂ] H2)) x = 0 at hx
    rw [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at hx
    have hpow : ∀ n : ℕ, x n = x 0 * μ ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hn := congrArg (fun z : H2 ↦ z n) hx
        rw [leftShift_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hn
        rw [hn, ih, pow_succ]; ring
    have hxeq : x = x 0 • geomVec μ hμ := lp.ext <| funext fun n ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, geomVec_apply, smul_eq_mul, hpow n]
    exact hxeq ▸ Submodule.smul_mem _ (x 0) (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    change (leftShift - μ • (1 : H2 →L[ℂ] H2)) (geomVec μ hμ) = 0
    rw [sub_apply, smul_apply, one_apply_eq_self, leftShift_geomVec, sub_self]
private lemma surjective_leftShift_sub_smul {μ : ℂ} (hμ : ‖μ‖ < 1) :
    Function.Surjective (leftShift - μ • (1 : H2 →L[ℂ] H2)) := by
  have hnorm : ‖μ • rightShift‖ < 1 := by
    rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg μ) norm_rightShift_le).trans_lt hμ
  let u := Units.oneSub (μ • rightShift) hnorm
  refine fun y ↦ ⟨rightShift ((↑u⁻¹ : H2 →L[ℂ] H2) y), ?_⟩
  have hcomp : (leftShift - μ • (1 : H2 →L[ℂ] H2)) * rightShift = (u : H2 →L[ℂ] H2) := by
    rw [sub_mul, ContinuousLinearMap.mul_def, leftShift_comp_rightShift, smul_mul_assoc, one_mul]
    rfl
  change ((leftShift - μ • (1 : H2 →L[ℂ] H2)) * (rightShift * ↑u⁻¹)) y = y
  rw [← mul_assoc, hcomp, Units.mul_inv, one_apply_eq_self]
private lemma nullity_leftShift_sub_smul {μ : ℂ} (hμ : ‖μ‖ < 1) :
    (leftShift - μ • (1 : H2 →L[ℂ] H2)).nullity = 1 := by
  have hfin : FiniteDimensional ℂ (leftShift - μ • (1 : H2 →L[ℂ] H2)).ker := by
    rw [ker_leftShift_sub_smul_eq_span hμ]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  rw [nullity_def, ← ENat.natCast_toNat ((LinearMap.nullity_lt_top_iff _).mpr hfin).ne,
    LinearMap.toNat_nullity_eq_finrank, ker_leftShift_sub_smul_eq_span hμ,
    finrank_span_singleton (geomVec_ne_zero μ hμ), Nat.cast_one]
private lemma deficiency_leftShift_sub_smul {μ : ℂ} (hμ : ‖μ‖ < 1) :
    (leftShift - μ • (1 : H2 →L[ℂ] H2)).deficiency = 0 :=
  (deficiency_eq_zero_iff _).mpr (LinearMap.range_eq_top.mpr (surjective_leftShift_sub_smul hμ))
private lemma isFredholm_and_index_leftShift_sub_smul {μ : ℂ} (hμ : ‖μ‖ < 1) :
    (leftShift - μ • (1 : H2 →L[ℂ] H2)).IsFredholm ∧
      (leftShift - μ • (1 : H2 →L[ℂ] H2)).index = 1 ∧
      (leftShift - μ • (1 : H2 →L[ℂ] H2)).extendedIndex = 1 := by
  let A : H2 →L[ℂ] H2 := leftShift - μ • 1
  have hker := (nullity_lt_top_iff A).mp (by simp [A, nullity_leftShift_sub_smul hμ])
  have hcoker := (deficiency_lt_top_iff A).mp (by simp [A, deficiency_leftShift_sub_smul hμ])
  have hfred : A.IsFredholm := .of_finite_ker_coker A hker hcoker
  have hidx : A.index = 1 := by
    rw [index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency, ← nullity_def,
      ← deficiency_def, nullity_leftShift_sub_smul hμ, deficiency_leftShift_sub_smul hμ]; rfl
  exact ⟨hfred, hidx, (A.extendedIndex_of_isFredholm hfred).trans (by simp [hidx])⟩
private lemma not_hasFiniteAscent_leftShift_sub_smul {μ : ℂ} (hμ : ‖μ‖ < 1) :
    ¬ Module.End.HasFiniteAscent ((leftShift - μ • (1 : H2 →L[ℂ] H2)) : Module.End ℂ H2) := by
  let A : H2 →L[ℂ] H2 := leftShift - μ • 1
  intro (hasc : Module.End.HasFiniteAscent (A : Module.End ℂ H2))
  have hle := LinearMap.nullity_le_deficiency_of_hasFiniteAscent hasc
  rw [← nullity_def A, ← deficiency_def A, nullity_leftShift_sub_smul hμ,
    deficiency_leftShift_sub_smul hμ] at hle
  exact not_le_of_gt zero_lt_one hle
/-- Nullity of `leftShift`: $\alpha(L) = 1$. -/
@[simp, grind =] theorem nullity_leftShift : leftShift.nullity = 1 := by
  simpa using nullity_leftShift_sub_smul (μ := 0) (by simp)
/-- Deficiency of `leftShift`: $\beta(L) = 0$. -/
@[simp, grind =] theorem deficiency_leftShift : leftShift.deficiency = 0 := by
  simpa using deficiency_leftShift_sub_smul (μ := 0) (by simp)

private lemma adjoint_one_h2 : ContinuousLinearMap.adjoint (1 : H2 →L[ℂ] H2) = 1 :=
  ContinuousLinearMap.ext fun _ ↦ ext_inner_right ℂ fun _ ↦ by rw [adjoint_inner_left]; simp
private lemma isFredholm_and_index_rightShift_sub_smul {μ : ℂ} (hμ : ‖μ‖ < 1) :
    (rightShift - μ • (1 : H2 →L[ℂ] H2)).IsFredholm ∧
      (rightShift - μ • (1 : H2 →L[ℂ] H2)).index = -1 ∧
      (rightShift - μ • (1 : H2 →L[ℂ] H2)).extendedIndex = -1 := by
  obtain ⟨hfredL, -, hextL⟩ := isFredholm_and_index_leftShift_sub_smul (by simpa using hμ :
    ‖star μ‖ < 1)
  let B : H2 →L[ℂ] H2 := rightShift - μ • 1
  have hadj : ContinuousLinearMap.adjoint (leftShift - star μ • (1 : H2 →L[ℂ] H2)) = B := by
    dsimp [B]; rw [map_sub, adjoint_leftShift, map_smulₛₗ]
    simp only [starRingEnd_apply, star_star, adjoint_one_h2]
  have hfredR : B.IsFredholm := hadj ▸ hfredL.adjoint
  have hextR : B.extendedIndex = -1 := by
    rw [← hadj, extendedIndex_adjoint _ hfredL.isClosed_range, hextL]
  have hidxR : B.index = -1 := by
    have h : ((B.index : ℝ) : EReal) = ((-1 : ℝ) : EReal) :=
      (B.extendedIndex_of_isFredholm hfredR).symm.trans hextR
    exact_mod_cast EReal.coe_eq_coe_iff.mp h
  exact ⟨hfredR, hidxR, hextR⟩
/-- Nullity of `rightShift`: $\alpha(R) = 0$. -/
@[simp, grind =] theorem nullity_rightShift : rightShift.nullity = 0 :=
  (nullity_eq_zero_iff _).mpr (LinearMap.ker_eq_bot.mpr injective_rightShift)
/-- Deficiency of `rightShift`: $\beta(R) = 1$. -/
@[simp, grind =] theorem deficiency_rightShift : rightShift.deficiency = 1 := by
  have hcl : IsClosed (leftShift.range : Set H2) := by
    simpa using (isFredholm_and_index_leftShift_sub_smul (μ := 0) (by simp)).1.isClosed_range
  rw [← adjoint_leftShift, deficiency_adjoint_eq_nullity leftShift hcl, nullity_leftShift]
private lemma notMem_approximatePointSpectrum_rightShift_of_lt {μ : ℂ} (hμ : ‖μ‖ < 1) :
    μ ∉ rightShift.approximatePointSpectrum := by
  rw [rightShift.notMem_approximatePointSpectrum_iff μ]
  refine ⟨1 - ‖μ‖, sub_pos.mpr hμ, fun x ↦ ?_⟩
  have htri : ‖rightShift x‖ - ‖μ • x‖ ≤ ‖rightShift x - μ • x‖ := norm_sub_norm_le _ _
  rw [norm_rightShift_apply, norm_smul] at htri; linarith
private lemma norm_sub_smul_scale_lt (T : H2 →L[ℂ] H2) {μ : ℂ} (hμ : ‖μ‖ = 1) {s ε : ℝ}
    (hs : |s| < ε) : ‖(T - (((1 + s : ℝ) : ℂ) * μ) • (1 : H2 →L[ℂ] H2)) - (T - μ • 1)‖ < ε := by
  have heq : (T - (((1 + s : ℝ) : ℂ) * μ) • (1 : H2 →L[ℂ] H2)) - (T - μ • 1) =
      (-((s : ℂ) * μ)) • (1 : H2 →L[ℂ] H2) := by
    rw [sub_sub_sub_cancel_left, ← sub_smul]; congr 1; push_cast; ring
  rw [heq, norm_smul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, hμ, mul_one]
  exact (mul_le_of_le_one_right (abs_nonneg s) norm_id_le).trans_lt hs
private lemma mem_upperSemiFredholmSpectrum_sphere_of_index_jump {T : H2 →L[ℂ] H2}
    (hT_norm : ‖T‖ ≤ 1) {k : EReal} (hk : k ≠ 0)
    (h_in : ∀ z : ℂ, ‖z‖ < 1 → (T - z • (1 : H2 →L[ℂ] H2)).extendedIndex = k)
    {μ : ℂ} (hμ : μ ∈ Metric.sphere (0 : ℂ) 1) :
    μ ∈ T.upperSemiFredholmSpectrum ℂ := by
  have hnormμ : ‖μ‖ = 1 := by simpa using hμ
  rw [mem_upperSemiFredholmSpectrum_iff]; intro hUF
  obtain ⟨ε, hε, hball⟩ := hUF.exists_pos_norm_sub_lt
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let μ₁ : ℂ := ((1 + (-δ) : ℝ) : ℂ) * μ
  let μ₂ : ℂ := ((1 + δ : ℝ) : ℂ) * μ
  have hnorm₁ : ‖μ₁‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hnormμ, mul_one]; linarith
  have hnorm₂ : 1 < ‖μ₂‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hnormμ, mul_one]; linarith
  have hd₁ := norm_sub_smul_scale_lt T hnormμ (s := -δ) (ε := ε)
    (by rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_lt_ε)
  have hd₂ := norm_sub_smul_scale_lt T hnormμ (s := δ) (ε := ε)
    (by rw [abs_of_pos hδ_pos]; exact hδ_lt_ε)
  have hidx₁ : (T - μ • (1 : H2 →L[ℂ] H2)).extendedIndex = k :=
    (hball (T - μ₁ • 1) hd₁).2.2.symm.trans (h_in μ₁ hnorm₁)
  have hw := (isUnit_sub_smul_one_of_notMem_spectrum
    (notMem_spectrum_of_one_lt_norm hT_norm hnorm₂)).isWeyl
  have hidx₂ : (T - μ • (1 : H2 →L[ℂ] H2)).extendedIndex = 0 :=
    (hball (T - μ₂ • 1) hd₂).2.2.symm.trans
      (((T - μ₂ • (1 : H2 →L[ℂ] H2)).extendedIndex_of_isFredholm hw.isFredholm).trans
        (by simp [hw.index_eq_zero]))
  exact hk (hidx₁.symm.trans hidx₂)
private lemma exists_unit_near_one {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ 0 < ‖u - 1‖ ∧ ‖u - 1‖ < ε := by
  let t : ℝ := ε / 4; have ht : 0 < t := by positivity
  let d : ℂ := 1 - (t : ℂ) * Complex.I
  have hd_re : d.re = 1 := by simp [d]
  have hd_norm_ge : 1 ≤ ‖d‖ := hd_re ▸ Complex.re_le_norm d
  have hd_ne : d ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [h0] using hd_re.symm)
  let u : ℂ := (1 + (t : ℂ) * Complex.I) / d
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, show 1 + (t : ℂ) * Complex.I = conj d by simp [d], Complex.norm_conj,
      div_self (norm_ne_zero_iff.mpr hd_ne)]
  have hu_sub : ‖u - 1‖ = (2 * t) / ‖d‖ := by
    have hu_eq : u - 1 = (2 * (t : ℂ) * Complex.I) / d := by
      dsimp [u, d]; rw [div_sub_one hd_ne]; congr 1; ring
    rw [hu_eq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg ht.le, Complex.norm_I, mul_one]
  refine ⟨u, hu_norm, hu_sub ▸ div_pos (by positivity) (norm_pos_iff.mpr hd_ne), ?_⟩
  rw [hu_sub]; have hle := div_le_self (by positivity : 0 ≤ 2 * t) hd_norm_ge
  dsimp [t] at hle; linarith
private lemma sphere_zero_one_subset_derivedSet :
    Metric.sphere (0 : ℂ) 1 ⊆ derivedSet (Metric.sphere (0 : ℂ) 1) := by
  intro μ hμ; have hnormμ : ‖μ‖ = 1 := by simpa using hμ
  by_contra hnot; obtain ⟨ε, hε, hall⟩ := notMem_derivedSet_iff_exists_pos.mp hnot
  obtain ⟨u, hu1, hpos, hlt⟩ := exists_unit_near_one hε
  have hsub : ‖u * μ - μ‖ = ‖u - 1‖ := by rw [← sub_one_mul, norm_mul, hnormμ, mul_one]
  exact hall (u * μ) (hsub ▸ hpos) (hsub ▸ hlt) (by simp [hu1, hnormμ])
private lemma closedBall_zero_one_subset_derivedSet :
    Metric.closedBall (0 : ℂ) 1 ⊆ derivedSet (Metric.closedBall (0 : ℂ) 1) := by
  intro μ hμ; rw [Metric.mem_closedBall, dist_zero_right] at hμ
  by_contra hnot; obtain ⟨ε, hε, hall⟩ := notMem_derivedSet_iff_exists_pos.mp hnot
  by_cases hμ0 : μ = 0
  · subst hμ0; let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hnorm : ‖(δ : ℂ) - 0‖ = δ := by simp [Real.norm_of_nonneg hδ_pos.le]
    exact hall (δ : ℂ) (by rw [hnorm]; exact hδ_pos)
      (by rw [hnorm]; exact (min_le_left _ _).trans_lt (half_lt_self hε))
      (by simp [Real.norm_of_nonneg hδ_pos.le]; linarith [min_le_right (ε / 2) (1 / 2)])
  · obtain ⟨u, hu1, hpos, hlt⟩ := exists_unit_near_one hε
    have hsub : ‖u * μ - μ‖ = ‖u - 1‖ * ‖μ‖ := by rw [← sub_one_mul, norm_mul]
    exact hall (u * μ) (hsub ▸ mul_pos hpos (norm_pos_iff.mpr hμ0))
      (hsub ▸ (mul_le_of_le_one_right (norm_nonneg _) hμ).trans_lt hlt)
      (by simpa [hu1] using hμ)

/-- The approximate point spectrum of `leftShift` is $\overline{B}(0, 1)$. -/
theorem approximatePointSpectrum_leftShift :
    leftShift.approximatePointSpectrum = Metric.closedBall (0 : ℂ) 1 := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) ?_
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun hgt ↦ notMem_spectrum_of_one_lt_norm norm_leftShift_le hgt
      (leftShift.approximatePointSpectrum_subset_spectrum hμ)
  · rw [← closure_ball (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0)]
    refine leftShift.isClosed_approximatePointSpectrum.closure_subset_iff.mpr fun μ hμ ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hμ
    exact mem_approximatePointSpectrum_of_apply_eq leftShift (geomVec_ne_zero μ hμ)
      (leftShift_geomVec μ hμ)
/-- The spectrum of `leftShift` is the closed unit disc $\overline{B}(0, 1)$. -/
theorem spectrum_leftShift : spectrum ℂ leftShift = Metric.closedBall (0 : ℂ) 1 :=
  Subset.antisymm
    (fun μ hμ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_not_gt fun hgt ↦ notMem_spectrum_of_one_lt_norm norm_leftShift_le hgt hμ)
    (approximatePointSpectrum_leftShift ▸ leftShift.approximatePointSpectrum_subset_spectrum)

private lemma subset_sphere_of_bounds {S : Set ℂ}
    (hsub : S ⊆ spectrum ℂ rightShift ∪ spectrum ℂ leftShift)
    (hlt : ∀ μ : ℂ, ‖μ‖ < 1 → μ ∉ S) : S ⊆ Metric.sphere (0 : ℂ) 1 := fun μ hμ ↦ by
  rw [Metric.mem_sphere, dist_zero_right]
  rcases lt_trichotomy ‖μ‖ 1 with h1 | heq | hgt
  · exact absurd hμ (hlt μ h1)
  · exact heq
  · rcases hsub hμ with hr | hl
    · exact absurd hr (notMem_spectrum_of_one_lt_norm norm_rightShift_le hgt)
    · exact absurd hl (notMem_spectrum_of_one_lt_norm norm_leftShift_le hgt)

/-- The upper semi-Fredholm spectrum of `leftShift` is the unit circle $S^1$. -/
theorem upperSemiFredholmSpectrum_leftShift :
    leftShift.upperSemiFredholmSpectrum ℂ = Metric.sphere (0 : ℂ) 1 :=
  Subset.antisymm
    (subset_sphere_of_bounds
      (fun _ h ↦ Or.inr (leftShift.approximatePointSpectrum_subset_spectrum
        (upperSemiFredholmSpectrum_subset_approximatePointSpectrum leftShift h)))
      fun _ hz h ↦ h (isFredholm_and_index_leftShift_sub_smul hz).1.isUpperSemiFredholm)
    fun _ ↦ mem_upperSemiFredholmSpectrum_sphere_of_index_jump norm_leftShift_le one_ne_zero
      fun _ hz ↦ (isFredholm_and_index_leftShift_sub_smul hz).2.2
/-- The upper semi-Weyl spectrum of `leftShift` is $\overline{B}(0, 1)$. -/
theorem upperSemiWeylSpectrum_leftShift :
    leftShift.upperSemiWeylSpectrum ℂ = Metric.closedBall (0 : ℂ) 1 := by
  refine Subset.antisymm
    (approximatePointSpectrum_leftShift ▸
      upperSemiWeylSpectrum_subset_approximatePointSpectrum leftShift) fun μ hμ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hμ
  rcases lt_or_eq_of_le hμ with hlt | heq
  · rw [mem_upperSemiWeylSpectrum_iff, isUpperSemiWeyl_iff,
      (isFredholm_and_index_leftShift_sub_smul hlt).2.2]
    exact fun ⟨_, hle⟩ ↦ not_le_of_gt zero_lt_one hle
  · exact upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum leftShift <| by
      rw [upperSemiFredholmSpectrum_leftShift, Metric.mem_sphere, dist_zero_right]; exact heq
/-- The upper semi-Browder spectrum of `leftShift` is $\overline{B}(0, 1)$. -/
theorem upperSemiBrowderSpectrum_leftShift :
    upperSemiBrowderSpectrum leftShift = Metric.closedBall (0 : ℂ) 1 :=
  Subset.antisymm
    (approximatePointSpectrum_leftShift ▸
      upperSemiBrowderSpectrum_subset_approximatePointSpectrum leftShift)
    (upperSemiWeylSpectrum_leftShift ▸
      upperSemiWeylSpectrum_subset_upperSemiBrowderSpectrum leftShift)
/-- The upper semi B-Fredholm spectrum of `leftShift` is the unit circle $S^1$. -/
theorem upperSemiBFredholmSpectrum_leftShift :
    upperSemiBFredholmSpectrum leftShift = Metric.sphere (0 : ℂ) 1 :=
  Subset.antisymm
    (upperSemiFredholmSpectrum_leftShift ▸
      upperSemiBFredholmSpectrum_subset_upperSemiFredholmSpectrum leftShift)
    (sphere_zero_one_subset_derivedSet.trans
      (upperSemiFredholmSpectrum_leftShift ▸
        derivedSet_upperSemiFredholmSpectrum_subset_upperSemiBFredholmSpectrum leftShift))
/-- The upper semi B-Weyl spectrum of `leftShift` is $\overline{B}(0, 1)$. -/
theorem upperSemiBWeylSpectrum_leftShift :
    upperSemiBWeylSpectrum leftShift = Metric.closedBall (0 : ℂ) 1 :=
  Subset.antisymm
    (upperSemiWeylSpectrum_leftShift ▸
      upperSemiBWeylSpectrum_subset_upperSemiWeylSpectrum leftShift)
    (closedBall_zero_one_subset_derivedSet.trans
      (upperSemiWeylSpectrum_leftShift ▸
        derivedSet_upperSemiWeylSpectrum_subset_upperSemiBWeylSpectrum leftShift))

/-- For `leftShift`, $\sigma(L) \setminus \sigma_{\mathrm{uf}}(L)$ is the open unit disc
$B(0, 1)$. -/
theorem spectrum_leftShift_diff_upperSemiFredholmSpectrum_leftShift :
    spectrum ℂ leftShift \ leftShift.upperSemiFredholmSpectrum ℂ = Metric.ball (0 : ℂ) 1 := by
  rw [spectrum_leftShift, upperSemiFredholmSpectrum_leftShift]; ext μ
  simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_sphere, Metric.mem_ball,
    dist_zero_right]
  exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne, fun hlt ↦ ⟨hlt.le, hlt.ne⟩⟩
/-- The set $\sigma(L) \setminus \sigma_{\mathrm{uf}}(L)$ is connected in $\mathbb{C}$. -/
theorem isConnected_spectrum_diff_upperSemiFredholmSpectrum_leftShift :
    IsConnected (spectrum ℂ leftShift \ leftShift.upperSemiFredholmSpectrum ℂ) := by
  rw [spectrum_leftShift_diff_upperSemiFredholmSpectrum_leftShift]
  exact Metric.isConnected_ball zero_lt_one

/-- The spectrum of `rightShift` is the closed unit disc $\overline{B}(0, 1)$. -/
theorem spectrum_rightShift : spectrum ℂ rightShift = Metric.closedBall (0 : ℂ) 1 := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) ?_
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun hgt ↦ notMem_spectrum_of_one_lt_norm norm_rightShift_le hgt hμ
  · rw [← closure_ball (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0)]
    refine (spectrum.isClosed rightShift).closure_subset_iff.mpr fun μ hμ ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hμ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hunit
    have hbij : Function.Bijective (rightShift - μ • (1 : H2 →L[ℂ] H2)) := by
      rw [← ContinuousLinearMap.isUnit_iff_bijective]
      exact (show rightShift - μ • (1 : H2 →L[ℂ] H2) = -(μ • 1 - rightShift) by abel) ▸ hunit.neg
    have hdef0 : (rightShift - μ • (1 : H2 →L[ℂ] H2)).deficiency = 0 :=
      (deficiency_eq_zero_iff _).mpr (LinearMap.range_eq_top.mpr hbij.2)
    have hidx := (isFredholm_and_index_rightShift_sub_smul hμ).2.1
    rw [index_def, LinearMap.index_eq_toNat_nullity_sub_toNat_deficiency, ← deficiency_def,
      hdef0] at hidx; simp at hidx
/-- The upper semi-Fredholm spectrum of `rightShift` is the unit circle $S^1$. -/
theorem upperSemiFredholmSpectrum_rightShift :
    rightShift.upperSemiFredholmSpectrum ℂ = Metric.sphere (0 : ℂ) 1 :=
  Subset.antisymm
    (subset_sphere_of_bounds
      (fun _ h ↦ Or.inl (rightShift.approximatePointSpectrum_subset_spectrum
        (upperSemiFredholmSpectrum_subset_approximatePointSpectrum rightShift h)))
      fun _ hz h ↦ notMem_approximatePointSpectrum_rightShift_of_lt hz
        (upperSemiFredholmSpectrum_subset_approximatePointSpectrum rightShift h))
    fun _ ↦ mem_upperSemiFredholmSpectrum_sphere_of_index_jump norm_rightShift_le (by simp)
      fun _ hz ↦ (isFredholm_and_index_rightShift_sub_smul hz).2.2
/-- The approximate point spectrum of `rightShift` is the unit circle $S^1$. -/
theorem approximatePointSpectrum_rightShift :
    rightShift.approximatePointSpectrum = Metric.sphere (0 : ℂ) 1 :=
  Subset.antisymm
    (subset_sphere_of_bounds
      (fun _ h ↦ Or.inl (rightShift.approximatePointSpectrum_subset_spectrum h))
      fun _ hz ↦ notMem_approximatePointSpectrum_rightShift_of_lt hz)
    (upperSemiFredholmSpectrum_rightShift ▸
      upperSemiFredholmSpectrum_subset_approximatePointSpectrum rightShift)
/-- The upper semi-Weyl spectrum of `rightShift` is the unit circle $S^1$. -/
theorem upperSemiWeylSpectrum_rightShift :
    rightShift.upperSemiWeylSpectrum ℂ = Metric.sphere (0 : ℂ) 1 :=
  Subset.antisymm
    (approximatePointSpectrum_rightShift ▸
      upperSemiWeylSpectrum_subset_approximatePointSpectrum rightShift)
    (upperSemiFredholmSpectrum_rightShift ▸
      upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum rightShift)
/-- The upper semi-Browder spectrum of `rightShift` is the unit circle $S^1$. -/
theorem upperSemiBrowderSpectrum_rightShift :
    upperSemiBrowderSpectrum rightShift = Metric.sphere (0 : ℂ) 1 :=
  Subset.antisymm
    (approximatePointSpectrum_rightShift ▸
      upperSemiBrowderSpectrum_subset_approximatePointSpectrum rightShift)
    (upperSemiWeylSpectrum_rightShift ▸
      upperSemiWeylSpectrum_subset_upperSemiBrowderSpectrum rightShift)
/-- The upper semi B-Fredholm spectrum of `rightShift` is the unit circle $S^1$. -/
theorem upperSemiBFredholmSpectrum_rightShift :
    upperSemiBFredholmSpectrum rightShift = Metric.sphere (0 : ℂ) 1 :=
  Subset.antisymm
    (upperSemiFredholmSpectrum_rightShift ▸
      upperSemiBFredholmSpectrum_subset_upperSemiFredholmSpectrum rightShift)
    (sphere_zero_one_subset_derivedSet.trans
      (upperSemiFredholmSpectrum_rightShift ▸
        derivedSet_upperSemiFredholmSpectrum_subset_upperSemiBFredholmSpectrum rightShift))
/-- The upper semi B-Weyl spectrum of `rightShift` is the unit circle $S^1$. -/
theorem upperSemiBWeylSpectrum_rightShift :
    upperSemiBWeylSpectrum rightShift = Metric.sphere (0 : ℂ) 1 :=
  Subset.antisymm
    (upperSemiWeylSpectrum_rightShift ▸
      upperSemiBWeylSpectrum_subset_upperSemiWeylSpectrum rightShift)
    (upperSemiBFredholmSpectrum_rightShift ▸
      upperSemiBFredholmSpectrum_subset_upperSemiBWeylSpectrum rightShift)

end ShiftSpectra

/-! ### 4. Tail Projection $T(x_0, x_1, \dots) = (0, x_1, x_2, \dots)$ -/

section TailProjection

/-- The coordinate tail projection $T = R \circ L$ on $\ell^2(\mathbb{N}, \mathbb{C})$ sending
$(x_0, x_1, x_2, \dots)$ to $(0, x_1, x_2, \dots)$. -/
def tailProj : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := rightShift.comp leftShift
/-- Definitional expansion of `tailProj`. -/
theorem tailProj_def : tailProj = rightShift.comp leftShift := by rfl
/-- Initial coordinate of `tailProj`: $(T x)_0 = 0$. -/
@[simp, grind =] theorem tailProj_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) : tailProj x 0 = 0 := by
  rw [tailProj_def]; simp
/-- Positive-index coordinates of `tailProj`: $(T x)_{n+1} = x_{n+1}$. -/
@[simp, grind =] theorem tailProj_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    tailProj x (n + 1) = x (n + 1) := by rw [tailProj_def]; simp

private lemma isIdempotentElem_tailProj : IsIdempotentElem tailProj :=
  ContinuousLinearMap.ext fun x ↦ lp.ext <| funext fun n ↦ by
    change tailProj (tailProj x) n = tailProj x n; cases n <;> simp
private lemma adjoint_tailProj : ContinuousLinearMap.adjoint tailProj = tailProj := by
  rw [tailProj_def, adjoint_comp, adjoint_leftShift, adjoint_rightShift]

private lemma ker_tailProj_eq_span :
    tailProj.ker = Submodule.span ℂ {lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 1} := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rw [LinearMap.mem_ker] at hx; change tailProj x = 0 at hx
    have hxeq : x = x 0 • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) :=
      lp.ext <| funext fun n ↦ by
        cases n with
        | zero => simp [lp.coeFn_smul]
        | succ k =>
          have hk := congrArg (fun z : H2 ↦ z (k + 1)) hx
          simp only [tailProj_apply_succ, lp.coeFn_zero, Pi.zero_apply] at hk
          simp [lp.coeFn_smul, hk]
    exact hxeq ▸ Submodule.smul_mem _ (x 0) (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact lp.ext <| funext fun n ↦ by cases n <;> simp
private lemma isClosed_range_tailProj : IsClosed (tailProj.range : Set H2) := by
  have heq : tailProj.range = ((1 : H2 →L[ℂ] H2) - tailProj).ker := by
    ext y; rw [LinearMap.mem_range, LinearMap.mem_ker]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hy ↦ ⟨y, ?_⟩⟩
    · subst hx; change ((1 : H2 →L[ℂ] H2) - tailProj) (tailProj x) = 0
      rw [sub_apply, one_apply_eq_self, ← _root_.mul_apply_eq_comp, isIdempotentElem_tailProj.eq,
        sub_self]
    · change ((1 : H2 →L[ℂ] H2) - tailProj) y = 0 at hy
      rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hy; exact hy.symm
  rw [heq]; exact ((1 : H2 →L[ℂ] H2) - tailProj).isClosed_ker
/-- Nullity of `tailProj`: $\alpha(T) = 1$. -/
@[simp, grind =] theorem nullity_tailProj : tailProj.nullity = 1 := by
  have hfin : FiniteDimensional ℂ tailProj.ker := by
    rw [ker_tailProj_eq_span]; exact FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  rw [nullity_def, ← ENat.natCast_toNat ((LinearMap.nullity_lt_top_iff _).mpr hfin).ne,
    LinearMap.toNat_nullity_eq_finrank, ker_tailProj_eq_span, finrank_span_singleton l2_e0_ne_zero,
    Nat.cast_one]
/-- Deficiency of `tailProj`: $\beta(T) = 1$. -/
@[simp, grind =] theorem deficiency_tailProj : tailProj.deficiency = 1 := by
  rw [← nullity_adjoint_eq_deficiency tailProj isClosed_range_tailProj, adjoint_tailProj,
    nullity_tailProj]
/-- Approximate point spectrum of `tailProj`: $\sigma_a(T) = \{0, 1\}$. -/
theorem approximatePointSpectrum_tailProj : tailProj.approximatePointSpectrum = {0, 1} := by
  refine Subset.antisymm
    ((tailProj.approximatePointSpectrum_subset_spectrum).trans
      (isIdempotentElem_tailProj.spectrum_subset ℂ)) ?_
  rintro μ (rfl | rfl)
  · exact mem_approximatePointSpectrum_of_apply_eq tailProj l2_e0_ne_zero
      (lp.ext <| funext fun n ↦ by cases n <;> simp)
  · have he1 : lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg (fun z : H2 ↦ z 1) h0; simp at this
    exact mem_approximatePointSpectrum_of_apply_eq tailProj he1
      (lp.ext <| funext fun n ↦ by cases n <;> simp)
private lemma isUpperSemiWeyl_tailProj : tailProj.IsUpperSemiWeyl := by
  have hfin := (nullity_lt_top_iff tailProj).mp (by simp)
  exact (tailProj.isUpperSemiWeyl_iff_nullity_le_deficiency).mpr
    ⟨.of_isClosed_range_of_finite_ker tailProj isClosed_range_tailProj hfin,
      by rw [nullity_tailProj, deficiency_tailProj]⟩
/-- Upper semi-Fredholm spectrum of `tailProj`: $\sigma_{\mathrm{uf}}(T) = \{1\}$. -/
theorem upperSemiFredholmSpectrum_tailProj : tailProj.upperSemiFredholmSpectrum ℂ = {1} := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) ?_
  · rcases approximatePointSpectrum_tailProj ▸
        upperSemiFredholmSpectrum_subset_approximatePointSpectrum tailProj hμ with rfl | h1
    · exfalso; rw [mem_upperSemiFredholmSpectrum_iff, zero_smul, sub_zero] at hμ
      exact hμ isUpperSemiWeyl_tailProj.isUpperSemiFredholm
    · exact h1
  · rw [Set.singleton_subset_iff, mem_upperSemiFredholmSpectrum_iff_smul_one_sub, one_smul]
    intro hUF
    have hmem_ker (x : H2) : rightShift x ∈ ((1 : H2 →L[ℂ] H2) - tailProj).ker := by
      rw [LinearMap.mem_ker]; change ((1 : H2 →L[ℂ] H2) - tailProj) (rightShift x) = 0
      rw [sub_apply, one_apply_eq_self, tailProj_def, ContinuousLinearMap.comp_apply,
        leftShift_rightShift, sub_self]
    let ι : H2 →ₗ[ℂ] ((1 : H2 →L[ℂ] H2) - tailProj).ker :=
      (rightShift : H2 →ₗ[ℂ] H2).codRestrict _ hmem_ker
    have : FiniteDimensional ℂ ((1 : H2 →L[ℂ] H2) - tailProj).ker := hUF.finite_ker
    exact not_finiteDimensional_l2_nat
      (FiniteDimensional.of_injective ι fun _ _ hxy ↦
        injective_rightShift (congrArg Subtype.val hxy))
/-- Upper semi-Weyl spectrum of `tailProj`: $\sigma_{\mathrm{uw}}(T) = \{1\}$. -/
theorem upperSemiWeylSpectrum_tailProj : tailProj.upperSemiWeylSpectrum ℂ = {1} := by
  refine Subset.antisymm (fun μ hμ ↦ ?_)
    (upperSemiFredholmSpectrum_tailProj ▸
      upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum tailProj)
  rcases approximatePointSpectrum_tailProj ▸
      upperSemiWeylSpectrum_subset_approximatePointSpectrum tailProj hμ with rfl | h1
  · exfalso; rw [mem_upperSemiWeylSpectrum_iff, zero_smul, sub_zero] at hμ
    exact hμ isUpperSemiWeyl_tailProj
  · exact h1
end TailProjection

/-! ### 5. Direct-Sum Helpers, $I \oplus S$ for Injective Quasinilpotent $S$, and $L \oplus R$ -/
section DirectSumNormed
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
private lemma smul_one_sub_prodMap (A : E →L[ℂ] E) (B : F →L[ℂ] F) (μ : ℂ) :
    μ • (1 : (E × F) →L[ℂ] (E × F)) - A.prodMap B =
      (μ • (1 : E →L[ℂ] E) - A).prodMap (μ • (1 : F →L[ℂ] F) - B) :=
  ContinuousLinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)
private lemma prodMap_sub_smul_one (A : E →L[ℂ] E) (B : F →L[ℂ] F) (μ : ℂ) :
    A.prodMap B - μ • (1 : (E × F) →L[ℂ] (E × F)) =
      (A - μ • (1 : E →L[ℂ] E)).prodMap (B - μ • (1 : F →L[ℂ] F)) :=
  ContinuousLinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)
private lemma isClosed_range_prodMap_iff (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    IsClosed ((A.prodMap B).range : Set (E × F)) ↔
      IsClosed (A.range : Set E) ∧ IsClosed (B.range : Set F) := by
  have hcoe : ((A.prodMap B).range : Set (E × F)) = (A.range : Set E) ×ˢ (B.range : Set F) := by
    ext ⟨x, y⟩; simp [coe_prodMap, LinearMap.range_prodMap]
  rw [hcoe]; refine ⟨fun hcl ↦ ⟨?_, ?_⟩, fun ⟨hA, hB⟩ ↦ hA.prod hB⟩
  · have hpre : (A.range : Set E) =
        (fun x : E ↦ (x, (0 : F))) ⁻¹' ((A.range : Set E) ×ˢ (B.range : Set F)) := by
      ext x; simp [zero_mem]
    exact hpre ▸ hcl.preimage (continuous_id.prodMk continuous_const)
  · have hpre : (B.range : Set F) =
        (fun y : F ↦ ((0 : E), y)) ⁻¹' ((A.range : Set E) ×ˢ (B.range : Set F)) := by
      ext y; simp [zero_mem]
    exact hpre ▸ hcl.preimage (continuous_const.prodMk continuous_id)
private lemma injective_prodMap_iff (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    Function.Injective (A.prodMap B) ↔ Function.Injective A ∧ Function.Injective B :=
  ⟨fun h ↦
    ⟨fun x₁ x₂ hx ↦ (Prod.mk.inj (h (a₁ := (x₁, 0)) (a₂ := (x₂, 0)) (Prod.ext hx rfl))).1,
     fun y₁ y₂ hy ↦ (Prod.mk.inj (h (a₁ := (0, y₁)) (a₂ := (0, y₂)) (Prod.ext rfl hy))).2⟩,
   fun ⟨hA, hB⟩ ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (hA (Prod.mk.inj h).1) (hB (Prod.mk.inj h).2)⟩
private lemma finiteDimensional_ker_prodMap_iff (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    FiniteDimensional ℂ (A.prodMap B).ker ↔
      FiniteDimensional ℂ A.ker ∧ FiniteDimensional ℂ B.ker := by
  rw [coe_prodMap, LinearMap.ker_prodMap]
  refine ⟨fun _ ↦ ?_, fun ⟨_, _⟩ ↦ (Submodule.prodEquiv A.ker B.ker).symm.finiteDimensional⟩
  have : FiniteDimensional ℂ (A.ker × B.ker) := (Submodule.prodEquiv A.ker B.ker).finiteDimensional
  exact ⟨Module.Finite.of_surjective (LinearMap.fst ℂ A.ker B.ker) LinearMap.fst_surjective,
    Module.Finite.of_surjective (LinearMap.snd ℂ A.ker B.ker) LinearMap.snd_surjective⟩
end DirectSumNormed

section DirectSumBanach
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
private lemma isUpperSemiFredholm_prodMap_iff (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    (A.prodMap B).IsUpperSemiFredholm ↔ A.IsUpperSemiFredholm ∧ B.IsUpperSemiFredholm := by
  rw [isUpperSemiFredholm_iff_isClosed_range_and_finite_ker,
    isUpperSemiFredholm_iff_isClosed_range_and_finite_ker,
    isUpperSemiFredholm_iff_isClosed_range_and_finite_ker,
    isClosed_range_prodMap_iff, finiteDimensional_ker_prodMap_iff]; tauto
private lemma approximatePointSpectrum_prodMap (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    (A.prodMap B).approximatePointSpectrum =
      A.approximatePointSpectrum ∪ B.approximatePointSpectrum := by
  ext μ; rw [Set.mem_union, ← not_iff_not, not_or,
    notMem_approximatePointSpectrum_iff_injective_and_isClosed_range,
    notMem_approximatePointSpectrum_iff_injective_and_isClosed_range,
    notMem_approximatePointSpectrum_iff_injective_and_isClosed_range,
    smul_one_sub_prodMap, injective_prodMap_iff, isClosed_range_prodMap_iff]; tauto
private lemma upperSemiFredholmSpectrum_prodMap (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    (A.prodMap B).upperSemiFredholmSpectrum ℂ =
      A.upperSemiFredholmSpectrum ℂ ∪ B.upperSemiFredholmSpectrum ℂ := by
  ext μ; rw [Set.mem_union, mem_upperSemiFredholmSpectrum_iff_smul_one_sub,
    mem_upperSemiFredholmSpectrum_iff_smul_one_sub, mem_upperSemiFredholmSpectrum_iff_smul_one_sub,
    smul_one_sub_prodMap, isUpperSemiFredholm_prodMap_iff]; tauto
end DirectSumBanach

section QuasinilpotentDirectSum
/-- Every injective operator on $\ell^2(\mathbb{N}, \mathbb{C})$ is non-nilpotent:
$S^n \neq 0$ for all $n \in \mathbb{N}$. -/
theorem pow_ne_zero_of_injective
    {S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hS_inj : Function.Injective S)
    (n : ℕ) : S ^ n ≠ 0 := by
  have hinj_pow : Function.Injective (S ^ n) := by
    induction n with
    | zero => exact Function.injective_id
    | succ k ih => exact fun x y hxy ↦ ih (hS_inj (by simpa [pow_succ'] using hxy))
  exact fun h0 ↦ l2_e0_ne_zero (hinj_pow (by simp [h0]))
private lemma frontier_singleton_zero_complex : frontier ({0} : Set ℂ) = {0} := by
  rw [frontier, isClosed_singleton.closure_eq, interior_singleton, Set.sdiff_empty]
private lemma approximatePointSpectrum_of_spectrum_eq_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] {S : X →L[ℂ] X} (hS_spec : spectrum ℂ S = {0}) :
    S.approximatePointSpectrum = {0} :=
  Subset.antisymm (hS_spec ▸ S.approximatePointSpectrum_subset_spectrum) <| by
    rw [← frontier_singleton_zero_complex, ← hS_spec]
    exact S.frontier_spectrum_subset_approximatePointSpectrum
private lemma upperSemiFredholmSpectrum_of_injective_quasinilpotent {S : H2 →L[ℂ] H2}
    (hS_inj : Function.Injective S) (hS_spec : spectrum ℂ S = {0}) :
    S.upperSemiFredholmSpectrum ℂ = {0} := by
  have hap := approximatePointSpectrum_of_spectrum_eq_zero hS_spec
  refine Subset.antisymm (hap ▸ upperSemiFredholmSpectrum_subset_approximatePointSpectrum S) ?_
  rw [Set.singleton_subset_iff, mem_upperSemiFredholmSpectrum_iff, zero_smul, sub_zero]
  exact fun hUF ↦ (notMem_approximatePointSpectrum_iff_injective_and_isClosed_range_sub S 0).mpr
    ⟨by simpa using hS_inj, by simpa using hUF.isClosed_range⟩ (by simp [hap])
/-- For quasinilpotent $S$ on $\ell^2(\mathbb{N}, \mathbb{C})$,
$\sigma_a(I \oplus S) = \{0, 1\}$. -/
theorem approximatePointSpectrum_one_prodMap_of_injective_quasinilpotent
    {S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hS_spec : spectrum ℂ S = {0}) :
    ((1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).prodMap S).approximatePointSpectrum =
      {0, 1} := by
  rw [approximatePointSpectrum_prodMap,
    approximatePointSpectrum_one_of_not_finiteDimensional not_finiteDimensional_l2_nat,
    approximatePointSpectrum_of_spectrum_eq_zero hS_spec, Set.pair_comm]; rfl
/-- For injective quasinilpotent $S$ on $\ell^2(\mathbb{N}, \mathbb{C})$,
$\sigma_{\mathrm{uf}}(I \oplus S) = \{0, 1\}$. -/
theorem upperSemiFredholmSpectrum_one_prodMap_of_injective_quasinilpotent
    {S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hS_inj : Function.Injective S)
    (hS_spec : spectrum ℂ S = {0}) :
    ((1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).prodMap
      S).upperSemiFredholmSpectrum ℂ = {0, 1} := by
  rw [upperSemiFredholmSpectrum_prodMap,
    upperSemiFredholmSpectrum_one_of_not_finiteDimensional not_finiteDimensional_l2_nat,
    upperSemiFredholmSpectrum_of_injective_quasinilpotent hS_inj hS_spec, Set.pair_comm]; rfl
/-- For injective quasinilpotent $S$ on $\ell^2(\mathbb{N}, \mathbb{C})$,
$\sigma_{\mathrm{uw}}(I \oplus S) = \{0, 1\}$. -/
theorem upperSemiWeylSpectrum_one_prodMap_of_injective_quasinilpotent
    {S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hS_inj : Function.Injective S)
    (hS_spec : spectrum ℂ S = {0}) :
    ((1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).prodMap S).upperSemiWeylSpectrum ℂ =
      {0, 1} :=
  Subset.antisymm
    (approximatePointSpectrum_one_prodMap_of_injective_quasinilpotent hS_spec ▸
      upperSemiWeylSpectrum_subset_approximatePointSpectrum _)
    (upperSemiFredholmSpectrum_one_prodMap_of_injective_quasinilpotent hS_inj hS_spec ▸
      upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum _)
private lemma notMem_upperSemiBWeylSpectrum_one_of_quasinilpotent {S : H2 →L[ℂ] H2}
    (hS_spec : spectrum ℂ S = {0}) :
    (1 : ℂ) ∉ upperSemiBWeylSpectrum ((1 : H2 →L[ℂ] H2).prodMap S) := by
  let T : (H2 × H2) →L[ℂ] (H2 × H2) := (1 : H2 →L[ℂ] H2).prodMap S
  let A : (H2 × H2) →L[ℂ] (H2 × H2) := (1 : ℂ) • (1 : (H2 × H2) →L[ℂ] (H2 × H2)) - T
  rw [mem_upperSemiBWeylSpectrum_iff, not_not]
  have h1S_unit : IsUnit ((1 : H2 →L[ℂ] H2) - S) := by
    have hnot : (1 : ℂ) ∉ spectrum ℂ S := by simp [hS_spec]
    simpa [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] using hnot
  have h1S_surj := (ContinuousLinearMap.isUnit_iff_bijective.mp h1S_unit).2
  have hA_eq : A = (0 : H2 →L[ℂ] H2).prodMap ((1 : H2 →L[ℂ] H2) - S) :=
    ContinuousLinearMap.ext fun _ ↦ Prod.ext (by simp [A, T]) (by simp [A, T])
  let Y := LinearMap.range ((A : Module.End ℂ (H2 × H2)) ^ 1)
  have hY_mem (p : H2 × H2) : p ∈ Y ↔ p.1 = 0 := by
    change p ∈ LinearMap.range ((A : Module.End ℂ (H2 × H2)) ^ 1) ↔ p.1 = 0
    rw [pow_one, hA_eq, coe_prodMap, LinearMap.range_prodMap, Submodule.mem_prod,
      toLinearMap_zero, LinearMap.range_zero, Submodule.mem_bot,
      LinearMap.range_eq_top.mpr h1S_surj]; simp
  have hY_set : (Y : Set (H2 × H2)) = ({0} : Set H2) ×ˢ (Set.univ : Set H2) := by
    ext ⟨x, y⟩; simp [hY_mem]
  let eY : Y ≃L[ℂ] H2 :=
    { toLinearEquiv :=
        { toFun := fun u ↦ u.1.2, invFun := fun z ↦ ⟨(0, z), (hY_mem (0, z)).mpr rfl⟩
          left_inv := fun u ↦ Subtype.ext <| Prod.ext ((hY_mem u.1).mp u.2).symm rfl
          right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  have hconj : rangePowRestrict A 1 =
      (eY.symm : H2 →L[ℂ] Y).comp (((1 : H2 →L[ℂ] H2) - S).comp (eY : Y →L[ℂ] H2)) :=
    ContinuousLinearMap.ext fun u ↦ Subtype.ext <| Prod.ext
      ((hY_mem (rangePowRestrict A 1 u).1).mp (rangePowRestrict A 1 u).2)
      (by let p : H2 × H2 := u.1; change (A p).2 = ((1 : H2 →L[ℂ] H2) - S) p.2; rw [hA_eq]; rfl)
  exact ⟨1, hY_set ▸ (isClosed_singleton.prod isClosed_univ), hconj ▸
    (h1S_unit.isWeyl.isUpperSemiWeyl.comp_equiv eY).equiv_comp eY.symm⟩
/-- For injective quasinilpotent $S$ on $\ell^2(\mathbb{N}, \mathbb{C})$,
$\sigma_{\mathrm{ubf}}(I \oplus S) = \{0\}$. -/
theorem upperSemiBFredholmSpectrum_one_prodMap_of_injective_quasinilpotent
    {S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hS_inj : Function.Injective S)
    (hS_spec : spectrum ℂ S = {0}) :
    upperSemiBFredholmSpectrum
        ((1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).prodMap S) = {0} := by
  let T : (H2 × H2) →L[ℂ] (H2 × H2) := (1 : H2 →L[ℂ] H2).prodMap S
  refine Subset.antisymm (fun μ hμ ↦ ?_) ?_
  · rcases upperSemiFredholmSpectrum_one_prodMap_of_injective_quasinilpotent hS_inj hS_spec ▸
        upperSemiBFredholmSpectrum_subset_upperSemiFredholmSpectrum T hμ with h0 | rfl
    · exact h0
    · exfalso; exact notMem_upperSemiBWeylSpectrum_one_of_quasinilpotent hS_spec
        (upperSemiBFredholmSpectrum_subset_upperSemiBWeylSpectrum T hμ)
  · rw [Set.singleton_subset_iff, mem_upperSemiBFredholmSpectrum_iff]; intro hBF
    have hinj : Function.Injective ((0 : ℂ) • (1 : (H2 × H2) →L[ℂ] (H2 × H2)) - T) := by
      rw [smul_one_sub_prodMap, injective_prodMap_iff, zero_smul, zero_sub, zero_sub]
      exact ⟨fun _ _ h ↦ neg_inj.mp h, fun _ _ h ↦ hS_inj (neg_inj.mp h)⟩
    have hnull : ((0 : ℂ) • (1 : (H2 × H2) →L[ℂ] (H2 × H2)) - T).nullity < ⊤ := by
      rw [(nullity_eq_zero_iff _).mpr (LinearMap.ker_eq_bot.mpr hinj)]; exact ENat.natCast_lt_top 0
    have h0_mem : (0 : ℂ) ∈ T.upperSemiFredholmSpectrum ℂ := by
      rw [upperSemiFredholmSpectrum_one_prodMap_of_injective_quasinilpotent hS_inj hS_spec]; simp
    exact (mem_upperSemiFredholmSpectrum_iff_smul_one_sub T 0).mp h0_mem
      (hBF.isUpperSemiFredholm_of_nullity_lt_top hnull)
/-- For injective quasinilpotent $S$ on $\ell^2(\mathbb{N}, \mathbb{C})$,
$\sigma_{\mathrm{ubw}}(I \oplus S) = \{0\}$. -/
theorem upperSemiBWeylSpectrum_one_prodMap_of_injective_quasinilpotent
    {S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2} (hS_inj : Function.Injective S)
    (hS_spec : spectrum ℂ S = {0}) :
    upperSemiBWeylSpectrum
        ((1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).prodMap S) = {0} := by
  refine Subset.antisymm (fun μ hμ ↦ ?_)
    (upperSemiBFredholmSpectrum_one_prodMap_of_injective_quasinilpotent hS_inj hS_spec ▸
      upperSemiBFredholmSpectrum_subset_upperSemiBWeylSpectrum _)
  rcases upperSemiWeylSpectrum_one_prodMap_of_injective_quasinilpotent hS_inj hS_spec ▸
      upperSemiBWeylSpectrum_subset_upperSemiWeylSpectrum _ hμ with h0 | rfl
  · exact h0
  · exfalso; exact notMem_upperSemiBWeylSpectrum_one_of_quasinilpotent hS_spec hμ
private lemma spectrum_eq_singleton_zero_of_norm_pow_le_inv_factorial {T : H2 →L[ℂ] H2}
    (h0 : (0 : ℂ) ∈ spectrum ℂ T) (hpow : ∀ k : ℕ, ‖T ^ k‖ ≤ (k.factorial : ℝ)⁻¹) :
    spectrum ℂ T = {0} := by
  refine Subset.antisymm (fun μ hμ ↦ by_contra fun hne ↦ ?_) (Set.singleton_subset_iff.mpr h0)
  have hne0 : μ ≠ 0 := Set.mem_singleton_iff.not.mp hne
  have hbound (k : ℕ) : 1 ≤ ‖μ⁻¹‖ ^ k / (k.factorial : ℝ) := by
    have hle := spectrum.norm_le_norm_mul_of_mem (spectrum.pow_mem_pow T k hμ)
    have hnormTk : ‖μ ^ k‖ ≤ (k.factorial : ℝ)⁻¹ :=
      hle.trans ((mul_le_mul (hpow k) norm_id_le (norm_nonneg _)
        (by positivity)).trans_eq (mul_one _))
    rw [norm_pow] at hnormTk
    have h1 : (1 : ℝ) = ‖μ‖ ^ k * ‖μ⁻¹‖ ^ k := by
      rw [← mul_pow, ← norm_mul, mul_inv_cancel₀ hne0, norm_one, one_pow]
    rw [h1, div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right hnormTk (by positivity)
  linarith [ge_of_tendsto (Real.summable_pow_div_factorial ‖μ⁻¹‖).tendsto_atTop_zero
    (Eventually.of_forall hbound)]
private def weightedRightShiftRaw (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => ((n + 1 : ℕ) : ℂ)⁻¹ * x n
/-- The injective quasinilpotent weighted right shift
$W(x_0, x_1, x_2, \dots) = (0, x_0, x_1 / 2, x_2 / 3, \dots)$ on
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
def weightedRightShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  mkLp2DominatedCLM rightShift (fun x ↦ (norm_rightShift_apply x).le)
    (fun x ↦ weightedRightShiftRaw x)
    (fun x y k ↦ by cases k <;> simp [weightedRightShiftRaw, mul_add])
    (fun c x k ↦ by cases k <;> simp [weightedRightShiftRaw, lp.coeFn_smul, mul_left_comm])
    fun x k ↦ by
      cases k with
      | zero => simp [weightedRightShiftRaw]
      | succ n =>
        simp only [weightedRightShiftRaw, rightShift_apply_succ, norm_mul, norm_inv,
          Complex.norm_natCast, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n))
/-- Coordinate formula defining `weightedRightShift`. -/
theorem weightedRightShift_def (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    weightedRightShift x k = match k with | 0 => 0 | n + 1 => ((n + 1 : ℕ) : ℂ)⁻¹ * x n := by rfl
/-- Initial coordinate of `weightedRightShift`: $(W x)_0 = 0$. -/
@[simp, grind =] theorem weightedRightShift_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    weightedRightShift x 0 = 0 := by rfl
/-- Shifted coordinate of `weightedRightShift`: $(W x)_{n+1} = (n + 1)^{-1} x_n$. -/
@[simp, grind =] theorem weightedRightShift_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    weightedRightShift x (n + 1) = ((n + 1 : ℕ) : ℂ)⁻¹ * x n := by rfl
/-- `weightedRightShift` is injective on $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem injective_weightedRightShift : Function.Injective weightedRightShift := fun x y hxy ↦
  lp.ext <| funext fun n ↦ mul_left_cancel₀
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
    (by simpa only [weightedRightShift_apply_succ] using congrArg (fun z : H2 ↦ z (n + 1)) hxy)
private lemma rightShift_pow_eq_zero_of_lt :
    ∀ (j m : ℕ) (x : H2), m < j → ((rightShift ^ j) x) m = 0
  | 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | j + 1, 0, _, _ => by rw [pow_succ', _root_.mul_apply_eq_comp, rightShift_apply_zero]
  | j + 1, m + 1, x, hm => by
      rw [pow_succ', _root_.mul_apply_eq_comp, rightShift_apply_succ]
      exact rightShift_pow_eq_zero_of_lt j m x (Nat.lt_of_succ_lt_succ hm)
private lemma norm_weightedRightShift_pow_coord :
    ∀ (k : ℕ) (x : H2) (n : ℕ),
      ‖((weightedRightShift ^ k) x) n‖ ≤ (k.factorial : ℝ)⁻¹ * ‖((rightShift ^ k) x) n‖
  | 0, x, n => by simp
  | k + 1, x, 0 => by simp [pow_succ', _root_.mul_apply_eq_comp]
  | k + 1, x, n + 1 => by
      rw [pow_succ', _root_.mul_apply_eq_comp, weightedRightShift_apply_succ,
        pow_succ', _root_.mul_apply_eq_comp, rightShift_apply_succ, norm_mul, norm_inv,
        Complex.norm_natCast]
      by_cases hnk : n < k
      · have hr := rightShift_pow_eq_zero_of_lt k n x hnk
        have hw : ‖((weightedRightShift ^ k) x) n‖ = 0 := le_antisymm
          (by simpa [hr] using norm_weightedRightShift_pow_coord k x n) (norm_nonneg _)
        rw [hw, hr, norm_zero, mul_zero, mul_zero]
      · have hkn : (k + 1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (not_lt.mp hnk)
        calc ((n + 1 : ℕ) : ℝ)⁻¹ * ‖((weightedRightShift ^ k) x) n‖
            ≤ (k + 1 : ℝ)⁻¹ * ((k.factorial : ℝ)⁻¹ * ‖((rightShift ^ k) x) n‖) :=
              mul_le_mul (inv_anti₀ (by positivity) hkn)
                (norm_weightedRightShift_pow_coord k x n) (norm_nonneg _) (by positivity)
          _ = ((k + 1).factorial : ℝ)⁻¹ * ‖((rightShift ^ k) x) n‖ := by
              rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc]; push_cast; rfl
private lemma norm_weightedRightShift_pow_le (k : ℕ) :
    ‖weightedRightShift ^ k‖ ≤ (k.factorial : ℝ)⁻¹ :=
  opNorm_le_bound _ (by positivity) fun x ↦ by
    simpa only [norm_rightShift_pow_apply] using
      norm_lp2_le_of_forall_norm_le (by positivity) (norm_weightedRightShift_pow_coord k x)
/-- `weightedRightShift` is quasinilpotent: $\sigma(W) = \{0\}$. -/
theorem spectrum_weightedRightShift : spectrum ℂ weightedRightShift = {0} := by
  refine spectrum_eq_singleton_zero_of_norm_pow_le_inv_factorial ?_ norm_weightedRightShift_pow_le
  rw [spectrum.zero_mem_iff]; intro hunit
  obtain ⟨x, hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).2 (lp.single 2 0 1)
  have h0 := congrArg (fun z : H2 ↦ z 0) hx; simp at h0
/-- `weightedRightShift` is not nilpotent: $W^n \neq 0$ for all $n \in \mathbb{N}$. -/
theorem weightedRightShift_pow_ne_zero (n : ℕ) : weightedRightShift ^ n ≠ 0 :=
  pow_ne_zero_of_injective injective_weightedRightShift n
end QuasinilpotentDirectSum

section ShiftDirectSum
/-- The direct sum $L \oplus R$ of the unilateral left and right shifts on
$\ell^2(\mathbb{N}, \mathbb{C}) \times \ell^2(\mathbb{N}, \mathbb{C})$. -/
def shiftDirectSum :
    (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
      (lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) := leftShift.prodMap rightShift
/-- Definitional expansion of `shiftDirectSum`. -/
theorem shiftDirectSum_def : shiftDirectSum = leftShift.prodMap rightShift := by rfl
/-- Coordinatewise action of `shiftDirectSum`. -/
@[simp, grind =] theorem shiftDirectSum_apply
    (p : lp (fun _ : ℕ ↦ ℂ) 2 × lp (fun _ : ℕ ↦ ℂ) 2) :
    shiftDirectSum p = (leftShift p.1, rightShift p.2) := by rfl
/-- Nullity of `shiftDirectSum`: $\alpha(L \oplus R) = 1$. -/
@[simp, grind =] theorem nullity_shiftDirectSum : shiftDirectSum.nullity = 1 := by
  have hkL := (nullity_lt_top_iff leftShift).mp (by simp)
  have hkR := (nullity_lt_top_iff rightShift).mp (by simp)
  have hkLR := (finiteDimensional_ker_prodMap_iff leftShift rightShift).mpr ⟨hkL, hkR⟩
  have hfr : Module.finrank ℂ shiftDirectSum.ker = 1 := by
    have hL : Module.finrank ℂ leftShift.ker = 1 := by
      simpa [nullity_def, LinearMap.toNat_nullity_eq_finrank] using
        congrArg ENat.toNat nullity_leftShift
    have hR : Module.finrank ℂ rightShift.ker = 0 := by
      simpa [nullity_def, LinearMap.toNat_nullity_eq_finrank] using
        congrArg ENat.toNat nullity_rightShift
    rw [shiftDirectSum_def, coe_prodMap, LinearMap.ker_prodMap]
    exact ((Submodule.prodEquiv leftShift.ker rightShift.ker).finrank_eq.trans
      Module.finrank_prod).trans (by rw [hL, hR])
  rw [nullity_def, ← ENat.natCast_toNat ((LinearMap.nullity_lt_top_iff _).mpr
    (shiftDirectSum_def ▸ hkLR)).ne, LinearMap.toNat_nullity_eq_finrank, hfr, Nat.cast_one]
/-- Deficiency of `shiftDirectSum`: $\beta(L \oplus R) = 1$. -/
@[simp, grind =] theorem deficiency_shiftDirectSum : shiftDirectSum.deficiency = 1 := by
  have : FiniteDimensional ℂ (H2 ⧸ leftShift.range) :=
    (deficiency_lt_top_iff leftShift).mp (by simp)
  have : FiniteDimensional ℂ (H2 ⧸ rightShift.range) :=
    (deficiency_lt_top_iff rightShift).mp (by simp)
  have hcLR : shiftDirectSum.range.CoFG := by
    rw [shiftDirectSum_def, coe_prodMap, LinearMap.range_prodMap]
    exact (Submodule.quotientProdEquiv leftShift.range rightShift.range).symm.finiteDimensional
  have hfr : Module.finrank ℂ ((H2 × H2) ⧸ shiftDirectSum.range) = 1 := by
    have hL : Module.finrank ℂ (H2 ⧸ leftShift.range) = 0 := by
      simpa [deficiency_def, LinearMap.toNat_deficiency_eq_finrank] using
        congrArg ENat.toNat deficiency_leftShift
    have hR : Module.finrank ℂ (H2 ⧸ rightShift.range) = 1 := by
      simpa [deficiency_def, LinearMap.toNat_deficiency_eq_finrank] using
        congrArg ENat.toNat deficiency_rightShift
    rw [shiftDirectSum_def, coe_prodMap, LinearMap.range_prodMap]
    exact ((Submodule.quotientProdEquiv leftShift.range rightShift.range).finrank_eq.trans
      Module.finrank_prod).trans (by rw [hL, hR, zero_add])
  rw [deficiency_def, ← ENat.natCast_toNat ((LinearMap.deficiency_lt_top_iff _).mpr hcLR).ne,
    LinearMap.toNat_deficiency_eq_finrank, hfr, Nat.cast_one]
/-- Upper semi-Fredholm spectrum of `shiftDirectSum`:
$\sigma_{\mathrm{uf}}(L \oplus R) = S^1$. -/
theorem upperSemiFredholmSpectrum_shiftDirectSum :
    shiftDirectSum.upperSemiFredholmSpectrum ℂ = Metric.sphere (0 : ℂ) 1 := by
  rw [shiftDirectSum_def, upperSemiFredholmSpectrum_prodMap, upperSemiFredholmSpectrum_leftShift,
    upperSemiFredholmSpectrum_rightShift, Set.union_self]
private def isUnitProdEquivL {A B : H2 →L[ℂ] H2} (hA : IsUnit A) (hB : IsUnit B) :
    (H2 × H2) ≃L[ℂ] (H2 × H2) :=
  let uA := hA.unit; let uB := hB.unit
  { toLinearEquiv :=
      { toFun := A.prodMap B
        invFun := (↑uA⁻¹ : H2 →L[ℂ] H2).prodMap (↑uB⁻¹ : H2 →L[ℂ] H2)
        left_inv := fun ⟨x, y⟩ ↦ Prod.ext
          (DFunLike.congr_fun uA.inv_val x) (DFunLike.congr_fun uB.inv_val y)
        right_inv := fun ⟨x, y⟩ ↦ Prod.ext
          (DFunLike.congr_fun uA.val_inv x) (DFunLike.congr_fun uB.val_inv y)
        map_add' := map_add (A.prodMap B), map_smul' := map_smul (A.prodMap B) }
    continuous_toFun := (A.prodMap B).continuous
    continuous_invFun := ((↑uA⁻¹ : H2 →L[ℂ] H2).prodMap (↑uB⁻¹ : H2 →L[ℂ] H2)).continuous }
private lemma isInvertible_shiftDirectSum_sub_smul_of_gt {μ : ℂ} (hgt : 1 < ‖μ‖) :
    (shiftDirectSum - μ • (1 : (H2 × H2) →L[ℂ] (H2 × H2))).IsInvertible := by
  have huL := isUnit_sub_smul_one_of_notMem_spectrum
    (notMem_spectrum_of_one_lt_norm norm_leftShift_le hgt)
  have huR := isUnit_sub_smul_one_of_notMem_spectrum
    (notMem_spectrum_of_one_lt_norm norm_rightShift_le hgt)
  rw [shiftDirectSum_def, prodMap_sub_smul_one]
  exact ⟨isUnitProdEquivL huL huR, ContinuousLinearMap.ext fun _ ↦ rfl⟩
/-- Upper semi-Weyl spectrum of `shiftDirectSum`: $\sigma_{\mathrm{uw}}(L \oplus R) = S^1$. -/
theorem upperSemiWeylSpectrum_shiftDirectSum :
    shiftDirectSum.upperSemiWeylSpectrum ℂ = Metric.sphere (0 : ℂ) 1 := by
  refine Subset.antisymm (fun μ hμ ↦ ?_)
    (upperSemiFredholmSpectrum_shiftDirectSum ▸
      upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum shiftDirectSum)
  rw [Metric.mem_sphere, dist_zero_right]
  rcases lt_trichotomy ‖μ‖ 1 with hlt | heq | hgt
  · exfalso
    obtain ⟨hfL, hidxL, -⟩ := isFredholm_and_index_leftShift_sub_smul hlt
    obtain ⟨hfR, hidxR, -⟩ := isFredholm_and_index_rightShift_sub_smul hlt
    have := hfL.finite_ker; have := hfR.finite_ker
    have := hfL.finite_coker; have := hfR.finite_coker
    have hfLR : (shiftDirectSum - μ • (1 : (H2 × H2) →L[ℂ] (H2 × H2))).IsFredholm := by
      rw [shiftDirectSum_def, prodMap_sub_smul_one]; exact hfL.prodMap hfR
    have hidxLR : (shiftDirectSum - μ • (1 : (H2 × H2) →L[ℂ] (H2 × H2))).index = 0 := by
      rw [shiftDirectSum_def, prodMap_sub_smul_one, ContinuousLinearMap.index_prodMap, hidxL, hidxR]
      omega
    exact hμ (isWeyl_iff.mpr ⟨hfLR, hidxLR⟩).isUpperSemiWeyl
  · exact heq
  · exfalso; exact hμ (isInvertible_shiftDirectSum_sub_smul_of_gt hgt).isWeyl.isUpperSemiWeyl
/-- Upper semi-Browder spectrum of `shiftDirectSum`:
$\sigma_{\mathrm{ub}}(L \oplus R) = \overline{B}(0, 1)$. -/
theorem upperSemiBrowderSpectrum_shiftDirectSum :
    upperSemiBrowderSpectrum shiftDirectSum = Metric.closedBall (0 : ℂ) 1 := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) fun μ hμ ↦ ?_
  · rw [Metric.mem_closedBall, dist_zero_right]; by_contra! hgt
    have hb := (isInvertible_shiftDirectSum_sub_smul_of_gt hgt).isBrowder
    exact (mem_upperSemiBrowderSpectrum_iff_sub_smul_one shiftDirectSum μ).mp hμ
      ⟨hb.isFredholm.isUpperSemiFredholm, hb.hasFiniteAscent⟩
  · rw [Metric.mem_closedBall, dist_zero_right] at hμ
    rcases lt_or_eq_of_le hμ with hlt | heq
    · rw [mem_upperSemiBrowderSpectrum_iff_sub_smul_one]; intro ⟨_, hasc⟩
      rw [← Module.End.ascent_lt_top_iff, shiftDirectSum_def, prodMap_sub_smul_one, coe_prodMap,
        Module.End.ascent_prodMap, max_lt_iff, Module.End.ascent_lt_top_iff] at hasc
      exact not_hasFiniteAscent_leftShift_sub_smul hlt hasc.1
    · exact upperSemiWeylSpectrum_subset_upperSemiBrowderSpectrum shiftDirectSum <| by
        rw [upperSemiWeylSpectrum_shiftDirectSum, Metric.mem_sphere, dist_zero_right]; exact heq
/-- Zero lies in $\sigma_{\mathrm{ub}}(L \oplus R)$. -/
theorem zero_mem_upperSemiBrowderSpectrum_shiftDirectSum :
    (0 : ℂ) ∈ upperSemiBrowderSpectrum shiftDirectSum := by
  rw [upperSemiBrowderSpectrum_shiftDirectSum]; simp
/-- Zero does not lie in $\sigma_{\mathrm{uw}}(L \oplus R)$. -/
theorem zero_notMem_upperSemiWeylSpectrum_shiftDirectSum :
    (0 : ℂ) ∉ shiftDirectSum.upperSemiWeylSpectrum ℂ := by
  rw [upperSemiWeylSpectrum_shiftDirectSum]; simp
end ShiftDirectSum

/-! ### 6. Finite-Rank Power / Algebraic Operators and Harmonic Backward Shift -/
section AlgebraicOperators
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
/-- Any continuous linear endomorphism $T \in \mathcal{L}(X)$ having a finite-rank power $T^n$ is
algebraic over $\mathbb{C}$. -/
theorem isAlgebraic_of_hasFiniteRange_pow {T : X →L[ℂ] X} {n : ℕ}
    (h : ((T ^ n : X →L[ℂ] X) : X →ₗ[ℂ] X).HasFiniteRange) : IsAlgebraic ℂ T := by
  let L : Module.End ℂ X := (T : X →ₗ[ℂ] X)
  have hLn_eq : ((T ^ n : X →L[ℂ] X) : X →ₗ[ℂ] X) = L ^ n := toLinearMap_pow T n
  let R : Submodule ℂ X := LinearMap.range (L ^ n)
  have : FiniteDimensional ℂ R := .of_fg (by dsimp [R]; rw [← hLn_eq]; exact h)
  have hinv : ∀ y ∈ R, L y ∈ R := fun y ⟨x, hx⟩ ↦
    ⟨L x, by rw [← _root_.mul_apply_eq_comp, ← pow_succ, pow_succ', _root_.mul_apply_eq_comp, hx]⟩
  let L_R : Module.End ℂ R := L.restrict hinv
  have : IsNoetherian ℂ (Module.End ℂ R) := IsNoetherian.iff_fg.mpr inferInstance
  obtain ⟨p, hp_monic, hp_eval⟩ := isIntegral_of_noetherian (R := ℂ) inferInstance L_R
  have hsub_pow : ∀ (k : ℕ) (r : R), (T ^ k) (r : X) = ((L_R ^ k) r : X) := fun k ↦ by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro r; rw [pow_succ, pow_succ, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp,
        ← ih (L_R r)]; rfl
  have haeval : ∀ (q : ℂ[X]) (r : R), (aeval T q) (r : X) = ((aeval L_R q) r : X) := by
    intro q; induction q using Polynomial.induction_on' with
    | add _ _ ih₁ ih₂ => intro r; simp [map_add, ih₁ r, ih₂ r]
    | monomial k c =>
      intro r; rw [aeval_monomial, aeval_monomial]
      change (c • (T ^ k : X →L[ℂ] X)) (r : X) = (((c • (L_R ^ k)) r : R) : X)
      simp only [smul_apply, LinearMap.smul_apply, SetLike.val_smul, hsub_pow k r]
  refine ⟨p * Polynomial.X ^ n, mul_ne_zero hp_monic.ne_zero (pow_ne_zero n Polynomial.X_ne_zero),
    ContinuousLinearMap.ext fun x ↦ ?_⟩
  rw [map_mul, aeval_X_pow, _root_.mul_apply_eq_comp]
  let r : R := ⟨(T ^ n) x, by dsimp [R]; rw [← hLn_eq]; exact ⟨x, rfl⟩⟩
  change (aeval T p) (r : X) = 0
  rw [haeval p r, aeval_def, hp_eval]; rfl

/-- Every algebraic bounded linear operator $T \in \mathcal{L}(X)$ has finite spectrum. -/
theorem finite_spectrum_of_isAlgebraic {T : X →L[ℂ] X} (h : IsAlgebraic ℂ T) :
    (spectrum ℂ T).Finite := by
  classical
  obtain ⟨p, hp0, hpT⟩ := h
  refine p.roots.toFinset.finite_toSet.subset fun μ hμ ↦ ?_
  have hmem := hpT ▸ spectrum.subset_polynomial_aeval T p ⟨μ, hμ, rfl⟩
  have heval0 : Polynomial.eval μ p = 0 := by_contra fun hne ↦
    (spectrum.mem_iff.mp hmem) (by simpa [Algebra.algebraMap_eq_smul_one] using isUnit_smul_one hne)
  simpa [Polynomial.mem_roots hp0] using heval0
/-- The spectrum of any algebraic operator $T \in \mathcal{L}(X)$ has no accumulation points. -/
theorem derivedSet_spectrum_eq_empty_of_isAlgebraic {T : X →L[ℂ] X} (h : IsAlgebraic ℂ T) :
    derivedSet (spectrum ℂ T) = ∅ := by
  have hfin := finite_spectrum_of_isAlgebraic h
  rw [Set.eq_empty_iff_forall_notMem]; intro μ₀ hacc
  have hcl : IsClosed (spectrum ℂ T \ {μ₀}) := (hfin.sdiff).isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl μ₀ (by simp)
  obtain ⟨μ, hμS, hpos, hlt⟩ := exists_mem_of_mem_derivedSet hacc hε
  exact hball (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
    ⟨hμS, sub_ne_zero.mp (norm_pos_iff.mp hpos)⟩
end AlgebraicOperators

section HarmonicLeftShift
/-- The weighted backward shift $P(x_0, x_1, x_2, \dots) = (x_1 / 2, x_2 / 3, \dots)$ on
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
def harmonicLeftShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  mkLp2DominatedCLM leftShift norm_leftShift_apply_le
    (fun x n ↦ x (n + 1) / ((n + 2 : ℕ) : ℂ))
    (fun x y n ↦ by rw [lp.coeFn_add, Pi.add_apply, add_div])
    (fun c x n ↦ by rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc])
    fun x n ↦ by
      rw [norm_div, Complex.norm_natCast, leftShift_apply, one_mul]
      exact div_le_self (norm_nonneg _) (by exact_mod_cast (show 1 ≤ n + 2 by omega))
/-- Coordinate formula defining `harmonicLeftShift`. -/
theorem harmonicLeftShift_def (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    harmonicLeftShift x n = x (n + 1) / ((n + 2 : ℕ) : ℂ) := by rfl
/-- Coordinate action of `harmonicLeftShift`: $(P x)_n = x_{n+1} / (n + 2)$. -/
@[simp, grind =] theorem harmonicLeftShift_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    harmonicLeftShift x n = x (n + 1) / ((n + 2 : ℕ) : ℂ) := by rfl
private lemma norm_harmonicLeftShift_pow_coord :
    ∀ (k : ℕ) (x : H2) (n : ℕ),
      ‖((harmonicLeftShift ^ k) x) n‖ ≤ (k.factorial : ℝ)⁻¹ * ‖((leftShift ^ k) x) n‖
  | 0, x, n => by simp
  | k + 1, x, n => by
      rw [pow_succ, _root_.mul_apply_eq_comp]
      refine (norm_harmonicLeftShift_pow_coord k (harmonicLeftShift x) n).trans ?_
      rw [leftShift_pow_apply, harmonicLeftShift_apply, norm_div, Complex.norm_natCast,
        leftShift_pow_apply, show n + k + 1 = n + (k + 1) by omega]
      have hge : (k + 1 : ℝ) ≤ (n + k + 2 : ℕ) :=
        by exact_mod_cast (show k + 1 ≤ n + k + 2 by omega)
      have hdiv : ‖x (n + (k + 1))‖ / ((n + k + 2 : ℕ) : ℝ) ≤
          (k + 1 : ℝ)⁻¹ * ‖x (n + (k + 1))‖ := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hge) (norm_nonneg _)
      have hfact : (k.factorial : ℝ)⁻¹ * ((k + 1 : ℝ)⁻¹ * ‖x (n + (k + 1))‖) =
          ((k + 1).factorial : ℝ)⁻¹ * ‖x (n + (k + 1))‖ := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, Nat.cast_add, Nat.cast_one]; ring
      exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq hfact
private lemma norm_harmonicLeftShift_pow_le (k : ℕ) :
    ‖harmonicLeftShift ^ k‖ ≤ (k.factorial : ℝ)⁻¹ :=
  opNorm_le_bound _ (by positivity) fun x ↦
    (norm_lp2_le_of_forall_norm_le (by positivity)
      (norm_harmonicLeftShift_pow_coord k x)).trans
      (mul_le_mul_of_nonneg_left (norm_leftShift_pow_apply_le k x) (by positivity))
private lemma zero_mem_approximatePointSpectrum_harmonicLeftShift :
    (0 : ℂ) ∈ harmonicLeftShift.approximatePointSpectrum :=
  mem_approximatePointSpectrum_of_apply_eq harmonicLeftShift l2_e0_ne_zero
    (lp.ext <| funext fun n ↦ by simp)
/-- Spectrum of `harmonicLeftShift`: $\sigma(P) = \{0\}$. -/
theorem spectrum_harmonicLeftShift : spectrum ℂ harmonicLeftShift = {0} :=
  spectrum_eq_singleton_zero_of_norm_pow_le_inv_factorial
    (harmonicLeftShift.approximatePointSpectrum_subset_spectrum
      zero_mem_approximatePointSpectrum_harmonicLeftShift)
    norm_harmonicLeftShift_pow_le
/-- Approximate point spectrum of `harmonicLeftShift`: $\sigma_a(P) = \{0\}$. -/
theorem approximatePointSpectrum_harmonicLeftShift :
    harmonicLeftShift.approximatePointSpectrum = {0} :=
  Subset.antisymm
    (spectrum_harmonicLeftShift ▸ harmonicLeftShift.approximatePointSpectrum_subset_spectrum)
    (Set.singleton_subset_iff.mpr zero_mem_approximatePointSpectrum_harmonicLeftShift)
/-- Upper semi-Fredholm spectrum of `harmonicLeftShift`: $\sigma_{\mathrm{uf}}(P) = \{0\}$. -/
theorem upperSemiFredholmSpectrum_harmonicLeftShift :
    harmonicLeftShift.upperSemiFredholmSpectrum ℂ = {0} := by
  refine Subset.antisymm
    (approximatePointSpectrum_harmonicLeftShift ▸
      upperSemiFredholmSpectrum_subset_approximatePointSpectrum harmonicLeftShift) ?_
  rw [Set.singleton_subset_iff, mem_upperSemiFredholmSpectrum_iff, zero_smul, sub_zero]; intro hUF
  have hsingle_mem (n : ℕ) (c : ℂ) : lp.single (E := fun _ : ℕ ↦ ℂ) 2 n c ∈
      harmonicLeftShift.range := by
    refine ⟨lp.single 2 (n + 1) (((n + 2 : ℕ) : ℂ) * c), lp.ext <| funext fun k ↦ ?_⟩
    change harmonicLeftShift (lp.single 2 (n + 1) (((n + 2 : ℕ) : ℂ) * c)) k =
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 n c k
    rw [harmonicLeftShift_apply, lp.single_apply, lp.single_apply]
    by_cases hkn : k = n
    · subst hkn; have hne : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Pi.single_eq_same, Pi.single_eq_same, mul_div_cancel_left₀ c hne]
    · rw [Pi.single_eq_of_ne (fun h ↦ hkn (Nat.succ.inj h)), Pi.single_eq_of_ne hkn, zero_div]
  have hmem_harmonic : Memℓp (fun n : ℕ ↦ (((n + 2 : ℕ) : ℂ))⁻¹) 2 := by
    refine memℓp_gen ?_
    have hshift : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective fun a b h ↦ by omega
    convert hshift using 1
    ext n; rw [norm_inv, Complex.norm_natCast, two_toReal, Real.rpow_two, inv_pow, one_div]
  let y : H2 := ⟨fun n ↦ (((n + 2 : ℕ) : ℂ))⁻¹, hmem_harmonic⟩
  obtain ⟨x, hx⟩ : y ∈ harmonicLeftShift.range :=
    hUF.isClosed_range.mem_of_tendsto (lp.hasSum_single (by norm_num) y)
      (Eventually.of_forall fun _ ↦
        harmonicLeftShift.range.sum_mem fun n _ ↦ hsingle_mem n (y n))
  change harmonicLeftShift x = y at hx
  have hx1 (n : ℕ) : ‖x (n + 1)‖ ^ (2 : ℝ≥0∞).toReal = 1 := by
    have hn := congrArg (fun z : H2 ↦ z n) hx
    rw [harmonicLeftShift_apply] at hn
    change x (n + 1) / ((n + 2 : ℕ) : ℂ) = (((n + 2 : ℕ) : ℂ))⁻¹ at hn
    have hne : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_eq_iff hne, inv_mul_cancel₀ hne] at hn; rw [hn, norm_one, Real.one_rpow]
  have htend : Tendsto (fun n : ℕ ↦ ‖x (n + 1)‖ ^ (2 : ℝ≥0∞).toReal) atTop (𝓝 0) :=
    (((lp.memℓp x).summable two_toReal_pos).comp_injective Nat.succ_injective).tendsto_atTop_zero
  simp only [hx1] at htend
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)
end HarmonicLeftShift
end Papers.arxiv_2402_10170
