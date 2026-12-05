module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Del Monte, Pietro Longhi,
   "Monodromies of Second Order $q$-difference Equations from the WKB Approximation",
   arXiv:2406.00175 (v1), https://arxiv.org/abs/2406.00175. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2406_00175.Basic
public import Papers.arxiv_2406_00175.ExamplesAiry
public import Papers.arxiv_2406_00175.ExamplesConifold
public import Papers.arxiv_2406_00175.ExamplesMathieu
public import Papers.arxiv_2406_00175.QRiccatiWKB
public import Papers.arxiv_2406_00175.StokesData
public import Papers.arxiv_2406_00175.VorosFockGoncharov

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Errata Counterexamples and Sharp Repaired Identities

This module formalizes concrete counterexamples on intended-domain mathematical carriers for each
compiled-source discrepancy observed during the formalization of Del Monte and Longhi,
*Monodromies of Second Order $q$-difference Equations from the WKB Approximation*
(`arXiv:2406.00175v1`), together with the corresponding sharp repaired identities, under standard
Lean axioms:

1. **Infinite $q$-Pochhammer shift convention** (`erratum_qPochhammer_shift_index`).
2. **Formal $q$-Riccati recursion sign and first-order ratio**
   (`erratum_qRiccati_recursion_and_firstOrder`).
3. **All-order WKB recursion sign, $\chi$ single-valuedness / basepoint normalization, and
   leading-order prefactor** (`erratum_wkbS_recursion_sign`,
   `erratum_wkb_chi_shift_and_leading_order`).
4. **Fock–Goncharov cross-ratios for $q$-difference equations** (`erratum_qFG_case1_and_case2`).
5. **Monodromy trace signs and Birkhoff cosine argument for $q$-Airy and $q$-Airy$_\kappa$**
   (`erratum_qAiry_and_qAiryKappa_monodromy_sign`).
6. **Involutive potential factor for the Ramanujan $q$-difference equation**
   (`erratum_ramanujan_involutive_factor`).
7. **Resolved conifold involutive reduction, branch points, equivariant trace, half-monodromy, and
   D-brane charges** (`erratum_conifold_branchPoints_halfMonodromy_equivTrace`,
   `erratum_conifold_involutive_and_dBrane`, `conifoldHalfMonodromy_corrected_eq`).
8. **Local $\mathbb{F}_0$ ($q$-Mathieu) degeneration limit, cluster shift exponent, infinite-matrix
   entry, and Appendix A shift labels** (`erratum_qMathieu_cluster_xi_sign_and_expNet_shifts`,
   `erratum_qMathieu_degeneration_and_matrix_typos`, `qMathieu_cluster_repaired_sq`).
-/

namespace Papers.arxiv_2406_00175

open Complex Matrix PowerSeries
open scoped PowerSeries

public section

/-! ### 1. Infinite $q$-Pochhammer Shift Index Convention -/

/-- For the shifted infinite product $P(x, q) = (qx; q)_\infty = \prod_{k \ge 1} (1 - x q^k)$ with
$\|q\| < 1$, scaling $x \mapsto qx$ pulls out $(1 - qx)^{-1}$ rather than $(1 - x)^{-1}$. -/
theorem qPochhammer_shifted_index_identity {q x : ℂ} (hq : ‖q‖ < 1) (hqx : 1 - q * x ≠ 0) :
    TauCeti.qPochhammerInf (q * (q * x)) q =
      (1 - q * x)⁻¹ * TauCeti.qPochhammerInf (q * x) q := by
  have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq (q * x)
  have harg : q * x * q = q * (q * x) := by ring
  rw [harg] at hshift
  have hinv : (1 - q * x)⁻¹ * (1 - q * x) = 1 := inv_mul_cancel₀ hqx
  linear_combination -(1 - q * x)⁻¹ * hshift -
    TauCeti.qPochhammerInf (q * (q * x)) q * hinv

/-- Counterexample at $q = x = 1/2$ showing that the $k \ge 1$ infinite product
$P(x, q) = (qx; q)_\infty$ is nonzero, satisfies $P(qx, q) = (1 - qx)^{-1} P(x, q)$, and does not
satisfy $P(qx, q) = (1 - x)^{-1} P(x, q)$, whereas the standard $k \ge 0$ product
`TauCeti.qPochhammerInf x q` satisfies the $(1 - x)^{-1}$ shift identity. -/
theorem erratum_qPochhammer_shift_index :
    let q : ℂ := 1 / 2
    let x : ℂ := 1 / 2
    let P : ℂ → ℂ := fun z ↦ TauCeti.qPochhammerInf (q * z) q
    ‖q‖ < 1 ∧ P x ≠ 0 ∧ P (q * x) = (1 - q * x)⁻¹ * P x ∧
      P (q * x) ≠ (1 - x)⁻¹ * P x ∧
      TauCeti.qPochhammerInf (q * x) q = (1 - x)⁻¹ * TauCeti.qPochhammerInf x q := by
  intro q x P
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hPx : P x ≠ 0 := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num [q, x])
  have h1qx : 1 - q * x ≠ 0 := by norm_num [q, x]
  have h1x : 1 - x ≠ 0 := by norm_num [x]
  have hPshift : P (q * x) = (1 - q * x)⁻¹ * P x := qPochhammer_shifted_index_identity hq h1qx
  have hPne : P (q * x) ≠ (1 - x)⁻¹ * P x := by
    rw [hPshift]
    intro heq
    have hcoeff : (1 - q * x)⁻¹ = (1 - x)⁻¹ := mul_right_cancel₀ hPx heq
    norm_num [q, x] at hcoeff
  have hstd : TauCeti.qPochhammerInf (q * x) q = (1 - x)⁻¹ * TauCeti.qPochhammerInf x q := by
    have hshift := TauCeti.qPochhammerInf_eq_mul_shift hq x
    rw [mul_comm x q] at hshift
    rw [hshift, ← mul_assoc, inv_mul_cancel₀ h1x, one_mul]
  exact ⟨hq, hPx, hPshift, hPne, hstd⟩

/-! ### 2. Formal $q$-Riccati Recursion Sign and First-Order Ratio -/

private lemma coeff_one_mul_of_constantCoeff_zero {f g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    coeff 1 (f * g) = constantCoeff f * coeff 1 g := by
  rw [PowerSeries.coeff_one_mul, hg, mul_zero, zero_add, mul_comm]

/-- Counterexample on $(\mathbb{Q}\llbracket X \rrbracket, x\partial_x)$ with $R_0 = 2 + X$ and
$T_0 = \frac{1}{2}(R_0 + R_0^{-1})$ showing that:
1. For $T = T_0 + \hbar$, using a positive sign before $(2\sqrt{T_0^2 - 1})^{-1}$ gives constant
   term $-8/3$ (ratio $-4/3$) instead of $+8/3$ (ratio $+4/3$), and fails `IsFormalQRiccatiSol`
   at order $\hbar^1$.
2. For $T = T_0$ ($T_1 = 0$), the exact ratio $\mathcal{R}_1 \mathcal{R}_0^{-1}$ has
   $X^1$-coefficient $-1/6$, whereas $-\frac{1}{2} D\log(y_+/y_-) + \frac{1}{2} D\log(y_+ - y_-)$
   equals $-2\,\mathrm{invDisc}\,D T_0 + \mathrm{invDisc}^2 (2 T_0 D T_0)$ with $X^1$-coefficient
   $-1/12 \neq -1/6$. -/
theorem erratum_qRiccati_recursion_and_firstOrder :
    let D : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative
    let R₀ : ℚ⟦X⟧ := 2 + X
    let R₀Inv : ℚ⟦X⟧ := invOfUnit R₀ (Units.mk0 (2 : ℚ) (by norm_num))
    let T₀ : ℚ⟦X⟧ := (2 : ℚ)⁻¹ • (R₀ + R₀Inv)
    let invDisc : ℚ⟦X⟧ := invOfUnit (R₀ - R₀Inv) (Units.mk0 (3 / 2 : ℚ) (by norm_num))
    let T : PowerSeries ℚ⟦X⟧ := C T₀ + X * C (1 : ℚ⟦X⟧)
    let R₁_printed : ℚ⟦X⟧ := invDisc * (R₀ * D (R₀ - 2 * T₀) - 2 * R₀ * coeff 1 T)
    let ratio_printed : ℚ⟦X⟧ := -(R₀Inv * D R₀) + (2 : ℚ)⁻¹ • (invDisc * D (R₀ - R₀Inv))
    T₀ ≠ 1 ∧ T₀ ≠ -1 ∧ D T₀ ≠ 0 ∧ R₀ ^ 2 - 2 * T₀ * R₀ + 1 = 0 ∧
      2 * (R₀ - T₀) * invDisc = 1 ∧
      constantCoeff (R₁_printed * R₀Inv) = -(4 / 3 : ℚ) ∧
      constantCoeff (qRiccatiCoeff D T R₀ invDisc 1 * R₀Inv) = (4 / 3 : ℚ) ∧
      R₁_printed ≠ qRiccatiCoeff D T R₀ invDisc 1 ∧
      (∀ R : PowerSeries ℚ⟦X⟧,
        constantCoeff R = R₀ → coeff 1 R = R₁_printed → ¬ IsFormalQRiccatiSol D T R) ∧
      ratio_printed = -(2 * invDisc * D T₀) + invDisc ^ 2 * (2 * T₀ * D T₀) ∧
      coeff 1 (qRiccatiCoeff D (C T₀) R₀ invDisc 1 * R₀Inv) = -(1 / 6 : ℚ) ∧
      coeff 1 ratio_printed = -(1 / 12 : ℚ) ∧
      qRiccatiCoeff D (C T₀) R₀ invDisc 1 * R₀Inv ≠ ratio_printed := by
  intro D R₀ R₀Inv T₀ invDisc T R₁_printed ratio_printed
  have hc2 : constantCoeff (2 : ℚ⟦X⟧) = 2 := map_ofNat constantCoeff 2
  have hR₀0 : constantCoeff R₀ = (Units.mk0 (2 : ℚ) (by norm_num) : ℚ) := by simp [R₀, hc2]
  have hinv : R₀ * R₀Inv = 1 := mul_invOfUnit R₀ _ hR₀0
  have hR₀Inv0 : constantCoeff R₀Inv = 2⁻¹ := by
    have h0 := congrArg constantCoeff hinv
    simp only [map_mul, map_one, hR₀0, Units.val_mk0] at h0; linarith
  have hdisc0 : constantCoeff (R₀ - R₀Inv) = (Units.mk0 (3 / 2 : ℚ) (by norm_num) : ℚ) := by
    simp only [map_sub, hR₀0, hR₀Inv0, Units.val_mk0]; norm_num
  have hdisc_mul : (R₀ - R₀Inv) * invDisc = 1 := mul_invOfUnit (R₀ - R₀Inv) _ hdisc0
  have hinvDisc0 : constantCoeff invDisc = 2 / 3 := by
    have h0 := congrArg constantCoeff hdisc_mul
    simp only [map_mul, map_one, hdisc0, Units.val_mk0] at h0; linarith
  have h2T₀ : 2 * T₀ = R₀ + R₀Inv := by
    simp only [T₀, Algebra.smul_def]
    have h2 : (2 : ℚ⟦X⟧) * algebraMap ℚ ℚ⟦X⟧ (2 : ℚ)⁻¹ = 1 := by
      rw [show (2 : ℚ⟦X⟧) = algebraMap ℚ ℚ⟦X⟧ 2 by rw [map_ofNat], ← map_mul]; norm_num
    linear_combination (R₀ + R₀Inv) * h2
  have hT₀_const : constantCoeff T₀ = 5 / 4 := by
    simp only [T₀, constantCoeff_smul, map_add, hR₀0, hR₀Inv0, Units.val_mk0, smul_eq_mul]; norm_num
  have hT₀_ne1 : T₀ ≠ 1 := fun h ↦ by
    have hc := congrArg constantCoeff h; rw [hT₀_const, map_one] at hc; norm_num at hc
  have hT₀_ne_neg1 : T₀ ≠ -1 := fun h ↦ by
    have hc := congrArg constantCoeff h; rw [hT₀_const, map_neg, map_one] at hc; norm_num at hc
  have hR₀eq : R₀ ^ 2 - 2 * T₀ * R₀ + 1 = 0 := by rw [h2T₀]; linear_combination -hinv
  have hdisc : 2 * (R₀ - T₀) * invDisc = 1 := by
    rw [show 2 * (R₀ - T₀) = R₀ - R₀Inv by linear_combination -h2T₀]; exact hdisc_mul
  have hT_const : constantCoeff T = T₀ := by simp [T]
  have hT_c1 : coeff 1 T = 1 := by simp [T, coeff_succ_C]
  have hD_const : ∀ f : ℚ⟦X⟧, constantCoeff (D f) = 0 := fun f ↦ by
    change constantCoeff (X * derivative f) = 0; simp
  have hR₀Inv1 : coeff 1 R₀Inv = -(1 / 4 : ℚ) := by
    have h1 : coeff 1 ((C (2 : ℚ) + X) * R₀Inv) = coeff 1 (1 : ℚ⟦X⟧) := by
      simpa [R₀, show (2 : ℚ⟦X⟧) = C 2 from rfl] using congrArg (coeff 1) hinv
    rw [add_mul, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
      coeff_one] at h1
    simp only [hR₀Inv0, one_ne_zero, ↓reduceIte] at h1; linarith
  have hDT₀_c1 : coeff 1 (D T₀) = (3 / 8 : ℚ) := by
    have h2c1 : coeff 1 (2 : ℚ⟦X⟧) = 0 := by rw [show (2 : ℚ⟦X⟧) = C 2 by rfl, coeff_succ_C]
    change coeff 1 (X * derivative T₀) = 3 / 8
    rw [coeff_succ_X_mul, coeff_derivative]
    simp only [Nat.cast_zero, zero_add, mul_one, T₀, coeff_smul, map_add, smul_eq_mul, hR₀Inv1,
      R₀, coeff_one_X, h2c1]; norm_num
  have hDT₀_ne0 : D T₀ ≠ 0 := fun h ↦ by
    have h1 := congrArg (coeff 1) h; rw [hDT₀_c1, map_zero] at h1; norm_num at h1
  have hqR1_eq : qRiccatiCoeff D T R₀ invDisc 1 = -R₁_printed := by
    rw [qRiccatiCoeff_succ D T R₀ invDisc 0]
    simp only [R₁_printed, hT_const, Finset.Ico_eq_empty_of_le (le_refl 1), Finset.sum_empty,
      Finset.Icc_self, Finset.sum_singleton, zero_add, Nat.factorial_one, Nat.cast_one, inv_one,
      one_smul, Nat.sub_self, qRiccatiCoeff_zero, Function.iterate_one]; ring
  have hR₁_pr_0 : constantCoeff R₁_printed = -(8 / 3 : ℚ) := by
    simp only [R₁_printed, map_mul, map_sub, hinvDisc0, hR₀0, Units.val_mk0, hD_const, hT_c1,
      hc2, map_one]; norm_num
  have hqR1_0 : constantCoeff (qRiccatiCoeff D T R₀ invDisc 1) = (8 / 3 : ℚ) := by
    rw [hqR1_eq, map_neg, hR₁_pr_0]; norm_num
  have hR₁_ne : R₁_printed ≠ qRiccatiCoeff D T R₀ invDisc 1 := fun h ↦ by
    have h0 := congrArg constantCoeff h; rw [hR₁_pr_0, hqR1_0] at h0; norm_num at h0
  have hfail : ∀ R : PowerSeries ℚ⟦X⟧,
      constantCoeff R = R₀ → coeff 1 R = R₁_printed → ¬ IsFormalQRiccatiSol D T R :=
    fun R hconst hc1 hsol ↦ hR₁_ne <| by
      have h1 := congrArg (coeff 1) (qRiccatiSeries_unique D T R hconst (by rwa [hT_const]) hsol)
      rwa [hc1, coeff_qRiccatiSeries] at h1
  have hratio_alg : ratio_printed = -(2 * invDisc * D T₀) + invDisc ^ 2 * (2 * T₀ * D T₀) := by
    have hlogR : R₀Inv * D R₀ = 2 * invDisc * D T₀ := by
      simpa using inv_mul_deriv_qRiccati_leading D (C T₀) (by simpa using hR₀eq)
        (by simpa using hdisc) hinv
    have hsq_rel : (R₀ - R₀Inv) ^ 2 = 4 * T₀ ^ 2 - 4 := by
      calc (R₀ - R₀Inv) ^ 2 = (R₀ + R₀Inv) ^ 2 - 4 * (R₀ * R₀Inv) := by ring
        _ = (2 * T₀) ^ 2 - 4 * 1 := by rw [← h2T₀, hinv]
        _ = 4 * T₀ ^ 2 - 4 := by ring
    have hDsq := congrArg D hsq_rel
    have h4 : D (4 : ℚ⟦X⟧) = 0 := by
      rw [show (4 : ℚ⟦X⟧) = algebraMap ℚ ℚ⟦X⟧ 4 by rw [map_ofNat], Derivation.map_algebraMap]
    rw [sq, sq, map_sub, D.leibniz, D.leibniz, D.leibniz, h4] at hDsq
    simp only [smul_eq_mul, mul_zero, sub_zero] at hDsq
    have hhalf_val : (2 : ℚ)⁻¹ • (invDisc * D (R₀ - R₀Inv)) = invDisc ^ 2 * (2 * T₀ * D T₀) := by
      rw [Algebra.smul_def]
      have h4inv : (4 : ℚ⟦X⟧) * algebraMap ℚ ℚ⟦X⟧ (2 : ℚ)⁻¹ = 2 := by
        rw [show (4 : ℚ⟦X⟧) = algebraMap ℚ ℚ⟦X⟧ 4 by rw [map_ofNat],
          show (2 : ℚ⟦X⟧) = algebraMap ℚ ℚ⟦X⟧ 2 by rw [map_ofNat], ← map_mul]; norm_num
      have h4one : (4 : ℚ⟦X⟧) * algebraMap ℚ ℚ⟦X⟧ (4 : ℚ)⁻¹ = 1 := by
        rw [show (4 : ℚ⟦X⟧) = algebraMap ℚ ℚ⟦X⟧ 4 by rw [map_ofNat], ← map_mul]; norm_num
      have hDdiff : 2 * invDisc * D (R₀ - R₀Inv) = 8 * invDisc ^ 2 * T₀ * D T₀ := by
        linear_combination invDisc ^ 2 * hDsq - 2 * invDisc * D (R₀ - R₀Inv) * hdisc_mul
      have hmul4 : 4 * (algebraMap ℚ ℚ⟦X⟧ (2 : ℚ)⁻¹ * (invDisc * D (R₀ - R₀Inv))) =
          4 * (invDisc ^ 2 * (2 * T₀ * D T₀)) := by
        linear_combination (invDisc * D (R₀ - R₀Inv)) * h4inv + hDdiff
      linear_combination algebraMap ℚ ℚ⟦X⟧ (4 : ℚ)⁻¹ * hmul4 -
        (algebraMap ℚ ℚ⟦X⟧ (2 : ℚ)⁻¹ * (invDisc * D (R₀ - R₀Inv)) -
          invDisc ^ 2 * (2 * T₀ * D T₀)) * h4one
    simp only [ratio_printed, hlogR, hhalf_val]
  have hterm1 : coeff 1 (invDisc * D T₀) = (1 / 4 : ℚ) := by
    rw [coeff_one_mul_of_constantCoeff_zero (hD_const T₀), hinvDisc0, hDT₀_c1]; norm_num
  have hterm2 : coeff 1 (invDisc ^ 2 * (2 * T₀ * D T₀)) = (5 / 12 : ℚ) := by
    rw [show invDisc ^ 2 * (2 * T₀ * D T₀) = (invDisc ^ 2 * (2 * T₀)) * D T₀ by ring,
      coeff_one_mul_of_constantCoeff_zero (hD_const T₀), map_mul, map_pow, map_mul, hc2,
      hinvDisc0, hT₀_const, hDT₀_c1]; norm_num
  have hexact_c1 : coeff 1 (qRiccatiCoeff D (C T₀) R₀ invDisc 1 * R₀Inv) = -(1 / 6 : ℚ) := by
    rw [qRiccatiCoeff_one_div_zero D (C T₀) (by simpa using hR₀eq) (by simpa using hdisc) hinv]
    simp only [constantCoeff_C, coeff_succ_C, mul_zero, zero_sub, map_add, map_neg, hterm1, hterm2]
    norm_num
  have hpr_c1 : coeff 1 ratio_printed = -(1 / 12 : ℚ) := by
    rw [hratio_alg, show -(2 * invDisc * D T₀) = -((2 : ℚ) • (invDisc * D T₀)) by
      rw [Algebra.smul_def, map_ofNat]; ring, map_add, map_neg, coeff_smul, smul_eq_mul, hterm1,
      hterm2]; norm_num
  have hratio_ne : qRiccatiCoeff D (C T₀) R₀ invDisc 1 * R₀Inv ≠ ratio_printed := fun h ↦ by
    have h1 := congrArg (coeff 1) h; rw [hexact_c1, hpr_c1] at h1; norm_num at h1
  exact ⟨hT₀_ne1, hT₀_ne_neg1, hDT₀_ne0, hR₀eq, hdisc,
    by rw [map_mul, hR₁_pr_0, hR₀Inv0]; norm_num, by rw [map_mul, hqR1_0, hR₀Inv0]; norm_num,
    hR₁_ne, hfail, hratio_alg, hexact_c1, hpr_c1, hratio_ne⟩

/-! ### 3. All-Order WKB Recursion Sign and Total-Derivative Series $\chi$ -/

/-- Counterexample on $(\mathbb{Q}\llbracket X \rrbracket, x\partial_x)$ with
$\log \mathcal{R}_0 = X$ and $D_n = 0$ ($n \ge 1$) showing that:
1. The exact WKB recursion gives $S_0 = -\frac{1}{2} X$ and solves
   $\phi_1(\hbar D)(\hbar S) = C(X)$.
2. Using a plus sign gives $S_{0,\mathrm{printed}} = +\frac{1}{2} X$, failing
   $\phi_1(\hbar D)(F) = C(X)$ at order $\hbar^1$ (`coeff 1 = X ≠ 0`).
3. Replacing $\chi$ by $\chi_{\mathrm{printed}} = \hbar D\chi$ fails
   $\hbar S + \hbar D \chi_{\mathrm{printed}} = C(X)$ at order $\hbar^1$. -/
theorem erratum_wkbS_recursion_sign :
    let D : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative
    let logR₀ : ℚ⟦X⟧ := X; let Dn : ℕ → ℚ⟦X⟧ := 0
    let S₀_printed : ℚ⟦X⟧ := Dn 1 + (((2 : ℕ).factorial : ℚ)⁻¹ : ℚ) • D logR₀
    let χ_printed : PowerSeries ℚ⟦X⟧ := X * liftLinear D.toLinearMap (wkbChi D logR₀ Dn)
    D logR₀ = logR₀ ∧ D logR₀ ≠ 0 ∧ wkbS D logR₀ Dn 1 = -(2 : ℚ)⁻¹ • logR₀ ∧
      formalLogShiftOp D (wkbSeries D logR₀ Dn) = C logR₀ ∧
      S₀_printed = (2 : ℚ)⁻¹ • logR₀ ∧ S₀_printed ≠ wkbS D logR₀ Dn 1 ∧
      (∀ F : PowerSeries ℚ⟦X⟧, constantCoeff F = logR₀ → coeff 1 F = S₀_printed →
        coeff 1 (formalLogShiftOp D F) = logR₀ ∧ formalLogShiftOp D F ≠ C logR₀) ∧
      wkbSeries D logR₀ Dn + X * liftLinear D.toLinearMap (wkbChi D logR₀ Dn) = C logR₀ ∧
      coeff 1 (wkbSeries D logR₀ Dn + X * liftLinear D.toLinearMap χ_printed) =
        -(2 : ℚ)⁻¹ • logR₀ ∧
      wkbSeries D logR₀ Dn + X * liftLinear D.toLinearMap χ_printed ≠ C logR₀ := by
  intro D logR₀ Dn S₀_printed χ_printed
  have hDX : D logR₀ = logR₀ := by
    change (X : ℚ⟦X⟧) * derivative (X : ℚ⟦X⟧) = X; rw [PowerSeries.derivative_X, mul_one]
  have hX_ne : logR₀ ≠ 0 := PowerSeries.X_ne_zero
  have hwkb1 : wkbS D logR₀ Dn 1 = -(2 : ℚ)⁻¹ • logR₀ := by
    rw [wkbS_succ D logR₀ Dn 0]; simp [Dn, hDX]
  have hC_eq : mk (fun n ↦ if n = 0 then logR₀ else Dn n) = C logR₀ := by
    ext n; cases n with | zero => simp | succ k => simp [Dn, coeff_succ_C]
  have hS₀_pr : S₀_printed = (2 : ℚ)⁻¹ • logR₀ := by simp [S₀_printed, Dn, hDX]
  have hS₀_ne : S₀_printed ≠ wkbS D logR₀ Dn 1 := by
    rw [hS₀_pr, hwkb1]; intro heq
    have h1 := congrArg (coeff 1) heq; simp [logR₀] at h1; norm_num at h1
  have hfail : ∀ F : PowerSeries ℚ⟦X⟧, constantCoeff F = logR₀ → coeff 1 F = S₀_printed →
      coeff 1 (formalLogShiftOp D F) = logR₀ ∧ formalLogShiftOp D F ≠ C logR₀ := by
    intro F hconst hc1
    have hphi1 : coeff 1 (formalLogShiftOp D F) = logR₀ := by
      rw [coeff_formalLogShiftOp, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
        Function.iterate_zero, id_eq, Nat.sub_zero, hc1, hS₀_pr, Nat.sub_self,
        coeff_zero_eq_constantCoeff_apply, hconst, Function.iterate_one, hDX]
      norm_num; rw [← add_smul]; norm_num
    refine ⟨hphi1, fun heq ↦ hX_ne ?_⟩
    have h1 := congrArg (coeff 1) heq; rwa [hphi1, coeff_succ_C] at h1
  have hchi_pr_c1 : coeff 1 (wkbSeries D logR₀ Dn + X * liftLinear D.toLinearMap χ_printed) =
      -(2 : ℚ)⁻¹ • logR₀ := by
    rw [map_add, coeff_wkbSeries, hwkb1, coeff_succ_X_mul, coeff_liftLinear, Derivation.coeFn_coe]
    have hc0 : coeff 0 χ_printed = 0 := by simp [χ_printed, coeff_zero_X_mul]
    rw [hc0, map_zero, add_zero]
  have hchi_pr_ne :
      wkbSeries D logR₀ Dn + X * liftLinear D.toLinearMap χ_printed ≠ C logR₀ := fun heq ↦ by
    have h1 := congrArg (coeff 1) heq; rw [hchi_pr_c1, coeff_succ_C] at h1
    have h11 := congrArg (coeff 1) h1; simp [logR₀] at h11
  exact ⟨hDX, hDX.symm ▸ hX_ne, hwkb1, by rw [formalLogShiftOp_wkbSeries, hC_eq], hS₀_pr, hS₀_ne,
    hfail, by rw [← logR_eq_hbarS_add_deriv_chi D logR₀ Dn, hC_eq], hchi_pr_c1, hchi_pr_ne⟩

private noncomputable def logDerivPrim (g : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  mk fun n ↦ if n = 0 then 0 else ((n : ℚ)⁻¹ : ℚ) • coeff n g

private lemma xDeriv_logDerivPrim {g : ℚ⟦X⟧} (hg : constantCoeff g = 0) :
    ((X : ℚ⟦X⟧) • derivative : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧) (logDerivPrim g) = g := by
  ext n
  cases n with
  | zero =>
    change coeff 0 (X * derivative (logDerivPrim g)) = coeff 0 g
    rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff_apply, hg]
  | succ m =>
    change coeff (m + 1) (X * derivative (logDerivPrim g)) = coeff (m + 1) g
    rw [coeff_succ_X_mul, coeff_derivative, logDerivPrim, coeff_mk,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), smul_eq_mul, mul_comm,
      ← mul_assoc]
    have hm : ((m : ℚ) + 1) * (((m + 1 : ℕ) : ℚ))⁻¹ = 1 := by
      push_cast; exact mul_inv_cancel₀ (by positivity)
    rw [hm, one_mul]

/-- Counterexamples for Theorem 1 (`\label{thm:WKBSol}`, un-normalized $\chi$ shift under
logarithmic branch shifts) and `\eqref{eq:psi-leading-order}` (extra $T_0 \mp \sqrt{T_0^2 - 1}$
prefactor and inverted $T_1$ sign):
1. On $(\mathbb{Q}\llbracket X \rrbracket, x\partial_x)$, shifting $\log\mathcal{R}_0$ by a
   nonzero constant $c = 2 \in \ker D$ shifts `wkbChi` by $C(1) \neq 0$, whereas the
   basepoint-subtracted series is invariant; analytically on $\mathbb{C}$, omitting $-\chi(u_0)$
   when $\chi_1(u) = \chi_0(u) + \pi i$ produces $-\psi_0(u)\xi(u) \neq \psi_0(u)\xi(u)$, whereas
   `wkbWavefunctionOnCover` satisfies Corollary 1.
2. On $(\mathbb{Q}\llbracket X \rrbracket, x\partial_x)$ with $R_0 = 2 + X$, the exact $O(\hbar^0)$
   WKB integrand `S₀` has constant term $+4/3$ for $T = T_0 + \hbar$ (vs $-4/3$ with inverted $T_1$
   sign) and $X^1$-coefficient $-5/12$ for $T = T_0$ (vs $-11/12$ when retaining the extra
   $D\log(R_0^{-1}) = -R_0^{-1} D R_0$ prefactor term). -/
theorem erratum_wkb_chi_shift_and_leading_order :
    let D : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := (X : ℚ⟦X⟧) • derivative
    let c : ℚ⟦X⟧ := 2
    let χ₀ : ℂ → ℂ := fun v ↦ v
    let χ₁ : ℂ → ℂ := fun v ↦ v + Real.pi * Complex.I
    let W_logR : ℂ → ℂ := fun v ↦ v
    let ψ_unnorm : ℤ → (ℂ → ℂ) → ℂ := fun m χ ↦
      Complex.exp (-(χ 1)) * Complex.exp (W_logR 1 + 2 * Real.pi * Complex.I * (m : ℂ) * (1 - 0))
    let R₀ : ℚ⟦X⟧ := 2 + X
    let R₀Inv : ℚ⟦X⟧ := invOfUnit R₀ (Units.mk0 (2 : ℚ) (by norm_num))
    let T₀ : ℚ⟦X⟧ := (2 : ℚ)⁻¹ • (R₀ + R₀Inv)
    let invDisc : ℚ⟦X⟧ := invOfUnit (R₀ - R₀Inv) (Units.mk0 (3 / 2 : ℚ) (by norm_num))
    let logR₀ : ℚ⟦X⟧ :=
      mk fun n ↦ if n = 0 then 0 else ((n : ℚ)⁻¹ : ℚ) • coeff n (R₀Inv * D R₀)
    let T : PowerSeries ℚ⟦X⟧ := C T₀ + X * C (1 : ℚ⟦X⟧)
    let S₀_T1 : ℚ⟦X⟧ :=
      wkbS D logR₀ (logRiccatiCoeff (qRiccatiSeries D T R₀ invDisc) R₀Inv) 1
    let S₀_printed_T1 : ℚ⟦X⟧ :=
      -(R₀Inv * D R₀) - invDisc ^ 2 * (2 * T₀ * D T₀) - (2 * invDisc) * coeff 1 T
    let S₀_T0 : ℚ⟦X⟧ :=
      wkbS D logR₀ (logRiccatiCoeff (qRiccatiSeries D (C T₀) R₀ invDisc) R₀Inv) 1
    let S₀_printed_T0 : ℚ⟦X⟧ := -(R₀Inv * D R₀) - invDisc ^ 2 * (2 * T₀ * D T₀)
    D c = 0 ∧
      constantCoeff (wkbChi D ((X : ℚ⟦X⟧) + c) 0) = constantCoeff (wkbChi D (X : ℚ⟦X⟧) 0) + 1 ∧
      wkbChi D ((X : ℚ⟦X⟧) + c) 0 ≠ wkbChi D (X : ℚ⟦X⟧) 0 ∧
      wkbChi D ((X : ℚ⟦X⟧) + c) 0 -
          map ((algebraMap ℚ ℚ⟦X⟧).comp constantCoeff) (wkbChi D ((X : ℚ⟦X⟧) + c) 0) =
        wkbChi D (X : ℚ⟦X⟧) 0 -
          map ((algebraMap ℚ ℚ⟦X⟧).comp constantCoeff) (wkbChi D (X : ℚ⟦X⟧) 0) ∧
      ψ_unnorm 0 χ₀ ≠ 0 ∧
      ψ_unnorm 1 χ₁ = -(ψ_unnorm 0 χ₀ * logShiftXi 1 0 1) ∧
      ψ_unnorm 1 χ₁ ≠ ψ_unnorm 0 χ₀ * logShiftXi 1 0 1 ∧
      wkbWavefunctionOnCover 1 0 χ₁ W_logR 1 1 =
        wkbWavefunctionOnCover 1 0 χ₀ W_logR 0 1 * logShiftXi 1 0 1 ∧
      D logR₀ = R₀Inv * D R₀ ∧
      constantCoeff S₀_T1 = (4 / 3 : ℚ) ∧ constantCoeff S₀_printed_T1 = -(4 / 3 : ℚ) ∧
      S₀_T1 ≠ S₀_printed_T1 ∧
      coeff 1 S₀_T0 = -(5 / 12 : ℚ) ∧ coeff 1 S₀_printed_T0 = -(11 / 12 : ℚ) ∧
      S₀_T0 ≠ S₀_printed_T0 := by
  intro D c χ₀ χ₁ W_logR ψ_unnorm R₀ R₀Inv T₀ invDisc logR₀ T S₀_T1 S₀_printed_T1
    S₀_T0 S₀_printed_T0
  have hDc : D c = 0 := by
    rw [show c = algebraMap ℚ ℚ⟦X⟧ 2 by simp [c, map_ofNat], Derivation.map_algebraMap]
  have hc2 : constantCoeff (2 : ℚ⟦X⟧) = 2 := map_ofNat constantCoeff 2
  have hchi_c0 :
      constantCoeff (wkbChi D ((X : ℚ⟦X⟧) + c) 0) = constantCoeff (wkbChi D (X : ℚ⟦X⟧) 0) + 1 := by
    rw [wkbChi_shift_const_series D (X : ℚ⟦X⟧) hDc 0, map_add, constantCoeff_C]
    have hsmul : ((2 : ℚ)⁻¹ : ℚ) • c = 1 := by
      rw [show c = algebraMap ℚ ℚ⟦X⟧ 2 by simp [c, map_ofNat], Algebra.smul_def, ← map_mul]
      norm_num
    rw [hsmul]
  have hchi_ne : wkbChi D ((X : ℚ⟦X⟧) + c) 0 ≠ wkbChi D (X : ℚ⟦X⟧) 0 := fun heq ↦ by
    have h0 := congrArg (fun f : PowerSeries ℚ⟦X⟧ ↦ constantCoeff (constantCoeff f)) heq
    rw [hchi_c0, map_add, map_one] at h0; linarith
  have hconst_ker : ∀ a : ℚ⟦X⟧, D a = 0 → a = algebraMap ℚ ℚ⟦X⟧ (constantCoeff a) := by
    intro a ha
    ext n
    cases n with
    | zero => simp
    | succ m =>
      have hm := congrArg (coeff (m + 1)) ha
      change coeff (m + 1) (X * derivative a) = 0 at hm
      rw [coeff_succ_X_mul, coeff_derivative] at hm
      have hpos : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hc_eq : coeff (m + 1) a = 0 := (mul_eq_zero.mp hm).resolve_right hpos
      simp [hc_eq, coeff_succ_C]
  have hchi_sub := wkbChi_sub_basepoint_shift_const D constantCoeff hconst_ker (X : ℚ⟦X⟧) hDc 0
  have hψ0_ne : ψ_unnorm 0 χ₀ ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hψ1_neg : ψ_unnorm 1 χ₁ = -(ψ_unnorm 0 χ₀ * logShiftXi 1 0 1) := by
    simp only [ψ_unnorm, χ₀, χ₁, W_logR, logShiftXi_apply, sub_zero, mul_one, Int.cast_zero,
      Int.cast_one, mul_zero, add_zero, div_one]
    have hexp_pi : Complex.exp (-(1 + ↑Real.pi * Complex.I)) =
        -Complex.exp (-1 : ℂ) := by
      rw [neg_add, Complex.exp_add, Complex.exp_neg, Complex.exp_neg, Complex.exp_pi_mul_I,
        inv_neg, inv_one, mul_neg, mul_one]
    rw [hexp_pi, Complex.exp_add]
    ring
  have hψ1_ne : ψ_unnorm 1 χ₁ ≠ ψ_unnorm 0 χ₀ * logShiftXi 1 0 1 := by
    rw [hψ1_neg]
    intro heq
    exact mul_ne_zero hψ0_ne (logShiftXi_ne_zero 1 0 1)
      (by linear_combination -((1 / 2 : ℂ) * heq))
  have hwkb_cov :
      wkbWavefunctionOnCover 1 0 χ₁ W_logR 1 1 =
        wkbWavefunctionOnCover 1 0 χ₀ W_logR 0 1 * logShiftXi 1 0 1 := by
    have hdiff : wkbWavefunctionOnCover 1 0 χ₁ W_logR 1 1 =
        wkbWavefunctionOnCover 1 0 χ₀ W_logR 1 1 := by
      simp only [wkbWavefunctionOnCover_apply, χ₁, χ₀]; ring_nf
    rw [hdiff]
    simpa using corollary_log_index_q_periodicity one_ne_zero 0 χ₀ W_logR 1 0 1
  have hR₀0 : constantCoeff R₀ = (Units.mk0 (2 : ℚ) (by norm_num) : ℚ) := by simp [R₀, hc2]
  have hinv : R₀ * R₀Inv = 1 := mul_invOfUnit R₀ _ hR₀0
  have hR₀Inv0 : constantCoeff R₀Inv = 2⁻¹ := by
    have h0 := congrArg constantCoeff hinv
    simp only [map_mul, map_one, hR₀0, Units.val_mk0] at h0; linarith
  have hdisc0 : constantCoeff (R₀ - R₀Inv) = (Units.mk0 (3 / 2 : ℚ) (by norm_num) : ℚ) := by
    simp only [map_sub, hR₀0, hR₀Inv0, Units.val_mk0]; norm_num
  have hdisc_mul : (R₀ - R₀Inv) * invDisc = 1 := mul_invOfUnit (R₀ - R₀Inv) _ hdisc0
  have hinvDisc0 : constantCoeff invDisc = 2 / 3 := by
    have h0 := congrArg constantCoeff hdisc_mul
    simp only [map_mul, map_one, hdisc0, Units.val_mk0] at h0; linarith
  have h2T₀ : 2 * T₀ = R₀ + R₀Inv := by
    simp only [T₀, Algebra.smul_def]
    have h2 : (2 : ℚ⟦X⟧) * algebraMap ℚ ℚ⟦X⟧ (2 : ℚ)⁻¹ = 1 := by
      rw [show (2 : ℚ⟦X⟧) = algebraMap ℚ ℚ⟦X⟧ 2 by rw [map_ofNat], ← map_mul]; norm_num
    linear_combination (R₀ + R₀Inv) * h2
  have hT₀_const : constantCoeff T₀ = 5 / 4 := by
    simp only [T₀, constantCoeff_smul, map_add, hR₀0, hR₀Inv0, Units.val_mk0, smul_eq_mul]; norm_num
  have hR₀eq : R₀ ^ 2 - 2 * T₀ * R₀ + 1 = 0 := by rw [h2T₀]; linear_combination -hinv
  have hdisc : 2 * (R₀ - T₀) * invDisc = 1 := by
    rw [show 2 * (R₀ - T₀) = R₀ - R₀Inv by linear_combination -h2T₀]; exact hdisc_mul
  have hD_const : ∀ f : ℚ⟦X⟧, constantCoeff (D f) = 0 := fun f ↦ by
    change constantCoeff (X * derivative f) = 0; simp
  have hlog : D logR₀ = R₀Inv * D R₀ :=
    xDeriv_logDerivPrim (g := R₀Inv * D R₀) (by rw [map_mul, hD_const R₀, mul_zero])
  have hT_const : constantCoeff T = T₀ := by simp [T]
  have hT_c1 : coeff 1 T = 1 := by simp [T, coeff_succ_C]
  have hS₀_T1_eq := wkbS_one_qRiccati D T (by rwa [hT_const]) (by rwa [hT_const]) hinv hlog
  have hS₀_T1_c0 : constantCoeff S₀_T1 = 4 / 3 := by
    change constantCoeff (wkbS D logR₀ _ 1) = 4 / 3
    rw [hS₀_T1_eq, hT_const, hT_c1]
    simp only [map_sub, map_mul, map_pow, map_one, hc2, hinvDisc0, hD_const]; norm_num
  have hS₀_pr_T1_c0 : constantCoeff S₀_printed_T1 = -(4 / 3 : ℚ) := by
    simp only [S₀_printed_T1, hT_c1, map_sub, map_neg, map_mul, map_pow, map_one, hc2,
      hinvDisc0, hD_const]; norm_num
  have hS₀_T1_ne : S₀_T1 ≠ S₀_printed_T1 := fun heq ↦ by
    have h0 := congrArg constantCoeff heq; rw [hS₀_T1_c0, hS₀_pr_T1_c0] at h0; norm_num at h0
  have hR₀Inv1 : coeff 1 R₀Inv = -(1 / 4 : ℚ) := by
    have h1 : coeff 1 ((C (2 : ℚ) + X) * R₀Inv) = coeff 1 (1 : ℚ⟦X⟧) := by
      simpa [R₀, show (2 : ℚ⟦X⟧) = C 2 from rfl] using congrArg (coeff 1) hinv
    rw [add_mul, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
      coeff_one] at h1
    simp only [hR₀Inv0, one_ne_zero, ↓reduceIte] at h1; linarith
  have hDT₀_c1 : coeff 1 (D T₀) = 3 / 8 := by
    have h2c1 : coeff 1 (2 : ℚ⟦X⟧) = 0 := by rw [show (2 : ℚ⟦X⟧) = C 2 by rfl, coeff_succ_C]
    change coeff 1 (X * derivative T₀) = 3 / 8
    rw [coeff_succ_X_mul, coeff_derivative]
    simp only [Nat.cast_zero, zero_add, mul_one, T₀, coeff_smul, map_add, smul_eq_mul, hR₀Inv1,
      R₀, coeff_one_X, h2c1]; norm_num
  have hterm2 : coeff 1 (invDisc ^ 2 * (2 * T₀ * D T₀)) = 5 / 12 := by
    rw [show invDisc ^ 2 * (2 * T₀ * D T₀) = (invDisc ^ 2 * (2 * T₀)) * D T₀ by ring,
      coeff_one_mul_of_constantCoeff_zero (hD_const T₀), map_mul, map_pow, map_mul, hc2,
      hinvDisc0, hT₀_const, hDT₀_c1]; norm_num
  have hDR₀_c1 : coeff 1 (R₀Inv * D R₀) = 1 / 2 := by
    have hDR₀ : coeff 1 (D R₀) = 1 := by
      change coeff 1 (X * derivative R₀) = 1
      rw [coeff_succ_X_mul, coeff_derivative]
      simp [R₀, show coeff 1 (2 : ℚ⟦X⟧) = 0 by rw [show (2 : ℚ⟦X⟧) = C 2 by rfl, coeff_succ_C]]
    rw [coeff_one_mul_of_constantCoeff_zero (hD_const R₀), hR₀Inv0, hDR₀]; norm_num
  have hS₀_T0_c1 : coeff 1 S₀_T0 = -(5 / 12 : ℚ) := by
    change coeff 1 (wkbS D logR₀ _ 1) = -(5 / 12 : ℚ)
    rw [wkbS_one_qRiccati D (C T₀) (by simpa using hR₀eq) (by simpa using hdisc) hinv hlog]
    simp only [constantCoeff_C, coeff_succ_C, mul_zero, zero_sub, map_neg, hterm2]
  have hS₀_pr_T0_c1 : coeff 1 S₀_printed_T0 = -(11 / 12 : ℚ) := by
    simp only [S₀_printed_T0, map_sub, map_neg, hDR₀_c1, hterm2]; norm_num
  have hS₀_T0_ne : S₀_T0 ≠ S₀_printed_T0 := fun heq ↦ by
    have h1 := congrArg (coeff 1) heq; rw [hS₀_T0_c1, hS₀_pr_T0_c1] at h1; norm_num at h1
  exact ⟨hDc, hchi_c0, hchi_ne, hchi_sub, hψ0_ne, hψ1_neg, hψ1_ne, hwkb_cov, hlog,
    hS₀_T1_c0, hS₀_pr_T1_c0, hS₀_T1_ne, hS₀_T0_c1, hS₀_pr_T0_c1, hS₀_T0_ne⟩

/-! ### 4. Fock–Goncharov Cross-Ratios for $q$-Difference Equations -/

/-- Counterexample for the $q$-Wronskian Fock–Goncharov cross-ratios:
1. In opposite-signature transport with $\Psi' = I_2$, $Y = 1$, $\xi_{\mathfrak{b}} = 2$,
   $\xi_{\mathfrak{b}'} = 1$, $\ell = 1$, $\ell' = 0$, the cross-ratio is $1/2 \neq 2 =
   Y^{-2} \xi_{\mathfrak{b}}^{\ell} \xi_{\mathfrak{b}'}^{-\ell'}$.
2. In same-signature transport with $\Psi' = I_2$, $Y = \xi_{\mathfrak{b}} = \xi_{\mathfrak{b}'} =
   1$, $\ell = \ell' = 0$, the cross-ratio is $-1 \neq 1$. -/
theorem erratum_qFG_case1_and_case2 :
    let Ψ' : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Ψ₁ := Ψ' * (stokesMatrix 1 0 * (transportOffDiag 1)⁻¹ * (stokesMatrix 2 1)⁻¹)
    let Ψ₂ := Ψ' * (stokesMatrix 1 0 * (transportDiag 1)⁻¹ * (stokesMatrix 1 0)⁻¹)
    Ψ'.det ≠ 0 ∧
      fgCrossRatio (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) (fun i ↦ Ψ₁ i 1) (fun i ↦ Ψ₁ i 0) = 1 / 2 ∧
      (1 : ℂ) ^ (-2 : ℤ) * (2 : ℂ) ^ (1 : ℤ) * (1 : ℂ) ^ (-(0 : ℤ)) = 2 ∧
      fgCrossRatio (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) (fun i ↦ Ψ₁ i 1) (fun i ↦ Ψ₁ i 0) ≠
        (1 : ℂ) ^ (-2 : ℤ) * (2 : ℂ) ^ (1 : ℤ) * (1 : ℂ) ^ (-(0 : ℤ)) ∧
      fgCrossRatio (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) (fun i ↦ Ψ₂ i 1) (fun i ↦ Ψ₂ i 0) = -1 ∧
      fgCrossRatio (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) (fun i ↦ Ψ₂ i 1) (fun i ↦ Ψ₂ i 0) ≠ 1 := by
  intro Ψ' Ψ₁ Ψ₂
  have hdet : Ψ'.det ≠ 0 := by simp [Ψ']
  have h1 := (fgCrossRatio_qDE_case1 (Ψ' := Ψ') hdet one_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
    one_ne_zero 1 0).2.2.2
  have hfg1 :
      fgCrossRatio (fun i ↦ Ψ' i 1) (fun i ↦ Ψ' i 0) (fun i ↦ Ψ₁ i 1) (fun i ↦ Ψ₁ i 0) = 1 / 2 :=
    by rw [h1]; norm_num
  have hpr1 : (1 : ℂ) ^ (-2 : ℤ) * (2 : ℂ) ^ (1 : ℤ) * (1 : ℂ) ^ (-(0 : ℤ)) = 2 := by norm_num
  have h2 := (fgCrossRatio_qDE_case2 (Ψ' := Ψ') hdet one_ne_zero 1 1 0 0).2.2.2.2
  exact ⟨hdet, hfg1, hpr1, by rw [hfg1, hpr1]; norm_num, h2, by rw [h2]; norm_num⟩

/-! ### 5. $q$-Airy and $q$-Airy$_\kappa$ Monodromy Trace Sign and Birkhoff Cosine Argument -/

/-- Counterexample for the $q$-Airy and $q$-Airy$_\kappa$ monodromy traces:
1. At $\xi = Y = Y_1 = Y_2 = 1$, both `qAiryMonodromy 1 1` and `qAiryKappaMonodromy 1 1 1` have
   trace $+2 \neq -2 = -Y^{-2} - Y^2$.
2. At $\mu = 1$ and $\hbar = 2$, the Birkhoff local monodromy trace equals
   $2\cos(2\pi\mu/\hbar) = -2$, whereas $2\cos(2\pi i\mu/\hbar) = 2\cosh\pi > 0 \neq -2$. -/
theorem erratum_qAiry_and_qAiryKappa_monodromy_sign :
    (qAiryMonodromy 1 1).det = 1 ∧ (qAiryMonodromy 1 1).trace = 2 ∧
      (qAiryMonodromy 1 1).trace ≠ -((1 : ℂ)⁻¹ ^ 2) - (1 : ℂ) ^ 2 ∧
      (qAiryKappaMonodromy 1 1 1).det = 1 ∧ (qAiryKappaMonodromy 1 1 1).trace = 2 ∧
      (qAiryKappaMonodromy 1 1 1).trace ≠ -((1 : ℂ) * 1)⁻¹ - (1 : ℂ) * 1 ∧
      (birkhoffKappaMonodromy 2 1 1 1).trace = 2 * Complex.cos (2 * Real.pi * 1 / 2) ∧
      2 * Complex.cos (2 * Real.pi * 1 / 2) = -2 ∧
      2 * Complex.cos (2 * Real.pi * Complex.I * 1 / 2) = ((2 * Real.cosh Real.pi : ℝ) : ℂ) ∧
      (birkhoffKappaMonodromy 2 1 1 1).trace ≠
        2 * Complex.cos (2 * Real.pi * Complex.I * 1 / 2) := by
  have htr1 : (qAiryMonodromy 1 1).trace = 2 := by rw [trace_qAiryMonodromy]; norm_num
  have htr2 : (qAiryKappaMonodromy 1 1 1).trace = 2 := by rw [trace_qAiryKappaMonodromy]; norm_num
  have hbirk : (birkhoffKappaMonodromy 2 1 1 1).trace = 2 * Complex.cos (2 * Real.pi * 1 / 2) :=
    trace_birkhoffKappaMonodromy_self (by simp : (1 : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0)
  have hcos : 2 * Complex.cos (2 * Real.pi * 1 / 2) = -2 := by
    rw [show (2 * Real.pi * 1 / 2 : ℂ) = Real.pi by ring, Complex.cos_pi]; norm_num
  have hcosh :
      2 * Complex.cos (2 * Real.pi * Complex.I * 1 / 2) = ((2 * Real.cosh Real.pi : ℝ) : ℂ) := by
    rw [show (2 * Real.pi * Complex.I * 1 / 2 : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.cos_mul_I, ← Complex.ofReal_cosh]; push_cast; ring
  have hne_birk :
      (birkhoffKappaMonodromy 2 1 1 1).trace ≠
        2 * Complex.cos (2 * Real.pi * Complex.I * 1 / 2) := by
    rw [hbirk, hcos, hcosh]; intro heq
    have hre := congrArg Complex.re heq
    simp only [Complex.neg_re, Complex.re_ofNat, Complex.ofReal_re] at hre
    linarith [Real.cosh_pos Real.pi]
  exact ⟨det_qAiryMonodromy 1 one_ne_zero, htr1, by rw [htr1]; norm_num,
    det_qAiryKappaMonodromy 1 one_ne_zero one_ne_zero, htr2, by rw [htr2]; norm_num,
    hbirk, hcos, hcosh, hne_birk⟩

/-! ### 6. Involutive Potential Factor for the Ramanujan $q$-Difference Equation -/

private lemma norm_qPochhammer_ge_half_pow {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) (n : ℕ) :
    (1 / 2 : ℝ) ^ n ≤ ‖TauCeti.qPochhammer q q n‖ := by
  induction n with
  | zero => simp [TauCeti.qPochhammer_zero]
  | succ k ih =>
    rw [TauCeti.qPochhammer_succ, norm_mul, pow_succ]
    have hpow : ‖q * q ^ k‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_pow, ← pow_succ']
      calc ‖q‖ ^ (k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg q) hq (k + 1)
        _ ≤ (1 / 2 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos k)
        _ = 1 / 2 := pow_one _
    have hfac : (1 / 2 : ℝ) ≤ ‖1 - q * q ^ k‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (q * q ^ k); rw [norm_one] at htri; linarith
    exact mul_le_mul ih hfac (by norm_num) (norm_nonneg _)

private lemma norm_ramanujanCoeff_le_one {q : ℂ} (hq : ‖q‖ ≤ 1 / 2) (n : ℕ) :
    ‖ramanujanCoeff q n‖ ≤ 1 := by
  rw [ramanujanCoeff_apply, norm_div, norm_mul, norm_pow, norm_pow, norm_neg, norm_one, one_pow,
    mul_one]
  have hden := norm_qPochhammer_ge_half_pow hq n
  have hden_pos : 0 < ‖TauCeti.qPochhammer q q n‖ := lt_of_lt_of_le (by positivity) hden
  have hnum : ‖q‖ ^ (n ^ 2) ≤ (1 / 2 : ℝ) ^ n :=
    le_trans (pow_le_pow_of_le_one (norm_nonneg q) (by linarith) (by nlinarith))
      (pow_le_pow_left₀ (norm_nonneg q) hq n)
  exact (div_le_one hden_pos).mpr (le_trans hnum hden)

/-- Counterexample for the involutive reduction of the Ramanujan $q$-difference equation:
1. On the classical ($q = 1$) $\mathbb{C}^3$ mirror curve $1 - Y + x Y^2 = 0$ at $x = 1$, the root
   $Y = \frac{1 + i\sqrt{3}}{2}$ satisfies $Y + Y^{-1} = 1 \neq 2$, while $y + y^{-1} = 2$ has
   unique root $y = 1$ with $1 - y + y^2 = 1 \neq 0$.
2. On the analytic universal-cover solution with $\hbar = -1$ ($\mathrm{Re}\,\hbar < 0$), the exact
   involutive potential factor is $e^{-1/4} e^{-u/2}$ ($e^{-1/4} \neq 2$ at $u = 0$), and
   $\psi(-2) \neq 0$ violates $\psi(u+\hbar) + \psi(u-\hbar) = 2 e^{-u/2} \psi(u)$. -/
theorem erratum_ramanujan_involutive_factor :
    let y₀ : ℂ := (1 + Complex.I * Real.sqrt 3) / 2
    let ψ : ℂ → ℂ := fun v ↦
      (ramanujanGaugeFactor (-1) v)⁻¹ * ramanujanFunc (Complex.exp (-1)) (Complex.exp v)
    y₀ ≠ 0 ∧ 1 - y₀ + (1 : ℂ) * y₀ ^ 2 = 0 ∧ y₀ + y₀⁻¹ = 1 ∧ y₀ + y₀⁻¹ ≠ 2 * (1 : ℂ)⁻¹ ∧
      (∀ y : ℂ, y ≠ 0 → y + y⁻¹ = 2 * (1 : ℂ)⁻¹ → y = 1 ∧ 1 - y + (1 : ℂ) * y ^ 2 ≠ 0) ∧
      (∀ u : ℂ,
        ψ (u + (-1)) + ψ (u - (-1)) =
          Complex.exp ((-1 : ℂ) / 4) * Complex.exp (-u / 2) * ψ u) ∧
      Complex.exp ((-1 : ℂ) / 4) * Complex.exp (-(0 : ℂ) / 2) = Complex.exp (-1 / 4 : ℂ) ∧
      Complex.exp (-1 / 4 : ℂ) ≠ 2 ∧ ψ (-2) ≠ 0 ∧
      ψ ((-2 : ℂ) + (-1)) + ψ ((-2 : ℂ) - (-1)) ≠ 2 * Complex.exp (-(-2 : ℂ) / 2) * ψ (-2) := by
  intro y₀ ψ
  have hsqrt3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcurve0 : 1 - y₀ + (1 : ℂ) * y₀ ^ 2 = 0 := by
    simp only [y₀]; linear_combination (1 / 4 : ℂ) * (Complex.I ^ 2 * hsqrt3 + 3 * Complex.I_sq)
  have hy₀_ne : y₀ ≠ 0 := fun h ↦ by rw [h] at hcurve0; norm_num at hcurve0
  have hinv0 : y₀ + y₀⁻¹ = 1 := by
    have hmir := (ramanujan_mirrorCurve_iff (s := 1) one_ne_zero hy₀_ne).mpr
    rw [inv_one, one_mul, one_pow] at hmir; exact inv_one (G := ℂ) ▸ hmir hcurve0
  have huniq :
      ∀ y : ℂ, y ≠ 0 → y + y⁻¹ = 2 * (1 : ℂ)⁻¹ → y = 1 ∧ 1 - y + (1 : ℂ) * y ^ 2 ≠ 0 := by
    intro y hy heq; have hmul := congrArg (fun z : ℂ ↦ y * z) heq
    rw [mul_add, mul_inv_cancel₀ hy] at hmul
    have hsq : (y - 1) ^ 2 = 0 := by simp only [inv_one, mul_one] at hmul; linear_combination hmul
    have hy1 : y = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact ⟨hy1, by rw [hy1]; norm_num⟩
  have hsol : ∀ u : ℂ, ψ (u + (-1)) + ψ (u - (-1)) =
      Complex.exp ((-1 : ℂ) / 4) * Complex.exp (-u / 2) * ψ u :=
    fun u ↦ ramanujanFunc_involutive_solves (by norm_num : (-1 : ℂ).re < 0) u
  have hexp_ne : Complex.exp (-1 / 4 : ℂ) ≠ 2 := by
    intro heq; have hn := congrArg norm heq
    rw [show (-1 / 4 : ℂ) = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal] at hn
    have hlt : Real.exp (-1 / 4 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    norm_num at hn; linarith
  have hegt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hq_norm : ‖Complex.exp (-1 : ℂ)‖ ≤ 1 / 2 := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, Complex.norm_exp_ofReal, Real.exp_neg]
    linarith [inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hegt2]
  have hx_norm : ‖Complex.exp (-2 : ℂ)‖ ≤ 1 / 4 := by
    rw [show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_exp_ofReal,
      show Real.exp (-2 : ℝ) = (Real.exp (-1 : ℝ)) ^ 2 by rw [← Real.exp_nat_mul]; norm_num,
      Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      linarith [inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hegt2]
    nlinarith [show 0 ≤ (Real.exp 1)⁻¹ by positivity]
  have hram_ne : ramanujanFunc (Complex.exp (-1)) (Complex.exp (-2)) ≠ 0 := by
    rw [ramanujanFunc_apply]
    have hsum := summable_ramanujanSeries (lt_of_le_of_lt hq_norm (by norm_num)) (Complex.exp (-2))
    rw [hsum.tsum_eq_zero_add]; simp only [ramanujanCoeff_zero, pow_zero, mul_one]
    have htail_sum := (summable_nat_add_iff 1).mpr hsum
    have hgeom : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ (n + 1)) := by
      simpa [pow_succ'] using (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).mul_left (1 / 4 : ℝ)
    have hbd : ∀ n : ℕ, ‖ramanujanCoeff (Complex.exp (-1)) (n + 1) * Complex.exp (-2) ^ (n + 1)‖ ≤
        (1 / 4 : ℝ) ^ (n + 1) := fun n ↦ by
      rw [norm_mul, norm_pow]
      simpa using mul_le_mul (norm_ramanujanCoeff_le_one hq_norm (n + 1))
        (pow_le_pow_left₀ (norm_nonneg _) hx_norm (n + 1)) (by positivity) (by norm_num)
    have htail_le :
        ‖∑' n : ℕ, ramanujanCoeff (Complex.exp (-1)) (n + 1) * Complex.exp (-2) ^ (n + 1)‖ ≤
          1 / 3 := by
      have h1 := norm_tsum_le_tsum_norm htail_sum.norm
      have h2 := htail_sum.norm.tsum_le_tsum hbd hgeom
      have h3 : (∑' n : ℕ, (1 / 4 : ℝ) ^ (n + 1)) = 1 / 3 := by
        simp_rw [pow_succ']
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      linarith
    intro heq; rw [eq_neg_of_add_eq_zero_right heq, norm_neg, norm_one] at htail_le; linarith
  have hψ_ne : ψ (-2) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (ramanujanGaugeFactor_ne_zero (-1) (-2))) hram_ne
  have hψ_fail :
      ψ ((-2 : ℂ) + (-1)) + ψ ((-2 : ℂ) - (-1)) ≠ 2 * Complex.exp (-(-2 : ℂ) / 2) * ψ (-2) := by
    rw [hsol (-2)]; intro heq
    have h1 := mul_right_cancel₀ (Complex.exp_ne_zero (-(-2 : ℂ) / 2)) (mul_right_cancel₀ hψ_ne heq)
    exact hexp_ne (by simpa using h1)
  exact ⟨hy₀_ne, hcurve0, hinv0, by rw [hinv0]; norm_num, huniq, hsol, by simp, hexp_ne, hψ_ne,
    hψ_fail⟩

/-! ### 7. Resolved Conifold Branch Points, Equivariant Trace, Half-Monodromy, and D-Brane Power -/

/-- Exact repaired half-monodromy matrix for the resolved conifold: replacing $(S^{(0)})^{-1}$ by
$S^{(0)}$ in $(S^{(-1)}(\xi_1))^{-1} \tilde{U}(X_B)^{-1} S^{(0)} U(X_A)^{-1}$ produces $(0,0)$
entry $0$, off-diagonal entries $-i X_A X_B$ and $-i (X_A X_B)^{-1}$, and $(1,1)$ entry
$(X_A / X_B)(1 - \xi_1^{-1} X_B^2)$. -/
theorem conifoldHalfMonodromy_corrected_eq {ξ₁ XA XB : ℂ} (hξ₁ : ξ₁ ≠ 0) (hXA : XA ≠ 0)
    (hXB : XB ≠ 0) :
    stokesMatrixInv ξ₁ (-1) * (transportDiag XB)⁻¹ * stokesMatrix 1 0 *
        (transportOffDiag XA)⁻¹ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 0
        | 0, 1 => -Complex.I * XA * XB
        | 1, 0 => -Complex.I / (XA * XB)
        | 1, 1 => XA / XB * (1 - ξ₁⁻¹ * XB ^ 2) := by
  rw [transportDiag_inv_eq hXB, transportOffDiag_inv_eq hXA]
  refine Matrix.ext fun i j ↦ ?_
  match i, j with
  | 0, 0 => simp [Matrix.mul_apply, Fin.sum_univ_two]
  | 0, 1 => simp [Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; simp
  | 1, 0 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrixInv_apply, transportDiag_apply,
      stokesMatrix_apply, Matrix.neg_apply, transportOffDiag_apply, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add, neg_zero]
    field_simp [hXA, hXB]; ring_nf; simp
  | 1, 1 =>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, stokesMatrixInv_apply, transportDiag_apply,
      stokesMatrix_apply, Matrix.neg_apply, transportOffDiag_apply, Matrix.of_apply, Fin.isValue,
      ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add, neg_zero,
      _root_.zpow_neg_one, zpow_zero]
    field_simp [hξ₁, hXB]; ring_nf; simp; ring

/-- Counterexamples for the resolved conifold WKB curve, monodromy, half-monodromy, and D-brane
charge identification:
1. At $Q = 1/2$, $w = 1$ ($x = 1 = (1 - 2Q^2 + \sqrt{1 - 4Q^2}) / (2Q^2)$), $Q^{-1}(w + w^{-1}) =
   4 \notin \{1, -1\}$, so $w = 1$ is not a branch point of $y + y^{-1} = 2 Q^{-1}(w + w^{-1})$.
2. At $c_1 = c_2 = X_A = X_B = 1$, `equivariantTrace` of $M_{\mathcal{PP}'}$ equals $4 \neq 3 =
   X_B^2 + X_B^{-2} + X_A^2 / X_B^2$.
3. At $\xi_1 = X_A = X_B = 1$, the product with $(S^{(0)})^{-1}$ has $(0,0)$ entry $1 \neq 0$ and
   trace $2 \neq 0$, whereas replacing $(S^{(0)})^{-1}$ with $S^{(0)}$ gives $(0,0)$ entry $0$ and
   trace $0$.
4. At $X_A = 1$, $X_B = 2$ ($X_{\gamma_1} = 16$, $X_{\gamma_2} = 1$), $(X_A / X_B)^4 = 1/16 \neq
   16 = X_{\gamma_1} X_{\gamma_2}$, while $(X_A / X_B)^4 = (X_{\gamma_1} X_{\gamma_2})^{-1}$. -/
theorem erratum_conifold_branchPoints_halfMonodromy_equivTrace :
    let Q : ℂ := 1 / 2
    let w : ℂ := 1
    let M_PP' : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℂ) :=
      stokesMatrixLaurentInv 1 (-1) * (transportDiagLaurent 1)⁻¹ *
        stokesMatrixLaurent 1 0 * (transportOffDiagLaurent 1)⁻¹ *
        stokesMatrixLaurentInv 1 0 * transportDiagLaurent 1 *
        stokesMatrixLaurent 1 1 * transportOffDiagLaurent 1
    let M_P_printed : Matrix (Fin 2) (Fin 2) ℂ :=
      stokesMatrixInv 1 (-1) * (transportDiag 1)⁻¹ * stokesMatrixInv 1 0 * (transportOffDiag 1)⁻¹
    let M_P_corrected : Matrix (Fin 2) (Fin 2) ℂ :=
      stokesMatrixInv 1 (-1) * (transportDiag 1)⁻¹ * stokesMatrix 1 0 * (transportOffDiag 1)⁻¹
    let XA : ℂ := 1; let XB : ℂ := 2
    let Xγ₁ : ℂ := XB ^ 4 / XA ^ 2; let Xγ₂ : ℂ := XA ^ (-2 : ℤ)
    1 - 4 * Q ^ 2 = 0 ∧ (1 - 2 * Q ^ 2 + 0) / (2 * Q ^ 2) = w ^ 2 ∧
      2 * Q⁻¹ * (w + w⁻¹) = 8 ∧ Q⁻¹ * (w + w⁻¹) = 4 ∧
      (∀ y : ℂ, (w, y) ∈ wkbCurve (fun z ↦ Q⁻¹ * (z + z⁻¹)) → y ≠ y⁻¹) ∧
      M_PP'.det = 1 ∧ equivariantTrace M_PP' = 4 ∧
      equivariantTrace M_PP' ≠ (1 : ℂ) ^ 2 + (1 : ℂ)⁻¹ ^ 2 + (1 : ℂ) ^ 2 / (1 : ℂ) ^ 2 ∧
      M_P_printed 0 0 = 1 ∧ M_P_printed 0 0 ≠ 0 ∧
      M_P_printed.trace = 2 ∧ M_P_printed.trace ≠ 0 ∧
      M_P_corrected 0 0 = 0 ∧ M_P_corrected.trace = 0 ∧
      Xγ₁ = 16 ∧ Xγ₂ = 1 ∧ (XA / XB) ^ 4 = 1 / 16 ∧
      (XA / XB) ^ 4 ≠ Xγ₁ * Xγ₂ ∧ (XA / XB) ^ 4 = (Xγ₁ * Xγ₂)⁻¹ := by
  intro Q w M_PP' M_P_printed M_P_corrected XA XB Xγ₁ Xγ₂
  have hbp : ∀ y : ℂ, (w, y) ∈ wkbCurve (fun z ↦ Q⁻¹ * (z + z⁻¹)) → y ≠ y⁻¹ := fun y hy heq ↦ by
    have hiff := (wkbCurve_branchPoint_iff hy).mp heq; norm_num [Q, w] at hiff
  have hdet_PP' : M_PP'.det = 1 := by
    simp only [M_PP', transportDiagLaurent_inv_eq one_ne_zero,
      transportOffDiagLaurent_inv_eq one_ne_zero, Matrix.det_mul, det_stokesMatrixLaurentInv,
      det_stokesMatrixLaurent, det_transportDiagLaurent one_ne_zero,
      det_transportDiagLaurent (inv_ne_zero one_ne_zero),
      det_transportOffDiagLaurent one_ne_zero, Matrix.det_neg, Fintype.card_fin]; norm_num
  have htr_PP' : M_PP'.trace =
      LaurentPolynomial.C 4 - LaurentPolynomial.T 1 - LaurentPolynomial.T (-1) := by
    have hdiag1 : transportDiagLaurent 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
    have hI_sq : LaurentPolynomial.C Complex.I * LaurentPolynomial.C Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have hT_inv_mul : LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.T (1 : ℤ) =
        (1 : LaurentPolynomial ℂ) := by rw [← LaurentPolynomial.T_add]; simp
    set A := stokesMatrixLaurentInv 1 (-1) * stokesMatrixLaurent 1 0 *
      (-transportOffDiagLaurent 1)
    set B := stokesMatrixLaurentInv 1 0 * stokesMatrixLaurent 1 1 * transportOffDiagLaurent 1
    have hM_AB : M_PP' = A * B := by
      simp only [M_PP', A, B, transportOffDiagLaurent_inv_eq one_ne_zero, hdiag1, inv_one,
        Matrix.mul_one, Matrix.mul_assoc]
    have hA : A = Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => -LaurentPolynomial.C Complex.I
        | 1, 0 => -LaurentPolynomial.C Complex.I | 1, 1 => 1 - LaurentPolynomial.T (-1) := by
      refine Matrix.ext fun i j ↦ ?_
      match i, j with
      | 0, 0 => simp [A, Matrix.mul_apply, Fin.sum_univ_two]
      | 0, 1 | 1, 0 =>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination LaurentPolynomial.C Complex.I * hI_sq
      | 1, 1 =>
        simp [A, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination (LaurentPolynomial.T (R := ℂ) (-1 : ℤ) - (1 : LaurentPolynomial ℂ)) *
          hI_sq
    have hB : B = Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 0 | 0, 1 => LaurentPolynomial.C Complex.I
        | 1, 0 => LaurentPolynomial.C Complex.I | 1, 1 => 1 - LaurentPolynomial.T 1 := by
      refine Matrix.ext fun i j ↦ ?_
      match i, j with
      | 0, 0 => simp [B, Matrix.mul_apply, Fin.sum_univ_two]
      | 0, 1 | 1, 0 =>
        simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination -LaurentPolynomial.C Complex.I * hI_sq
      | 1, 1 =>
        simp [B, Matrix.mul_apply, Fin.sum_univ_two]
        linear_combination (LaurentPolynomial.T (R := ℂ) (1 : ℤ) - (1 : LaurentPolynomial ℂ)) *
          hI_sq
    rw [hM_AB, hA, hB, Matrix.trace_fin_two,
      show LaurentPolynomial.C (4 : ℂ) = 4 from map_ofNat _ 4]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, mul_zero,
      zero_add, neg_mul]
    linear_combination -2 * hI_sq + hT_inv_mul
  have heqTr : equivariantTrace M_PP' = 4 := by rw [equivariantTrace_def, htr_PP']; simp
  have hpr_eq : M_P_printed =
      stokesMatrixInv 1 (-1) * stokesMatrixInv 1 0 * (-transportOffDiag 1) := by
    dsimp [M_P_printed]
    rw [transportDiag_one, inv_one, Matrix.mul_one, transportOffDiag_inv_eq one_ne_zero]
  have hpr00 : M_P_printed 0 0 = 1 := by rw [hpr_eq]; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hpr_tr : M_P_printed.trace = 2 := by
    rw [hpr_eq, Matrix.trace_fin_two]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring_nf
  have hcorr : M_P_corrected = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => -Complex.I | 1, 0 => -Complex.I | 1, 1 => 0 := by
    simpa [M_P_corrected] using
      conifoldHalfMonodromy_corrected_eq one_ne_zero one_ne_zero one_ne_zero
  exact ⟨by norm_num [Q], by norm_num [Q, w], by norm_num [Q, w], by norm_num [Q, w], hbp,
    hdet_PP', heqTr, by rw [heqTr]; norm_num, hpr00, by rw [hpr00]; norm_num, hpr_tr,
    by rw [hpr_tr]; norm_num, by rw [hcorr]; simp, by rw [hcorr, Matrix.trace_fin_two]; simp,
    by norm_num [Xγ₁, XA, XB], by norm_num [Xγ₂, XA], by norm_num [XA, XB],
    by norm_num [Xγ₁, Xγ₂, XA, XB], by norm_num [Xγ₁, Xγ₂, XA, XB]⟩

/-- Counterexamples for the resolved conifold involutive gauge reduction, mirror-curve
reparameterization, and exponential D-brane charge relations:
1. At $\hbar = 1$, $Q = 4$, $u = 0$ ($x = 1$), the printed gauge factor
   $g_{\mathrm{printed}}(u) = \exp(+\frac{\log Q}{2\hbar} u + \frac{u(u - \hbar)}{4\hbar})$ gives
   $g_{\mathrm{printed}}(\hbar) = 2 \neq 1/2 = \sqrt{x / Q}\,g_{\mathrm{printed}}(0)$, whereas
   `conifoldGaugeFactor 1 4 1 = (1 / 4) * conifoldGaugeFactor 1 4 (-1)`.
2. For the constant solution $\phi \equiv 1$ of `IsQHypergeometricSolution (exp (-1)) (exp (-1))`
   ($Q = q = e^{-1}$), the reduced cover wavefunction $\psi(v) = F(v)^{-1}$ satisfies
   $\psi(-1) + \psi(1) = e^{-1/4}(e + 1)\psi(0) \neq 2 e (e + 1)\psi(0)$; on the classical curve at
   $Q = 1$, $w = 1$, $y = 2 + \sqrt{3} \in \Sigma$, setting $y' = y / 2$ with $Q' = Q = 1$ gives
   $y' + 1 / (Q' y') \neq 2 = 1 + w^2$, whereas $Q' = 4 / Q^2 = 4$ gives equality.
3. At $\hbar = -1$, $\log\tau = 0$, omitting $1/\hbar$ gives $e^{2\pi^2} \neq e^{-2\pi^2} =
   X_{\gamma_2}$ and $(e^{\pi^2/2})^4 \neq X_{\gamma_1} X_{\gamma_2}$, while
   $X_{D0} X_{D2_b}^{-1} = e^{6\pi^2}$ equals neither $X_{\gamma_1} X_{\gamma_2} = e^{-2\pi^2}$ nor
   $(X_{\gamma_1} X_{\gamma_2})^{-1} = e^{2\pi^2} = X_{D0} X_{D2_b}$. -/
theorem erratum_conifold_involutive_and_dBrane :
    let g_printed : ℂ → ℂ := fun u ↦
      Complex.exp ((Complex.log (4 : ℂ) / 2) * u + u * (u - 1) / 4)
    let q : ℂ := Complex.exp (-1)
    let ψ : ℂ → ℂ := fun v ↦ (conifoldGaugeFactor (-1) q v)⁻¹ * (1 : ℂ)
    let y : ℂ := 2 + (Real.sqrt 3 : ℂ)
    let y' : ℂ := (1 / 2 : ℂ) * 1 * y
    g_printed 0 = 1 ∧ g_printed 1 = 2 ∧ g_printed 1 ≠ (1 / 2 : ℂ) * g_printed 0 ∧
      conifoldGaugeFactor 1 4 1 = (1 / 4 : ℂ) * conifoldGaugeFactor 1 4 (-1) ∧
      IsQHypergeometricSolution q q (fun _ ↦ 1) ∧ ψ 0 = 1 ∧
      ψ (0 + (-1)) + ψ (0 - (-1)) =
        Complex.exp (-1 / 4 : ℂ) * (Complex.exp 1 + 1) * ψ 0 ∧
      ψ (0 + (-1)) + ψ (0 - (-1)) ≠
        2 * q⁻¹ * (q⁻¹ * Complex.exp 0 + Complex.exp 0) * ψ 0 ∧
      ((1 : ℂ), y) ∈ wkbCurve (conifoldPotential 1) ∧
      y' + (1 : ℂ) ^ 2 / ((1 : ℂ) * y') ≠ 1 + (1 : ℂ) ^ 2 ∧
      y' + (1 : ℂ) ^ 2 / ((4 / (1 : ℂ) ^ 2) * y') = 1 + (1 : ℂ) ^ 2 ∧
      Complex.exp (2 * Real.pi ^ 2) ≠ conifoldXGamma2 (-1) 0 ∧
      Complex.exp (Real.pi ^ 2 / 2) ^ 4 ≠ conifoldXGamma1 (-1) 0 * conifoldXGamma2 (-1) 0 ∧
      conifoldXD0 (-1) * (conifoldXD2b (-1) 0)⁻¹ ≠
        conifoldXGamma1 (-1) 0 * conifoldXGamma2 (-1) 0 ∧
      conifoldXD0 (-1) * (conifoldXD2b (-1) 0)⁻¹ ≠
        (conifoldXGamma1 (-1) 0 * conifoldXGamma2 (-1) 0)⁻¹ ∧
      conifoldXD0 (-1) * conifoldXD2b (-1) 0 =
        (conifoldXGamma1 (-1) 0 * conifoldXGamma2 (-1) 0)⁻¹ := by
  intro g_printed q ψ y y'
  have hg0 : g_printed 0 = 1 := by simp [g_printed]
  have hg1 : g_printed 1 = 2 := by
    simp only [g_printed, mul_one, sub_self, mul_zero, zero_div, add_zero]
    have h4 : (4 : ℂ) = (2 : ℂ) ^ 2 := by norm_num
    have hlog4 : Complex.log (4 : ℂ) / 2 = Complex.log (2 : ℂ) := by
      have hre : (0 : ℝ) < 2 := by norm_num
      have hexp : Complex.exp (2 * Complex.log (2 : ℂ)) = 4 := by
        rw [show (2 : ℂ) * Complex.log 2 = ((2 : ℕ) : ℂ) * Complex.log 2 by norm_num,
          Complex.exp_nat_mul, Complex.exp_log (by norm_num)]; norm_num
      have him : (2 * Complex.log (2 : ℂ)).im = 0 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num),
          ← Complex.ofReal_mul, Complex.ofReal_im]
      rw [← hexp, Complex.log_exp (by rw [him]; linarith [Real.pi_pos])
        (by rw [him]; exact Real.pi_nonneg)]
      ring
    rw [hlog4, Complex.exp_log (by norm_num)]
  have hg_shift := conifoldGaugeFactor_centered_shift one_ne_zero (by norm_num : (4 : ℂ) ≠ 0) 0
  simp only [zero_add, zero_sub, Complex.exp_zero] at hg_shift
  have hsol_const : IsQHypergeometricSolution q q (fun _ ↦ 1) := by
    rw [isQHypergeometricSolution_iff]
    intro x; simp [div_eq_inv_mul]
  have hψ0 : ψ 0 = 1 := by simp [ψ, conifoldGaugeFactor_apply]
  have hq_ne : q ≠ 0 := Complex.exp_ne_zero _
  have hlog_q : Complex.log q = -1 := by
    dsimp [q]
    exact Complex.log_exp (by simp only [neg_im, one_im, neg_zero]; linarith [Real.pi_pos])
      (by simp only [neg_im, one_im, neg_zero]; exact Real.pi_nonneg)
  have hψ_eq : ψ (0 + (-1)) + ψ (0 - (-1)) =
      Complex.exp (-1 / 4 : ℂ) * (Complex.exp 1 + 1) * ψ 0 := by
    have hcov := isQHypergeometricSolution_cover_involutive (by norm_num : (-1 : ℂ) ≠ 0) hq_ne
      hsol_const 0
    dsimp only at hcov
    rw [hcov, hlog_q]
    congr 2
    · congr 1; ring
    · simp
  have hψ_ne : ψ (0 + (-1)) + ψ (0 - (-1)) ≠
      2 * q⁻¹ * (q⁻¹ * Complex.exp 0 + Complex.exp 0) * ψ 0 := by
    rw [hψ_eq, hψ0]
    simp only [q, Complex.exp_neg, inv_inv, Complex.exp_zero, mul_one]
    intro heq
    have hfac_ne : (Complex.exp 1 + 1 : ℂ) ≠ 0 := by
      intro h0
      have hr := congrArg Complex.re h0
      rw [Complex.add_re, Complex.one_re, Complex.zero_re,
        show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, Complex.exp_ofReal_re] at hr
      linarith [Real.exp_pos 1]
    have h1 := mul_right_cancel₀ hfac_ne heq
    have hre := congrArg Complex.re h1
    rw [show (-1 / 4 : ℂ) = ((-1 / 4 : ℝ) : ℂ) by push_cast; ring,
      show (1 : ℂ) = ((1 : ℝ) : ℂ) by norm_num, Complex.exp_ofReal_re,
      show (2 : ℂ) * Complex.exp ((1 : ℝ) : ℂ) = ((2 * Real.exp 1 : ℝ) : ℂ) by
        rw [Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; rfl,
      Complex.ofReal_re] at hre
    have h1lt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 / 4 : ℝ) < 0), h1lt]
  have hsqrt3_sq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hy_prod : y * (2 - (Real.sqrt 3 : ℂ)) = 1 := by
    dsimp [y]; linear_combination -hsqrt3_sq
  have hy_ne : y ≠ 0 := left_ne_zero_of_mul_eq_one hy_prod
  have hy_inv : y⁻¹ = 2 - (Real.sqrt 3 : ℂ) := eq_inv_of_mul_eq_one_right hy_prod |>.symm
  have hwkb_y : ((1 : ℂ), y) ∈ wkbCurve (conifoldPotential 1) := by
    rw [mem_wkbCurve, conifoldPotential_apply, hy_inv]
    exact ⟨one_ne_zero, hy_ne, by dsimp [y]; ring⟩
  have hmir_ok : y' + (1 : ℂ) ^ 2 / ((4 / (1 : ℂ) ^ 2) * y') = 1 + (1 : ℂ) ^ 2 :=
    (conifold_mirrorCurve_iff one_ne_zero one_ne_zero hy_ne).mpr hwkb_y
  have hmir_fail : y' + (1 : ℂ) ^ 2 / ((1 : ℂ) * y') ≠ 1 + (1 : ℂ) ^ 2 := by
    have hy'_inv : ((1 : ℂ) * y')⁻¹ = 2 * y⁻¹ := by
      dsimp [y']; field_simp [hy_ne]
    rw [one_pow, div_eq_mul_inv, one_mul, hy'_inv, hy_inv]
    dsimp [y', y]
    intro heq
    have hrt2 : ((Real.sqrt 3 : ℝ) : ℂ) = 2 := by linear_combination -(2 / 3 : ℂ) * heq
    rw [hrt2] at hsqrt3_sq
    norm_num at hsqrt3_sq
  have hexp_ne : ∀ a b : ℝ, a ≠ b → Complex.exp (a : ℂ) ≠ Complex.exp (b : ℂ) := by
    intro a b hab heq
    have hn := congrArg norm heq
    rw [Complex.norm_exp_ofReal, Complex.norm_exp_ofReal] at hn
    exact hab (Real.exp_injective hn)
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hd1 : Complex.exp (2 * Real.pi ^ 2) ≠ conifoldXGamma2 (-1) 0 := by
    rw [conifoldXGamma2_apply]
    convert hexp_ne (2 * Real.pi ^ 2) (-(2 * Real.pi ^ 2)) (by linarith) using 2 <;> push_cast <;>
      ring
  have hd2 :
      Complex.exp (Real.pi ^ 2 / 2) ^ 4 ≠ conifoldXGamma1 (-1) 0 * conifoldXGamma2 (-1) 0 := by
    rw [← Complex.exp_nat_mul, (conifoldDBrane_identities (-1) 0).2.2.2.1]
    convert hexp_ne (2 * Real.pi ^ 2) (-(2 * Real.pi ^ 2)) (by linarith) using 2 <;> push_cast <;>
      ring
  have hd3 :
      conifoldXD0 (-1) * (conifoldXD2b (-1) 0)⁻¹ ≠
        conifoldXGamma1 (-1) 0 * conifoldXGamma2 (-1) 0 := by
    rw [(conifoldDBrane_identities (-1) 0).2.2.2.2.2.2,
      (conifoldDBrane_identities (-1) 0).2.2.2.1]
    convert hexp_ne (6 * Real.pi ^ 2) (-(2 * Real.pi ^ 2)) (by linarith) using 2 <;> push_cast <;>
      ring
  have hd4 :
      conifoldXD0 (-1) * (conifoldXD2b (-1) 0)⁻¹ ≠
        (conifoldXGamma1 (-1) 0 * conifoldXGamma2 (-1) 0)⁻¹ := by
    rw [(conifoldDBrane_identities (-1) 0).2.2.2.2.2.2,
      (conifoldDBrane_identities (-1) 0).2.2.2.1, ← Complex.exp_neg]
    convert hexp_ne (6 * Real.pi ^ 2) (2 * Real.pi ^ 2) (by linarith) using 2 <;> push_cast <;>
      ring
  have hd5 :
      conifoldXD0 (-1) * conifoldXD2b (-1) 0 =
        (conifoldXGamma1 (-1) 0 * conifoldXGamma2 (-1) 0)⁻¹ := by
    rw [← (conifoldDBrane_identities (-1) 0).2.2.2.2.2.1, mul_inv, inv_inv, inv_inv]
  exact ⟨hg0, hg1, by rw [hg1, hg0]; norm_num, hg_shift, hsol_const, hψ0, hψ_eq, hψ_ne, hwkb_y,
    hmir_fail, hmir_ok, hd1, hd2, hd3, hd4, hd5⟩

/-! ### 8. Local $\mathbb{F}_0$ ($q$-Mathieu) Cluster Exponent Sign and Soliton Shift Labels -/

/-- Repaired local $\mathbb{F}_0$ cluster–Voros dictionary: reversing the sign of the exponent of
$r = (x_1 / x_2)^{2\pi i / \hbar}$ in $X_{\gamma_1}$ and $X_{\gamma_2}$ preserves
$X_{\gamma_1} X_{\gamma_2} X_{\gamma_3} X_{\gamma_4} = X_{D0}$ and matches the squared trace term
$X_{\gamma_1}^{-1} X_{\gamma_2} X_{D0} = (Y_{31} Y_{42} Y_{43} Y_{21} r)^2$. -/
theorem qMathieu_cluster_repaired_sq {Y₂₁ Y₃₁ Y₄₂ Y₄₃ XD0 r : ℂ}
    (h21 : Y₂₁ ≠ 0) (h31 : Y₃₁ ≠ 0) (h42 : Y₄₂ ≠ 0) (h43 : Y₄₃ ≠ 0)
    (hD0 : XD0 ≠ 0) (hr : r ≠ 0) :
    let Xγ₁ := XD0 / (Y₃₁ ^ 2 * Y₄₂ ^ 2 * Y₄₃ ^ 2) * r⁻¹
    let Xγ₂ := Y₂₁ ^ 2 * r
    let Xγ₃ := Y₃₁ ^ 2 * Y₄₂ ^ 2 / Y₂₁ ^ 2
    let Xγ₄ := Y₄₃ ^ 2
    Xγ₁ * Xγ₂ * Xγ₃ * Xγ₄ = XD0 ∧
      Xγ₁⁻¹ * Xγ₂ * XD0 = (Y₃₁ * Y₄₂ * Y₄₃ * Y₂₁ * r) ^ 2 := by
  intro Xγ₁ Xγ₂ Xγ₃ Xγ₄
  exact ⟨by simp only [Xγ₁, Xγ₂, Xγ₃, Xγ₄]; field_simp [h21, h31, h42, h43, hr],
    by simp only [Xγ₁, Xγ₂]; field_simp [h31, h42, h43, hD0, hr]⟩

/-- Counterexamples for the local $\mathbb{F}_0$ cluster-variable dictionary and the exponential
network soliton shift labels:
1. At $Y_{21} = Y_{31} = Y_{42} = Y_{43} = X_{D0} = 1$ and $r = (x_1 / x_2)^{2\pi i/\hbar} = 2$,
   assigning $X_{\gamma_1} = r = 2$ and $X_{\gamma_2} = r^{-1} = 1/2$ yields
   $X_{\gamma_1}^{-1} X_{\gamma_2} X_{D0} = 1/4 \neq 4 = (Y_{31} Y_{42} Y_{43} Y_{21} r)^2$,
   whereas reversing the exponent of $r$ restores equality.
2. For the four off-diagonal soliton labels $a = (+-, 0)$, $b = (-+, 0)$, $c = (-+, 1)$, and
   $d = (+-, -1)$ modeled via `StokesLineLabel`, the concatenated logarithmic-index shifts satisfy
   $\mathrm{shift}(c) + \mathrm{shift}(d) = 0 \neq -1$ (so $cd$ closes up and survives in the
   total trace) and $\mathrm{shift}(b) + \mathrm{shift}(d) = -1 \neq 0$ (so $bd$ drops out). -/
theorem erratum_qMathieu_cluster_xi_sign_and_expNet_shifts :
    let Y₂₁ : ℂ := 1; let Y₃₁ : ℂ := 1; let Y₄₂ : ℂ := 1; let Y₄₃ : ℂ := 1
    let XD0 : ℂ := 1; let r : ℂ := 2
    let Xγ₁_printed : ℂ := XD0 / (Y₃₁ ^ 2 * Y₄₂ ^ 2 * Y₄₃ ^ 2) * r
    let Xγ₂_printed : ℂ := Y₂₁ ^ 2 * r⁻¹
    let Xγ₁_repaired : ℂ := XD0 / (Y₃₁ ^ 2 * Y₄₂ ^ 2 * Y₄₃ ^ 2) * r⁻¹
    let Xγ₂_repaired : ℂ := Y₂₁ ^ 2 * r
    let a : StokesLineLabel := ⟨.plus, .minus, 0⟩; let b : StokesLineLabel := ⟨.minus, .plus, 0⟩
    let c : StokesLineLabel := ⟨.minus, .plus, 1⟩; let d : StokesLineLabel := ⟨.plus, .minus, -1⟩
    Xγ₁_printed = 2 ∧ Xγ₂_printed = 1 / 2 ∧
      Xγ₁_printed⁻¹ * Xγ₂_printed * XD0 = 1 / 4 ∧
      (Y₃₁ * Y₄₂ * Y₄₃ * Y₂₁ * r) ^ 2 = 4 ∧
      Xγ₁_printed⁻¹ * Xγ₂_printed * XD0 ≠ (Y₃₁ * Y₄₂ * Y₄₃ * Y₂₁ * r) ^ 2 ∧
      Xγ₁_repaired⁻¹ * Xγ₂_repaired * XD0 = (Y₃₁ * Y₄₂ * Y₄₃ * Y₂₁ * r) ^ 2 ∧
      a.isOffDiagonal ∧ b.isOffDiagonal ∧ c.isOffDiagonal ∧ d.isOffDiagonal ∧
      c.toSheet = d.fromSheet ∧ b.toSheet = d.fromSheet ∧
      a.shift + b.shift = 0 ∧ a.shift + c.shift = 1 ∧
      c.shift + d.shift = 0 ∧ c.shift + d.shift ≠ -1 ∧
      b.shift + d.shift = -1 ∧ b.shift + d.shift ≠ 0 := by
  intro Y₂₁ Y₃₁ Y₄₂ Y₄₃ XD0 r Xγ₁_printed Xγ₂_printed Xγ₁_repaired Xγ₂_repaired a b c d
  have hrep := (qMathieu_cluster_repaired_sq one_ne_zero one_ne_zero one_ne_zero one_ne_zero
    one_ne_zero (by norm_num : (2 : ℂ) ≠ 0)).2
  refine ⟨by norm_num [Xγ₁_printed, Y₃₁, Y₄₂, Y₄₃, XD0, r], by norm_num [Xγ₂_printed, Y₂₁, r],
    by norm_num [Xγ₁_printed, Xγ₂_printed, Y₂₁, Y₃₁, Y₄₂, Y₄₃, XD0, r],
    by norm_num [Y₂₁, Y₃₁, Y₄₂, Y₄₃, r],
    by norm_num [Xγ₁_printed, Xγ₂_printed, Y₂₁, Y₃₁, Y₄₂, Y₄₃, XD0, r],
    hrep, ?_, ?_, ?_, ?_, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
    by decide⟩ <;> simp [StokesLineLabel.isOffDiagonal_def, a, b, c, d]

/-- Counterexamples for the $q$-Mathieu $\tau \to \infty$ degeneration direction, the
$\delta_{m,n-1}$ block entry of $\mathbb{M}_{\mathcal{P}}$, and the omitted $1/\hbar$ in
Appendix A:
1. For every $x \neq 0$ and $\kappa \in \mathbb{C}$, $2 T_{\mathrm{Mathieu}}(\tau, 2\kappa;
   -2x/\tau)$ fails to converge to $2(x + \kappa)$ along $\tau_n = n + 1 \to \infty$ (hence fails
   along `Bornology.cobounded ℂ`), whereas it converges to $2(x + \kappa)$ as $\tau \to 0$.
2. At unit parameters, the $(1,0)$ entry of the $\delta_{m,n-1}$ block (`m = 0, n = 1`) of
   `toInfiniteMonodromy (qMathieuMonodromyLaurent 1 1 1 1 1 1)` equals $-i \neq +1 = -i (i)$.
3. At $\hbar = -1$, $\exp((1/\hbar)(2\pi i)^2) = e^{4\pi^2} = X_{D0}(-1) \neq e^{-4\pi^2}$. -/
theorem erratum_qMathieu_degeneration_and_matrix_typos :
    (∀ {x : ℂ}, x ≠ 0 → ∀ κ : ℂ,
      ¬ Filter.Tendsto
          (fun n : ℕ ↦ 2 * qMathieuPotential ((n : ℂ) + 1) (2 * κ) (-2 * x / ((n : ℂ) + 1)))
          Filter.atTop (nhds (2 * (x + κ))) ∧
        ¬ Filter.Tendsto (fun τ : ℂ ↦ 2 * qMathieuPotential τ (2 * κ) (-2 * x / τ))
            (Bornology.cobounded ℂ) (nhds (2 * (x + κ)))) ∧
      toInfiniteMonodromy (qMathieuMonodromyLaurent 1 1 1 1 1 1) 0 1 1 0 = -Complex.I ∧
      toInfiniteMonodromy (qMathieuMonodromyLaurent 1 1 1 1 1 1) 0 1 1 0 ≠
        -Complex.I * (1 : ℂ)⁻¹ * (Complex.I * 1 * 1 * 1 / 1) ∧
      Complex.exp ((1 / (-1 : ℂ)) * (2 * Real.pi * Complex.I) ^ 2) = conifoldXD0 (-1) ∧
      Complex.exp ((1 / (-1 : ℂ)) * (2 * Real.pi * Complex.I) ^ 2) ≠
        Complex.exp (-(4 * Real.pi ^ 2)) := by
  refine ⟨fun {x} hx κ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hnorm_succ : ∀ n : ℕ, ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := fun n ↦ by
      rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    have hseq_fail : ¬ Filter.Tendsto
        (fun n : ℕ ↦ 2 * qMathieuPotential ((n : ℂ) + 1) (2 * κ) (-2 * x / ((n : ℂ) + 1)))
        Filter.atTop (nhds (2 * (x + κ))) := by
      intro hlim
      have hdiff : Filter.Tendsto
          (fun n : ℕ ↦
            2 * qMathieuPotential ((n : ℂ) + 1) (2 * κ) (-2 * x / ((n : ℂ) + 1)) - 2 * (x + κ))
          Filter.atTop (nhds 0) := by simpa using hlim.sub_const (2 * (x + κ))
      have heq_fn : (fun n : ℕ ↦
            2 * qMathieuPotential ((n : ℂ) + 1) (2 * κ) (-2 * x / ((n : ℂ) + 1)) - 2 * (x + κ)) =
          fun n : ℕ ↦ (((n : ℂ) + 1) ^ 2) / (2 * x) := by
        ext n
        have hn_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        rw [qMathieuPotential_degeneration_qAiryKappa hn_ne hx κ]; ring
      rw [heq_fn] at hdiff
      have hsq0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1) ^ 2) Filter.atTop (nhds 0) := by
        simpa [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hx)] using hdiff.mul_const (2 * x)
      have hnorm0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) Filter.atTop (nhds 0) := by
        simpa [norm_pow, hnorm_succ] using hsq0.norm
      have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := fun n ↦ by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hle0 : (1 : ℝ) ≤ 0 :=
        ge_of_tendsto hnorm0 (Filter.Eventually.of_forall hge1)
      linarith
    refine ⟨hseq_fail, fun hcob ↦ hseq_fail ?_⟩
    have hnat_cob : Filter.Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)) Filter.atTop
        (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      simp_rw [hnorm_succ]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact hcob.comp hnat_cob
  · have hm := toInfiniteMonodromy_qMathieuMonodromyLaurent 1 1 (Y₂₁ := 1) one_ne_zero one_ne_zero
      one_ne_zero 0 1
    rw [hm]; simp
  · have hval :
        toInfiniteMonodromy (qMathieuMonodromyLaurent 1 1 1 1 1 1) 0 1 1 0 = -Complex.I := by
      rw [toInfiniteMonodromy_qMathieuMonodromyLaurent 1 1 (Y₂₁ := 1) one_ne_zero one_ne_zero
        one_ne_zero 0 1]
      simp
    rw [hval]
    intro heq
    have him := congrArg Complex.im heq
    simp at him
  · rw [conifoldXD0_apply]
    congr 1
    calc (1 / (-1 : ℂ)) * (2 * ↑Real.pi * Complex.I) ^ 2
        = (-4 * ↑Real.pi ^ 2) * Complex.I ^ 2 := by ring
      _ = -(4 * ↑Real.pi ^ 2 / (-1 : ℂ)) := by rw [Complex.I_sq]; ring
  · have hlhs : Complex.exp ((1 / (-1 : ℂ)) * (2 * Real.pi * Complex.I) ^ 2) =
        Complex.exp ((4 * Real.pi ^ 2 : ℝ) : ℂ) := by
      congr 1
      calc (1 / (-1 : ℂ)) * (2 * ↑Real.pi * Complex.I) ^ 2
          = (-4 * ↑Real.pi ^ 2) * Complex.I ^ 2 := by ring
        _ = ((4 * Real.pi ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    rw [hlhs, show -(4 * (Real.pi : ℂ) ^ 2) = ((-(4 * Real.pi ^ 2) : ℝ) : ℂ) by push_cast; ring]
    intro heq
    have hn := congrArg norm heq
    rw [Complex.norm_exp_ofReal, Complex.norm_exp_ofReal] at hn
    have hpos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    linarith [Real.exp_injective hn]

end

end Papers.arxiv_2406_00175
