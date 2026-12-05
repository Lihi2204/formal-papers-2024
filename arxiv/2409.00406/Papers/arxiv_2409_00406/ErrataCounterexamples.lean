module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. E. Harrow, A. N. W. Hone, "Casting
   more light in the shadows: dual Somos-5 sequences", arXiv:2409.00406 (v1),
   https://arxiv.org/abs/2409.00406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00406.DualSomosBasic
public import Papers.arxiv_2409_00406.LaurentProperty
public import Papers.arxiv_2409_00406.AnalyticSigma
public import Papers.arxiv_2409_00406.AnalyticSigmaIVP
public import Papers.arxiv_2409_00406.ShadowsBasic
public import Papers.arxiv_2409_00406.ShadowsOperators
public import Papers.arxiv_2409_00406.ShadowsVop
public import Papers.arxiv_2409_00406.ShadowsTableExample
public import Papers.arxiv_2409_00406.HankelFormulae
public import Papers.arxiv_2409_00406.DualHankelExamples
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Sharp Repairs for All 7 Compiled-Source Discrepancies

Explicit counterexamples on genuine intended-domain objects (never vacuous or toy instances)
refuting all 7 literal discrepancies in `S5shadows.tex` (`arXiv:2409.00406v1`), paired with the
corresponding sharp repaired identities proved in upstream modules of `Papers.arxiv_2409_00406`.

## Main declarations

* `printedDualJ1NumD`, `printedDualJ1`, `erratum_353_printedDualJ1_counterexample`: refutation of
  `D_n` (`S5shadows.tex:353`), which prints an extraneous degree-4 term `α₁ x_n x_{n+2}^2 x_{n+4}`
  yielding `6 ≠ 4` on `ovsienkoExampleSeq` and breaking degree-5 homogeneity, versus `dualJ1 = 4`.
* `erratum_398_weierstrassG2_counterexample`: refutation of `g₂ = 12 \tilde{\lambda} - 2 J`
  (`S5shadows.tex:398`) on every Weierstrass sigma uniformization of `baseSomos5Seq`, versus
  `g₂ = 12 \tilde{\lambda}^2 - 2 J`.
* `erratum_649_shifted_w_counterexample`: refutation of Lemma 4.2's shifted ratio
  `w_n = x_n x_{n+3} / (x_{n+1} x_{n+2})` (`S5shadows.tex:649`) against Corollary 4.3, Table 1,
  and the linearized Somos-5 recurrence on `baseSomos5Seq`, versus `shadowY4Bar`.
* `printedVopCofactorVec`, `erratum_795_vopCofactorVec_counterexample`: refutation of the
  signless cofactor column in Theorem 4.4 (`S5shadows.tex:795–807`) on the Example 4.5 kernel
  basis, versus `vopCofactorVec` and `vopDelta`.
* `erratum_865_table_shadowY5_counterexample`: refutation of Table 1's printed `y_9^{(v)} = 23`,
  `y_{10}^{(v)} = 118` (`S5shadows.tex:865`) against `shadowY5Explicit` (`33, 115`) and the
  linearized Somos-5 recurrence at `n = 4, 5`.
* `erratum_903_hankelParam_c2_counterexample`: refutation of `c₂ = 12 \tilde{\mu} \tilde{\lambda}`
  (`S5shadows.tex:903`) on every Weierstrass sigma uniformization of `baseSomos5Seq`, versus
  `c₂ = 12 \tilde{\mu}^2 \tilde{\lambda}`.
* `erratum_1050_ovsienkoExample_J1_counterexample`: refutation of Example 5.5's intermediate
  `J^{(1)} = 6` (`S5shadows.tex:1050`), showing `dualJ1 = 4`, the inconsistency of `J^{(1)} = 6`
  with `k_1^{(1)} = 4`, and `Δ_3 = 3 + 8ε ≠ 3 + 6ε`, versus `ovsienkoHankelDet`.
-/

public section

namespace Papers.arxiv_2409_00406

open DualNumber TrivSqZeroExt PeriodPair
open scoped Matrix

/-! ### 1. Erratum `S5shadows.tex:353`: extraneous degree-4 term in `D_n` -/

/-- Literal printed numerator `D_n` from `S5shadows.tex:353`, containing the extraneous degree-4
middle term `α₁ x_n x_{n+2}^2 x_{n+4}`. -/
def printedDualJ1NumD {R : Type*} [CommRing R] (α₁ β₁ : R) (x : ℤ → R) (n : ℤ) : R :=
  α₁ * (x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) + x n * x (n + 2) ^ 2 * x (n + 4) +
      x n * x (n + 2) ^ 2 * x (n + 3) ^ 2) +
    β₁ * x (n + 1) * x (n + 2) ^ 3 * x (n + 3)

theorem printedDualJ1NumD_def {R : Type*} [CommRing R] (α₁ β₁ : R) (x : ℤ → R) (n : ℤ) :
    printedDualJ1NumD α₁ β₁ x n =
      α₁ * (x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) + x n * x (n + 2) ^ 2 * x (n + 4) +
          x n * x (n + 2) ^ 2 * x (n + 3) ^ 2) +
        β₁ * x (n + 1) * x (n + 2) ^ 3 * x (n + 3) := by
  rfl

@[simp, grind =]
theorem printedDualJ1NumD_apply {R : Type*} [CommRing R] (α₁ β₁ : R) (x : ℤ → R) (n : ℤ) :
    printedDualJ1NumD α₁ β₁ x n =
      α₁ * (x (n + 1) ^ 2 * x (n + 2) ^ 2 * x (n + 4) + x n * x (n + 2) ^ 2 * x (n + 4) +
          x n * x (n + 2) ^ 2 * x (n + 3) ^ 2) +
        β₁ * x (n + 1) * x (n + 2) ^ 3 * x (n + 3) := by
  rfl

/-- Literal printed expression for `J^{(1)}` obtained by using
`printedDualJ1NumD` in place of `dualJ1NumD`. -/
noncomputable def printedDualJ1 {R : Type*} [CommRing R] (α₀ β₀ α₁ β₁ : R)
    (x y : ℤ → R) (n : ℤ) : R :=
  (printedDualJ1NumD α₁ β₁ x n -
    ∑ j : Fin 5, dualJ1CoeffC α₀ β₀ x n j * Ring.inverse (x (n + j)) * y (n + j)) *
    Ring.inverse (fiveProd x n)

theorem printedDualJ1_def {R : Type*} [CommRing R] (α₀ β₀ α₁ β₁ : R) (x y : ℤ → R) (n : ℤ) :
    printedDualJ1 α₀ β₀ α₁ β₁ x y n =
      (printedDualJ1NumD α₁ β₁ x n -
        ∑ j : Fin 5, dualJ1CoeffC α₀ β₀ x n j * Ring.inverse (x (n + j)) * y (n + j)) *
        Ring.inverse (fiveProd x n) := by
  rfl

@[simp, grind =]
theorem printedDualJ1_apply {R : Type*} [CommRing R] (α₀ β₀ α₁ β₁ : R) (x y : ℤ → R) (n : ℤ) :
    printedDualJ1 α₀ β₀ α₁ β₁ x y n =
      (printedDualJ1NumD α₁ β₁ x n -
        ∑ j : Fin 5, dualJ1CoeffC α₀ β₀ x n j * Ring.inverse (x (n + j)) * y (n + j)) *
        Ring.inverse (fiveProd x n) := by
  rfl

/-- **Erratum 1 (`S5shadows.tex:353`)**: on `ovsienkoExampleSeq` cast to `DualNumber ℚ`
(`α = 1 + 2ε`, `β = 1`, `x₀ = … = x₄ = 1`, `y₀ = … = y₄ = 0`), `(somos5InvariantJ ...).snd = 4`
(matching `dualJ1`), whereas `printedDualJ1` gives `6 ≠ 4`; moreover `printedDualJ1NumD` breaks
degree-5 scaling homogeneity whenever `α₁ ≠ 0`, whereas `dualJ1NumD` is homogeneous of degree 5.
-/
theorem erratum_353_printedDualJ1_counterexample :
    let X : ℤ → DualNumber ℚ :=
      fun n ↦ inl ((ovsienkoExampleSeq n).fst : ℚ) + inr ((ovsienkoExampleSeq n).snd : ℚ)
    let x : ℤ → ℚ := fun m ↦ (X m).fst
    let y : ℤ → ℚ := fun m ↦ (X m).snd
    IsDualSomos5 (inl 1 + inr 2) 1 X ∧
      (∀ m : ℤ, IsUnit (X m) ∧ IsUnit (x m)) ∧
      (∀ j : Fin 5, x j = 1 ∧ y j = 0) ∧
      (somos5InvariantJ (inl 1 + inr 2) 1 X 0).snd = 4 ∧
      (somos5InvariantJ (inl 1 + inr 2) 1 X 0).snd = dualJ1 1 1 2 0 x y 0 ∧
      printedDualJ1 1 1 2 0 x y 0 = 6 ∧ (6 : ℚ) ≠ 4 ∧
      (∀ (α₁ β₁ : ℚ), α₁ ≠ 0 →
        printedDualJ1NumD α₁ β₁ (fun _ ↦ 2) 0 ≠
          (2 : ℚ) ^ 5 * printedDualJ1NumD α₁ β₁ (fun _ ↦ 1) 0) ∧
      (∀ (α₁ β₁ c : ℚ) (z : ℤ → ℚ) (n : ℤ),
        dualJ1NumD α₁ β₁ (fun m ↦ c * z m) n = c ^ 5 * dualJ1NumD α₁ β₁ z n) := by
  intro X x y
  obtain ⟨hdualZ, hfstZ, _, _, _⟩ := ovsienkoExampleSeq_invariantJ
  have hsplitZ := isDualSomos5Ovsienko1_iff.mp hdualZ
  have hdualQ : IsDualSomos5 (inl 1 + inr 2) 1 X := by
    rw [isDualSomos5_iff]
    refine ⟨?_, ?_⟩
    · rw [isSomos5_iff]; intro n
      simpa [X] using congrArg (Int.cast (R := ℚ)) (isSomos5_iff.mp hsplitZ.1 n)
    · rw [isOddDualSomos5_iff]; intro n
      simpa [X] using congrArg (Int.cast (R := ℚ)) (isOddDualSomos5_iff.mp hsplitZ.2 n)
  have hx_pos : ∀ m : ℤ, (0 : ℚ) < x m := fun m ↦ by
    have hm : (ovsienkoExampleSeq m).fst = baseSomos5Seq m := congrFun hfstZ m
    dsimp [x, X]; rw [add_zero, hm]; exact_mod_cast baseSomos5Seq_pos m
  have hu : ∀ m : ℤ, IsUnit (X m) ∧ IsUnit (x m) := fun m ↦ by
    have hux : IsUnit (x m) := (ne_of_gt (hx_pos m)).isUnit
    have hmul : X m * dualUnitInv (x m)⁻¹ (y m) = 1 := by
      have hX_eq : inl (x m) + inr (y m) = X m := by ext <;> simp [x, y]
      have hm := mul_dualUnitInv (y := y m) (mul_inv_cancel₀ (ne_of_gt (hx_pos m)))
      rwa [hX_eq] at hm
    refine ⟨⟨⟨X m, dualUnitInv (x m)⁻¹ (y m), hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩, hux⟩
  have hinit_Z : ∀ j : Fin 5, ovsienkoExampleSeq j = 1 := fun j ↦ by
    simp [ovsienkoExampleSeq_def]
  have hinit : ∀ j : Fin 5, x j = 1 ∧ y j = 0 := fun j ↦ by
    dsimp [x, y, X]; simp [hinit_Z j]
  have hx0 : x 0 = 1 := (hinit 0).1; have hx1 : x 1 = 1 := (hinit 1).1
  have hx2 : x 2 = 1 := (hinit 2).1; have hx3 : x 3 = 1 := (hinit 3).1
  have hx4 : x 4 = 1 := (hinit 4).1
  have hy0 : y 0 = 0 := (hinit 0).2; have hy1 : y 1 = 0 := (hinit 1).2
  have hy2 : y 2 = 0 := (hinit 2).2; have hy3 : y 3 = 0 := (hinit 3).2
  have hy4 : y 4 = 0 := (hinit 4).2
  have hsharp := (somos5InvariantJ_dualNumber (inl (1 : ℚ) + inr 2) 1 X 0
    (fun j ↦ (hu (0 + j)).2)).2
  simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
    TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one] at hsharp
  have hdualJ1_val : dualJ1 1 1 2 0 x y 0 = 4 := by
    rw [dualJ1_def, dualJ1NumD_def, fiveProd_def, Fin.sum_univ_five]
    simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_add, add_zero, hx0, hx1, hx2, hx3, hx4, hy0, hy1, hy2, hy3, hy4]
    norm_num
  have hprinted_val : printedDualJ1 1 1 2 0 x y 0 = 6 := by
    rw [printedDualJ1_apply, printedDualJ1NumD_apply, fiveProd_def, Fin.sum_univ_five]
    simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      zero_add, add_zero, hx0, hx1, hx2, hx3, hx4, hy0, hy1, hy2, hy3, hy4]
    norm_num
  refine ⟨hdualQ, hu, hinit, hsharp.trans hdualJ1_val, hsharp, hprinted_val, by norm_num, ?_, ?_⟩
  · intro α₁ β₁ hα₁ hhom
    rw [printedDualJ1NumD_apply, printedDualJ1NumD_apply] at hhom
    apply hα₁; linear_combination -hhom / 16
  · intro α₁ β₁ c z n; rw [dualJ1NumD_def, dualJ1NumD_def]; ring

/-! ### 2. Errata `S5shadows.tex:398` & `903`: elliptic curve `g₂` and Hankel parameter `c₂` -/

private lemma baseSomos5Seq_complex_invariantJ :
    somos5InvariantJ (1 : ℂ) (1 : ℂ) (fun n ↦ (baseSomos5Seq n : ℂ)) 0 = 5 := by
  have h0 : (baseSomos5Seq (0 : ℤ) : ℂ) = 1 := by exact_mod_cast baseSomos5Seq_init 0
  have h1 : (baseSomos5Seq (1 : ℤ) : ℂ) = 1 := by exact_mod_cast baseSomos5Seq_init 1
  have h2 : (baseSomos5Seq (2 : ℤ) : ℂ) = 1 := by exact_mod_cast baseSomos5Seq_init 2
  have h3 : (baseSomos5Seq (3 : ℤ) : ℂ) = 1 := by exact_mod_cast baseSomos5Seq_init 3
  have h4 : (baseSomos5Seq (4 : ℤ) : ℂ) = 1 := by exact_mod_cast baseSomos5Seq_init 4
  rw [somos5InvariantJ_def, invariantJNum_def, fiveProd_def]
  simp only [zero_add, h0, h1, h2, h3, h4, Ring.inverse_eq_inv]
  norm_num

/-- **Erratum 2 (`S5shadows.tex:398`)**: for every Weierstrass sigma uniformization
`(L, Aplus, Aminus, Bminus, κ, z₀)` of `baseSomos5Seq` (witnessed by
`exists_analyticSomos5Seq_baseSomos5Seq`), one has `J = 5` and `(℘[L] κ)^2 = 841 / 864`, so
`L.g₂ ≠ 12 * ℘[L] κ - 2 * J`, whereas `L.g₂ = 12 * (℘[L] κ)^2 - 2 * J`
(`weierstrassG2_eq_of_invariant`) holds. -/
theorem erratum_398_weierstrassG2_counterexample :
    let J : ℂ := somos5InvariantJ 1 1 (fun n ↦ (baseSomos5Seq n : ℂ)) 0
    (∃ (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ),
      L.g₂ = 121 / 72 ∧ L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = 17 / 6 ∧
      Aplus ≠ 0 ∧ Aminus ≠ 0 ∧ Bminus ≠ 0 ∧
      2 * κ ∉ L.lattice ∧ (∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) ∧
      sigmaAlpha L κ = 1 ∧ sigmaBeta L κ = 1 ∧
      ∀ n : ℤ, (baseSomos5Seq n : ℂ) = analyticSomos5Seq L Aplus Aminus Bminus κ z₀ n) ∧
    ∀ (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ),
      L.g₂ = 121 / 72 → Aplus ≠ 0 → Aminus ≠ 0 → Bminus ≠ 0 →
      2 * κ ∉ L.lattice → (∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) →
      sigmaAlpha L κ = 1 → sigmaBeta L κ = 1 →
      (∀ n : ℤ, (baseSomos5Seq n : ℂ) = analyticSomos5Seq L Aplus Aminus Bminus κ z₀ n) →
      J = 5 ∧ (℘[L] κ) ^ 2 = 841 / 864 ∧
      L.g₂ ≠ 12 * ℘[L] κ - 2 * J ∧ L.g₂ = 12 * (℘[L] κ) ^ 2 - 2 * J := by
  intro J
  refine ⟨exists_analyticSomos5Seq_baseSomos5Seq, ?_⟩
  intro L Aplus Aminus Bminus κ z₀ hLg₂ hAp hAm hBm h2κ hlat hα hβ hall
  have hJ : J = 5 := baseSomos5Seq_complex_invariantJ
  have hseq : analyticSomos5Seq L Aplus Aminus Bminus κ z₀ = fun n ↦ (baseSomos5Seq n : ℂ) :=
    funext fun n ↦ (hall n).symm
  have hJ_ell : 6 * (℘[L] κ) ^ 2 - L.g₂ / 2 = J := by
    have h := somos5InvariantJ_analyticSomos5Seq L hAp hAm hBm h2κ 0 (fun j ↦ by
      simpa using hlat (0 + j))
    rw [hα, hβ, hseq] at h; exact h.symm
  have hrepair : L.g₂ = 12 * (℘[L] κ) ^ 2 - 2 * J := by
    rw [← hJ_ell]; exact weierstrassG2_eq_of_invariant L κ
  have htla_sq : (℘[L] κ) ^ 2 = 841 / 864 := by
    have hg := hrepair; rw [hLg₂, hJ] at hg; linear_combination -hg / 12
  refine ⟨hJ, htla_sq, ?_, hrepair⟩
  intro hbad; rw [hLg₂, hJ] at hbad
  have htla_val : ℘[L] κ = 841 / 864 := by linear_combination -hbad / 12
  rw [htla_val] at htla_sq; norm_num at htla_sq

/-- **Erratum 6 (`S5shadows.tex:903`)**: for every Weierstrass sigma uniformization
`(L, Aplus, Aminus, Bminus, κ, z₀)` of `baseSomos5Seq`, one has `J = 5` and `(℘'[L] κ)^4 = 6`,
so `4 * α + J^2 ≠ 12 * \tilde{\mu} * \tilde{\lambda}`, whereas the repaired identity
`4 * α + J^2 = 12 * \tilde{\mu}^2 * \tilde{\lambda}` (`hankelParam_c2_eq`) holds. -/
theorem erratum_903_hankelParam_c2_counterexample :
    let J : ℂ := somos5InvariantJ 1 1 (fun n ↦ (baseSomos5Seq n : ℂ)) 0
    (∃ (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ),
      L.g₂ = 121 / 72 ∧ L.g₂ ^ 3 - 27 * L.g₃ ^ 2 = 17 / 6 ∧
      Aplus ≠ 0 ∧ Aminus ≠ 0 ∧ Bminus ≠ 0 ∧
      2 * κ ∉ L.lattice ∧ (∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) ∧
      sigmaAlpha L κ = 1 ∧ sigmaBeta L κ = 1 ∧
      ∀ n : ℤ, (baseSomos5Seq n : ℂ) = analyticSomos5Seq L Aplus Aminus Bminus κ z₀ n) ∧
    ∀ (L : PeriodPair) (Aplus Aminus Bminus κ z₀ : ℂ),
      Aplus ≠ 0 → Aminus ≠ 0 → Bminus ≠ 0 →
      2 * κ ∉ L.lattice → (∀ n : ℤ, (n : ℂ) * κ + z₀ ∉ L.lattice) →
      sigmaAlpha L κ = 1 → sigmaBeta L κ = 1 →
      (∀ n : ℤ, (baseSomos5Seq n : ℂ) = analyticSomos5Seq L Aplus Aminus Bminus κ z₀ n) →
      J = 5 ∧ (℘'[L] κ) ^ 4 = 6 ∧
      4 * (1 : ℂ) + J ^ 2 ≠ 12 * ℘'[L] κ * ℘[L] κ ∧
      4 * (1 : ℂ) + J ^ 2 = 12 * (℘'[L] κ) ^ 2 * ℘[L] κ := by
  intro J
  refine ⟨exists_analyticSomos5Seq_baseSomos5Seq, ?_⟩
  intro L Aplus Aminus Bminus κ z₀ hAp hAm hBm h2κ hlat hα hβ hall
  have hJ : J = 5 := baseSomos5Seq_complex_invariantJ
  have hseq : analyticSomos5Seq L Aplus Aminus Bminus κ z₀ = fun n ↦ (baseSomos5Seq n : ℂ) :=
    funext fun n ↦ (hall n).symm
  have hJ_ell : 6 * (℘[L] κ) ^ 2 - L.g₂ / 2 = J := by
    have h := somos5InvariantJ_analyticSomos5Seq L hAp hAm hBm h2κ 0 (fun j ↦ by
      simpa using hlat (0 + j))
    rw [hα, hβ, hseq] at h; exact h.symm
  have htmu_ne : ℘'[L] κ ≠ 0 := (weierstrassP_two_mul_and_deriv L h2κ).1
  have htmu4 : (℘'[L] κ) ^ 4 = 6 := by
    have hb := sigmaBeta_add_sigmaAlpha_mul_eq_pow_four L h2κ
    dsimp only at hb; rw [hα, hβ, hJ_ell, hJ] at hb; linear_combination -hb
  have htla_eq : ℘[L] κ = (J ^ 2 / 4 + 1) / (3 * (℘'[L] κ) ^ 2) := by
    have ha := weierstrassP_eq_of_sigmaAlpha L h2κ
    dsimp only at ha; rwa [hα, hJ_ell] at ha
  have hc2 := (hankelParam_c2_eq (F := ℂ) (α := 1) (J := J) (tmu := ℘'[L] κ)
    (by norm_num) (by norm_num) htmu_ne).2
  have hc2_left : 4 * (1 : ℂ) + (-2 * J) ^ 2 / 4 = 4 * (1 : ℂ) + J ^ 2 := by ring
  have hrepair : 4 * (1 : ℂ) + J ^ 2 = 12 * (℘'[L] κ) ^ 2 * ℘[L] κ := by
    rw [← hc2_left, hc2, htla_eq]
  refine ⟨hJ, htmu4, ?_, hrepair⟩
  intro hbad
  have hbad' := hbad
  rw [hrepair] at hbad'
  have hdiff : 12 * (℘'[L] κ) * ℘[L] κ * (℘'[L] κ - 1) = 0 := by
    linear_combination hbad'
  have hnz : 12 * (℘'[L] κ) * ℘[L] κ ≠ 0 := by
    intro hzero
    have h29 : 4 * (1 : ℂ) + J ^ 2 = 0 := by rw [hbad]; exact hzero
    rw [hJ] at h29; norm_num at h29
  have htmu1 : ℘'[L] κ = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hnz)
  rw [htmu1] at htmu4; norm_num at htmu4

/-! ### 3. Erratum `S5shadows.tex:649`: shifted ratio `w_n` in Lemma 4.2 -/

/-- **Erratum 3 (`S5shadows.tex:649`)**: using Lemma 4.2's printed shifted ratio `somos5RatioW x`
instead of `volterraSub x` on `x := fun n ↦ (baseSomos5Seq n : ℚ)` yields `y_shifted` violating
Corollary 4.3 at `n = 0` (`1 ≠ 2`), Table 1 at `n = 1` (`1 ≠ 2`), and the linearized Somos-5
recurrence at `n = 0` (`y_shifted 5 = 38 / 3`, residual `1 / 6 ≠ 0`); whereas `shadowY4Bar x`
satisfies Corollary 4.3, Table 1, and `IsLinearizedShadow 1 1 x` globally. -/
theorem erratum_649_shifted_w_counterexample :
    let x : ℤ → ℚ := fun n ↦ (baseSomos5Seq n : ℚ)
    let y_shifted : ℤ → ℚ := fun n ↦ x n * intPrefixSum (somos5RatioW x) n
    (x 0 * y_shifted 1 = 1 ∧ x 1 * y_shifted 0 + x (-1) * x 2 = 2 ∧
      x 0 * y_shifted 1 ≠ x 1 * y_shifted 0 + x (-1) * x 2) ∧
    (y_shifted 1 = 1 ∧ shadowY4Bar x 1 = 2 ∧ y_shifted 1 ≠ shadowY4Bar x 1) ∧
    (y_shifted 5 = 38 / 3 ∧ ¬ IsLinearizedShadow 1 1 x y_shifted) ∧
    (∀ n : ℤ, x n * shadowY4Bar x (n + 1) = x (n + 1) * shadowY4Bar x n + x (n - 1) * x (n + 2)) ∧
      shadowY4Bar x 1 = 2 ∧ IsLinearizedShadow 1 1 x (shadowY4Bar x) := by
  intro x y_shifted
  have ht := baseSomos5Seq_table
  have hx_m1 : x (-1) = 2 := by
    have h : baseSomos5Seq (-1) = baseSomos5Nat 5 := by rw [baseSomos5Seq_def]; simp
    simp [x, h, baseSomos5Nat_five]
  have hx0 : x 0 = 1 := by simp [x, show baseSomos5Seq 0 = 1 from congrFun ht 0]
  have hx1 : x 1 = 1 := by simp [x, show baseSomos5Seq 1 = 1 from congrFun ht 1]
  have hx2 : x 2 = 1 := by simp [x, show baseSomos5Seq 2 = 1 from congrFun ht 2]
  have hx3 : x 3 = 1 := by simp [x, show baseSomos5Seq 3 = 1 from congrFun ht 3]
  have hx4 : x 4 = 1 := by simp [x, show baseSomos5Seq 4 = 1 from congrFun ht 4]
  have hx5 : x 5 = 2 := by simp [x, show baseSomos5Seq 5 = 2 from congrFun ht 5]
  have hx6 : x 6 = 3 := by simp [x, show baseSomos5Seq 6 = 3 from congrFun ht 6]
  have hx7 : x 7 = 5 := by simp [x, show baseSomos5Seq 7 = 5 from congrFun ht 7]
  have hw0 : somos5RatioW x 0 = 1 := by rw [somos5RatioW_apply]; simp [hx0, hx1, hx2, hx3]
  have hw1 : somos5RatioW x 1 = 1 := by
    rw [somos5RatioW_apply, show (1 : ℤ) + 3 = 4 by ring, show (1 : ℤ) + 1 = 2 by ring,
      show (1 : ℤ) + 2 = 3 by ring, hx1, hx2, hx3, hx4]; norm_num
  have hw2 : somos5RatioW x 2 = 2 := by
    rw [somos5RatioW_apply, show (2 : ℤ) + 3 = 5 by ring, show (2 : ℤ) + 1 = 3 by ring,
      show (2 : ℤ) + 2 = 4 by ring, hx2, hx3, hx4, hx5]; norm_num
  have hw3 : somos5RatioW x 3 = 3 / 2 := by
    rw [somos5RatioW_apply, show (3 : ℤ) + 3 = 6 by ring, show (3 : ℤ) + 1 = 4 by ring,
      show (3 : ℤ) + 2 = 5 by ring, hx3, hx4, hx5, hx6]; norm_num
  have hw4 : somos5RatioW x 4 = 5 / 6 := by
    rw [somos5RatioW_apply, show (4 : ℤ) + 3 = 7 by ring, show (4 : ℤ) + 1 = 5 by ring,
      show (4 : ℤ) + 2 = 6 by ring, hx4, hx5, hx6, hx7]; norm_num
  have hs0 : intPrefixSum (somos5RatioW x) 0 = 0 := intPrefixSum_zero _
  have hs1 : intPrefixSum (somos5RatioW x) 1 = 1 := by
    rw [show (1 : ℤ) = 0 + 1 by rfl, intPrefixSum_add_one, hs0, hw0]; norm_num
  have hs2 : intPrefixSum (somos5RatioW x) 2 = 2 := by
    rw [show (2 : ℤ) = 1 + 1 by rfl, intPrefixSum_add_one, hs1, hw1]; norm_num
  have hs3 : intPrefixSum (somos5RatioW x) 3 = 4 := by
    rw [show (3 : ℤ) = 2 + 1 by rfl, intPrefixSum_add_one, hs2, hw2]; norm_num
  have hs4 : intPrefixSum (somos5RatioW x) 4 = 11 / 2 := by
    rw [show (4 : ℤ) = 3 + 1 by rfl, intPrefixSum_add_one, hs3, hw3]; norm_num
  have hs5 : intPrefixSum (somos5RatioW x) 5 = 19 / 3 := by
    rw [show (5 : ℤ) = 4 + 1 by rfl, intPrefixSum_add_one, hs4, hw4]; norm_num
  have hy0 : y_shifted 0 = 0 := by dsimp [y_shifted]; rw [hs0, mul_zero]
  have hy1 : y_shifted 1 = 1 := by dsimp [y_shifted]; rw [hs1, hx1, mul_one]
  have hy2 : y_shifted 2 = 2 := by dsimp [y_shifted]; rw [hs2, hx2, one_mul]
  have hy3 : y_shifted 3 = 4 := by dsimp [y_shifted]; rw [hs3, hx3, one_mul]
  have hy4 : y_shifted 4 = 11 / 2 := by dsimp [y_shifted]; rw [hs4, hx4, one_mul]
  have hy5 : y_shifted 5 = 38 / 3 := by dsimp [y_shifted]; rw [hs5, hx5]; norm_num
  have hbar1 : shadowY4Bar x 1 = 2 := by simpa [x] using congrFun shadowY4Bar_table 1
  have hnotlin : ¬ IsLinearizedShadow 1 1 x y_shifted := by
    intro hlin
    have h0 := isLinearizedShadow_iff.mp hlin 0
    simp only [zero_add, hx0, hx1, hx2, hx3, hx4, hx5, hy0, hy1, hy2, hy3, hy4, hy5] at h0
    norm_num at h0
  have hx_somos : IsSomos5 (1 : ℚ) 1 x := isSomos5_iff.mpr fun n ↦ by
    dsimp [x]; exact_mod_cast isSomos5_iff.mp isSomos5_baseSomos5Seq n
  have hu : ∀ m : ℤ, IsUnit (x m) := fun m ↦
    (Int.cast_ne_zero.mpr (ne_of_gt (baseSomos5Seq_pos m))).isUnit
  refine ⟨⟨by rw [hx0, hy1, mul_one], by rw [hx1, hy0, hx_m1, hx2]; norm_num,
    by rw [hx0, hy1, hx1, hy0, hx_m1, hx2]; norm_num⟩,
    ⟨hy1, hbar1, by rw [hy1, hbar1]; norm_num⟩, ⟨hy5, hnotlin⟩,
    fun n ↦ shadowY4Bar_step (hu n) (hu (n + 1)), hbar1,
    isLinearizedShadow_shadowY4Bar hx_somos hu⟩

/-! ### 4. Erratum `S5shadows.tex:795–807`: missing signs in Theorem 4.4 cofactor vector -/

/-- Literal printed cofactor column from Theorem 4.4 (`S5shadows.tex:801–806`), omitting the
alternating Laplace signs `(-1)^{4+j}`. -/
def printedVopCofactorVec {K : Type*} [Field K] (ys : Fin 4 → ℤ → K) (n : ℤ) : Fin 4 → K :=
  ![shadowMinor3 ys n 1 2 3, shadowMinor3 ys n 0 2 3,
    shadowMinor3 ys n 0 1 3, shadowMinor3 ys n 0 1 2]

theorem printedVopCofactorVec_def {K : Type*} [Field K] (ys : Fin 4 → ℤ → K) (n : ℤ) :
    printedVopCofactorVec ys n =
      ![shadowMinor3 ys n 1 2 3, shadowMinor3 ys n 0 2 3,
        shadowMinor3 ys n 0 1 3, shadowMinor3 ys n 0 1 2] := by
  rfl

@[simp]
theorem printedVopCofactorVec_zero {K : Type*} [Field K] (ys : Fin 4 → ℤ → K) (n : ℤ) :
    printedVopCofactorVec ys n 0 = shadowMinor3 ys n 1 2 3 := by
  rfl

@[simp]
theorem printedVopCofactorVec_one {K : Type*} [Field K] (ys : Fin 4 → ℤ → K) (n : ℤ) :
    printedVopCofactorVec ys n 1 = shadowMinor3 ys n 0 2 3 := by
  rfl

@[simp]
theorem printedVopCofactorVec_two {K : Type*} [Field K] (ys : Fin 4 → ℤ → K) (n : ℤ) :
    printedVopCofactorVec ys n 2 = shadowMinor3 ys n 0 1 3 := by
  rfl

@[simp]
theorem printedVopCofactorVec_three {K : Type*} [Field K] (ys : Fin 4 → ℤ → K) (n : ℤ) :
    printedVopCofactorVec ys n 3 = shadowMinor3 ys n 0 1 2 := by
  rfl

private lemma exampleShadowSeqQ_init_eval (j k : Fin 4) :
    exampleShadowSeqQ ⟨j.1, by omega⟩ (1 + (k : ℤ)) =
      (![![(0 : ℚ), 1, 0, 1], ![1, 0, 1, 0], ![1, 2, 3, 4], ![2, 3, 4, 6]] j k) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := exampleShadowSeqQ_standardBasis
  let v : Fin 5 → Fin 5 → ℚ := fun i m ↦ exampleShadowSeqQ i m
  have hv4 : v 4 = ![0, 0, 0, 0, 1] := h4
  have hv1 : v 1 = ![0, 1, 0, 1, 0] := by
    have heq : v 1 = (v 3 - (3 / 2 : ℚ) • v 2 + (1 / 2 : ℚ) • v 1) +
        ((1 / 2 : ℚ) • v 1 - v 3 + (3 / 2 : ℚ) • v 2) := by ext m; simp; ring
    rw [heq, h1, h3]; ext m; fin_cases m <;> norm_num
  have hv2 : v 2 = ![0, 1, 2, 3, 4] := by
    have heq : v 2 = (2 : ℚ) • (v 3 - (2 : ℚ) • v 4 - v 1 - v 2) -
        (v 3 - (3 / 2 : ℚ) • v 2 + (1 / 2 : ℚ) • v 1) +
        ((1 / 2 : ℚ) • v 1 - v 3 + (3 / 2 : ℚ) • v 2) + (2 : ℚ) • v 1 + (4 : ℚ) • v 4 := by
      ext m; simp; ring
    rw [heq, h2, h1, h3, hv1, hv4]; ext m; fin_cases m <;> norm_num
  have hv3 : v 3 = ![0, 2, 3, 4, 6] := by
    have heq : v 3 = (v 3 - (2 : ℚ) • v 4 - v 1 - v 2) + (2 : ℚ) • v 4 + v 1 + v 2 := by
      ext m; simp; ring
    rw [heq, h2, hv4, hv1, hv2]; ext m; fin_cases m <;> norm_num
  have hv0 : v 0 = ![1, 0, 1, 0, 1] := by
    have heq : v 0 = (v 0 + v 4 - v 3 + v 1 + v 2) - v 4 + v 3 - v 1 - v 2 := by
      ext m; simp; ring
    rw [heq, h0, hv4, hv3, hv1, hv2]; ext m; fin_cases m <;> norm_num
  fin_cases j
  · have p := fun m ↦ congrFun hv0 m
    fin_cases k <;> [simpa [v] using p 1; simpa [v] using p 2;
      simpa [v] using p 3; simpa [v] using p 4]
  · have p := fun m ↦ congrFun hv1 m
    fin_cases k <;> [simpa [v] using p 1; simpa [v] using p 2;
      simpa [v] using p 3; simpa [v] using p 4]
  · have p := fun m ↦ congrFun hv2 m
    fin_cases k <;> [simpa [v] using p 1; simpa [v] using p 2;
      simpa [v] using p 3; simpa [v] using p 4]
  · have p := fun m ↦ congrFun hv3 m
    fin_cases k <;> [simpa [v] using p 1; simpa [v] using p 2;
      simpa [v] using p 3; simpa [v] using p 4]

/-- **Erratum 4 (`S5shadows.tex:795–807`)**: on the Example 4.5 kernel basis
`ys := fun j ↦ exampleShadowSeqQ ⟨j.1, _⟩` along `x := fun m ↦ (baseSomos5Seq m : ℚ)` at `n = 0`,
`det = -2 ≠ 0`, but `shadowCasoratian ys 0 *ᵥ printedVopCofactorVec ys 0 = ![-4, -12, -12, -22] ≠
![0, 0, 0, -2]` and the resulting printed `δ` gives `![2, 6, 6, 11] ≠ ![0, 0, 0, 1]` in
`\eqref{kconstr}` for `(α₀, β₀, α₁, β₁, J₁) = (1, 1, 0, 0, -1)`; whereas `vopCofactorVec` and
`vopDelta` satisfy `shadowCasoratian_mulVec_vopCofactorVec` and `shadowCasoratian_mulVec_vopDelta`.
-/
theorem erratum_795_vopCofactorVec_counterexample :
    let ys : Fin 4 → ℤ → ℚ := fun j ↦ exampleShadowSeqQ ⟨j.1, by omega⟩
    let x : ℤ → ℚ := fun m ↦ (baseSomos5Seq m : ℚ)
    let δ_printed : Fin 4 → ℚ :=
      ((x 4 * shadowRhsF 0 0 (-1) x 0 / dualJ1CoeffC 1 1 x 0 4) /
        (shadowCasoratian ys 0).det) • printedVopCofactorVec ys 0
    (shadowCasoratian ys 0).det = -2 ∧ (shadowCasoratian ys 0).det ≠ 0 ∧
      shadowCasoratian ys 0 *ᵥ printedVopCofactorVec ys 0 = ![-4, -12, -12, -22] ∧
      shadowCasoratian ys 0 *ᵥ printedVopCofactorVec ys 0 ≠
        ![0, 0, 0, (shadowCasoratian ys 0).det] ∧
      shadowCasoratian ys 0 *ᵥ δ_printed = ![2, 6, 6, 11] ∧
      shadowCasoratian ys 0 *ᵥ δ_printed ≠
        ![0, 0, 0, x 4 * shadowRhsF 0 0 (-1) x 0 / dualJ1CoeffC 1 1 x 0 4] ∧
      shadowCasoratian ys 0 *ᵥ vopCofactorVec ys 0 = ![0, 0, 0, (shadowCasoratian ys 0).det] ∧
      shadowCasoratian ys 0 *ᵥ vopDelta 1 1 0 0 (-1) x ys 0 =
        ![0, 0, 0, x 4 * shadowRhsF 0 0 (-1) x 0 / dualJ1CoeffC 1 1 x 0 4] := by
  intro ys x δ_printed
  have hM : ∀ r c : Fin 4, shadowCasoratian ys 0 r c =
      (![![(0 : ℚ), 1, 1, 2], ![1, 0, 2, 3], ![0, 1, 3, 4], ![1, 0, 4, 6]] r c) := fun r c ↦ by
    rw [shadowCasoratian_apply, zero_add]
    dsimp [ys]; rw [exampleShadowSeqQ_init_eval c r]
    fin_cases r <;> fin_cases c <;> rfl
  have hys : ∀ c : Fin 4, ∀ r : Fin 3,
      ys c (1 + (r : ℤ)) = shadowCasoratian ys 0 ⟨r.1, by omega⟩ c := fun c r ↦ by
    rw [shadowCasoratian_apply, zero_add]
  have hm123 : shadowMinor3 ys 0 1 2 3 = -2 := by
    rw [shadowMinor3_def, Matrix.det_fin_three]; simp only [Matrix.of_apply, zero_add, hys, hM]
    norm_num
  have hm023 : shadowMinor3 ys 0 0 2 3 = 2 := by
    rw [shadowMinor3_def, Matrix.det_fin_three]; simp only [Matrix.of_apply, zero_add, hys, hM]
    norm_num
  have hm013 : shadowMinor3 ys 0 0 1 3 = -2 := by
    rw [shadowMinor3_def, Matrix.det_fin_three]; simp only [Matrix.of_apply, zero_add, hys, hM]
    norm_num
  have hm012 : shadowMinor3 ys 0 0 1 2 = -2 := by
    rw [shadowMinor3_def, Matrix.det_fin_three]; simp only [Matrix.of_apply, zero_add, hys, hM]
    norm_num
  have hdet_eq : (shadowCasoratian ys 0).det = -2 := by
    have hmul := congrFun (shadowCasoratian_mulVec_vopCofactorVec ys 0) 3
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hmul
    simp only [vopCofactorVec_zero, vopCofactorVec_one, vopCofactorVec_two, vopCofactorVec_three,
      hm123, hm023, hm013, hm012, hM] at hmul
    norm_num at hmul; exact hmul.symm
  have hdet_ne : (shadowCasoratian ys 0).det ≠ 0 := by rw [hdet_eq]; norm_num
  have hmul_printed :
      shadowCasoratian ys 0 *ᵥ printedVopCofactorVec ys 0 = ![-4, -12, -12, -22] := by
    ext r; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp only [printedVopCofactorVec_zero, printedVopCofactorVec_one, printedVopCofactorVec_two,
      printedVopCofactorVec_three, hm123, hm023, hm013, hm012, hM]
    fin_cases r <;> norm_num
  have hmul_printed_ne :
      shadowCasoratian ys 0 *ᵥ printedVopCofactorVec ys 0 ≠
        ![0, 0, 0, (shadowCasoratian ys 0).det] :=
    fun heq ↦ by have h0 := congrFun heq 0; rw [hmul_printed] at h0; norm_num at h0
  have ht := baseSomos5Seq_table
  have hx0 : x 0 = 1 := by simp [x, show baseSomos5Seq 0 = 1 from congrFun ht 0]
  have hx1 : x 1 = 1 := by simp [x, show baseSomos5Seq 1 = 1 from congrFun ht 1]
  have hx2 : x 2 = 1 := by simp [x, show baseSomos5Seq 2 = 1 from congrFun ht 2]
  have hx3 : x 3 = 1 := by simp [x, show baseSomos5Seq 3 = 1 from congrFun ht 3]
  have hx4 : x 4 = 1 := by simp [x, show baseSomos5Seq 4 = 1 from congrFun ht 4]
  have hrhs_val : x 4 * shadowRhsF 0 0 (-1) x 0 / dualJ1CoeffC 1 1 x 0 4 = 1 := by
    rw [shadowRhsF_apply, dualJ1NumD_def, fiveProd_def, dualJ1CoeffC_four]
    simp only [zero_add, hx0, hx1, hx2, hx3, hx4]; norm_num
  have hδ_mul : shadowCasoratian ys 0 *ᵥ δ_printed = ![2, 6, 6, 11] := by
    dsimp [δ_printed]; rw [Matrix.mulVec_smul, hmul_printed, hrhs_val, hdet_eq]
    ext r; fin_cases r <;> norm_num
  have hδ_ne : shadowCasoratian ys 0 *ᵥ δ_printed ≠
      ![0, 0, 0, x 4 * shadowRhsF 0 0 (-1) x 0 / dualJ1CoeffC 1 1 x 0 4] := fun heq ↦ by
    have h0 := congrFun heq 0; rw [hδ_mul] at h0; norm_num at h0
  exact ⟨hdet_eq, hdet_ne, hmul_printed, hmul_printed_ne, hδ_mul, hδ_ne,
    shadowCasoratian_mulVec_vopCofactorVec ys 0,
    shadowCasoratian_mulVec_vopDelta 1 1 0 0 (-1) x ys hdet_ne⟩

/-! ### 5. Erratum `S5shadows.tex:865`: Table 1 values `y_9^{(v)}, y_{10}^{(v)}` -/

/-- **Erratum 5 (`S5shadows.tex:865`)**: Table 1 prints `23, 118` for
`y_9^{(v)}, y_{10}^{(v)}`, whereas `shadowY5Explicit` gives `33, 115`; substituting `y_9 = 23`
violates the linearized Somos-5 recurrence at `n = 4` (`-10 ≠ 0`) and `n = 5` (`36 ≠ 0`), and
keeping `y_9 = 33` with `y_{10} = 118` still violates it at `n = 5` (`6 ≠ 0`). -/
theorem erratum_865_table_shadowY5_counterexample :
    let y_printed910 : ℤ → ℤ :=
      fun n ↦ if n = 9 then 23 else if n = 10 then 118 else shadowY5Explicit n
    let y_printed10 : ℤ → ℤ :=
      fun n ↦ if n = 10 then 118 else shadowY5Explicit n
    shadowY5Explicit 9 = 33 ∧ shadowY5Explicit 9 ≠ 23 ∧
      shadowY5Explicit 10 = 115 ∧ shadowY5Explicit 10 ≠ 118 ∧
      IsLinearizedShadow 1 1 baseSomos5Seq shadowY5Explicit ∧
      ¬ IsLinearizedShadow 1 1 baseSomos5Seq y_printed910 ∧
      ¬ IsLinearizedShadow 1 1 baseSomos5Seq y_printed10 := by
  intro y_printed910 y_printed10
  have ht := baseSomos5Seq_table; have hy := shadowY5Explicit_table
  have hy4 : shadowY5Explicit 4 = 1 := congrFun hy 4
  have hy5 : shadowY5Explicit 5 = 1 := congrFun hy 5
  have hy6 : shadowY5Explicit 6 = 2 := congrFun hy 6
  have hy7 : shadowY5Explicit 7 = 5 := congrFun hy 7
  have hy8 : shadowY5Explicit 8 = 17 := congrFun hy 8
  have hy9 : shadowY5Explicit 9 = 33 := congrFun hy 9
  have hy10 : shadowY5Explicit 10 = 115 := congrFun hy 10
  have hx4 : baseSomos5Seq 4 = 1 := congrFun ht 4
  have hx5 : baseSomos5Seq 5 = 2 := congrFun ht 5
  have hx6 : baseSomos5Seq 6 = 3 := congrFun ht 6
  have hx7 : baseSomos5Seq 7 = 5 := congrFun ht 7
  have hx8 : baseSomos5Seq 8 = 11 := congrFun ht 8
  have hx9 : baseSomos5Seq 9 = 37 := congrFun ht 9
  have hx10 : baseSomos5Seq 10 = 83 := congrFun ht 10
  have hnot910 : ¬ IsLinearizedShadow 1 1 baseSomos5Seq y_printed910 := by
    intro hlin; have h4 := isLinearizedShadow_iff.mp hlin 4
    dsimp [y_printed910] at h4
    norm_num [hx4, hx5, hx6, hx7, hx8, hx9, hy4, hy5, hy6, hy7, hy8] at h4
  have hnot10 : ¬ IsLinearizedShadow 1 1 baseSomos5Seq y_printed10 := by
    intro hlin; have h5 := isLinearizedShadow_iff.mp hlin 5
    dsimp [y_printed10] at h5
    norm_num [hx5, hx6, hx7, hx8, hx9, hx10, hy5, hy6, hy7, hy8, hy9] at h5
  exact ⟨hy9, by rw [hy9]; decide, hy10, by rw [hy10]; decide,
    isLinearizedShadow_shadowY5Explicit, hnot910, hnot10⟩

/-! ### 6. Erratum `S5shadows.tex:1050`: Example 5.5 intermediate `J^{(1)} = 6` -/

/-- **Erratum 7 (`S5shadows.tex:1050`)**: in Example 5.5 on `ovsienkoExampleSeq` (`α = 1 + 2ε`,
`β = 1`, `X₀ = … = X₄ = 1`), the true odd invariant is `J^{(1)} = 4 ≠ 6`; the printed
`J^{(1)} = 6` contradicts `k_1^{(1)} = 4` (`6 - 2·0 = 6 ≠ 4`) and produces
`Δ_3 = 3 + 8ε ≠ 3 + 6ε = ovsienkoExampleSeq 6`, whereas `J^{(1)} = 4` gives
`ovsienkoHankelDet n = ovsienkoExampleSeq (n + 3)` for all `n ≥ -2`. -/
theorem erratum_1050_ovsienkoExample_J1_counterexample :
    let α : DualNumber ℤ := inl 1 + inr 2
    let J_true : DualNumber ℤ := somos5InvariantJ α 1 ovsienkoExampleSeq 0
    let J_printed : DualNumber ℤ := inl 5 + inr 6
    let k₁_err : DualNumber ℤ := dualK1 J_printed ovsienkoExampleSeq
    let k₂_err : DualNumber ℤ := dualK2 J_printed ovsienkoExampleSeq
    IsDualSomos5Ovsienko1 2 ovsienkoExampleSeq ∧
      (∀ j : Fin 5, ovsienkoExampleSeq j = 1) ∧
      J_true.snd = 4 ∧ J_true.snd ≠ 6 ∧
      (dualK1 J_printed ovsienkoExampleSeq).snd = 6 ∧
      (dualK1 J_printed ovsienkoExampleSeq).snd ≠ 4 ∧
      (dualK1 J_true ovsienkoExampleSeq).snd = 4 ∧
      k₁_err = inl 3 + inr 6 ∧ k₂_err = inl (-3) - inr 6 ∧
      hankelDetSeq k₁_err k₂_err 1 (inl 2 + inr 2) 3 = inl 3 + inr 8 ∧
      hankelDetSeq k₁_err k₂_err 1 (inl 2 + inr 2) 3 ≠ ovsienkoExampleSeq 6 ∧
      ovsienkoExampleSeq 6 = inl 3 + inr 6 ∧
      ∀ n : ℤ, -2 ≤ n → ovsienkoHankelDet n = ovsienkoExampleSeq (n + 3) := by
  intro α J_true J_printed k₁_err k₂_err
  obtain ⟨hdual, _, hJ, hk1_true, _⟩ := ovsienkoExampleSeq_invariantJ
  have hinit : ∀ j : Fin 5, ovsienkoExampleSeq j = 1 := fun j ↦ by
    simp [ovsienkoExampleSeq_def]
  have hi0 : ovsienkoExampleSeq 0 = 1 := hinit 0
  have hi1 : ovsienkoExampleSeq 1 = 1 := hinit 1
  have hi2 : ovsienkoExampleSeq 2 = 1 := hinit 2
  have hi3 : ovsienkoExampleSeq 3 = 1 := hinit 3
  have hi4 : ovsienkoExampleSeq 4 = 1 := hinit 4
  obtain ⟨hk1_0, hk1_1⟩ := dualK1_unit_init J_printed ovsienkoExampleSeq
    (by rw [hi1]; rfl) (by rw [hi2]; rfl) (by rw [hi3]; rfl)
    (by rw [hi1]; rfl) (by rw [hi2]; rfl) (by rw [hi3]; rfl)
  obtain ⟨hk2_0, hk2_1⟩ := dualK2_unit_init J_printed ovsienkoExampleSeq
    (by rw [hi1]; rfl) (by rw [hi2]; rfl) (by rw [hi3]; rfl)
    (by rw [hi1]; rfl) (by rw [hi2]; rfl) (by rw [hi3]; rfl)
  have hk1_err_eq : k₁_err = inl 3 + inr 6 := by
    dsimp [k₁_err]; ext <;> [rw [hk1_0, hi4]; rw [hk1_1, hi4]] <;> rfl
  have hk2_err_eq : k₂_err = inl (-3) - inr 6 := by
    dsimp [k₂_err]; ext <;> [rw [hk2_0, hi0, hi4]; rw [hk2_1, hi0, hi4]] <;> rfl
  have hk1_err_snd : (dualK1 J_printed ovsienkoExampleSeq).snd = 6 := by
    change k₁_err.snd = 6; rw [hk1_err_eq]; rfl
  have hk1_true_snd : (dualK1 J_true ovsienkoExampleSeq).snd = 4 := by
    rw [hk1_true]; rfl
  have hs3_err : hankelMoment k₁_err k₂_err 1 (inl 2 + inr 2) 3 = inl 7 + inr 16 := by
    rw [hankelMoment_three, hk1_err_eq, hk2_err_eq]; ext <;> rfl
  have hΔ3_err : hankelDetSeq k₁_err k₂_err 1 (inl 2 + inr 2) 3 = inl 3 + inr 8 := by
    have h3 := (hankelDetSeq_three k₁_err k₂_err 1 (inl 2 + inr 2)).2
    rw [hs3_err] at h3; rw [h3]; ext <;> rfl
  have hov6 : ovsienkoExampleSeq 6 = inl 3 + inr 6 := by
    have h := ovsienkoHankelDet_eq_ovsienkoExampleSeq (n := 3) (by omega)
    have h3 := ovsienkoHankelDet_values.2.2.2.1
    rw [show (3 : ℤ) + 3 = 6 by ring, h3] at h; exact h.symm
  have hΔ3_ne : hankelDetSeq k₁_err k₂_err 1 (inl 2 + inr 2) 3 ≠ ovsienkoExampleSeq 6 := by
    rw [hΔ3_err, hov6]; intro heq
    have hsnd := congrArg TrivSqZeroExt.snd heq
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      zero_add] at hsnd
    omega
  exact ⟨hdual, hinit, by dsimp [J_true]; rw [hJ]; rfl, by dsimp [J_true]; rw [hJ]; decide,
    hk1_err_snd, by rw [hk1_err_snd]; decide, hk1_true_snd, hk1_err_eq, hk2_err_eq, hΔ3_err,
    hΔ3_ne, hov6, fun _ hn ↦ ovsienkoHankelDet_eq_ovsienkoExampleSeq hn⟩

end Papers.arxiv_2409_00406

end
