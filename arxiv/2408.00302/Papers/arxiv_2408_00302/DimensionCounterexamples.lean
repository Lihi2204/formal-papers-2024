module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Kumbhakar, "New and General Type
   Meromorphic $1$-forms on Curves", arXiv:2408.00302, https://arxiv.org/abs/2408.00302, DOI:
   https://doi.org/10.1080/00927872.2025.2569453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00302.Defs
public import Papers.arxiv_2408_00302.RatFuncBridge
public import Papers.arxiv_2408_00302.Pullback
public import Papers.arxiv_2408_00302.EllipticHyperelliptic
public import Papers.arxiv_2408_00302.RatFuncForms

import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Derivative
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import all Papers.arxiv_2408_00302.EllipticHyperelliptic

/-!
# Explicit Families in `Ω(D)` and Counterexamples to Theorem 4.11

Formalizes the three families of differentials in `Ω(D)` (`NGADE.tex`, Section 4.2, items (1)–(3),
lines 556–567) and constructs explicit counterexamples refuting the stated arbitrary-subspace lower
bound `n ⌊m/2⌋` of `Theorem 4.11(i)–(ii)` (`NGADE.tex`, lines 575–579) on both `ℙ¹` (`n = 5,
m = 4, z₀ = 1`) and the elliptic curve `E₀ : y ^ 2 = x ^ 3 - 4 x` (`n = 10, m = 10`).

## Formalization notes

* In `NGADE.tex:557`, `x^(z₀ - 2)` evaluates to `x⁻¹` when `z₀ = 1` and `c ≠ 0`, introducing an
  unintended pole at `0`; `p1DivisorForm` guards this term with `if 2 ≤ z₀`, while
  `p1DivisorForm_unguarded_z0_one_not_mem_omegaDivisor` and
  `p1DivisorForm_unguarded_z0_one_counterexample` prove the unguarded `z₀ = 1` form fails `Ω(D)`.
* In `NGADE.tex:562, 566`, `Res_{S_i}(ω) = d_{i,1}` omits both the `y(S_i)⁻¹` factor from `dx / y`
  and the contributions of higher polar terms `d_{i,j}` (`j ≥ 2`);
  `OddModel.kres_oddModelDivisorForm_S_add` establishes linearity in `d_{i₀,1}` with slope
  `y(S_{i₀})⁻¹`, `OddModel.kres_oddModelDivisorForm_S_add_sq` computes the `d_{i₀,2}` residue
  shift, `OddModel.kres_oddModelDivisorForm_S_eq` recovers the residue when higher terms vanish,
  and `OddModel.oddModelDivisorForm_res_counterexample` witnesses both failures on `E₀`.
* In `NGADE.tex:566`, the `∞` pole multiplicity on `H` is written `2u + 2g - 2` whereas the actual
  order of `(x - x_P)^u dx / y` at `∞` is `2g - 2 - 2u ≥ -(2u + 2g - 2)` for `1 ≤ g`
  (`OddModel.kord_oddModelDivisorForm_leading_inftyPlace`); on `H₀` (`g = 2`, `u = 0`),
  `OddModel.oddModelDivisorForm_infty_order_counterexample` gives `∞`-order `2 ≠ -2`.
* `NGADE.tex` Theorem 4.11(i)–(ii) (`NGADE.tex:575–579`) holds for a constructed subspace of
  dimension `min n (m / 2)`, not of dimension `n ⌊m/2⌋` (see `dim_thm_p1_counterexample` and
  `dim_thm_elliptic_counterexample`).
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry KaehlerDifferential
open TauCeti.AlgebraicGeometry.RegularProperCurveCat
open scoped IntermediateField PaperLib.AlgebraicGeometry.Curves

namespace Papers.arxiv_2408_00302

section DivisorFamilies

variable {C : Type*} [Field C]

/-- Construction (1) of `NGADE.tex:557–559` on `ℙ¹_C`, guarded by `if 2 ≤ z₀` on the leading
polynomial term so `z₀ = 1` introduces no pole at `0`. -/
def p1DivisorForm (n m z₀ : ℕ) (R : Fin n → C) (S : Fin m → C) (w : Fin m → ℕ)
    (c : C) (cR : Fin n → C) (d : Fin m → ℕ → C) :
    Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
  p1OfRatFunc ((if 2 ≤ z₀ then RatFunc.C c * RatFunc.X ^ (z₀ - 2) else 0) +
    ∑ i : Fin n, RatFunc.C (cR i) / (RatFunc.X - RatFunc.C (R i)) +
    ∑ i : Fin m, ∑ j ∈ Finset.Icc 1 (w i),
      RatFunc.C (d i j) / (RatFunc.X - RatFunc.C (S i)) ^ j) • p1Dx C

theorem p1DivisorForm_def (n m z₀ : ℕ) (R : Fin n → C) (S : Fin m → C) (w : Fin m → ℕ)
    (c : C) (cR : Fin n → C) (d : Fin m → ℕ → C) :
    p1DivisorForm n m z₀ R S w c cR d =
      p1OfRatFunc ((if 2 ≤ z₀ then RatFunc.C c * RatFunc.X ^ (z₀ - 2) else 0) +
        ∑ i : Fin n, RatFunc.C (cR i) / (RatFunc.X - RatFunc.C (R i)) +
        ∑ i : Fin m, ∑ j ∈ Finset.Icc 1 (w i),
          RatFunc.C (d i j) / (RatFunc.X - RatFunc.C (S i)) ^ j) • p1Dx C := by
  rw [p1DivisorForm]

private theorem mem_omegaDivisor_of_coeff_le [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} {D : Divisor C X.toScheme.functionField}
    {ω : Ω[X.toScheme.functionField⁄C]}
    (h : ∀ hω : ω ≠ 0, ∀ P : Place C X.toScheme.functionField, -D.coeff P ≤ kord hω P) :
    ω ∈ omegaDivisor X D :=
  (mem_omegaDivisor_iff).mpr fun hω ↦ WeilDivisor.le_iff.mpr fun P ↦ by
    rw [WeilDivisor.coeff_neg, coeff_kdiv]; exact h hω P

private theorem zero_le_coeff {k K : Type*} [Field k] [Field K] [Algebra k K]
    {D : Divisor k K} (hD : 0 ≤ D) (P : Place k K) : 0 ≤ WeilDivisor.coeff D P := by
  have h := WeilDivisor.coeff_le_coeff hD P
  rwa [WeilDivisor.coeff_zero] at h

private theorem coeff_sum {k K : Type*} [Field k] [Field K] [Algebra k K]
    {ι : Type*} (s : Finset ι) (f : ι → Divisor k K) (P : Place k K) :
    WeilDivisor.coeff (∑ i ∈ s, f i) P = ∑ i ∈ s, WeilDivisor.coeff (f i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [WeilDivisor.coeff_zero]
  | insert _ _ h ih => simp only [Finset.sum_insert h, WeilDivisor.coeff_add, ih]

private theorem single_le_coeff_sum {k K : Type*} [Field k] [Field K] [Algebra k K]
    {ι : Type*} [Fintype ι] (f : ι → Divisor k K) (hf : ∀ i, 0 ≤ f i) (i₀ : ι)
    (P : Place k K) : WeilDivisor.coeff (f i₀) P ≤ WeilDivisor.coeff (∑ i, f i) P := by
  rw [coeff_sum]
  exact Finset.single_le_sum (fun i _ ↦ zero_le_coeff (hf i) P) (Finset.mem_univ i₀)

/-- Membership of `p1DivisorForm` in `Ω(D)` for `1 ≤ z₀` (`NGADE.tex:557–559`). -/
theorem p1DivisorForm_mem_omegaDivisor [IsAlgClosed C] [CharZero C] {n m z₀ : ℕ} (hz₀ : 1 ≤ z₀)
    (R : Fin n → C) (S : Fin m → C) (w : Fin m → ℕ) (c : C) (cR : Fin n → C)
    (d : Fin m → ℕ → C) :
    p1DivisorForm n m z₀ R S w c cR d ∈
      omegaDivisor (projectiveLineCurve C)
        ((∑ i : Fin n, WeilDivisor.ofPoint (p1Point (R i))) +
          (z₀ : ℤ) • WeilDivisor.ofPoint (p1Infty C) +
          ∑ i : Fin m, (w i : ℤ) • WeilDivisor.ofPoint (p1Point (S i))) := by
  set D : Divisor C (projectiveLineCurve C).toScheme.functionField :=
    (∑ i : Fin n, WeilDivisor.ofPoint (p1Point (R i))) +
      (z₀ : ℤ) • WeilDivisor.ofPoint (p1Infty C) +
      ∑ i : Fin m, (w i : ℤ) • WeilDivisor.ofPoint (p1Point (S i))
  have hnnR : 0 ≤ ∑ i : Fin n, WeilDivisor.ofPoint (p1Point (R i)) :=
    Finset.sum_nonneg fun _ _ ↦ WeilDivisor.ofPoint_nonneg _
  have hnnZ : 0 ≤ (z₀ : ℤ) • WeilDivisor.ofPoint (p1Infty C) :=
    smul_nonneg (Int.natCast_nonneg z₀) (WeilDivisor.ofPoint_nonneg _)
  have hnnS : 0 ≤ ∑ i : Fin m, (w i : ℤ) • WeilDivisor.ofPoint (p1Point (S i)) :=
    Finset.sum_nonneg fun i _ ↦
      smul_nonneg (Int.natCast_nonneg (w i)) (WeilDivisor.ofPoint_nonneg _)
  have hD_nonneg : 0 ≤ D := add_nonneg (add_nonneg hnnR hnnZ) hnnS
  have hInf_le : (z₀ : ℤ) ≤ WeilDivisor.coeff D (p1Infty C) := by
    have h1 := zero_le_coeff hnnR (p1Infty C); have h2 := zero_le_coeff hnnS (p1Infty C)
    simp only [D, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
      mul_one] at *; omega
  have hR_le (i : Fin n) : (1 : ℤ) ≤ WeilDivisor.coeff D (p1Point (R i)) := by
    have h1 := single_le_coeff_sum (fun k ↦ WeilDivisor.ofPoint (p1Point (R k)))
      (fun _ ↦ WeilDivisor.ofPoint_nonneg _) i (p1Point (R i))
    have h2 := zero_le_coeff hnnZ (p1Point (R i)); have h3 := zero_le_coeff hnnS (p1Point (R i))
    rw [WeilDivisor.coeff_ofPoint_self] at h1; simp only [D, WeilDivisor.coeff_add] at *; omega
  have hS_le (i : Fin m) : (w i : ℤ) ≤ WeilDivisor.coeff D (p1Point (S i)) := by
    have h1 := single_le_coeff_sum (fun k ↦ (w k : ℤ) • WeilDivisor.ofPoint (p1Point (S k)))
      (fun k ↦ smul_nonneg (Int.natCast_nonneg (w k)) (WeilDivisor.ofPoint_nonneg _))
      i (p1Point (S i))
    have h2 := zero_le_coeff hnnR (p1Point (S i)); have h3 := zero_le_coeff hnnZ (p1Point (S i))
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at h1
    simp only [D, WeilDivisor.coeff_add] at *; omega
  have h0_mem : p1OfRatFunc (if 2 ≤ z₀ then RatFunc.C c * RatFunc.X ^ (z₀ - 2) else 0) •
      p1Dx C ∈ omegaDivisor (projectiveLineCurve C) D := by
    split_ifs with hz2
    · refine mem_omegaDivisor_of_coeff_le fun hω P ↦ ?_
      have hc0 : c ≠ 0 := fun hc0 ↦
        hω (by rw [hc0, map_zero, zero_mul, p1OfRatFunc_zero, zero_smul])
      rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
      · rw [kord_smul_p1Dx_p1Infty hω, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X,
          ← map_pow, ← map_mul, RatFunc.intDegree_polynomial,
          Polynomial.natDegree_C_mul_X_pow _ _ hc0]
        omega
      · rw [kord_smul_p1Dx_p1Point hω a, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X,
          ← map_pow, ← map_mul, Place.ord_adicOfIrreducible_algebraMap]
        have := zero_le_coeff hD_nonneg (p1Point a); omega
    · rw [p1OfRatFunc_zero, zero_smul]; exact (omegaDivisor _ D).zero_mem
  have hpole_mem (a α : C) (k : ℕ) (hk : 1 ≤ k)
      (hka : (k : ℤ) ≤ WeilDivisor.coeff D (p1Point a)) :
      p1OfRatFunc (RatFunc.C α / (RatFunc.X - RatFunc.C a) ^ k) • p1Dx C ∈
        omegaDivisor (projectiveLineCurve C) D := by
    refine mem_omegaDivisor_of_coeff_le fun hω P ↦ ?_
    have hα : α ≠ 0 := fun h0 ↦ hω (by rw [h0, map_zero, zero_div, p1OfRatFunc_zero, zero_smul])
    rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨b, rfl⟩
    · have hX := pow_ne_zero k (TauCeti.RatFunc.X_sub_C_ne_zero a)
      rw [kord_smul_p1Dx_p1Infty hω, RatFunc.intDegree_div ((map_ne_zero _).mpr hα) hX,
        RatFunc.intDegree_C, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
        ← map_pow, RatFunc.intDegree_polynomial, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one]
      omega
    · rw [kord_smul_p1Dx_p1Point hω b, ← ord_p1OfRatFunc_p1Point b, p1OfRatFunc_div,
        p1OfRatFunc_C, p1OfRatFunc_pow, p1OfRatFunc_sub, p1OfRatFunc_X, p1OfRatFunc_C,
        (p1Point b).ord_div ((map_ne_zero _).mpr hα) (pow_ne_zero k (p1X_sub_C_ne_zero a)),
        Place.ord_algebraMap, Place.ord_pow]
      rcases eq_or_ne b a with rfl | hba
      · rw [ord_p1X_sub_C_p1Point, mul_one]; omega
      · rw [ord_p1X_sub_C_p1Point_of_ne hba, mul_zero]
        have := zero_le_coeff hD_nonneg (p1Point b); omega
  rw [p1DivisorForm_def, p1OfRatFunc_add, p1OfRatFunc_add, add_smul, add_smul]
  refine (omegaDivisor _ D).add_mem ((omegaDivisor _ D).add_mem h0_mem ?_) ?_
  · rw [p1OfRatFunc_sum, Finset.sum_smul]
    exact (omegaDivisor _ D).sum_mem fun i _ ↦ by
      simpa only [pow_one] using hpole_mem (R i) (cR i) 1 le_rfl (hR_le i)
  · rw [p1OfRatFunc_sum, Finset.sum_smul]
    refine (omegaDivisor _ D).sum_mem fun i _ ↦ ?_
    rw [p1OfRatFunc_sum, Finset.sum_smul]
    exact (omegaDivisor _ D).sum_mem fun j hj ↦
      hpole_mem (S i) (d i j) j (Finset.mem_Icc.mp hj).1
        (le_trans (Int.ofNat_le.mpr (Finset.mem_Icc.mp hj).2) (hS_le i))

/-- For `z₀ = 1` and `c ≠ 0`, the unguarded leading term `c x ^ (-1 : ℤ)` of `NGADE.tex:557`
introduces a simple pole at `x = 0`, so the unguarded form lies outside `Ω(D)` whenever
`0 ∉ range R ∪ range S`. -/
theorem p1DivisorForm_unguarded_z0_one_not_mem_omegaDivisor [IsAlgClosed C] [CharZero C]
    {n m : ℕ} (R : Fin n → C) (S : Fin m → C) (w : Fin m → ℕ)
    (hR0 : ∀ i, R i ≠ 0) (hS0 : ∀ j, S j ≠ 0)
    (c : C) (hc : c ≠ 0) (cR : Fin n → C) (d : Fin m → ℕ → C) :
    p1OfRatFunc (RatFunc.C c * RatFunc.X ^ (-1 : ℤ) +
        ∑ i : Fin n, RatFunc.C (cR i) / (RatFunc.X - RatFunc.C (R i)) +
        ∑ i : Fin m, ∑ j ∈ Finset.Icc 1 (w i),
          RatFunc.C (d i j) / (RatFunc.X - RatFunc.C (S i)) ^ j) • p1Dx C ∉
      omegaDivisor (projectiveLineCurve C)
        ((∑ i : Fin n, WeilDivisor.ofPoint (p1Point (R i))) +
          (1 : ℤ) • WeilDivisor.ofPoint (p1Infty C) +
          ∑ i : Fin m, (w i : ℤ) • WeilDivisor.ofPoint (p1Point (S i))) := by
  classical
  set D : Divisor C (projectiveLineCurve C).toScheme.functionField :=
    (∑ i : Fin n, WeilDivisor.ofPoint (p1Point (R i))) +
      (1 : ℤ) • WeilDivisor.ofPoint (p1Infty C) +
      ∑ i : Fin m, (w i : ℤ) • WeilDivisor.ofPoint (p1Point (S i))
  set ω₀ : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
    p1OfRatFunc (RatFunc.C c / (RatFunc.X - RatFunc.C (0 : C))) • p1Dx C
  have hsplit : p1OfRatFunc (RatFunc.C c * RatFunc.X ^ (-1 : ℤ) +
        ∑ i : Fin n, RatFunc.C (cR i) / (RatFunc.X - RatFunc.C (R i)) +
        ∑ i : Fin m, ∑ j ∈ Finset.Icc 1 (w i),
          RatFunc.C (d i j) / (RatFunc.X - RatFunc.C (S i)) ^ j) • p1Dx C =
      ω₀ + p1DivisorForm n m 1 R S w 0 cR d := by
    rw [p1DivisorForm_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : ¬ 2 ≤ 1), zero_add]
    simp only [ω₀, zpow_neg_one, map_zero, sub_zero, div_eq_mul_inv, p1OfRatFunc_add, add_smul,
      add_assoc]
  have hres : kres (p1Point (0 : C)) ω₀ = c := kres_C_div_X_sub_C_p1Point_self 0 c
  have hω₀ : ω₀ ≠ 0 := fun h0 ↦ hc (by rw [← hres, h0, kres_zero])
  have hD0 : WeilDivisor.coeff D (p1Point (0 : C)) = 0 := by
    rw [show D = _ from rfl, WeilDivisor.coeff_add, WeilDivisor.coeff_add, coeff_sum, coeff_sum,
      WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (p1Infty_ne_p1Point (0 : C)).symm,
      mul_zero, Finset.sum_eq_zero fun i _ ↦
        WeilDivisor.coeff_ofPoint_of_ne (p1Point_injective.ne (hR0 i)).symm,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_of_ne (p1Point_injective.ne (hS0 i)).symm, mul_zero],
      add_zero, add_zero]
  intro hmem
  have hmem₀ : ω₀ ∈ omegaDivisor (projectiveLineCurve C) D := by
    have hsub := (omegaDivisor (projectiveLineCurve C) D).sub_mem (hsplit ▸ hmem)
      (p1DivisorForm_mem_omegaDivisor le_rfl R S w 0 cR d)
    simpa only [add_sub_cancel_right] using hsub
  have hle := WeilDivisor.coeff_le_coeff ((mem_omegaDivisor_iff).mp hmem₀ hω₀) (p1Point (0 : C))
  rw [WeilDivisor.coeff_neg, coeff_kdiv, hD0, neg_zero] at hle
  exact hc (hres.symm.trans (kres_eq_zero_of_nonneg_kord hω₀ hle))

/-- Concrete witness showing the unguarded `z₀ = 1` expression of `NGADE.tex:557` (`n = 1`,
`m = 2`, `R = ![1]`, `S = ![2, 3]`, `w = ![2, 2]`, `c = 1`) fails to lie in `Ω(D)`. -/
theorem p1DivisorForm_unguarded_z0_one_counterexample [IsAlgClosed C] [CharZero C] :
    let R : Fin 1 → C := ![1]
    let S : Fin 2 → C := ![2, 3]
    let w : Fin 2 → ℕ := ![2, 2]
    let cR : Fin 1 → C := ![1]
    let d : Fin 2 → ℕ → C := fun _ j ↦ if j = 2 then 1 else 0
    let D : Divisor C (projectiveLineCurve C).toScheme.functionField :=
      (∑ i : Fin 1, WeilDivisor.ofPoint (p1Point (R i))) +
        (1 : ℤ) • WeilDivisor.ofPoint (p1Infty C) +
        ∑ i : Fin 2, (w i : ℤ) • WeilDivisor.ofPoint (p1Point (S i))
    ∃ ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C],
      ω = p1OfRatFunc (RatFunc.C (1 : C) * RatFunc.X ^ (-1 : ℤ) +
          ∑ i : Fin 1, RatFunc.C (cR i) / (RatFunc.X - RatFunc.C (R i)) +
          ∑ i : Fin 2, ∑ j ∈ Finset.Icc 1 (w i),
            RatFunc.C (d i j) / (RatFunc.X - RatFunc.C (S i)) ^ j) • p1Dx C ∧
        ω ∉ omegaDivisor (projectiveLineCurve C) D ∧
        p1DivisorForm 1 2 1 R S w 1 cR d ∈ omegaDivisor (projectiveLineCurve C) D := by
  intro R S w cR d D
  refine ⟨_, rfl, p1DivisorForm_unguarded_z0_one_not_mem_omegaDivisor R S w ?_ ?_ 1 one_ne_zero
    cR d, p1DivisorForm_mem_omegaDivisor le_rfl R S w 1 cR d⟩
  · intro i; fin_cases i; norm_num [R]
  · intro j; fin_cases j <;> norm_num [S]

/-- Residue of `p1DivisorForm` at `p1Point (S i₀)` (`NGADE.tex:559`). -/
theorem kres_p1DivisorForm_S [IsAlgClosed C] [CharZero C] {n m z₀ : ℕ}
    {R : Fin n → C} {S : Fin m → C} (hS : Function.Injective S) (hRS : ∀ i j, R i ≠ S j)
    (w : Fin m → ℕ) (c : C) (cR : Fin n → C) (d : Fin m → ℕ → C) (i₀ : Fin m) :
    kres (p1Point (S i₀)) (p1DivisorForm n m z₀ R S w c cR d) =
      if 1 ≤ w i₀ then d i₀ 1 else 0 := by
  rw [p1DivisorForm_def, p1OfRatFunc_add, p1OfRatFunc_add, add_smul, add_smul, kres_add, kres_add]
  have h0 : kres (p1Point (S i₀))
      (p1OfRatFunc (if 2 ≤ z₀ then RatFunc.C c * RatFunc.X ^ (z₀ - 2) else 0) • p1Dx C) = 0 := by
    split_ifs
    · rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_pow, ← map_mul]
      exact kres_poly_p1Dx _ _
    · rw [p1OfRatFunc_zero, zero_smul, kres_zero]
  have h1 : kres (p1Point (S i₀))
      (p1OfRatFunc (∑ i : Fin n, RatFunc.C (cR i) / (RatFunc.X - RatFunc.C (R i))) •
        p1Dx C) = 0 := by
    rw [p1OfRatFunc_sum, Finset.sum_smul, kres_def, Place.kaehlerResidueOfPerfectField_sum]
    simp only [← kres_def]
    exact Finset.sum_eq_zero fun i _ ↦ kres_C_div_X_sub_C_p1Point_ne (hRS i i₀).symm (cR i)
  rw [h0, h1, zero_add, zero_add, p1OfRatFunc_sum, Finset.sum_smul, kres_def,
    Place.kaehlerResidueOfPerfectField_sum]
  simp only [← kres_def]
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
      rw [p1OfRatFunc_sum, Finset.sum_smul, kres_def, Place.kaehlerResidueOfPerfectField_sum]
      simp only [← kres_def]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).1 with rfl | hj2
        · simpa only [pow_one] using kres_C_div_X_sub_C_p1Point_ne (hS.ne hi).symm (d i 1)
        · exact kres_C_div_X_sub_C_pow_p1Dx hj2 (S i) (d i j) (p1Point (S i₀)))
    (fun h ↦ absurd (Finset.mem_univ i₀) h), p1OfRatFunc_sum, Finset.sum_smul, kres_def,
    Place.kaehlerResidueOfPerfectField_sum]
  simp only [← kres_def]
  split_ifs with hw
  · rw [Finset.sum_eq_single 1 (fun j hj hj1 ↦ kres_C_div_X_sub_C_pow_p1Dx
        (by have := (Finset.mem_Icc.mp hj).1; omega) (S i₀) (d i₀ j) (p1Point (S i₀)))
      (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hw⟩) h), pow_one,
      kres_C_div_X_sub_C_p1Point_self]
  · exact Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_Icc.mp hj; omega

/-- Residue of `p1DivisorForm` at `p1Point (R i₀)` (`NGADE.tex:559`). -/
theorem kres_p1DivisorForm_R [IsAlgClosed C] [CharZero C] {n m z₀ : ℕ}
    {R : Fin n → C} {S : Fin m → C} (hR : Function.Injective R) (hRS : ∀ i j, R i ≠ S j)
    (w : Fin m → ℕ) (c : C) (cR : Fin n → C) (d : Fin m → ℕ → C) (i₀ : Fin n) :
    kres (p1Point (R i₀)) (p1DivisorForm n m z₀ R S w c cR d) = cR i₀ := by
  rw [p1DivisorForm_def, p1OfRatFunc_add, p1OfRatFunc_add, add_smul, add_smul, kres_add, kres_add]
  have h0 : kres (p1Point (R i₀))
      (p1OfRatFunc (if 2 ≤ z₀ then RatFunc.C c * RatFunc.X ^ (z₀ - 2) else 0) • p1Dx C) = 0 := by
    split_ifs
    · rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_pow, ← map_mul]
      exact kres_poly_p1Dx _ _
    · rw [p1OfRatFunc_zero, zero_smul, kres_zero]
  have h2 : kres (p1Point (R i₀))
      (p1OfRatFunc (∑ i : Fin m, ∑ j ∈ Finset.Icc 1 (w i),
        RatFunc.C (d i j) / (RatFunc.X - RatFunc.C (S i)) ^ j) • p1Dx C) = 0 := by
    rw [p1OfRatFunc_sum, Finset.sum_smul, kres_def, Place.kaehlerResidueOfPerfectField_sum]
    simp only [← kres_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [p1OfRatFunc_sum, Finset.sum_smul, kres_def, Place.kaehlerResidueOfPerfectField_sum]
    simp only [← kres_def]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).1 with rfl | hj2
      · simpa only [pow_one] using kres_C_div_X_sub_C_p1Point_ne (hRS i₀ i) (d i 1)
      · exact kres_C_div_X_sub_C_pow_p1Dx hj2 (S i) (d i j) (p1Point (R i₀))
  rw [h0, h2, zero_add, add_zero, p1OfRatFunc_sum, Finset.sum_smul, kres_def,
    Place.kaehlerResidueOfPerfectField_sum]
  simp only [← kres_def]
  rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ kres_C_div_X_sub_C_p1Point_ne (hR.ne hi.symm) (cR i))
    (fun h ↦ absurd (Finset.mem_univ i₀) h), kres_C_div_X_sub_C_p1Point_self]

namespace OddModel

/-- Constructions (2) and (3) of `NGADE.tex:561–567` unified on `OddModel X g` (`1 ≤ g`). -/
def oddModelDivisorForm {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g)
    (n m u : ℕ) (xP : C) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℕ) (c : C) (cR : Fin n → C) (d : Fin m → ℕ → C)
    (f : Fin (2 * g + 1) → ℕ → C) : Ω[X.toScheme.functionField⁄C] :=
  let al := algebraMap C X.toScheme.functionField
  ((al c * (M.x - al xP) ^ u +
      ∑ i : Fin n, al (cR i) / (M.x - al (xR i)) +
      ∑ i : Fin m, ∑ j ∈ Finset.Icc 1 (w i), al (d i j) / (M.x - al (xS i)) ^ j +
      ∑ t : Fin (2 * g + 1), ∑ j ∈ Finset.Icc 1 (k t), al (f t j) / (M.x - al (M.e t)) ^ j) *
    M.y⁻¹) • D C X.toScheme.functionField M.x

theorem oddModelDivisorForm_def {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g)
    (n m u : ℕ) (xP : C) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℕ) (c : C) (cR : Fin n → C) (d : Fin m → ℕ → C)
    (f : Fin (2 * g + 1) → ℕ → C) :
    M.oddModelDivisorForm n m u xP xR xS w k c cR d f =
      let al := algebraMap C X.toScheme.functionField
      ((al c * (M.x - al xP) ^ u +
          ∑ i : Fin n, al (cR i) / (M.x - al (xR i)) +
          ∑ i : Fin m, ∑ j ∈ Finset.Icc 1 (w i), al (d i j) / (M.x - al (xS i)) ^ j +
          ∑ t : Fin (2 * g + 1), ∑ j ∈ Finset.Icc 1 (k t),
            al (f t j) / (M.x - al (M.e t)) ^ j) *
        M.y⁻¹) • D C X.toScheme.functionField M.x := by
  rw [oddModelDivisorForm]

private theorem ord_x_sub_eq_zero_of_ord_ne {X : RegularProperCurveCat C} {g : ℕ}
    (M : OddModel X g) {P : Place C X.toScheme.functionField} {a b : C}
    (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1) (hba : b ≠ a) :
    P.ord (M.x - algebraMap C X.toScheme.functionField b) = 0 := by
  have hdiff : (M.x - algebraMap C X.toScheme.functionField a) -
      (M.x - algebraMap C X.toScheme.functionField b) =
      algebraMap C X.toScheme.functionField (b - a) := by simp only [map_sub]; ring
  have hne : M.x - algebraMap C X.toScheme.functionField b ≠ 0 := M.x_sub_ne_zero b
  by_contra h0
  have hle := P.min_ord_le_ord_add (f := M.x - algebraMap C _ a) (g := -(M.x - algebraMap C _ b))
    (by rw [← sub_eq_add_neg, hdiff]; exact (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hba))
  rw [← sub_eq_add_neg, hdiff, P.ord_algebraMap, hPa, Place.ord_neg] at hle
  have h2 : -(M.x - algebraMap C X.toScheme.functionField a) +
      algebraMap C X.toScheme.functionField (b - a) =
      -(M.x - algebraMap C X.toScheme.functionField b) := by simp only [map_sub]; ring
  have hle' := P.min_ord_le_ord_add (f := -(M.x - algebraMap C _ a))
    (g := algebraMap C _ (b - a)) (by rw [h2]; exact neg_ne_zero.mpr hne)
  rw [h2, Place.ord_neg, Place.ord_neg, hPa, P.ord_algebraMap] at hle'; omega

private theorem ord_x_sub_nonneg_of_ne_inftyPlace [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g)
    {P : Place C X.toScheme.functionField} (hP : P ≠ M.inftyPlace) (a : C) :
    0 ≤ P.ord (M.x - algebraMap C X.toScheme.functionField a) := by
  rcases M.place_trichotomy P with rfl | ⟨t, rfl⟩ | ⟨b, _, hPb, _, _⟩
  · exact absurd rfl hP
  · rcases eq_or_ne (M.e t) a with h | h
    · rw [← h, M.ord_specialPlace_x_sub_self t]; decide
    · rw [M.ord_specialPlace_x_sub_of_ne t h]
  · rcases eq_or_ne a b with rfl | hab
    · rw [hPb]; decide
    · rw [M.ord_x_sub_eq_zero_of_ord_ne hPb hab]

private theorem eq_or_conjugate_of_ordinary [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g)
    {P Q : Place C X.toScheme.functionField} {a : C}
    (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1) (hPy : P.ord M.y = 0)
    (hQa : 0 < Q.ord (M.x - algebraMap C X.toScheme.functionField a)) :
    Q = P ∨ Q = M.conjugatePlace P := by
  have hne : ∀ t, a ≠ M.e t := fun t ht ↦ by
    have hysq := congrArg P.ord M.hy_sq
    rw [Place.ord_pow, hPy, mul_zero,
      P.ord_prod Finset.univ fun s _ ↦ M.x_sub_ne_zero (M.e s)] at hysq
    have hsum_pos : 0 < ∑ s : Fin (2 * g + 1), P.ord (M.x - algebraMap C _ (M.e s)) :=
      Finset.sum_pos' (fun s _ ↦ M.ord_x_sub_nonneg_of_ne_inftyPlace
        (fun hinf ↦ by rw [hinf, M.ord_inftyPlace_x_sub] at hPa; omega) (M.e s))
        ⟨t, Finset.mem_univ t, by rw [← ht, hPa]; decide⟩
    omega
  have hprod : (∏ t : Fin (2 * g + 1), (a - M.e t)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ ↦ sub_ne_zero.mpr (hne t)
  obtain ⟨b, hb_sq⟩ := IsAlgClosed.exists_pow_nat_eq (∏ t : Fin (2 * g + 1), (a - M.e t)) two_pos
  have hb0 : b ≠ 0 := fun h0 ↦ hprod (by rw [← hb_sq, h0, zero_pow two_ne_zero])
  obtain ⟨P₀, -, -, -, -, -, -, hfib⟩ := M.exists_ordinaryPair hb0 hb_sq
  rcases hfib P (by rw [hPa]; decide) with rfl | rfl
  · exact hfib Q hQa
  · exact (hfib Q hQa).elim (fun h ↦ Or.inr (by rw [h, M.conjugatePlace_conjugatePlace]))
      (fun h ↦ Or.inl h)

private theorem kord_smul_D_x [IsAlgClosed C] [CharZero C] {X : RegularProperCurveCat C} {g : ℕ}
    (M : OddModel X g) {z : X.toScheme.functionField} (hz : z ≠ 0)
    (Q : Place C X.toScheme.functionField) :
    kord (smul_ne_zero hz M.D_x_ne_zero) Q = Q.ord z + kord M.D_x_ne_zero Q := by
  let uz : X.toScheme.functionFieldˣ := Units.mk0 z hz
  have hcongr := kdiv_congr (show z • D C _ M.x = (uz : _) • D C _ M.x from rfl)
    (smul_ne_zero hz M.D_x_ne_zero) (smul_ne_zero uz.ne_zero M.D_x_ne_zero)
  rw [← coeff_kdiv, hcongr, kdiv_smul M.D_x_ne_zero uz, WeilDivisor.coeff_add,
    Divisor.coeff_principal, coeff_kdiv]; rfl

/-- Membership of `oddModelDivisorForm` in `Ω(D)` (`NGADE.tex:561–567`). -/
theorem oddModelDivisorForm_mem_omegaDivisor [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g) (n m u : ℕ) (xP : C)
    (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ) (k : Fin (2 * g + 1) → ℕ)
    (c : C) (cR : Fin n → C) (d : Fin m → ℕ → C) (f : Fin (2 * g + 1) → ℕ → C)
    (R_pl : Fin n → Place C X.toScheme.functionField)
    (S_pl : Fin m → Place C X.toScheme.functionField)
    (hRx : ∀ i, (R_pl i).ord (M.x - algebraMap C X.toScheme.functionField (xR i)) = 1)
    (hRy : ∀ i, (R_pl i).ord M.y = 0)
    (hSx : ∀ i, (S_pl i).ord (M.x - algebraMap C X.toScheme.functionField (xS i)) = 1)
    (hSy : ∀ i, (S_pl i).ord M.y = 0) :
    M.oddModelDivisorForm n m u xP xR xS w k c cR d f ∈
      omegaDivisor X
        ((∑ i : Fin n, (WeilDivisor.ofPoint (R_pl i) +
            WeilDivisor.ofPoint (M.conjugatePlace (R_pl i)))) +
          (∑ i : Fin m, (w i : ℤ) • (WeilDivisor.ofPoint (S_pl i) +
            WeilDivisor.ofPoint (M.conjugatePlace (S_pl i)))) +
          (∑ t : Fin (2 * g + 1), (2 * k t : ℤ) • WeilDivisor.ofPoint (M.specialPlace t)) +
          (2 * u + 2 * g - 2 : ℤ) • WeilDivisor.ofPoint M.inftyPlace) := by
  set D₁ : Divisor C X.toScheme.functionField :=
    ∑ i : Fin n, (WeilDivisor.ofPoint (R_pl i) + WeilDivisor.ofPoint (M.conjugatePlace (R_pl i)))
  set D₂ : Divisor C X.toScheme.functionField :=
    ∑ i : Fin m, (w i : ℤ) •
      (WeilDivisor.ofPoint (S_pl i) + WeilDivisor.ofPoint (M.conjugatePlace (S_pl i)))
  set D₃ : Divisor C X.toScheme.functionField :=
    ∑ t : Fin (2 * g + 1), (2 * k t : ℤ) • WeilDivisor.ofPoint (M.specialPlace t)
  set D₄ : Divisor C X.toScheme.functionField :=
    (2 * u + 2 * g - 2 : ℤ) • WeilDivisor.ofPoint M.inftyPlace
  set D : Divisor C X.toScheme.functionField := D₁ + D₂ + D₃ + D₄
  have h1g : 1 ≤ g := M.hg
  have hD₁_nonneg : 0 ≤ D₁ := Finset.sum_nonneg fun _ _ ↦
    add_nonneg (WeilDivisor.ofPoint_nonneg _) (WeilDivisor.ofPoint_nonneg _)
  have hD₂_nonneg : 0 ≤ D₂ := Finset.sum_nonneg fun i _ ↦ smul_nonneg (Int.natCast_nonneg _)
    (add_nonneg (WeilDivisor.ofPoint_nonneg _) (WeilDivisor.ofPoint_nonneg _))
  have hD₃_nonneg : 0 ≤ D₃ := Finset.sum_nonneg fun t _ ↦
    smul_nonneg (by omega) (WeilDivisor.ofPoint_nonneg _)
  have hD₄_nonneg : 0 ≤ D₄ := smul_nonneg (by omega) (WeilDivisor.ofPoint_nonneg _)
  have hD_nonneg : 0 ≤ D := add_nonneg (add_nonneg (add_nonneg hD₁_nonneg hD₂_nonneg) hD₃_nonneg)
    hD₄_nonneg
  have hInf_le : (2 * u + 2 * g - 2 : ℤ) ≤ D.coeff M.inftyPlace := by
    have hle : D₄ ≤ D := le_add_of_nonneg_left (add_nonneg (add_nonneg hD₁_nonneg hD₂_nonneg)
      hD₃_nonneg)
    simpa [D₄, WeilDivisor.coeff_zsmul] using WeilDivisor.coeff_le_coeff hle M.inftyPlace
  have hord_pole_mem (a α : C) (j : ℕ) (hj : 1 ≤ j) (P₀ : Place C X.toScheme.functionField)
      (hPx : P₀.ord (M.x - algebraMap C _ a) = 1) (hPy : P₀.ord M.y = 0)
      (hjP₀ : (j : ℤ) ≤ D.coeff P₀) (hjConj : (j : ℤ) ≤ D.coeff (M.conjugatePlace P₀)) :
      ((algebraMap C X.toScheme.functionField α /
        (M.x - algebraMap C _ a) ^ j) * M.y⁻¹) •
          KaehlerDifferential.D C X.toScheme.functionField M.x ∈
          omegaDivisor X D := by
    refine mem_omegaDivisor_of_coeff_le fun hω Q ↦ ?_
    have hz : (algebraMap C X.toScheme.functionField α / (M.x - algebraMap C _ a) ^ j) *
        M.y⁻¹ ≠ 0 := fun hz0 ↦ hω (by rw [hz0, zero_smul])
    have hα : α ≠ 0 := fun h0 ↦ hz (by rw [h0, map_zero, zero_div, zero_mul])
    rw [← kord_congr rfl hω (smul_ne_zero hz M.D_x_ne_zero), M.kord_smul_D_x hz Q,
      Q.ord_mul (div_ne_zero ((_root_.map_ne_zero _).mpr hα) (pow_ne_zero j (M.x_sub_ne_zero a)))
        (inv_ne_zero M.y_ne_zero),
      Q.ord_div ((_root_.map_ne_zero _).mpr hα) (pow_ne_zero j (M.x_sub_ne_zero a)),
      Q.ord_algebraMap, Place.ord_pow, Place.ord_inv, zero_sub]
    rcases M.place_trichotomy Q with rfl | ⟨t, rfl⟩ | ⟨b, _, hQb, hQy, _⟩
    · rw [M.ord_inftyPlace_x_sub, M.ord_inftyPlace_y, M.kord_Dx_inftyPlace]
      have := zero_le_coeff hD_nonneg M.inftyPlace; omega
    · have hne : M.e t ≠ a := fun het ↦ by
        rcases M.eq_or_conjugate_of_ordinary hPx hPy
          (show 0 < (M.specialPlace t).ord (M.x - algebraMap C _ a) by
            rw [← het, M.ord_specialPlace_x_sub_self t]; decide) with h | h
        · rw [← h, M.ord_specialPlace_y] at hPy; omega
        · have h' := congrArg (fun P ↦ P.ord M.y) h
          rw [M.ord_conjugatePlace_y, M.ord_specialPlace_y] at h'; omega
      rw [M.ord_specialPlace_x_sub_of_ne t hne, M.ord_specialPlace_y, M.kord_Dx_specialPlace]
      have := zero_le_coeff hD_nonneg (M.specialPlace t); omega
    · rw [hQy, M.kord_Dx_of_ord_x_sub_eq_one hQb, neg_zero, add_zero]
      rcases eq_or_ne a b with rfl | hab
      · rw [hQb]; rcases M.eq_or_conjugate_of_ordinary hPx hPy (by rw [hQb]; decide) with rfl | rfl
        · omega
        · omega
      · rw [M.ord_x_sub_eq_zero_of_ord_ne hQb hab]
        have := zero_le_coeff hD_nonneg Q; omega
  have hspec_mem (t : Fin (2 * g + 1)) (α : C) (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k t) :
      ((algebraMap C X.toScheme.functionField α /
        (M.x - algebraMap C _ (M.e t)) ^ j) * M.y⁻¹) •
          KaehlerDifferential.D C X.toScheme.functionField M.x ∈
          omegaDivisor X D := by
    refine mem_omegaDivisor_of_coeff_le fun hω Q ↦ ?_
    have hz : (algebraMap C X.toScheme.functionField α / (M.x - algebraMap C _ (M.e t)) ^ j) *
        M.y⁻¹ ≠ 0 := fun hz0 ↦ hω (by rw [hz0, zero_smul])
    have hα : α ≠ 0 := fun h0 ↦ hz (by rw [h0, map_zero, zero_div, zero_mul])
    rw [← kord_congr rfl hω (smul_ne_zero hz M.D_x_ne_zero), M.kord_smul_D_x hz Q,
      Q.ord_mul (div_ne_zero ((_root_.map_ne_zero _).mpr hα)
        (pow_ne_zero j (M.x_sub_ne_zero (M.e t)))) (inv_ne_zero M.y_ne_zero),
      Q.ord_div ((_root_.map_ne_zero _).mpr hα) (pow_ne_zero j (M.x_sub_ne_zero (M.e t))),
      Q.ord_algebraMap, Place.ord_pow, Place.ord_inv, zero_sub]
    rcases M.place_trichotomy Q with rfl | ⟨s, rfl⟩ | ⟨b, hb, hQb, hQy, _⟩
    · rw [M.ord_inftyPlace_x_sub, M.ord_inftyPlace_y, M.kord_Dx_inftyPlace]
      have := zero_le_coeff hD_nonneg M.inftyPlace; omega
    · rw [M.ord_specialPlace_y, M.kord_Dx_specialPlace]
      rcases eq_or_ne s t with rfl | hst
      · rw [M.ord_specialPlace_x_sub_self]
        have hc : (2 * k s : ℤ) ≤ D₃.coeff (M.specialPlace s) := by
          have h := single_le_coeff_sum
            (fun r ↦ (2 * k r : ℤ) • WeilDivisor.ofPoint (M.specialPlace r))
            (fun _ ↦ smul_nonneg (by omega) (WeilDivisor.ofPoint_nonneg _)) s (M.specialPlace s)
          rwa [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at h
        have h1 := zero_le_coeff hD₁_nonneg (M.specialPlace s)
        have h2 := zero_le_coeff hD₂_nonneg (M.specialPlace s)
        have h4 := zero_le_coeff hD₄_nonneg (M.specialPlace s)
        simp only [D, WeilDivisor.coeff_add] at *; omega
      · rw [M.ord_specialPlace_x_sub_of_ne s (fun h ↦ hst (M.he h))]
        have := zero_le_coeff hD_nonneg (M.specialPlace s); omega
    · rw [hQy, M.kord_Dx_of_ord_x_sub_eq_one hQb, M.ord_x_sub_eq_zero_of_ord_ne hQb (hb t).symm]
      have := zero_le_coeff hD_nonneg Q; omega
  have hpoly_mem : ((algebraMap C X.toScheme.functionField c *
      (M.x - algebraMap C _ xP) ^ u) * M.y⁻¹) •
        KaehlerDifferential.D C X.toScheme.functionField M.x ∈
        omegaDivisor X D := by
    refine mem_omegaDivisor_of_coeff_le fun hω Q ↦ ?_
    have hz : (algebraMap C X.toScheme.functionField c * (M.x - algebraMap C _ xP) ^ u) *
        M.y⁻¹ ≠ 0 := fun hz0 ↦ hω (by rw [hz0, zero_smul])
    have hc : c ≠ 0 := fun h0 ↦ hz (by rw [h0, map_zero, zero_mul, zero_mul])
    rw [← kord_congr rfl hω (smul_ne_zero hz M.D_x_ne_zero), M.kord_smul_D_x hz Q,
      Q.ord_mul (mul_ne_zero ((_root_.map_ne_zero _).mpr hc) (pow_ne_zero u (M.x_sub_ne_zero xP)))
        (inv_ne_zero M.y_ne_zero),
      Q.ord_mul ((_root_.map_ne_zero _).mpr hc) (pow_ne_zero u (M.x_sub_ne_zero xP)),
      Q.ord_algebraMap, Place.ord_pow, Place.ord_inv, zero_add]
    rcases M.place_trichotomy Q with rfl | ⟨t, rfl⟩ | ⟨b, _, hQb, hQy, _⟩
    · rw [M.ord_inftyPlace_x_sub, M.ord_inftyPlace_y, M.kord_Dx_inftyPlace]; omega
    · have := M.ord_x_sub_nonneg_of_ne_inftyPlace (M.specialPlace_ne_inftyPlace t) xP
      have : (0 : ℤ) ≤ u := Int.natCast_nonneg u
      rw [M.ord_specialPlace_y, M.kord_Dx_specialPlace]
      have := zero_le_coeff hD_nonneg (M.specialPlace t); nlinarith
    · have := M.ord_x_sub_nonneg_of_ne_inftyPlace (P := Q) (fun hinf ↦ by
        rw [hinf, M.ord_inftyPlace_x_sub] at hQb; omega) xP
      have : (0 : ℤ) ≤ u := Int.natCast_nonneg u
      rw [hQy, M.kord_Dx_of_ord_x_sub_eq_one hQb]
      have := zero_le_coeff hD_nonneg Q; nlinarith
  rw [M.oddModelDivisorForm_def]
  simp only [add_mul, Finset.sum_mul, add_smul, Finset.sum_smul]
  refine (omegaDivisor X D).add_mem ((omegaDivisor X D).add_mem ((omegaDivisor X D).add_mem
    hpoly_mem ((omegaDivisor X D).sum_mem fun i _ ↦ ?_)) ((omegaDivisor X D).sum_mem fun i _ ↦
      (omegaDivisor X D).sum_mem fun j hj ↦ ?_))
    ((omegaDivisor X D).sum_mem fun t _ ↦ (omegaDivisor X D).sum_mem fun j hj ↦ ?_)
  · have hsum (Q : Place C X.toScheme.functionField) :
        (WeilDivisor.ofPoint (R_pl i) + WeilDivisor.ofPoint (M.conjugatePlace (R_pl i))).coeff Q
          ≤ D₁.coeff Q := single_le_coeff_sum
      (fun l ↦ WeilDivisor.ofPoint (R_pl l) + WeilDivisor.ofPoint (M.conjugatePlace (R_pl l)))
      (fun _ ↦ add_nonneg (WeilDivisor.ofPoint_nonneg _) (WeilDivisor.ofPoint_nonneg _)) i Q
    have hc1 := hsum (R_pl i); have hc2 := hsum (M.conjugatePlace (R_pl i))
    have hnn1 := zero_le_coeff (WeilDivisor.ofPoint_nonneg (M.conjugatePlace (R_pl i))) (R_pl i)
    have hnn2 := zero_le_coeff (WeilDivisor.ofPoint_nonneg (R_pl i)) (M.conjugatePlace (R_pl i))
    have hD1 : ∀ Q, D₁.coeff Q ≤ D.coeff Q := fun Q ↦ by
      have := zero_le_coeff hD₂_nonneg Q; have := zero_le_coeff hD₃_nonneg Q
      have := zero_le_coeff hD₄_nonneg Q; simp only [D, WeilDivisor.coeff_add]; omega
    have _ := hD1 (R_pl i); have _ := hD1 (M.conjugatePlace (R_pl i))
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_self] at hc1 hc2
    simpa only [pow_one] using
      hord_pole_mem (xR i) (cR i) 1 le_rfl (R_pl i) (hRx i) (hRy i) (by omega) (by omega)
  · have hsum (Q : Place C X.toScheme.functionField) :
        ((w i : ℤ) • (WeilDivisor.ofPoint (S_pl i) +
          WeilDivisor.ofPoint (M.conjugatePlace (S_pl i)))).coeff Q ≤ D₂.coeff Q :=
      single_le_coeff_sum (fun l ↦ (w l : ℤ) • (WeilDivisor.ofPoint (S_pl l) +
          WeilDivisor.ofPoint (M.conjugatePlace (S_pl l))))
        (fun l ↦ smul_nonneg (Int.natCast_nonneg _)
          (add_nonneg (WeilDivisor.ofPoint_nonneg _) (WeilDivisor.ofPoint_nonneg _))) i Q
    have hc1 := hsum (S_pl i); have hc2 := hsum (M.conjugatePlace (S_pl i))
    have hnn1 := zero_le_coeff (WeilDivisor.ofPoint_nonneg (M.conjugatePlace (S_pl i))) (S_pl i)
    have hnn2 := zero_le_coeff (WeilDivisor.ofPoint_nonneg (S_pl i)) (M.conjugatePlace (S_pl i))
    have hD2 : ∀ Q, D₂.coeff Q ≤ D.coeff Q := fun Q ↦ by
      have := zero_le_coeff hD₁_nonneg Q; have := zero_le_coeff hD₃_nonneg Q
      have := zero_le_coeff hD₄_nonneg Q; simp only [D, WeilDivisor.coeff_add]; omega
    have _ := hD2 (S_pl i); have _ := hD2 (M.conjugatePlace (S_pl i))
    rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_self] at hc1 hc2
    have hj' := Finset.mem_Icc.mp hj
    exact hord_pole_mem (xS i) (d i j) j hj'.1 (S_pl i) (hSx i) (hSy i)
      (by nlinarith) (by nlinarith)
  · exact hspec_mem t (f t j) j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2

private theorem oddModelDivisorForm_sub_term {X : RegularProperCurveCat C} {g : ℕ}
    (M : OddModel X g) (n m u : ℕ) (xP : C) (xR : Fin n → C) (xS : Fin m → C)
    (w : Fin m → ℕ) (k : Fin (2 * g + 1) → ℕ) (c : C) (cR : Fin n → C)
    (d d' : Fin m → ℕ → C) (f : Fin (2 * g + 1) → ℕ → C) {i₀ : Fin m} {j₀ : ℕ}
    (hj₀ : 1 ≤ j₀) (hw : j₀ ≤ w i₀) (hd : ∀ i j, (i, j) ≠ (i₀, j₀) → d' i j = d i j) :
    M.oddModelDivisorForm n m u xP xR xS w k c cR d' f -
        M.oddModelDivisorForm n m u xP xR xS w k c cR d f =
      ((algebraMap C X.toScheme.functionField (d' i₀ j₀ - d i₀ j₀) /
        (M.x - algebraMap C X.toScheme.functionField (xS i₀)) ^ j₀) * M.y⁻¹) •
        D C X.toScheme.functionField M.x := by
  rw [M.oddModelDivisorForm_def, M.oddModelDivisorForm_def, ← sub_smul]; congr 1
  have hsum_eq : ∑ i : Fin m, ∑ j ∈ Finset.Icc 1 (w i),
        algebraMap C X.toScheme.functionField (d' i j) / (M.x - algebraMap C _ (xS i)) ^ j -
      ∑ i : Fin m, ∑ j ∈ Finset.Icc 1 (w i),
        algebraMap C X.toScheme.functionField (d i j) / (M.x - algebraMap C _ (xS i)) ^ j =
      algebraMap C X.toScheme.functionField (d' i₀ j₀ - d i₀ j₀) /
        (M.x - algebraMap C _ (xS i₀)) ^ j₀ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀
      (fun i _ hi ↦ sub_eq_zero.mpr (Finset.sum_congr rfl fun j _ ↦ by
        rw [hd i j (fun h ↦ hi (Prod.ext_iff.mp h).1)]))
      (fun h ↦ absurd (Finset.mem_univ i₀) h), ← Finset.sum_sub_distrib,
      Finset.sum_eq_single j₀
        (fun j _ hj ↦ sub_eq_zero.mpr (by rw [hd i₀ j (fun h ↦ hj (Prod.ext_iff.mp h).2)]))
        (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hj₀, hw⟩) h), map_sub, sub_div]
  rw [← sub_mul, ← hsum_eq]; congr 1; ring

/-- Exact linearity of the residue at `S₀` with respect to `d i₀ 1` in `oddModelDivisorForm`:
comparing `d'` against `d` differing only at `(i₀, 1)` shifts `Res_{S₀}` by
`(d' i₀ 1 - d i₀ 1) * b⁻¹`. (Unlike the simplified `NGADE.tex:562, 566`, higher-order terms
`d_{i, j}` (`j ≥ 2`) also shift `Res_{S_i}` by Taylor coefficients of `y⁻¹`.) -/
theorem kres_oddModelDivisorForm_S_add [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g) (n m u : ℕ) (xP : C)
    (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ) (k : Fin (2 * g + 1) → ℕ)
    (c : C) (cR : Fin n → C) (d d' : Fin m → ℕ → C) (f : Fin (2 * g + 1) → ℕ → C)
    {i₀ : Fin m} (hw : 1 ≤ w i₀) (hd : ∀ i j, (i, j) ≠ (i₀, 1) → d' i j = d i j)
    {S₀ : Place C X.toScheme.functionField} {b : C} (hb : b ≠ 0)
    (hSx : S₀.ord (M.x - algebraMap C X.toScheme.functionField (xS i₀)) = 1)
    (hSy : 0 < S₀.ord (M.y - algebraMap C X.toScheme.functionField b)) :
    kres S₀ (M.oddModelDivisorForm n m u xP xR xS w k c cR d' f) -
        kres S₀ (M.oddModelDivisorForm n m u xP xR xS w k c cR d f) =
      (d' i₀ 1 - d i₀ 1) * b⁻¹ := by
  rw [← kres_sub, M.oddModelDivisorForm_sub_term n m u xP xR xS w k c cR d d' f le_rfl hw hd,
    pow_one]
  exact M.kres_const_div_x_sub_mul_inv_y (d' i₀ 1 - d i₀ 1) hb hSx hSy

/-- Exact residue of `oddModelDivisorForm` at an ordinary place `S₀ = (xS i₀, b)` (`b ≠ 0`) when
all higher polar terms `d i₀ j` (`2 ≤ j ≤ w i₀`) vanish (`NGADE.tex:562, 566`). -/
theorem kres_oddModelDivisorForm_S_eq [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g) (n m u : ℕ) (xP : C)
    (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ) (k : Fin (2 * g + 1) → ℕ)
    (c : C) (cR : Fin n → C) (d : Fin m → ℕ → C) (f : Fin (2 * g + 1) → ℕ → C)
    {i₀ : Fin m} (hxS : Function.Injective xS) (hxRS : ∀ i, xR i ≠ xS i₀)
    (hd2 : ∀ j, 2 ≤ j → j ≤ w i₀ → d i₀ j = 0)
    {S₀ : Place C X.toScheme.functionField} {b : C} (hb : b ≠ 0)
    (hSx : S₀.ord (M.x - algebraMap C X.toScheme.functionField (xS i₀)) = 1)
    (hSy : 0 < S₀.ord (M.y - algebraMap C X.toScheme.functionField b)) :
    kres S₀ (M.oddModelDivisorForm n m u xP xR xS w k c cR d f) =
      if 1 ≤ w i₀ then d i₀ 1 * b⁻¹ else 0 := by
  classical
  have hy0 : S₀.ord M.y = 0 := by
    by_contra h0
    have hne : S₀.ord M.y ≠ S₀.ord (-algebraMap C X.toScheme.functionField b) := by
      rw [Place.ord_neg, S₀.ord_algebraMap]; exact h0
    have heq := S₀.ord_add_eq_min_of_ord_ne M.y_ne_zero
      (neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr hb)) hne
    rw [← sub_eq_add_neg, Place.ord_neg, S₀.ord_algebraMap] at heq; omega
  have hS_ne_inf : S₀ ≠ M.inftyPlace := fun hinf ↦ by
    rw [hinf, M.ord_inftyPlace_x_sub] at hSx; omega
  have hS_ne_e : ∀ t, M.e t ≠ xS i₀ := fun t het ↦ by
    have hysq := congrArg S₀.ord M.hy_sq
    rw [Place.ord_pow, hy0, mul_zero,
      S₀.ord_prod Finset.univ fun s _ ↦ M.x_sub_ne_zero (M.e s)] at hysq
    have hsum_pos : 0 < ∑ s : Fin (2 * g + 1), S₀.ord (M.x - algebraMap C _ (M.e s)) :=
      Finset.sum_pos' (fun s _ ↦ M.ord_x_sub_nonneg_of_ne_inftyPlace hS_ne_inf (M.e s))
        ⟨t, Finset.mem_univ t, by rw [het, hSx]; decide⟩
    omega
  have hreg_div (α a : C) (j : ℕ) (ha : a ≠ xS i₀) :
      algebraMap C X.toScheme.functionField α / (M.x - algebraMap C _ a) ^ j ∈ S₀.integers := by
    by_cases hα : α = 0
    · simp [hα, S₀.integers.zero_mem]
    · rw [S₀.mem_integers_iff_ord_nonneg,
        S₀.ord_div ((_root_.map_ne_zero _).mpr hα) (pow_ne_zero j (M.x_sub_ne_zero a)),
        S₀.ord_algebraMap, Place.ord_pow, M.ord_x_sub_eq_zero_of_ord_ne hSx ha, mul_zero, sub_zero]
  let d₀ : Fin m → ℕ → C := fun i j ↦ if (i, j) = (i₀, 1) then 0 else d i j
  have hzero : kres S₀ (M.oddModelDivisorForm n m u xP xR xS w k c cR d₀ f) = 0 := by
    rw [M.oddModelDivisorForm_def]
    refine M.kres_regular_mul_inv_y hb hSx hSy (S₀.mem_integers_iff_ord_nonneg.mp ?_)
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact mul_mem (S₀.mem_integers_iff_ord_nonneg.mpr (by rw [S₀.ord_algebraMap]))
        (pow_mem (S₀.mem_integers_iff_ord_nonneg.mpr
          (M.ord_x_sub_nonneg_of_ne_inftyPlace hS_ne_inf xP)) u)
    · exact sum_mem fun i _ ↦ by simpa only [pow_one] using hreg_div (cR i) (xR i) 1 (hxRS i)
    · refine sum_mem fun i _ ↦ sum_mem fun j hj ↦ ?_
      rcases eq_or_ne i i₀ with rfl | hii₀
      · rcases eq_or_ne j 1 with rfl | hj1
        · simp [d₀, S₀.integers.zero_mem]
        · have hj2 : 2 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
          simp [d₀, hj1, hd2 j hj2 (Finset.mem_Icc.mp hj).2, S₀.integers.zero_mem]
      · exact hreg_div (d₀ i j) (xS i) j (hxS.ne hii₀)
    · exact sum_mem fun t _ ↦ sum_mem fun j _ ↦ hreg_div (f t j) (M.e t) j (hS_ne_e t)
  split_ifs with hw
  · have hlin := M.kres_oddModelDivisorForm_S_add n m u xP xR xS w k c cR d₀ d f hw
      (fun i j hij ↦ (ite_eq_right_iff.mpr fun h ↦ absurd h hij).symm) hb hSx hSy
    have h0 : d₀ i₀ 1 = 0 := by dsimp only [d₀]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [hzero, sub_zero, h0, sub_zero] at hlin
    exact hlin
  · have hsum : ∀ al : C → X.toScheme.functionField,
        (∑ i : Fin m, ∑ j ∈ Finset.Icc 1 (w i), al (d i j) / (M.x - al (xS i)) ^ j) =
        ∑ i : Fin m, ∑ j ∈ Finset.Icc 1 (w i), al (d₀ i j) / (M.x - al (xS i)) ^ j :=
      fun al ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
        rcases eq_or_ne i i₀ with rfl | hii₀
        · exact absurd (Finset.mem_Icc.mp hj).1
            fun hj1 ↦ hw (hj1.trans (Finset.mem_Icc.mp hj).2)
        · have hij : (i, j) ≠ (i₀, 1) := fun h ↦ hii₀ (Prod.ext_iff.mp h).1
          rw [show d₀ i j = d i j from ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    have heq : M.oddModelDivisorForm n m u xP xR xS w k c cR d f =
        M.oddModelDivisorForm n m u xP xR xS w k c cR d₀ f := by
      rw [M.oddModelDivisorForm_def, M.oddModelDivisorForm_def]; dsimp only; rw [hsum _]
    rw [heq, hzero]

private theorem kres_const_div_x_sub_sq_mul_inv_y [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g)
    {P : Place C X.toScheme.functionField} {a b : C} (α : C)
    (hb : b ≠ 0) (ht : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1)
    (hyb : 0 < P.ord (M.y - algebraMap C X.toScheme.functionField b)) :
    kres P ((algebraMap C X.toScheme.functionField α /
      (M.x - algebraMap C X.toScheme.functionField a) ^ 2 * M.y⁻¹) •
      D C X.toScheme.functionField M.x) =
      -α * (∑ t : Fin (2 * g + 1), ∏ s ∈ Finset.univ.erase t, (a - M.e s)) * (2 * b ^ 3)⁻¹ := by
  let al := algebraMap C X.toScheme.functionField
  let t : X.toScheme.functionField := M.x - al a
  let p' : C := ∑ s : Fin (2 * g + 1), ∏ r ∈ Finset.univ.erase s, (a - M.e r)
  have hunit : kres P (((t ^ 2)⁻¹ * M.y⁻¹) • D C X.toScheme.functionField M.x) =
      -p' * (2 * b ^ 3)⁻¹ := by
    have hP := placeDegree_eq_one X P; have ht0 : t ≠ 0 := M.x_sub_ne_zero a
    have ht' : P.ord t = 1 := ht; have hyb' : 0 < P.ord (M.y - al b) := hyb
    have hD : D C X.toScheme.functionField M.x = D C X.toScheme.functionField t := by
      simp only [t, al, map_sub, Derivation.map_algebraMap, sub_zero]
    have hy0 : P.ord M.y = 0 := by
      by_contra h0
      have heq := P.ord_add_eq_min_of_ord_ne M.y_ne_zero
        (neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr hb))
        (by rw [Place.ord_neg, P.ord_algebraMap]; exact h0)
      rw [← sub_eq_add_neg, Place.ord_neg, P.ord_algebraMap] at heq; omega
    have hy_add_ord : P.ord (M.y + al b) = 0 := by
      rw [show M.y + al b = (M.y - al b) + al (2 * b) by simp only [al, map_mul, map_ofNat]; ring]
      rcases eq_or_ne (M.y - al b) 0 with h0 | hyb0
      · rw [h0, zero_add, P.ord_algebraMap]
      · have hmin := P.ord_add_eq_min_of_ord_ne hyb0
          ((_root_.map_ne_zero _).mpr (mul_ne_zero two_ne_zero hb))
          (by rw [P.ord_algebraMap]; exact hyb'.ne')
        rw [P.ord_algebraMap, min_eq_right hyb'.le] at hmin; exact hmin
    have hy_add_ne : M.y + al b ≠ 0 := fun h ↦ by
      have heq : M.y - al b = -al (2 * b) := by
        simp only [al, map_mul, map_ofNat]; linear_combination h
      have hord := congrArg P.ord heq
      rw [Place.ord_neg, P.ord_algebraMap] at hord; omega
    have ht_int : t ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
    have hal_int (r : C) : al r ∈ P.integers :=
      P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_algebraMap])
    have hx_int : M.x ∈ P.integers := by
      rw [show M.x = t + al a by simp [t]]; exact add_mem ht_int (hal_int a)
    have haeval_int (Q : Polynomial C) : Polynomial.aeval M.x Q ∈ P.integers := by
      induction Q using Polynomial.induction_on' with
      | add _ _ h₁ h₂ => simp only [map_add]; exact add_mem h₁ h₂
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X]
        exact mul_mem (hal_int c) (pow_mem hx_int n)
    have hu_int : (M.y - al b) * t⁻¹ ∈ P.integers := by
      rcases eq_or_ne (M.y - al b) 0 with h0 | hyb0
      · simp [h0, zero_mem]
      · rw [P.mem_integers_iff_ord_nonneg, P.ord_mul hyb0 (inv_ne_zero ht0), Place.ord_inv, ht']
        omega
    have hu_eq : t * ((M.y - al b) * t⁻¹) = M.y - al b := by
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ ht0, mul_one]
    have haeval_poly : Polynomial.aeval M.x M.poly = M.y ^ 2 := by
      rw [M.poly_def, map_prod, M.hy_sq]; exact Finset.prod_congr rfl fun _ _ ↦ by simp
    let R : Polynomial C := M.poly - Polynomial.C (M.poly.eval a) -
      Polynomial.C (M.poly.derivative.eval a) * (Polynomial.X - Polynomial.C a)
    obtain ⟨Q₁', hQ₁'⟩ := Polynomial.dvd_iff_isRoot.mpr (by simp [R] : R.IsRoot a)
    have hR_deriv : R.derivative = M.poly.derivative - Polynomial.C (M.poly.derivative.eval a) :=
      by simp [R]
    have hQ₁'_root : Q₁'.IsRoot a := by
      have hd := congrArg (Polynomial.eval a ∘ Polynomial.derivative) hQ₁'
      simp only [Function.comp_apply, hR_deriv, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
        one_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_mul, add_zero] at hd
      exact hd.symm
    obtain ⟨Q₂, hQ₂⟩ := Polynomial.dvd_iff_isRoot.mpr hQ₁'_root
    have hR_sq : R = (Polynomial.X - Polynomial.C a) ^ 2 * Q₂ := by rw [hQ₁', hQ₂]; ring
    have hp'_eq : M.poly.derivative.eval a = p' := by
      rw [M.poly_def, Polynomial.derivative_prod_finset]
      trans ∑ s : Fin (2 * g + 1),
          ((∏ r ∈ Finset.univ.erase s, (Polynomial.X - Polynomial.C (M.e r))) *
            (Polynomial.X - Polynomial.C (M.e s)).derivative).eval a
      · exact map_sum (Polynomial.evalRingHom a) _ _
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
          mul_one, Polynomial.eval_prod]
        exact Finset.prod_congr rfl fun r _ ↦ by simp
    have hR_aeval : M.y ^ 2 - al (M.poly.eval a) - al p' * t = t ^ 2 * Polynomial.aeval M.x Q₂ := by
      have h1 := congrArg (Polynomial.aeval M.x) hR_sq
      simp only [R, map_sub, map_mul, map_pow, haeval_poly, Polynomial.aeval_C,
        Polynomial.aeval_X, hp'_eq] at h1
      exact h1
    have hb_sq : b ^ 2 = M.poly.eval a := by
      by_contra hne
      set w := al p' + t * Polynomial.aeval M.x Q₂ - ((M.y - al b) * t⁻¹) * (M.y + al b)
      have hid : al (b ^ 2 - M.poly.eval a) = t * w := by
        rw [map_sub, map_pow]; simp only [w, mul_sub, mul_add, ← mul_assoc, hu_eq]
        linear_combination hR_aeval
      have hw_int : w ∈ P.integers := sub_mem
        (add_mem (hal_int p') (mul_mem ht_int (haeval_int Q₂)))
        (mul_mem hu_int (add_mem (P.mem_integers_iff_ord_nonneg.mpr hy0.ge) (hal_int b)))
      have hw0 : w ≠ 0 := fun h0 ↦
        (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hne) (by rw [hid, h0, mul_zero])
      have hord := congrArg P.ord hid
      rw [P.ord_algebraMap, P.ord_mul ht0 hw0, ht'] at hord
      have hw_nn := P.mem_integers_iff_ord_nonneg.mp hw_int; omega
    have hpoly_taylor : M.y ^ 2 - al (b ^ 2) - al p' * t = t ^ 2 * Polynomial.aeval M.x Q₂ := by
      rwa [hb_sq]
    have hD_inv : D C X.toScheme.functionField (al (-b⁻¹) * t⁻¹) =
        ((t ^ 2)⁻¹ * (al b)⁻¹) • D C X.toScheme.functionField t := by
      have hDt_inv : t • D C X.toScheme.functionField t⁻¹ +
          t⁻¹ • D C X.toScheme.functionField t = 0 := by
        rw [← Derivation.leibniz, mul_inv_cancel₀ ht0,
          ← map_one (algebraMap C X.toScheme.functionField), Derivation.map_algebraMap]
      have h1 := congrArg (t⁻¹ • ·) hDt_inv
      rw [smul_zero, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ht0, one_smul,
        add_eq_zero_iff_neg_eq] at h1
      have h2 : D C X.toScheme.functionField t⁻¹ =
          (-(t⁻¹ * t⁻¹)) • D C X.toScheme.functionField t := by rw [neg_smul, ← h1, neg_neg]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, h2, smul_smul]
      congr 1; simp only [al, map_neg, map_inv₀, ← inv_pow]; ring
    rw [hD, ← sub_zero (kres P _),
      ← show kres P (((t ^ 2)⁻¹ * (al b)⁻¹) • D C X.toScheme.functionField t) = 0 by
        rw [← hD_inv, kres_def, Place.kaehlerResidueOfPerfectField_D],
      ← kres_sub, ← sub_smul, kres_def,
      P.kaehlerResidueOfPerfectField_smul_D hP ht' X.isFunctionField]
    have hdiff : ((t ^ 2)⁻¹ * M.y⁻¹ - (t ^ 2)⁻¹ * (al b)⁻¹) - (-p' * (2 * b ^ 3)⁻¹) • t⁻¹ ∈
        P.integers := by
      set u := (M.y - al b) * t⁻¹; set q₂ := Polynomial.aeval M.x Q₂
      have hal_b0 : al b ≠ 0 := (_root_.map_ne_zero _).mpr hb
      have hal_2b30 : al (2 * b ^ 3) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (mul_ne_zero two_ne_zero (pow_ne_zero 3 hb))
      have hsq_diff : M.y ^ 2 - al b ^ 2 = al p' * t + t ^ 2 * q₂ := by
        have h1 := hpoly_taylor; rw [map_pow] at h1; linear_combination h1
      have hinv_y : M.y⁻¹ - (al b)⁻¹ =
          -(al p' * t + t ^ 2 * q₂) * M.y⁻¹ * (al b)⁻¹ * (M.y + al b)⁻¹ := by
        rw [← hsq_diff, show -(M.y ^ 2 - al b ^ 2) * M.y⁻¹ * (al b)⁻¹ * (M.y + al b)⁻¹ =
          (al b - M.y) * M.y⁻¹ * (al b)⁻¹ * ((M.y + al b) * (M.y + al b)⁻¹) by ring,
          mul_inv_cancel₀ hy_add_ne, mul_one, inv_sub_inv M.y_ne_zero hal_b0, div_eq_mul_inv,
          mul_inv]; ring
      have hid : ((t ^ 2)⁻¹ * M.y⁻¹ - (t ^ 2)⁻¹ * (al b)⁻¹) - (-p' * (2 * b ^ 3)⁻¹) • t⁻¹ =
          al p' * u * (M.y + al (2 * b)) * M.y⁻¹ * (M.y + al b)⁻¹ * (al (2 * b ^ 3))⁻¹ -
            q₂ * M.y⁻¹ * (al b)⁻¹ * (M.y + al b)⁻¹ := by
        have ht2 : (t ^ 2)⁻¹ * t ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 ht0)
        have ht1 : (t ^ 2)⁻¹ * t = t⁻¹ := by
          rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ ht0, mul_one]
        have hfac : (al (2 * b ^ 3))⁻¹ * t⁻¹ - t⁻¹ * M.y⁻¹ * (al b)⁻¹ * (M.y + al b)⁻¹ =
            u * (M.y + al (2 * b)) * M.y⁻¹ * (M.y + al b)⁻¹ * (al (2 * b ^ 3))⁻¹ := by
          have h1 : M.y * al b * (M.y + al b) - al (2 * b ^ 3) =
              t * u * (M.y + al (2 * b)) * al b := by
            rw [hu_eq]; simp only [al, map_mul, map_pow, map_ofNat]; ring
          rw [← show t⁻¹ * (M.y * al b * (M.y + al b) - al (2 * b ^ 3)) * M.y⁻¹ * (al b)⁻¹ *
              (M.y + al b)⁻¹ * (al (2 * b ^ 3))⁻¹ =
            u * (M.y + al (2 * b)) * M.y⁻¹ * (M.y + al b)⁻¹ * (al (2 * b ^ 3))⁻¹ by
              rw [h1, show t⁻¹ * (t * u * (M.y + al (2 * b)) * al b) * M.y⁻¹ * (al b)⁻¹ *
                  (M.y + al b)⁻¹ * (al (2 * b ^ 3))⁻¹ = (t⁻¹ * t) * (al b * (al b)⁻¹) * u *
                    (M.y + al (2 * b)) * M.y⁻¹ * (M.y + al b)⁻¹ * (al (2 * b ^ 3))⁻¹ by ring,
                inv_mul_cancel₀ ht0, mul_inv_cancel₀ hal_b0]; ring,
            mul_sub, sub_mul, sub_mul, sub_mul, sub_mul,
            show t⁻¹ * (M.y * al b * (M.y + al b)) * M.y⁻¹ * (al b)⁻¹ * (M.y + al b)⁻¹ *
                (al (2 * b ^ 3))⁻¹ = (al (2 * b ^ 3))⁻¹ * t⁻¹ * (M.y * M.y⁻¹) *
                  (al b * (al b)⁻¹) * ((M.y + al b) * (M.y + al b)⁻¹) by ring,
            mul_inv_cancel₀ M.y_ne_zero, mul_inv_cancel₀ hal_b0, mul_inv_cancel₀ hy_add_ne,
            show t⁻¹ * al (2 * b ^ 3) * M.y⁻¹ * (al b)⁻¹ * (M.y + al b)⁻¹ * (al (2 * b ^ 3))⁻¹ =
              t⁻¹ * M.y⁻¹ * (al b)⁻¹ * (M.y + al b)⁻¹ *
                (al (2 * b ^ 3) * (al (2 * b ^ 3))⁻¹) by ring,
            mul_inv_cancel₀ hal_2b30]; ring
        rw [← mul_sub, hinv_y, Algebra.smul_def, map_mul, map_neg, map_inv₀]
        linear_combination -(al p' * M.y⁻¹ * (al b)⁻¹ * (M.y + al b)⁻¹) * ht1 -
          q₂ * M.y⁻¹ * (al b)⁻¹ * (M.y + al b)⁻¹ * ht2 + al p' * hfac
      have inv_mem {z : X.toScheme.functionField} (hz : P.ord z = 0) : z⁻¹ ∈ P.integers :=
        P.mem_integers_iff_ord_nonneg.mpr (by rw [Place.ord_inv, hz, neg_zero])
      rw [hid]
      exact sub_mem
        (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (hal_int p') hu_int)
          (add_mem (P.mem_integers_iff_ord_nonneg.mpr hy0.ge) (hal_int (2 * b))))
          (inv_mem hy0)) (inv_mem hy_add_ord)) (inv_mem (P.ord_algebraMap _)))
        (mul_mem (mul_mem (mul_mem (haeval_int Q₂)
          (inv_mem hy0)) (inv_mem (P.ord_algebraMap _))) (inv_mem hy_add_ord))
    rw [P.residue_eq_of_sub_mem_integers hP ht' hdiff, map_smul, P.residue_inv_uniformizer hP ht',
      smul_eq_mul, mul_one]
  have hsmul : (al α / t ^ 2 * M.y⁻¹) • D C X.toScheme.functionField M.x =
      al α • (((t ^ 2)⁻¹ * M.y⁻¹) • D C X.toScheme.functionField M.x) := by
    rw [smul_smul]; congr 1; ring
  rw [show (al α / (M.x - al a) ^ 2 * M.y⁻¹) • D C X.toScheme.functionField M.x = _ from hsmul,
    kres_smul_const, hunit]; ring

/-- Shifting `d i₀ 2` to `d' i₀ 2` in `oddModelDivisorForm` shifts `Res_{S₀}` at an ordinary
place `S₀ = (xS i₀, b)` (`b ≠ 0`, `2 ≤ w i₀`) by
`-(d' i₀ 2 - d i₀ 2) * (∑ t, ∏ s ≠ t, (xS i₀ - M.e s)) * (2 * b ^ 3)⁻¹`
(`NGADE.tex:562, 566`). -/
theorem kres_oddModelDivisorForm_S_add_sq [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g) (n m u : ℕ) (xP : C)
    (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ) (k : Fin (2 * g + 1) → ℕ)
    (c : C) (cR : Fin n → C) (d d' : Fin m → ℕ → C) (f : Fin (2 * g + 1) → ℕ → C)
    {i₀ : Fin m} (hw : 2 ≤ w i₀) (hd : ∀ i j, (i, j) ≠ (i₀, 2) → d' i j = d i j)
    {S₀ : Place C X.toScheme.functionField} {b : C} (hb : b ≠ 0)
    (hSx : S₀.ord (M.x - algebraMap C X.toScheme.functionField (xS i₀)) = 1)
    (hSy : 0 < S₀.ord (M.y - algebraMap C X.toScheme.functionField b)) :
    kres S₀ (M.oddModelDivisorForm n m u xP xR xS w k c cR d' f) -
        kres S₀ (M.oddModelDivisorForm n m u xP xR xS w k c cR d f) =
      -(d' i₀ 2 - d i₀ 2) *
        (∑ t : Fin (2 * g + 1), ∏ s ∈ Finset.univ.erase t, (xS i₀ - M.e s)) *
        (2 * b ^ 3)⁻¹ := by
  rw [← kres_sub, M.oddModelDivisorForm_sub_term n m u xP xR xS w k c cR d d' f (by decide) hw hd]
  exact M.kres_const_div_x_sub_sq_mul_inv_y (d' i₀ 2 - d i₀ 2) hb hSx hSy

/-- Counterexample on `E₀ : y^2 = x^3 - 4x` refuting `Res_{S_i}(ω) = d_{i,1}` of
`NGADE.tex:562, 566` in both failure modes: at `S₀ = (1, b)` (`b^2 = -3`),
(i) `d₀ 0 1 = 1, d₀ 0 2 = 0` gives `Res_{S₀}(ω₀) = b⁻¹ ≠ 1 = d₀ 0 1`, and
(ii) `d₁ 0 1 = 0, d₁ 0 2 = 1` gives `Res_{S₀}(ω₁) = (2 b^3)⁻¹ ≠ 0 = d₁ 0 1`. -/
theorem oddModelDivisorForm_res_counterexample [IsAlgClosed C] [CharZero C] :
    ∃ (M₀ : OddModel (exampleEllipticCurve (C := C)) 1)
      (S₀ : Place C (exampleEllipticCurve (C := C)).toScheme.functionField) (b : C),
      M₀.e = ![0, 2, -2] ∧ b ≠ 0 ∧ b ^ 2 = -3 ∧
      S₀.ord (M₀.x - algebraMap C _ (1 : C)) = 1 ∧
      0 < S₀.ord (M₀.y - algebraMap C _ b) ∧
      let xS : Fin 1 → C := ![1]
      let w : Fin 1 → ℕ := ![2]
      let d₀ : Fin 1 → ℕ → C := fun _ j ↦ if j = 1 then 1 else 0
      let d₁ : Fin 1 → ℕ → C := fun _ j ↦ if j = 2 then 1 else 0
      let ω₀ := M₀.oddModelDivisorForm 0 1 0 0 Fin.elim0 xS w 0 0 Fin.elim0 d₀ 0
      let ω₁ := M₀.oddModelDivisorForm 0 1 0 0 Fin.elim0 xS w 0 0 Fin.elim0 d₁ 0
      ω₀ ∈ omegaDivisor (exampleEllipticCurve (C := C))
        ((w 0 : ℤ) • (WeilDivisor.ofPoint S₀ + WeilDivisor.ofPoint (M₀.conjugatePlace S₀))) ∧
      ω₁ ∈ omegaDivisor (exampleEllipticCurve (C := C))
        ((w 0 : ℤ) • (WeilDivisor.ofPoint S₀ + WeilDivisor.ofPoint (M₀.conjugatePlace S₀))) ∧
      kres S₀ ω₀ = b⁻¹ ∧ kres S₀ ω₀ ≠ d₀ 0 1 ∧
      kres S₀ ω₁ = (2 * b ^ 3)⁻¹ ∧ kres S₀ ω₁ ≠ d₁ 0 1 := by
  let E₀ := exampleEllipticCurve (C := C)
  let M₀ : OddModel E₀ 1 := oddModelOfOddRoots (le_rfl : 1 ≤ 1) exampleEllipticRoots_injective
  have he : M₀.e = ![0, 2, -2] := rfl
  have hprod : ∏ t : Fin 3, ((1 : C) - M₀.e t) = -3 := by
    rw [he, Fin.prod_univ_three]; norm_num
  obtain ⟨b, hb_sq⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : C) two_pos
  have hb : b ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hb_sq; norm_num at hb_sq
  obtain ⟨S₀, -, hSx, -, hSy, -, hSy0, -⟩ := M₀.exists_ordinaryPair hb (hb_sq.trans hprod.symm)
  let xS : Fin 1 → C := ![1]; let w : Fin 1 → ℕ := ![2]
  let d₀ : Fin 1 → ℕ → C := fun _ j ↦ if j = 1 then 1 else 0
  let d₁ : Fin 1 → ℕ → C := fun _ j ↦ if j = 2 then 1 else 0
  let dzero : Fin 1 → ℕ → C := fun _ _ ↦ 0
  have hmem (d : Fin 1 → ℕ → C) :
      M₀.oddModelDivisorForm 0 1 0 0 Fin.elim0 xS w 0 0 Fin.elim0 d 0 ∈
        omegaDivisor E₀ ((w 0 : ℤ) •
          (WeilDivisor.ofPoint S₀ + WeilDivisor.ofPoint (M₀.conjugatePlace S₀))) := by
    simpa using M₀.oddModelDivisorForm_mem_omegaDivisor 0 1 0 0 Fin.elim0 xS w 0 0
      Fin.elim0 d 0 Fin.elim0 ![S₀] (fun i ↦ i.elim0) (fun i ↦ i.elim0)
      (fun i ↦ by fin_cases i; exact hSx) (fun i ↦ by fin_cases i; exact hSy0)
  have hres0 : kres S₀ (M₀.oddModelDivisorForm 0 1 0 0 Fin.elim0 xS w 0 0 Fin.elim0 d₀ 0) =
      b⁻¹ := by
    rw [M₀.kres_oddModelDivisorForm_S_eq 0 1 0 0 Fin.elim0 xS w 0 0 Fin.elim0 d₀ 0 (i₀ := 0)
      (fun _ _ _ ↦ Subsingleton.elim _ _) (fun i ↦ i.elim0)
      (fun j hj _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)) hb hSx hSy]
    simp [w, d₀]
  have hne0 : b⁻¹ ≠ d₀ 0 1 := fun heq ↦ by
    have hb1 : b = 1 := inv_eq_one.mp (by simpa [d₀] using heq)
    rw [hb1, one_pow] at hb_sq; norm_num at hb_sq
  have hres_z :
      kres S₀ (M₀.oddModelDivisorForm 0 1 0 0 Fin.elim0 xS w 0 0 Fin.elim0 dzero 0) = 0 := by
    rw [M₀.kres_oddModelDivisorForm_S_eq 0 1 0 0 Fin.elim0 xS w 0 0 Fin.elim0 dzero 0 (i₀ := 0)
      (fun _ _ _ ↦ Subsingleton.elim _ _) (fun i ↦ i.elim0) (fun _ _ _ ↦ rfl) hb hSx hSy]
    simp [dzero]
  have hres1 : kres S₀ (M₀.oddModelDivisorForm 0 1 0 0 Fin.elim0 xS w 0 0 Fin.elim0 d₁ 0) =
      (2 * b ^ 3)⁻¹ := by
    have hadd := M₀.kres_oddModelDivisorForm_S_add_sq 0 1 0 0 Fin.elim0 xS w 0 0 Fin.elim0
      dzero d₁ 0 (i₀ := 0) (by decide) (fun i j hij ↦ by
        fin_cases i; dsimp only at hij; simp only [d₁, dzero]; split_ifs with hj
        · exact absurd (Prod.ext (Subsingleton.elim _ _) hj) hij
        · rfl) hb hSx hSy
    have hsum : ∑ t : Fin 3, ∏ s ∈ Finset.univ.erase t, (xS 0 - M₀.e s) = -1 := by
      rw [Fin.sum_univ_three, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
        show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
        show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide,
        Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
      simp only [xS, he, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
    rw [hres_z, sub_zero, hsum] at hadd
    rwa [show -(d₁ 0 2 - dzero 0 2) * (-1) * (2 * b ^ 3)⁻¹ = (2 * b ^ 3)⁻¹ by
      simp [d₁, dzero]] at hadd
  have hne1 : (2 * b ^ 3)⁻¹ ≠ d₁ 0 1 := by
    simp only [d₁, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
    exact inv_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hb))
  exact ⟨M₀, S₀, b, he, hb, hb_sq, hSx, hSy, hmem d₀, hmem d₁, hres0, hres0 ▸ hne0, hres1,
    hres1 ▸ hne1⟩

private theorem oddModelDivisorForm_coeff_inftyPlace
    {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g)
    (n m u : ℕ) (xP : C) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℕ) {c : C} (hc : c ≠ 0)
    (cR : Fin n → C) (d : Fin m → ℕ → C) (f : Fin (2 * g + 1) → ℕ → C) :
    let al := algebraMap C X.toScheme.functionField
    let q := (al c * (M.x - al xP) ^ u +
      ∑ i : Fin n, al (cR i) / (M.x - al (xR i)) +
      ∑ i : Fin m, ∑ j ∈ Finset.Icc 1 (w i), al (d i j) / (M.x - al (xS i)) ^ j +
      ∑ t : Fin (2 * g + 1), ∑ j ∈ Finset.Icc 1 (k t), al (f t j) / (M.x - al (M.e t)) ^ j)
    q ≠ 0 ∧ M.inftyPlace.ord q = -2 * (u : ℤ) := by
  intro al q
  set lead : X.toScheme.functionField := al c * (M.x - al xP) ^ u
  set tail : X.toScheme.functionField :=
    (∑ i : Fin n, al (cR i) / (M.x - al (xR i))) +
    (∑ i : Fin m, ∑ j ∈ Finset.Icc 1 (w i), al (d i j) / (M.x - al (xS i)) ^ j) +
    (∑ t : Fin (2 * g + 1), ∑ j ∈ Finset.Icc 1 (k t), al (f t j) / (M.x - al (M.e t)) ^ j)
  have hq : q = lead + tail := by simp only [q, lead, tail]; ring
  have hlead_ne : lead ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr hc) (pow_ne_zero u (M.x_sub_ne_zero xP))
  have hlead_ord : M.inftyPlace.ord lead = -2 * (u : ℤ) := by
    rw [show lead = al c * (M.x - al xP) ^ u from rfl,
      M.inftyPlace.ord_mul ((_root_.map_ne_zero _).mpr hc) (pow_ne_zero u (M.x_sub_ne_zero xP)),
      M.inftyPlace.ord_algebraMap, zero_add, Place.ord_pow, M.ord_inftyPlace_x_sub]; ring
  have hterm (α a : C) {j : ℕ} (hj : 1 ≤ j) :
      al α / (M.x - al a) ^ j ∈ M.inftyPlace.filtration 2 := by
    rcases eq_or_ne α 0 with rfl | hα
    · simp [(M.inftyPlace.filtration 2).zero_mem]
    · have hnz : al α / (M.x - al a) ^ j ≠ 0 :=
        div_ne_zero ((_root_.map_ne_zero _).mpr hα) (pow_ne_zero j (M.x_sub_ne_zero a))
      rw [M.inftyPlace.mem_filtration_iff_le_ord hnz,
        M.inftyPlace.ord_div ((_root_.map_ne_zero _).mpr hα) (pow_ne_zero j (M.x_sub_ne_zero a)),
        M.inftyPlace.ord_algebraMap, Place.ord_pow, M.ord_inftyPlace_x_sub]; omega
  have htail_mem : tail ∈ M.inftyPlace.filtration 2 := add_mem (add_mem
    (sum_mem fun i _ ↦ by simpa only [pow_one] using hterm (cR i) (xR i) le_rfl)
    (sum_mem fun i _ ↦ sum_mem fun j hj ↦ hterm (d i j) (xS i) (Finset.mem_Icc.mp hj).1))
    (sum_mem fun t _ ↦ sum_mem fun j hj ↦ hterm (f t j) (M.e t) (Finset.mem_Icc.mp hj).1)
  rw [hq]
  rcases eq_or_ne tail 0 with h0 | htne
  · rw [h0, add_zero]; exact ⟨hlead_ne, hlead_ord⟩
  · have htail_ord : 2 ≤ M.inftyPlace.ord tail :=
      (M.inftyPlace.mem_filtration_iff_le_ord htne).mp htail_mem
    have hlt : M.inftyPlace.ord lead < M.inftyPlace.ord tail := by rw [hlead_ord]; omega
    exact ⟨fun hs0 ↦ by
      have hneg := congrArg M.inftyPlace.ord (eq_neg_of_add_eq_zero_right hs0)
      rw [Place.ord_neg] at hneg; omega, by
      rw [M.inftyPlace.ord_add_eq_min_of_ord_ne hlead_ne htne hlt.ne, min_eq_left hlt.le,
        hlead_ord]⟩

/-- Whenever `c ≠ 0`, `M.oddModelDivisorForm` is nonzero (`NGADE.tex:561–566`). -/
theorem oddModelDivisorForm_ne_zero_of_c_ne_zero [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g)
    (n m u : ℕ) (xP : C) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℕ) {c : C} (hc : c ≠ 0)
    (cR : Fin n → C) (d : Fin m → ℕ → C) (f : Fin (2 * g + 1) → ℕ → C) :
    M.oddModelDivisorForm n m u xP xR xS w k c cR d f ≠ 0 := by
  obtain ⟨hq_ne, -⟩ := M.oddModelDivisorForm_coeff_inftyPlace n m u xP xR xS w k hc cR d f
  rw [M.oddModelDivisorForm_def]
  exact smul_ne_zero (mul_ne_zero hq_ne (inv_ne_zero M.y_ne_zero)) M.D_x_ne_zero

/-- Exact order at `∞` of `oddModelDivisorForm` when `c ≠ 0`: `2 g - 2 - 2 u`, contradicting the
`∞`-pole multiplicity `2 u + 2 g - 2` written in `NGADE.tex:566` whenever `1 ≤ g`. -/
theorem kord_oddModelDivisorForm_leading_inftyPlace [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g)
    (n m u : ℕ) (xP : C) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℕ) {c : C} (hc : c ≠ 0)
    (cR : Fin n → C) (d : Fin m → ℕ → C) (f : Fin (2 * g + 1) → ℕ → C)
    (hω : M.oddModelDivisorForm n m u xP xR xS w k c cR d f ≠ 0 :=
      M.oddModelDivisorForm_ne_zero_of_c_ne_zero n m u xP xR xS w k hc cR d f) :
    kord hω M.inftyPlace = 2 * (g : ℤ) - 2 - 2 * (u : ℤ) := by
  obtain ⟨hq_ne, hq_ord⟩ := M.oddModelDivisorForm_coeff_inftyPlace n m u xP xR xS w k hc cR d f
  rw [kord_congr (M.oddModelDivisorForm_def n m u xP xR xS w k c cR d f) hω
      (smul_ne_zero (mul_ne_zero hq_ne (inv_ne_zero M.y_ne_zero)) M.D_x_ne_zero),
    M.kord_smul_D_x (mul_ne_zero hq_ne (inv_ne_zero M.y_ne_zero)) M.inftyPlace,
    M.inftyPlace.ord_mul hq_ne (inv_ne_zero M.y_ne_zero), Place.ord_inv, M.ord_inftyPlace_y,
    M.kord_Dx_inftyPlace, hq_ord]
  ring

/-- Counterexample on `H₀ : y^2 = x(x+1)(x+2)(x-2)(x-3)` (`g = 2`, `u = 0`, `c = 1`) refuting
`NGADE.tex:566`'s `∞`-pole multiplicity formula `2u + 2g - 2`: `dx / y` lies in `Ω(2 [∞])` yet
has `kord hω M₂.inftyPlace = 2 ≠ -(2 * 0 + 2 * 2 - 2) = -2`. -/
theorem oddModelDivisorForm_infty_order_counterexample [IsAlgClosed C] [CharZero C] :
    ∃ M₂ : OddModel (exampleHyperellipticCurve (C := C)) 2,
      M₂.e = ![0, -1, -2, 2, 3] ∧
      let ω := M₂.oddModelDivisorForm 0 0 0 0 Fin.elim0 Fin.elim0 Fin.elim0 0 1
        Fin.elim0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      ∃ hω : ω ≠ 0,
        ω ∈ omegaDivisor (exampleHyperellipticCurve (C := C))
          ((2 * (0 : ℤ) + 2 * 2 - 2) • WeilDivisor.ofPoint M₂.inftyPlace) ∧
        kord hω M₂.inftyPlace = 2 ∧
        kord hω M₂.inftyPlace ≠ -(2 * (0 : ℤ) + 2 * (2 : ℤ) - 2) := by
  let H₀ := exampleHyperellipticCurve (C := C)
  let M₂ : OddModel H₀ 2 :=
    oddModelOfOddRoots (by omega : 1 ≤ 2) exampleHyperellipticRoots_injective
  let ω := M₂.oddModelDivisorForm 0 0 0 0 Fin.elim0 Fin.elim0 Fin.elim0 0 1
    Fin.elim0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
  have hω : ω ≠ 0 := M₂.oddModelDivisorForm_ne_zero_of_c_ne_zero 0 0 0 0 Fin.elim0 Fin.elim0
    Fin.elim0 0 one_ne_zero Fin.elim0 (fun _ _ ↦ 0) (fun _ _ ↦ 0)
  have hmem : ω ∈ omegaDivisor H₀
      ((2 * (0 : ℤ) + 2 * 2 - 2) • WeilDivisor.ofPoint M₂.inftyPlace) := by
    have h := M₂.oddModelDivisorForm_mem_omegaDivisor 0 0 0 0 Fin.elim0 Fin.elim0 Fin.elim0 0 1
      Fin.elim0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) Fin.elim0 Fin.elim0
      (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    simp only [Fin.sum_univ_zero, zero_add, Pi.zero_apply, add_zero] at h
    convert h using 3; norm_num
  have hord : kord hω M₂.inftyPlace = 2 := by
    have h := M₂.kord_oddModelDivisorForm_leading_inftyPlace 0 0 0 0 Fin.elim0 Fin.elim0
      Fin.elim0 0 one_ne_zero Fin.elim0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) hω
    norm_num at h; exact h
  exact ⟨M₂, rfl, hω, hmem, hord, by rw [hord]; norm_num⟩

end OddModel

end DivisorFamilies

section Theorem411Counterexamples

/-- **Counterexample to `NGADE.tex` Theorem 4.11(i)** (`NGADE.tex:576`): for `n = 5, m = 4, z₀ = 1`
and `w = 13` (the third element of `𝔇(5 + 4 + 1)`), every subspace `W ≤ Ω(D)` of dimension at least
`10 = n ⌊m/2⌋` contains a nonzero exact (hence non-general-type) `1`-form. -/
theorem dim_thm_p1_counterexample {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    (R : Fin 5 → C) (S : Fin 4 → C) :
    let D : Divisor C (projectiveLineCurve C).toScheme.functionField :=
      (∑ i : Fin 5, WeilDivisor.ofPoint (p1Point (R i))) + WeilDivisor.ofPoint (p1Infty C) +
        ∑ j : Fin 4, (13 : ℤ) • WeilDivisor.ofPoint (p1Point (S j))
    ∀ W : Submodule C Ω[(projectiveLineCurve C).toScheme.functionField⁄C],
      W ≤ omegaDivisor (projectiveLineCurve C) D → 10 ≤ Module.finrank C W →
      ∃ ω ∈ W, ω ≠ 0 ∧ IsExactType ω ∧ ¬ IsGeneralType ω := by
  classical
  intro D W hW hdim
  let F : Finset (Place C (projectiveLineCurve C).toScheme.functionField) :=
    insert (p1Infty C) (Finset.univ.image (fun i ↦ p1Point (R i)) ∪
      Finset.univ.image (fun j ↦ p1Point (S j)))
  have hF_card : F.card ≤ 10 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_union_le _ _).trans (add_le_add
      (Finset.card_image_le.trans (Fintype.card_fin 5).le)
      (Finset.card_image_le.trans (Fintype.card_fin 4).le))))
  have hsupp : ∀ P ∉ F, WeilDivisor.coeff D P = 0 := fun P hP ↦ by
    have h1 : P ≠ p1Infty C := fun h ↦ hP (h ▸ Finset.mem_insert_self _ _)
    have h2 : ∀ i : Fin 5, P ≠ p1Point (R i) := fun i h ↦
      hP (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)))
    have h3 : ∀ j : Fin 4, P ≠ p1Point (S j) := fun j h ↦
      hP (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h.symm⟩)))
    rw [WeilDivisor.coeff_add, WeilDivisor.coeff_add, coeff_sum, coeff_sum,
      WeilDivisor.coeff_ofPoint_of_ne h1,
      Finset.sum_eq_zero fun i _ ↦ WeilDivisor.coeff_ofPoint_of_ne (h2 i),
      Finset.sum_eq_zero fun j _ ↦ by
        rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (h3 j), mul_zero],
      zero_add, add_zero]
  let resMap : ↥(omegaDivisor (projectiveLineCurve C) D) →ₗ[C] (F → C) :=
    { toFun := fun ω P ↦ kres P.1 ω.1
      map_add' := fun ω₁ ω₂ ↦ funext fun P ↦ kres_add P.1 ω₁.1 ω₂.1
      map_smul' := fun c ω ↦ funext fun P ↦ by
        change kres P.1 (c • ω.1) = c * kres P.1 ω.1
        rw [← IsScalarTower.algebraMap_smul (projectiveLineCurve C).toScheme.functionField c ω.1,
          kres_smul_const] }
  let sumMap : (F → C) →ₗ[C] C :=
    { toFun := fun v ↦ ∑ P : F, v P
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun c _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        RingHom.id_apply] }
  have hsub_ker : LinearMap.range resMap ≤ LinearMap.ker sumMap := by
    rintro _ ⟨ω, rfl⟩
    rw [LinearMap.mem_ker]
    dsimp only [sumMap, resMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_coe_sort F (fun P ↦ kres P ω.1)]
    have hfin := finsum_kres_eq_zero ω.1
    rwa [finsum_eq_sum_of_support_subset (fun P ↦ kres P ω.1) (s := F) fun P hP ↦ by
      rw [Finset.mem_coe]
      by_contra hPF
      rcases eq_or_ne ω.1 0 with h0 | hω
      · exact hP (by dsimp only; rw [h0, kres_zero])
      · have hle := WeilDivisor.coeff_le_coeff ((mem_omegaDivisor_iff).mp ω.2 hω) P
        rw [WeilDivisor.coeff_neg, coeff_kdiv, hsupp P hPF, neg_zero] at hle
        exact hP (kres_eq_zero_of_nonneg_kord hω hle)] at hfin
  have hsum_top : LinearMap.range sumMap = ⊤ := LinearMap.range_eq_top.mpr fun y ↦ by
    refine ⟨fun P ↦ if P.1 = p1Infty C then y else 0, ?_⟩
    dsimp only [sumMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_coe_sort F (fun P ↦ if P = p1Infty C then y else 0), Finset.sum_ite_eq']
    dsimp only [F]
    simp only [Finset.mem_insert_self, ↓reduceIte]
  have hker_dim : Module.finrank C (LinearMap.ker sumMap) + 1 = F.card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [hsum_top, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, add_comm] at hrn
    exact hrn
  let T : W →ₗ[C] (F → C) := resMap.comp (Submodule.inclusion hW)
  have _ : FiniteDimensional C ↥(omegaDivisor (projectiveLineCurve C) D) := by
    rw [omegaDivisor_def]; exact finiteDimensional_kaehlerOmegaDivisor _ _ D
  have _ : FiniteDimensional C W := FiniteDimensional.of_injective (Submodule.inclusion hW)
    (Submodule.inclusion_injective hW)
  have hT_range : Module.finrank C (LinearMap.range T) ≤ 9 := by
    have hle1 := Submodule.finrank_mono (show LinearMap.range T ≤ LinearMap.range resMap by
      rintro _ ⟨⟨ω, hωW⟩, rfl⟩; exact ⟨⟨ω, hW hωW⟩, rfl⟩)
    have hle2 := Submodule.finrank_mono hsub_ker
    omega
  have hrn_T := LinearMap.finrank_range_add_finrank_ker T
  have hker_pos : 0 < Module.finrank C (LinearMap.ker T) := by omega
  have _ : Nontrivial (LinearMap.ker T) := Module.finrank_pos_iff.mp hker_pos
  obtain ⟨⟨⟨ω, hωW⟩, hω_mem⟩, hω_ne⟩ := exists_ne (0 : LinearMap.ker T)
  have hω0 : ω ≠ 0 := fun h0 ↦ hω_ne (Subtype.ext (Subtype.ext h0))
  have hex : IsExactType ω := (isExactType_iff_forall_kres_eq_zero_on_p1 ω).mpr fun P ↦ by
    by_cases hP : P ∈ F
    · have h0 := LinearMap.mem_ker.mp hω_mem
      exact congrFun h0 ⟨P, hP⟩
    · have hle := WeilDivisor.coeff_le_coeff ((mem_omegaDivisor_iff).mp (hW hωW) hω0) P
      rw [WeilDivisor.coeff_neg, coeff_kdiv, hsupp P hP, neg_zero] at hle
      exact kres_eq_zero_of_nonneg_kord hω0 hle
  exact ⟨ω, hωW, hω0, hex, fun hgen ↦ (isGeneralType_iff ω).mp hgen |>.2.1 hex⟩

private theorem mem_riemannRochSpace_zero_of_D_eq_zero {C : Type*} [Field C] [IsAlgClosed C]
    [CharZero C] {X : RegularProperCurveCat C} {f : X.toScheme.functionField}
    (hDf : D C X.toScheme.functionField f = 0) :
    f ∈ riemannRochSpace (0 : Divisor C X.toScheme.functionField) := by
  have hnot_tr : ¬ Transcendental C f := fun htr ↦ by
    let _ := X.isFunctionField.finiteDimensional_adjoin htr
    have _ := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective C C⟮f⟯)
    exact D_ne_zero_of_separating htr hDf
  rw [TauCeti.riemannRochSpace_zero_of_isIntegrallyClosedIn X.isFunctionField
    (isIntegrallyClosedIn_curve X)]
  obtain ⟨c, hc⟩ := (isIntegrallyClosedIn_curve X).isIntegral_iff.mp
    (Classical.not_not.mp hnot_tr : IsAlgebraic C f).isIntegral
  exact ⟨c, hc⟩

private theorem kord_D_ge_of_mem_riemannRochSpace {C : Type*} [Field C] [IsAlgClosed C]
    [CharZero C] {X : RegularProperCurveCat C} {D' : Divisor C X.toScheme.functionField}
    (hD' : 0 ≤ D') {f : X.toScheme.functionField} (hf : f ∈ riemannRochSpace D')
    (hDf : D C X.toScheme.functionField f ≠ 0) (P : Place C X.toScheme.functionField) :
    -(if 0 < D'.coeff P then D'.coeff P + 1 else 0) ≤ kord hDf P := by
  have hf0 : f ≠ 0 := fun h0 ↦ hDf (by rw [h0, map_zero])
  have hord_f : -D'.coeff P ≤ P.ord f :=
    (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf P
  obtain ⟨t, ht, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  have ht0 : t ≠ 0 := fun h0 ↦ one_ne_zero (ht.symm.trans (by rw [h0, Place.ord_zero]))
  obtain ⟨htr, hsep⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one X.isFunctionField ht
  let _ := hsep; let _ := P.isSeparable_residueField_of_perfectField X.isFunctionField
  rw [kord_def, KaehlerDifferential.kaehlerOrder_eq_ord_add_of_smul_D X.isFunctionField
      (isIntegrallyClosedIn_curve X) hDf (derivativeOfSeparating_smul_D htr f).symm P,
    KaehlerDifferential.kaehlerOrder_D_of_ord_eq_one X.isFunctionField
      (isIntegrallyClosedIn_curve X) ht (P.D_ne_zero_of_ord_eq_one ht), add_zero]
  rcases le_or_gt 0 (P.ord f) with hge | hlt
  · have hmem : derivativeOfSeparating htr f ∈ P.integers :=
      P.derivativeOfSeparating_mem_integers ht htr (P.mem_integers_iff_ord_nonneg.mpr hge)
    have hnonneg := P.mem_integers_iff_ord_nonneg.mp hmem
    split_ifs with hD'p
    · have := WeilDivisor.coeff_le_coeff hD' P; linarith
    · exact hnonneg
  · have hD'p : 0 < D'.coeff P := by linarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hD'p h]
    set m : ℤ := P.ord f
    have hmF : algebraMap C X.toScheme.functionField (m : C) ≠ 0 :=
      (_root_.map_ne_zero _).mpr (Int.cast_ne_zero.mpr hlt.ne)
    have hm_eq : m • (t⁻¹ * f) = algebraMap C _ (m : C) * (t⁻¹ * f) := by
      rw [zsmul_eq_mul, map_intCast]
    have hlead_ne : m • (t⁻¹ * f) ≠ 0 :=
      hm_eq ▸ mul_ne_zero hmF (mul_ne_zero (inv_ne_zero ht0) hf0)
    have hord_lead : P.ord (m • (t⁻¹ * f)) = m - 1 := by
      rw [hm_eq, P.ord_mul hmF (mul_ne_zero (inv_ne_zero ht0) hf0), P.ord_algebraMap, zero_add,
        P.ord_mul (inv_ne_zero ht0) hf0, P.ord_inv, ht]; ring
    have hrem : derivativeOfSeparating htr f - m • (t⁻¹ * f) ∈ P.filtration (m - 1 + 1) := by
      rw [sub_add_cancel]
      exact P.derivativeOfSeparating_sub_zsmul_mem_filtration ht htr (P.mem_filtration_ord f)
    have hord_eq : P.ord (derivativeOfSeparating htr f) = m - 1 := by
      rw [show derivativeOfSeparating htr f = m • (t⁻¹ * f) +
          (derivativeOfSeparating htr f - m • (t⁻¹ * f)) by abel]
      rcases eq_or_ne (derivativeOfSeparating htr f - m • (t⁻¹ * f)) 0 with hr0 | hrne
      · rw [hr0, add_zero, hord_lead]
      · have hfilt := (P.mem_filtration_iff_le_ord hrne).mp hrem
        rw [P.ord_add_eq_min_of_ord_ne hlead_ne hrne (by rw [hord_lead]; omega),
          hord_lead, min_eq_left (by omega)]
    rw [hord_eq]; omega

/-- **Counterexample to `NGADE.tex` Theorem 4.11(ii)** (`NGADE.tex:577`): on
`E₀ : y ^ 2 = x ^ 3 - 4 x`, for `n = 10, m = 10`, any `1 ≤ w` and `1 ≤ v` (for instance `w = 30,
v = 30`, exceeding the third element `29` of `𝔇(10 + 10 + 1)`), every subspace `W ≤ Ω(D)` of
dimension at least `50 = n ⌊m/2⌋` contains a nonzero exact (hence non-general-type) `1`-form. -/
theorem dim_thm_elliptic_counterexample {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {w v : ℕ} (hw : 1 ≤ w) (hv : 1 ≤ v)
    (R S : Fin 10 → Place C (curveOfOddRoots (le_rfl : 1 ≤ 1)
      (exampleEllipticRoots_injective (C := C))).toScheme.functionField) :
    let E₀ := curveOfOddRoots (le_rfl : 1 ≤ 1) (exampleEllipticRoots_injective (C := C))
    let M := oddModelOfOddRoots (le_rfl : 1 ≤ 1) (exampleEllipticRoots_injective (C := C))
    let D : Divisor C E₀.toScheme.functionField :=
      (∑ i : Fin 10,
          (WeilDivisor.ofPoint (R i) + WeilDivisor.ofPoint (M.conjugatePlace (R i)))) +
        (∑ j : Fin 10, (w : ℤ) •
          (WeilDivisor.ofPoint (S j) + WeilDivisor.ofPoint (M.conjugatePlace (S j)))) +
        (∑ t : Fin 3, (v : ℤ) • WeilDivisor.ofPoint (M.specialPlace t)) +
        (v : ℤ) • WeilDivisor.ofPoint M.inftyPlace
    ∀ W : Submodule C Ω[E₀.toScheme.functionField⁄C],
      W ≤ omegaDivisor E₀ D → 50 ≤ Module.finrank C W →
      ∃ ω ∈ W, ω ≠ 0 ∧ IsExactType ω ∧ ¬ IsGeneralType ω := by
  intro E₀ M D W hW hdim
  let D' : Divisor C E₀.toScheme.functionField :=
    (∑ j : Fin 10, ((w : ℤ) - 1) •
        (WeilDivisor.ofPoint (S j) + WeilDivisor.ofPoint (M.conjugatePlace (S j)))) +
      (∑ t : Fin 3, ((v : ℤ) - 1) • WeilDivisor.ofPoint (M.specialPlace t)) +
      ((v : ℤ) - 1) • WeilDivisor.ofPoint M.inftyPlace
  let E : Divisor C E₀.toScheme.functionField :=
    (∑ i : Fin 10, (WeilDivisor.ofPoint (R i) + WeilDivisor.ofPoint (M.conjugatePlace (R i)))) +
      (∑ j : Fin 10, (WeilDivisor.ofPoint (S j) + WeilDivisor.ofPoint (M.conjugatePlace (S j)))) +
      (∑ t : Fin 3, WeilDivisor.ofPoint (M.specialPlace t)) +
      WeilDivisor.ofPoint M.inftyPlace
  have hD_eq : D = D' + E := by
    have hz (n : ℕ) (a : Divisor C E₀.toScheme.functionField) :
        (n : ℤ) • a = ((n : ℤ) - 1) • a + a := by
      conv_lhs => rw [show (n : ℤ) = ((n : ℤ) - 1) + 1 by ring, add_zsmul, one_zsmul]
    simp only [D, D', E, hz, Finset.sum_add_distrib]; abel
  have hD'_nonneg : 0 ≤ D' := add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦
    smul_nonneg (by omega) (add_nonneg (WeilDivisor.ofPoint_nonneg _)
      (WeilDivisor.ofPoint_nonneg _)))
    (Finset.sum_nonneg fun _ _ ↦ smul_nonneg (by omega) (WeilDivisor.ofPoint_nonneg _)))
    (smul_nonneg (by omega) (WeilDivisor.ofPoint_nonneg _))
  have hE_nonneg : 0 ≤ E := add_nonneg (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦
    add_nonneg (WeilDivisor.ofPoint_nonneg _) (WeilDivisor.ofPoint_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (WeilDivisor.ofPoint_nonneg _)
      (WeilDivisor.ofPoint_nonneg _)))
    (Finset.sum_nonneg fun _ _ ↦ WeilDivisor.ofPoint_nonneg _)) (WeilDivisor.ofPoint_nonneg _)
  have hE_deg : Divisor.degree E = 44 := by
    simp only [E, map_add, map_sum, Divisor.degree_ofPoint, placeDegree_eq_one, Nat.cast_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  have hD_pos : 0 < D := by
    refine lt_of_le_of_ne (hD_eq ▸ add_nonneg hD'_nonneg hE_nonneg) fun h0 ↦ ?_
    have hdeg := congrArg Divisor.degree h0
    rw [hD_eq, map_add, map_zero, hE_deg] at hdeg
    have := Divisor.degree_nonneg hD'_nonneg; omega
  have hDiff_le : ∀ P, (if 0 < WeilDivisor.coeff D' P then WeilDivisor.coeff D' P + 1 else 0) ≤
      WeilDivisor.coeff D P := fun P ↦ by
    have hD'_le : WeilDivisor.coeff D' P ≤ ((w : ℤ) + (v : ℤ)) * WeilDivisor.coeff E P := by
      simp only [D', E, WeilDivisor.coeff_add, coeff_sum, WeilDivisor.coeff_zsmul]
      rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have nn (Q : Place C E₀.toScheme.functionField) :=
        zero_le_coeff (WeilDivisor.ofPoint_nonneg Q) P
      refine add_le_add (add_le_add (le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by omega) (add_nonneg (nn _) (nn _))) (Finset.sum_le_sum fun _ _ ↦
        mul_le_mul_of_nonneg_right (by omega) (add_nonneg (nn _) (nn _))))
        (Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_right (by omega) (nn _)))
        (mul_le_mul_of_nonneg_right (by omega) (nn _))
    split_ifs with hP
    · have hEpos : 1 ≤ WeilDivisor.coeff E P := by nlinarith [zero_le_coeff hE_nonneg P]
      rw [hD_eq, WeilDivisor.coeff_add D' E P]; omega
    · rw [hD_eq, WeilDivisor.coeff_add D' E P]
      have := zero_le_coeff hD'_nonneg P; have := zero_le_coeff hE_nonneg P; omega
  let V := omegaDivisor E₀ D
  have hfinV : FiniteDimensional C ↥V := by
    rw [show V = omegaDivisor E₀ D from rfl, omegaDivisor_def]
    exact finiteDimensional_kaehlerOmegaDivisor _ _ D
  let dMap : riemannRochSpace D' →ₗ[C] ↥V :=
    { toFun := fun f ↦ ⟨KaehlerDifferential.D C E₀.toScheme.functionField f.1,
        mem_omegaDivisor_of_coeff_le fun hDf P ↦ by
          have := kord_D_ge_of_mem_riemannRochSpace hD'_nonneg f.2 hDf P
          have := hDiff_le P; omega⟩
      map_add' := fun f g ↦ Subtype.ext (map_add _ f.1 g.1)
      map_smul' := fun c f ↦ Subtype.ext (by
        change KaehlerDifferential.D C E₀.toScheme.functionField (algebraMap C _ c * f.1) =
          algebraMap C _ c • KaehlerDifferential.D C E₀.toScheme.functionField f.1
        rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]; rfl) }
  let kerEmbed : LinearMap.ker dMap →ₗ[C]
      riemannRochSpace (0 : Divisor C E₀.toScheme.functionField) :=
    { toFun := fun x ↦ ⟨x.1.1, mem_riemannRochSpace_zero_of_D_eq_zero
        (congrArg Subtype.val (LinearMap.mem_ker.mp x.2))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker_inj : Function.Injective kerEmbed := fun _ _ h ↦ Subtype.ext (Subtype.ext
    (congrArg (fun z : riemannRochSpace (0 : Divisor C E₀.toScheme.functionField) ↦
      (z : E₀.toScheme.functionField)) h))
  have _ : FiniteDimensional C (riemannRochSpace (0 : Divisor C E₀.toScheme.functionField)) :=
    TauCeti.finiteDimensional_riemannRochSpace_zero E₀.isFunctionField
  have hker_le : Module.finrank C (LinearMap.ker dMap) ≤ 1 :=
    (LinearMap.finrank_le_finrank_of_injective hker_inj).trans_eq (by
      rw [← Divisor.dim_def, Divisor.dim_zero_of_isIntegrallyClosedIn E₀.isFunctionField
        (isIntegrallyClosedIn_curve E₀)])
  have hgE₀ : E₀.toScheme.genus C = 1 := genus_curveOfOddRoots le_rfl exampleEllipticRoots_injective
  have hgF : TauCeti.genus C E₀.toScheme.functionField = 1 := by
    rw [← E₀.genus_toScheme_eq_genus_functionField (isIntegrallyClosedIn_curve E₀), hgE₀]
  have hV_fin : (Module.finrank C ↥V : ℤ) = Divisor.degree D := by
    change (Module.finrank C ↥(omegaDivisor E₀ D) : ℤ) = Divisor.degree D
    rw [finrank_omegaDivisor_of_pos hD_pos, hgE₀]; ring
  have h_fin_rr : Divisor.degree D' ≤ (Module.finrank C (riemannRochSpace D') : ℤ) := by
    have hrr := Divisor.degree_add_one_sub_genus_le_dim E₀.isFunctionField D'
    rw [hgF, Divisor.dim_def] at hrr; omega
  have _ : FiniteDimensional C (riemannRochSpace D') :=
    TauCeti.finiteDimensional_riemannRochSpace E₀.isFunctionField D'
  have hrn := LinearMap.finrank_range_add_finrank_ker dMap
  have h_fin_rng : Divisor.degree D - 45 ≤
      (Module.finrank C (LinearMap.range dMap) : ℤ) := by
    have hdeg_eq : Divisor.degree D = Divisor.degree D' + 44 := by rw [hD_eq, map_add, hE_deg]
    omega
  let W' : Submodule C V := W.comap V.subtype
  have hW'_fin : 50 ≤ Module.finrank C W' := by
    have heqv := W'.equivMapOfInjective V.subtype (Submodule.subtype_injective V)
    have hmap : W'.map V.subtype = W := by rw [Submodule.map_comap_subtype, inf_of_le_right hW]
    rw [heqv.finrank_eq, hmap]; exact hdim
  have _ : FiniteDimensional C V := hfinV
  have hsum_inf := Submodule.finrank_sup_add_finrank_inf_eq W' (LinearMap.range dMap)
  have hsup_le : Module.finrank C ↥(W' ⊔ LinearMap.range dMap) ≤ Module.finrank C V :=
    Submodule.finrank_le _
  have hinf_pos : 0 < Module.finrank C ↥(W' ⊓ LinearMap.range dMap) := by omega
  have _ : Nontrivial ↥(W' ⊓ LinearMap.range dMap) := Module.finrank_pos_iff.mp hinf_pos
  obtain ⟨⟨⟨ω, hωV⟩, ⟨hωW', ⟨f, hf_eq⟩⟩⟩, hω_ne⟩ :=
    exists_ne (0 : ↥(W' ⊓ LinearMap.range dMap))
  have hω0 : ω ≠ 0 := fun h0 ↦ hω_ne (Subtype.ext (Subtype.ext h0))
  have hex : IsExactType ω := (isExactType_iff ω).mpr ⟨f.1, (congrArg Subtype.val hf_eq).symm⟩
  exact ⟨ω, hωW', hω0, hex, fun hgen ↦ (isGeneralType_iff ω).mp hgen |>.2.1 hex⟩

/-- Non-vacuity witness for `dim_thm_p1_counterexample`: `Ω(D)` itself satisfies `10 ≤ dim Ω(D)`
(`57 ≥ 10`) and therefore contains a nonzero exact differential. -/
theorem dim_thm_p1_counterexample_nonvacuous {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    (R : Fin 5 → C) (S : Fin 4 → C) :
    let D : Divisor C (projectiveLineCurve C).toScheme.functionField :=
      (∑ i : Fin 5, WeilDivisor.ofPoint (p1Point (R i))) + WeilDivisor.ofPoint (p1Infty C) +
        ∑ j : Fin 4, (13 : ℤ) • WeilDivisor.ofPoint (p1Point (S j))
    10 ≤ Module.finrank C ↥(omegaDivisor (projectiveLineCurve C) D) ∧
      ∃ ω ∈ omegaDivisor (projectiveLineCurve C) D, ω ≠ 0 ∧ IsExactType ω ∧ ¬ IsGeneralType ω := by
  intro D
  have hD_nn : 0 ≤ D := add_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ WeilDivisor.ofPoint_nonneg _) (WeilDivisor.ofPoint_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ smul_nonneg (by decide) (WeilDivisor.ofPoint_nonneg _))
  have hdeg : Divisor.degree D = 58 := by
    simp only [D, map_add, map_sum, map_zsmul, Divisor.degree_ofPoint, placeDegree_eq_one,
      Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  have hD_pos : 0 < D := lt_of_le_of_ne hD_nn fun h0 ↦ by
    rw [← h0, map_zero] at hdeg; norm_num at hdeg
  have hdim : 10 ≤ Module.finrank C ↥(omegaDivisor (projectiveLineCurve C) D) := by
    have hfin := finrank_omegaDivisor_of_pos hD_pos
    rw [hdeg, genus_projectiveLineCurve] at hfin; omega
  exact ⟨hdim, dim_thm_p1_counterexample R S (omegaDivisor (projectiveLineCurve C) D) le_rfl hdim⟩

/-- Non-vacuity witness for `dim_thm_elliptic_counterexample` at `w = 32, v = 32` (exceeding
`29, 31` in `𝔇(21)`): `Ω(D)` itself satisfies `50 ≤ dim Ω(D)` (`788 ≥ 50`) and therefore contains
a nonzero exact differential. -/
theorem dim_thm_elliptic_counterexample_nonvacuous {C : Type*} [Field C] [IsAlgClosed C]
    [CharZero C] (R S : Fin 10 → Place C (curveOfOddRoots (le_rfl : 1 ≤ 1)
      (exampleEllipticRoots_injective (C := C))).toScheme.functionField) :
    let E₀ := curveOfOddRoots (le_rfl : 1 ≤ 1) (exampleEllipticRoots_injective (C := C))
    let M := oddModelOfOddRoots (le_rfl : 1 ≤ 1) (exampleEllipticRoots_injective (C := C))
    let D : Divisor C E₀.toScheme.functionField :=
      (∑ i : Fin 10,
          (WeilDivisor.ofPoint (R i) + WeilDivisor.ofPoint (M.conjugatePlace (R i)))) +
        (∑ j : Fin 10, (32 : ℤ) •
          (WeilDivisor.ofPoint (S j) + WeilDivisor.ofPoint (M.conjugatePlace (S j)))) +
        (∑ t : Fin 3, (32 : ℤ) • WeilDivisor.ofPoint (M.specialPlace t)) +
        (32 : ℤ) • WeilDivisor.ofPoint M.inftyPlace
    50 ≤ Module.finrank C ↥(omegaDivisor E₀ D) ∧
      ∃ ω ∈ omegaDivisor E₀ D, ω ≠ 0 ∧ IsExactType ω ∧ ¬ IsGeneralType ω := by
  intro E₀ M D
  have hD_nn : 0 ≤ D := add_nonneg (add_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (WeilDivisor.ofPoint_nonneg _)
      (WeilDivisor.ofPoint_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ smul_nonneg (by decide) (add_nonneg
      (WeilDivisor.ofPoint_nonneg _) (WeilDivisor.ofPoint_nonneg _))))
    (Finset.sum_nonneg fun _ _ ↦ smul_nonneg (by decide) (WeilDivisor.ofPoint_nonneg _)))
    (smul_nonneg (by decide) (WeilDivisor.ofPoint_nonneg _))
  have hdeg : Divisor.degree D = 788 := by
    simp only [D, map_add, map_sum, map_zsmul, Divisor.degree_ofPoint, placeDegree_eq_one,
      Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  have hD_pos : 0 < D := lt_of_le_of_ne hD_nn fun h0 ↦ by
    rw [← h0, map_zero] at hdeg; norm_num at hdeg
  have hdim : 50 ≤ Module.finrank C ↥(omegaDivisor E₀ D) := by
    have hfin := finrank_omegaDivisor_of_pos hD_pos
    have hg : E₀.toScheme.genus C = 1 :=
      genus_curveOfOddRoots le_rfl exampleEllipticRoots_injective
    rw [hdeg, hg] at hfin; omega
  exact ⟨hdim, dim_thm_elliptic_counterexample (by decide : 1 ≤ 32) (by decide : 1 ≤ 32) R S
    (omegaDivisor E₀ D) le_rfl hdim⟩

end Theorem411Counterexamples

end Papers.arxiv_2408_00302
