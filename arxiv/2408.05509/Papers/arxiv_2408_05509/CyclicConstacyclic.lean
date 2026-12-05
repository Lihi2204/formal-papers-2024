module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Nikseresht, Shohreh Namazi, Marziyeh
   Beygi Khormaei, "Linear Complementary Equi-Dual Codes", arXiv:2408.05509 (v1),
   https://arxiv.org/abs/2408.05509v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ConstacyclicCode
public import PaperLib.InformationTheory.Coding.CyclicCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.Content
public import Papers.arxiv_2408_05509.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.EuclideanDomain

/-!
# Cyclic and Constacyclic Linear Complementary Equi-Dual Codes

Formalization of Section 2 (lines 267–361) of `arXiv:2408.05509v1` on canonical
`TauCeti.LinearCode`, `TauCeti.cyclicCodeOfGenPoly`, `TauCeti.IsCyclicCode`,
`TauCeti.IsConstacyclicCode`, and `Papers.arxiv_2408_05509.IsLCED`.

## Main declarations

* `euclideanDual_cyclicCodeOfGenPoly_of_mul_eq_X_pow_sub_C`,
  `isLCP_cyclicCodeOfGenPoly_of_mul_eq_X_pow_sub_C`, `isLCED_cyclicCodeOfGenPoly_of_isCoprime`,
  `isLCED_cyclicCodeOfGenPoly_of_gcd_eq_one`, `isConstacyclicCode_and_isLCED_of_isCoprime`,
  `isConstacyclicCode_and_isLCED_of_gcd_eq_one`,
  `isCoprime_of_isLCP_cyclicCodeOfGenPoly_of_isCyclicCode`.
* `cyclicUpperBlock`, `cyclicLowerBlock`, `cyclicBlockGenMatrix`, `cyclicBlockGenMatrixFin`,
  `det_cyclicUpperBlock`, `det_cyclicLowerBlock`, `linearIndependent_row_cyclicBlockGenMatrixFin`,
  `isGeneratorMatrix_cyclicBlockGenMatrixFin`.
* `cyclicUpper_mul_lower_transpose_add_eq_zero_iff`, `swapOuterBlocksPerm`,
  `cyclicBlockGenMatrix_mul_swapOuterBlocksPerm_mul_transpose`,
  `isLCED_cyclicCodeOfGenPoly_three_mul`.
* `exampleExrePoly`, `exampleExrePoly_dvd_X_pow_twelve_sub_one`,
  `exampleExrePoly_sq_dvd_X_pow_twelve_sub_one`, `exampleExrePoly_not_isCoprime`,
  `exampleExrePoly_gcd_eq_self`, `example_exre_isLCED`, `example_exre_no_cyclic_LCP`.

## Source correspondence (`main.tex`, `arXiv:2408.05509v1`)

* `\label{consta}`: `euclideanDual_cyclicCodeOfGenPoly_of_mul_eq_X_pow_sub_C`,
  `isLCED_cyclicCodeOfGenPoly_of_isCoprime`, `isLCED_cyclicCodeOfGenPoly_of_gcd_eq_one`,
  `isConstacyclicCode_and_isLCED_of_isCoprime`, `isConstacyclicCode_and_isLCED_of_gcd_eq_one`.
* Block matrices `U`, `L`, `G` (lines 281–304): `cyclicUpperBlock`, `cyclicLowerBlock`,
  `cyclicBlockGenMatrix`, `cyclicBlockGenMatrixFin`,
  `linearIndependent_row_cyclicBlockGenMatrixFin`, `isGeneratorMatrix_cyclicBlockGenMatrixFin`.
* `\label{25t}`: `cyclicUpper_mul_lower_transpose_add_eq_zero_iff`.
* `\label{reciprocal}`: `isLCED_cyclicCodeOfGenPoly_three_mul`.
* `\label{exre}`: `exampleExrePoly`, `exampleExrePoly_dvd_X_pow_twelve_sub_one`,
  `exampleExrePoly_sq_dvd_X_pow_twelve_sub_one`, `exampleExrePoly_not_isCoprime`,
  `exampleExrePoly_gcd_eq_self`, `example_exre_isLCED`, `example_exre_no_cyclic_LCP`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Matrix Polynomial TauCeti
open scoped Matrix

namespace Papers.arxiv_2408_05509

/-! ### Constacyclic reciprocal duality and `Proposition \ref{consta}` -/

section ConstacyclicLCED

private lemma coeff_mul_codewordToPoly_eq_dotProduct_rev {R : Type*} [CommSemiring R]
    {n : ℕ} [NeZero n] (c d : Fin n → R) :
    (codewordToPoly c * codewordToPoly d).coeff (n - 1) = c ⬝ᵥ (d ∘ Fin.rev) := by
  have hsucc : (n - 1).succ = n := Nat.succ_pred_eq_of_pos (NeZero.pos n)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (codewordToPoly c).coeff i * (codewordToPoly d).coeff j),
    hsucc, dotProduct, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [coeff_codewordToPoly, show n - 1 - (i : ℕ) = (Fin.rev i : ℕ) by rw [Fin.val_rev]; omega,
      coeff_codewordToPoly, Function.comp_apply]

variable {F : Type*} [Field F]

/-- Over a field `F` (`n ≠ 0`), the polynomial `X ^ n - C lam` generates the zero code `⊥`. -/
theorem cyclicCodeOfGenPoly_X_pow_sub_C {n : ℕ} [NeZero n] (lam : F) :
    cyclicCodeOfGenPoly (R := F) n (X ^ n - C lam) = ⊥ := by
  ext v; rw [mem_cyclicCodeOfGenPoly, Submodule.mem_bot]
  refine ⟨fun ⟨q, hq⟩ ↦ codewordToPoly_injective (by
    rw [map_zero]; by_contra hv0
    have hq0 : q ≠ 0 := fun h ↦ hv0 (by simpa [h] using hq)
    have hXn0 : (X ^ n - C lam : F[X]) ≠ 0 := (monic_X_pow_sub_C lam (NeZero.ne n)).ne_zero
    exact not_lt_of_ge (by
      rw [hq, natDegree_mul hXn0 hq0, natDegree_X_pow_sub_C]; exact Nat.le_add_right _ _)
      (natDegree_codewordToPoly_lt v)), fun h ↦ by simp [h]⟩

/-- Reciprocal Euclidean duality for constacyclic codes: if `g * h = X ^ n - C lam` (`n ≠ 0`),
then the Euclidean dual of `cyclicCodeOfGenPoly n g` is the coordinate-reversed image of
`cyclicCodeOfGenPoly n h`. -/
theorem euclideanDual_cyclicCodeOfGenPoly_of_mul_eq_X_pow_sub_C
    {n : ℕ} [NeZero n] {lam : F} {g h : F[X]} (hgh : g * h = X ^ n - C lam) :
    (cyclicCodeOfGenPoly n g).euclideanDual =
      (cyclicCodeOfGenPoly n h).map
        (LinearEquiv.funCongrLeft F F (Fin.revPerm (n := n)) :
          (Fin n → F) →ₗ[F] (Fin n → F)) := by
  have hpos : 0 < n := NeZero.pos n
  have hg_dvd : g ∣ X ^ n - C lam := ⟨h, hgh.symm⟩
  have hh_dvd : h ∣ X ^ n - C lam := ⟨g, by rw [← hgh, mul_comm]⟩
  have hXn0 : (X ^ n - C lam : F[X]) ≠ 0 := (monic_X_pow_sub_C lam (NeZero.ne n)).ne_zero
  let revMap : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
    LinearEquiv.funCongrLeft F F (Fin.revPerm (n := n))
  have hle : (cyclicCodeOfGenPoly n h).map (revMap : (Fin n → F) →ₗ[F] (Fin n → F)) ≤
      (cyclicCodeOfGenPoly n g).euclideanDual := by
    rintro y ⟨d, hd, rfl⟩; rw [Submodule.mem_euclideanDual]; intro c hc
    rw [show (revMap : (Fin n → F) →ₗ[F] (Fin n → F)) d = d ∘ Fin.rev from funext fun _ ↦ rfl,
      ← coeff_mul_codewordToPoly_eq_dotProduct_rev c d]
    obtain ⟨q, hq⟩ : (X ^ n - C lam) ∣ codewordToPoly c * codewordToPoly d :=
      hgh ▸ mul_dvd_mul (mem_cyclicCodeOfGenPoly.mp hc) (mem_cyclicCodeOfGenPoly.mp hd)
    rw [hq]; by_cases hq0 : q = 0
    · simp [hq0]
    · have hcd_ne : codewordToPoly c * codewordToPoly d ≠ 0 := hq ▸ mul_ne_zero hXn0 hq0
      have hbound : n + q.natDegree ≤ (n - 1) + (n - 1) := by
        calc n + q.natDegree = ((X ^ n - C lam) * q).natDegree := by
              rw [natDegree_mul hXn0 hq0, natDegree_X_pow_sub_C]
          _ = (codewordToPoly c).natDegree + (codewordToPoly d).natDegree := by
              rw [← hq, natDegree_mul (left_ne_zero_of_mul hcd_ne) (right_ne_zero_of_mul hcd_ne)]
          _ ≤ (n - 1) + (n - 1) := Nat.add_le_add
              (Nat.le_sub_one_of_lt (natDegree_codewordToPoly_lt c))
              (Nat.le_sub_one_of_lt (natDegree_codewordToPoly_lt d))
      rw [sub_mul, coeff_sub, coeff_X_pow_mul', coeff_C_mul]
      simp [show ¬ n ≤ n - 1 by omega,
        coeff_eq_zero_of_natDegree_lt (show q.natDegree < n - 1 by omega)]
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hmap_dim := (Submodule.equivMapOfInjective (revMap : (Fin n → F) →ₗ[F] (Fin n → F))
    revMap.injective (cyclicCodeOfGenPoly n h)).finrank_eq.symm
  have hsum_deg : g.natDegree + h.natDegree = n := by
    rw [← natDegree_mul (ne_zero_of_dvd_X_pow_sub_C hg_dvd) (ne_zero_of_dvd_X_pow_sub_C hh_dvd),
      hgh, natDegree_X_pow_sub_C]
  have hdual := Submodule.finrank_add_finrank_euclideanDual (cyclicCodeOfGenPoly n g)
  rw [finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg_dvd, Fintype.card_fin] at hdual
  rw [hmap_dim, finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hh_dvd]; omega

/-- If `g * h = X ^ n - C lam` with `IsCoprime g h`, then `cyclicCodeOfGenPoly n g` and
`cyclicCodeOfGenPoly n h` form an LCP of codes. -/
theorem isLCP_cyclicCodeOfGenPoly_of_mul_eq_X_pow_sub_C
    {n : ℕ} [NeZero n] {lam : F} {g h : F[X]}
    (hgh : g * h = X ^ n - C lam) (hcop : IsCoprime g h) :
    IsLCP (cyclicCodeOfGenPoly n g) (cyclicCodeOfGenPoly n h) := by
  have hg_dvd : g ∣ X ^ n - C lam := ⟨h, hgh.symm⟩
  have hh_dvd : h ∣ X ^ n - C lam := ⟨g, by rw [← hgh, mul_comm]⟩
  rw [isLCP_iff_inf_eq_bot_and_finrank_add]
  refine ⟨eq_bot_iff.mpr fun v ⟨hv_g, hv_h⟩ ↦ ?_, ?_⟩
  · have hv : v ∈ cyclicCodeOfGenPoly n (X ^ n - C lam) := mem_cyclicCodeOfGenPoly.mpr
      (hgh ▸ hcop.mul_dvd (mem_cyclicCodeOfGenPoly.mp hv_g) (mem_cyclicCodeOfGenPoly.mp hv_h))
    rwa [cyclicCodeOfGenPoly_X_pow_sub_C] at hv
  · have hsum_deg : g.natDegree + h.natDegree = n := by
      rw [← natDegree_mul (ne_zero_of_dvd_X_pow_sub_C hg_dvd) (ne_zero_of_dvd_X_pow_sub_C hh_dvd),
        hgh, natDegree_X_pow_sub_C]
    rw [finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg_dvd,
      finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hh_dvd, Fintype.card_fin]; omega

/-- Coprime constacyclic LCED criterion: if `g ∣ X ^ n - C lam` and
`IsCoprime g ((X ^ n - C lam) / g)` (`n ≠ 0`), then `cyclicCodeOfGenPoly n g` is LCED. -/
theorem isLCED_cyclicCodeOfGenPoly_of_isCoprime
    {n : ℕ} [NeZero n] {lam : F} {g : F[X]}
    (hg : g ∣ X ^ n - C lam) (hcop : IsCoprime g ((X ^ n - C lam) / g)) :
    IsLCED (cyclicCodeOfGenPoly n g) := by
  have hgh := EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_C hg) hg
  rw [isLCED_def]
  refine ⟨cyclicCodeOfGenPoly n ((X ^ n - C lam) / g),
    isPermutationEquivalent_iff.mpr ⟨Fin.revPerm (n := n), ?_⟩,
    isLCP_cyclicCodeOfGenPoly_of_mul_eq_X_pow_sub_C hgh hcop⟩
  simpa only [Fin.revPerm_symm] using
    (euclideanDual_cyclicCodeOfGenPoly_of_mul_eq_X_pow_sub_C hgh).symm

/-- Monic-gcd constacyclic LCED criterion: over any field `F` with `n ≠ 0`, if
`g ∣ X ^ n - C lam` and the normalized polynomial `gcd g ((X ^ n - C lam) / g) = 1`, then
`cyclicCodeOfGenPoly n g` is LCED. -/
theorem isLCED_cyclicCodeOfGenPoly_of_gcd_eq_one [DecidableEq F]
    {n : ℕ} [NeZero n] {lam : F} {g : F[X]}
    (hg : g ∣ X ^ n - C lam) (hgcd : gcd g ((X ^ n - C lam) / g) = 1) :
    IsLCED (cyclicCodeOfGenPoly n g) :=
  isLCED_cyclicCodeOfGenPoly_of_isCoprime hg
    ((gcd_isUnit_iff g ((X ^ n - C lam) / g)).mp (hgcd ▸ isUnit_one))

/-- Explicit `c`-constacyclic LCED criterion (coprime form): for a unit `c : Fˣ`, if
`g ∣ X ^ n - C (c : F)` and `IsCoprime g ((X ^ n - C (c : F)) / g)` (`n ≠ 0`), then
`cyclicCodeOfGenPoly n g` is a `c`-constacyclic LCED code. -/
theorem isConstacyclicCode_and_isLCED_of_isCoprime
    {n : ℕ} [NeZero n] {c : Fˣ} {g : F[X]}
    (hg : g ∣ X ^ n - C (c : F)) (hcop : IsCoprime g ((X ^ n - C (c : F)) / g)) :
    IsConstacyclicCode c (cyclicCodeOfGenPoly n g) ∧ IsLCED (cyclicCodeOfGenPoly n g) :=
  ⟨isConstacyclicCode_cyclicCodeOfGenPoly hg, isLCED_cyclicCodeOfGenPoly_of_isCoprime hg hcop⟩

/-- Explicit `c`-constacyclic LCED criterion (normalized `gcd` form): for a unit `c : Fˣ`, if
`g ∣ X ^ n - C (c : F)` and `gcd g ((X ^ n - C (c : F)) / g) = 1`, then
`cyclicCodeOfGenPoly n g` is a `c`-constacyclic LCED code. -/
theorem isConstacyclicCode_and_isLCED_of_gcd_eq_one [DecidableEq F]
    {n : ℕ} [NeZero n] {c : Fˣ} {g : F[X]}
    (hg : g ∣ X ^ n - C (c : F)) (hgcd : gcd g ((X ^ n - C (c : F)) / g) = 1) :
    IsConstacyclicCode c (cyclicCodeOfGenPoly n g) ∧ IsLCED (cyclicCodeOfGenPoly n g) :=
  ⟨isConstacyclicCode_cyclicCodeOfGenPoly hg, isLCED_cyclicCodeOfGenPoly_of_gcd_eq_one hg hgcd⟩

private lemma polyToCodeword_modByMonic_mul_mem_of_isCyclicCode
    {n : ℕ} [NeZero n] {D : LinearCode F (Fin n)} (hD : IsCyclicCode D)
    {d : Fin n → F} (hd : d ∈ D) (f : F[X]) :
    polyToCodeword n ((f * codewordToPoly d) %ₘ (X ^ n - 1 : F[X])) ∈ D := by
  set M : F[X] := X ^ n - 1
  have hM : M.Monic := by simpa only [M, C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n)
  have hM_deg : M.degree = (n : WithBot ℕ) := by
    simpa only [M, C_1] using degree_X_pow_sub_C (NeZero.pos n) (1 : F)
  induction f using Polynomial.induction_on with
  | C a =>
    rw [← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic,
      (Polynomial.modByMonic_eq_self_iff hM).mpr (hM_deg.symm ▸ degree_codewordToPoly_lt d),
      map_smul, polyToCodeword_codewordToPoly]; exact D.smul_mem a hd
  | add f₁ f₂ ih₁ ih₂ =>
    rw [add_mul, Polynomial.add_modByMonic, map_add]; exact D.add_mem ih₁ ih₂
  | monomial k a ih =>
    set p : F[X] := C a * X ^ k * codewordToPoly d
    set v : Fin n → F := polyToCodeword n (p %ₘ M)
    have hv : codewordToPoly v = p %ₘ M :=
      codewordToPoly_polyToCodeword_of_degree_lt (hM_deg ▸ Polynomial.degree_modByMonic_lt _ hM)
    set cLast : F := v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
    have hXr : X * (p %ₘ M) = codewordToPoly (cyclicShift F n v) + C cLast * M := by
      rw [← hv, codewordToPoly_cyclicShift v]; ring
    have hdecomp : C a * X ^ (k + 1) * codewordToPoly d =
        codewordToPoly (cyclicShift F n v) + M * (C cLast + X * (p /ₘ M)) := by
      calc C a * X ^ (k + 1) * codewordToPoly d = X * (p %ₘ M + M * (p /ₘ M)) := by
            rw [Polynomial.modByMonic_add_div, pow_succ]; ring
        _ = codewordToPoly (cyclicShift F n v) + M * (C cLast + X * (p /ₘ M)) := by
            rw [mul_add, hXr]; ring
    rw [hdecomp, Polynomial.add_modByMonic,
      (Polynomial.modByMonic_eq_zero_iff_dvd hM).mpr (dvd_mul_right M _), add_zero,
      (Polynomial.modByMonic_eq_self_iff hM).mpr
        (hM_deg.symm ▸ degree_codewordToPoly_lt (cyclicShift F n v)),
      polyToCodeword_codewordToPoly]
    exact hD v ih

/-- Necessity of coprimality for cyclic LCPs (Carlet–Güneri–Özbudak–Özkaya–Solé, 2018):
if `g ∣ X ^ n - 1` (`n ≠ 0`) and `cyclicCodeOfGenPoly n g` forms an LCP with a cyclic code `D`,
then `g` and `(X ^ n - 1) / g` are coprime. -/
theorem isCoprime_of_isLCP_cyclicCodeOfGenPoly_of_isCyclicCode
    {n : ℕ} [NeZero n] {g : F[X]} (hg : g ∣ X ^ n - 1)
    {D : LinearCode F (Fin n)} (hD : IsCyclicCode D)
    (hLCP : IsLCP (cyclicCodeOfGenPoly n g) D) :
    IsCoprime g ((X ^ n - 1) / g) := by
  classical
  set M : F[X] := X ^ n - 1
  have hM : M.Monic := by simpa only [M, C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n)
  have hM_deg : M.degree = (n : WithBot ℕ) := by
    simpa only [M, C_1] using degree_X_pow_sub_C (NeZero.pos n) (1 : F)
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  set h : F[X] := M / g; set p : F[X] := EuclideanDomain.gcd g h; set q : F[X] := g * (h / p)
  have hpg : p ∣ g := EuclideanDomain.gcd_dvd_left g h
  have hp0 : p ≠ 0 := fun hp ↦ hg0 (zero_dvd_iff.mp (hp ▸ hpg))
  have hpq : p * q = M := by
    calc p * q = g * (p * (h / p)) := by ring
      _ = M := by rw [EuclideanDomain.mul_div_cancel' hp0 (EuclideanDomain.gcd_dvd_right g h),
          EuclideanDomain.mul_div_cancel' hg0 hg]
  have hq0 : q ≠ 0 := fun hq ↦ hM.ne_zero (by rw [← hpq, hq, mul_zero])
  obtain ⟨hinf, hsup⟩ := isLCP_iff_inf_sup.mp hLCP
  obtain ⟨c, hc, d, hd, hcd⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top :
    polyToCodeword n (1 : F[X]) ∈ cyclicCodeOfGenPoly n g ⊔ D)
  have hab : codewordToPoly c + codewordToPoly d = 1 := by
    rw [← map_add, hcd, codewordToPoly_polyToCodeword_of_degree_lt
      ((Polynomial.degree_one (R := F)).symm ▸ WithBot.coe_lt_coe.mpr (NeZero.pos n))]
  set w : Fin n → F := polyToCodeword n ((q * codewordToPoly d) %ₘ M)
  have hw_poly : codewordToPoly w = (q * codewordToPoly d) %ₘ M :=
    codewordToPoly_polyToCodeword_of_degree_lt (hM_deg ▸ Polynomial.degree_modByMonic_lt _ hM)
  have hw0 : w = 0 := by
    have hwC : w ∈ cyclicCodeOfGenPoly n g := by
      rw [mem_cyclicCodeOfGenPoly, hw_poly,
        eq_sub_of_add_eq (Polynomial.modByMonic_add_div (q * codewordToPoly d) M)]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right g (h / p)) _) (dvd_mul_of_dvd_left hg _)
    have hw_inf : w ∈ cyclicCodeOfGenPoly n g ⊓ D :=
      ⟨hwC, polyToCodeword_modByMonic_mul_mem_of_isCyclicCode hD hd q⟩
    rwa [hinf, Submodule.mem_bot] at hw_inf
  obtain ⟨t, ht⟩ := (Polynomial.modByMonic_eq_zero_iff_dvd hM).mp (by rw [← hw_poly, hw0, map_zero])
  have hpb : p ∣ codewordToPoly d := ⟨t, mul_left_cancel₀ hq0 (by rw [ht, ← hpq]; ring)⟩
  obtain ⟨u, hu⟩ := isUnit_iff_dvd_one.mpr
    (hab ▸ dvd_add (dvd_trans hpg (mem_cyclicCodeOfGenPoly.mp hc)) hpb)
  refine ⟨(u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdA g h,
    (u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdB g h, ?_⟩
  have hgcd_u : g * EuclideanDomain.gcdA g h + h * EuclideanDomain.gcdB g h = (u : F[X]) := by
    rw [← EuclideanDomain.gcd_eq_gcd_ab]; exact hu.symm
  calc (u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdA g h * g +
        (u⁻¹ : F[X]ˣ) * EuclideanDomain.gcdB g h * h
      = (u⁻¹ : F[X]ˣ) * (g * EuclideanDomain.gcdA g h + h * EuclideanDomain.gcdB g h) := by ring
    _ = 1 := by rw [hgcd_u]; exact_mod_cast Units.inv_mul u

end ConstacyclicLCED

/-! ### Block matrices `U`, `L`, and `G` for cyclic `[3r, 2r]`-codes -/

section CyclicBlockMatrices

/-- The `r × r` upper-triangular Toeplitz block `U` built from `g_0, …, g_{r-1}`. -/
def cyclicUpperBlock {R : Type*} [Semiring R] (r : ℕ) (g : R[X]) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦ if (i : ℕ) ≤ j then g.coeff ((j : ℕ) - i) else 0

/-- Entry evaluation of `cyclicUpperBlock`. -/
@[simp]
theorem cyclicUpperBlock_apply {R : Type*} [Semiring R] (r : ℕ) (g : R[X]) (i j : Fin r) :
    cyclicUpperBlock r g i j = if (i : ℕ) ≤ j then g.coeff ((j : ℕ) - i) else 0 := by rfl

/-- The `r × r` lower-triangular Toeplitz block `L` built from `g_1, …, g_r`. -/
def cyclicLowerBlock {R : Type*} [Semiring R] (r : ℕ) (g : R[X]) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦ if (j : ℕ) ≤ i then g.coeff (r + (j : ℕ) - i) else 0

/-- Entry evaluation of `cyclicLowerBlock`. -/
@[simp]
theorem cyclicLowerBlock_apply {R : Type*} [Semiring R] (r : ℕ) (g : R[X]) (i j : Fin r) :
    cyclicLowerBlock r g i j = if (j : ℕ) ≤ i then g.coeff (r + (j : ℕ) - i) else 0 := by rfl

/-- The `2r × 3r` block generator matrix `[[U, L, 0], [0, U, L]]`. -/
def cyclicBlockGenMatrix {R : Type*} [Semiring R] (r : ℕ) (g : R[X]) :
    Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r ⊕ Fin r) R :=
  Matrix.fromBlocks (cyclicUpperBlock r g) (Matrix.fromCols (cyclicLowerBlock r g) 0)
    0 (Matrix.fromCols (cyclicUpperBlock r g) (cyclicLowerBlock r g))

/-- Equivalence splitting `Fin (2 * r)` into `Fin r ⊕ Fin r`. -/
def finTwoMulEquiv (r : ℕ) : Fin (2 * r) ≃ Fin r ⊕ Fin r :=
  (finCongr (Nat.two_mul r)).trans finSumFinEquiv.symm

/-- Equivalence splitting `Fin (3 * r)` into `Fin r ⊕ Fin r ⊕ Fin r`. -/
def finThreeMulEquiv (r : ℕ) : Fin (3 * r) ≃ Fin r ⊕ Fin r ⊕ Fin r :=
  (finCongr (by omega : 3 * r = r + (r + r))).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))

/-- The block generator matrix `cyclicBlockGenMatrix r g` reindexed onto
`Fin (2 * r) × Fin (3 * r)`. -/
def cyclicBlockGenMatrixFin {R : Type*} [Semiring R] (r : ℕ) (g : R[X]) :
    Matrix (Fin (2 * r)) (Fin (3 * r)) R :=
  (cyclicBlockGenMatrix r g).submatrix (finTwoMulEquiv r) (finThreeMulEquiv r)

/-- For any polynomial `g` of degree at most `r`, row `s` of `cyclicBlockGenMatrixFin r g`
contains the first `3 * r` coefficients of `X ^ s * g`. -/
theorem cyclicBlockGenMatrixFin_apply {R : Type*} [Semiring R] {r : ℕ} {g : R[X]}
    (hdeg : g.natDegree ≤ r) (s : Fin (2 * r)) (t : Fin (3 * r)) :
    cyclicBlockGenMatrixFin r g s t = (X ^ (s : ℕ) * g).coeff (t : ℕ) := by
  obtain ⟨s', rfl⟩ := (finTwoMulEquiv r).symm.surjective s
  obtain ⟨t', rfl⟩ := (finThreeMulEquiv r).symm.surjective t
  rw [Polynomial.coeff_X_pow_mul']
  change cyclicBlockGenMatrix r g (finTwoMulEquiv r ((finTwoMulEquiv r).symm s'))
      (finThreeMulEquiv r ((finThreeMulEquiv r).symm t')) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rcases s' with i | i <;> rcases t' with j | (j | j) <;>
    simp only [cyclicBlockGenMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Matrix.zero_apply, cyclicUpperBlock_apply, cyclicLowerBlock_apply,
      finTwoMulEquiv, finThreeMulEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.refl_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
  · simp only [show (i : ℕ) ≤ r + j by omega, ↓reduceIte]
    split_ifs <;> first | rfl | exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · simp only [show (i : ℕ) ≤ r + (r + j) by omega, ↓reduceIte]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · simp [show ¬ r + (i : ℕ) ≤ j by omega]
  · by_cases hij : (i : ℕ) ≤ j
    · simp only [hij, show r + (i : ℕ) ≤ r + j by omega, ↓reduceIte]; congr 1; omega
    · simp [hij, show ¬ r + (i : ℕ) ≤ r + j by omega]
  · simp only [show r + (i : ℕ) ≤ r + (r + j) by omega, ↓reduceIte]
    split_ifs
    · congr 1; omega
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- The upper-triangular Toeplitz block `cyclicUpperBlock r g` has determinant `(g.coeff 0) ^ r`.
-/
theorem det_cyclicUpperBlock {R : Type*} [CommRing R] (r : ℕ) (g : R[X]) :
    (cyclicUpperBlock r g).det = (g.coeff 0) ^ r := by
  have htri : (cyclicUpperBlock r g).IsUpperTriangular := fun i j hij ↦ by
    have hlt : (j : ℕ) < i := hij
    rw [cyclicUpperBlock_apply, ite_eq_right_iff]; intro h; omega
  rw [Matrix.det_of_isUpperTriangular htri]; simp

/-- The lower-triangular Toeplitz block `cyclicLowerBlock r g` has determinant `(g.coeff r) ^ r`.
-/
theorem det_cyclicLowerBlock {R : Type*} [CommRing R] (r : ℕ) (g : R[X]) :
    (cyclicLowerBlock r g).det = (g.coeff r) ^ r := by
  have htri : (cyclicLowerBlock r g).IsLowerTriangular := fun i j hij ↦ by
    have hlt : (i : ℕ) < j := hij
    rw [cyclicLowerBlock_apply, ite_eq_right_iff]; intro h; omega
  rw [Matrix.det_of_isLowerTriangular _ htri]; simp

/-- The `2r` rows of `cyclicBlockGenMatrixFin r g` are linearly independent whenever `g ≠ 0` has
degree `r`. -/
theorem linearIndependent_row_cyclicBlockGenMatrixFin {F : Type*} [Field F]
    {r : ℕ} {g : F[X]} (hg0 : g ≠ 0) (hdeg : g.natDegree = r) :
    LinearIndependent F (cyclicBlockGenMatrixFin r g).row := by
  rw [← Matrix.vecMul_injective_iff]; intro a b hab; dsimp only at hab
  suffices hzero : ∀ v : Fin (2 * r) → F, v ᵥ* cyclicBlockGenMatrixFin r g = 0 → v = 0 from
    sub_eq_zero.mp (hzero (a - b) (by rw [Matrix.sub_vecMul, hab, sub_self]))
  intro v hv; set q : F[X] := codewordToPoly v
  have hqg_code : polyToCodeword (3 * r) (q * g) = v ᵥ* cyclicBlockGenMatrixFin r g := by
    ext t; rw [polyToCodeword_apply, Matrix.vecMul, dotProduct]
    have hq_sum : q * g = ∑ s : Fin (2 * r), v s • (X ^ (s : ℕ) * g) := by
      change (∑ s : Fin (2 * r), Polynomial.monomial (s : ℕ) (v s)) * g = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul, mul_assoc]
    have hcoeff : (q * g).coeff (t : ℕ) =
        ∑ s : Fin (2 * r), (v s • (X ^ (s : ℕ) * g)).coeff (t : ℕ) := by
      rw [hq_sum]; simpa only [Polynomial.lcoeff_apply] using
        map_sum (Polynomial.lcoeff F (t : ℕ)) (fun s : Fin (2 * r) ↦ v s • (X ^ (s : ℕ) * g)) _
    rw [hcoeff]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, cyclicBlockGenMatrixFin_apply hdeg.le]
  have hqg_deg : (q * g).degree < ((3 * r : ℕ) : WithBot ℕ) := by
    by_cases hq0 : q = 0
    · rw [hq0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have := (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr (degree_codewordToPoly_lt v)
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq0 hg0),
        Polynomial.natDegree_mul hq0 hg0, hdeg, Nat.cast_lt]; omega
  have hqg0 : q * g = 0 := by
    rw [← codewordToPoly_polyToCodeword_of_degree_lt hqg_deg, hqg_code, hv, map_zero]
  exact codewordToPoly_injective
    (((mul_eq_zero.mp hqg0).resolve_right hg0).trans (map_zero _).symm)

/-- For `r ≥ 1`, if `g` has degree `r` and divides `X ^ (3 * r) - 1`, then
`cyclicBlockGenMatrixFin r g` is a generator matrix of `cyclicCodeOfGenPoly (3 * r) g`. -/
theorem isGeneratorMatrix_cyclicBlockGenMatrixFin {F : Type*} [Field F]
    {r : ℕ} (hr : 1 ≤ r) {g : F[X]} (hdeg : g.natDegree = r) (hg : g ∣ X ^ (3 * r) - 1) :
    (cyclicCodeOfGenPoly (3 * r) g).IsGeneratorMatrix (cyclicBlockGenMatrixFin r g) := by
  have : NeZero (3 * r) := ⟨by omega⟩
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg
  rw [LinearCode.isGeneratorMatrix_def]
  have hle : (cyclicBlockGenMatrixFin r g).generatedBy ≤ cyclicCodeOfGenPoly (3 * r) g := by
    rw [Matrix.generatedBy_le_iff]; intro s
    rw [show (cyclicBlockGenMatrixFin r g).row s = polyToCodeword (3 * r) (X ^ (s : ℕ) * g) from
      funext fun t ↦ cyclicBlockGenMatrixFin_apply hdeg.le s t]
    have hX0 : (X ^ (s : ℕ) : F[X]) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
    exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt (by
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hX0 hg0), Polynomial.natDegree_mul hX0 hg0,
        Polynomial.natDegree_X_pow, hdeg, Nat.cast_lt]; omega) (dvd_mul_left g _)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hcard := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy (cyclicBlockGenMatrixFin r g))
    (linearIndependent_row_cyclicBlockGenMatrixFin hg0 hdeg)
  rw [Fintype.card_fin] at hcard; rw [← hcard, finrank_cyclicCodeOfGenPoly hg, hdeg]; omega

end CyclicBlockMatrices

/-! ### Reciprocal criterion (`Lemma \ref{25t}`) and `Proposition \ref{reciprocal}` -/

section ReciprocalCriterion

private lemma coeff_reverse_eq_of_le {R : Type*} [Semiring R] {r : ℕ} {g : R[X]}
    (hdeg : g.natDegree = r) {k : ℕ} (hk : k ≤ r) : g.reverse.coeff k = g.coeff (r - k) := by
  rw [Polynomial.coeff_reverse, hdeg, revAt_le hk]

private lemma coeff_reverse_eq_zero_of_gt {R : Type*} [Semiring R] {r : ℕ} {g : R[X]}
    (hdeg : g.natDegree = r) {k : ℕ} (hk : r < k) : g.reverse.coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt
    ((Polynomial.reverse_natDegree_le g).trans_lt (hdeg ▸ hk))

private lemma coeff_mul_reverse_self_symm {R : Type*} [CommSemiring R] {r : ℕ} {g : R[X]}
    (hdeg : g.natDegree = r) {m : ℕ} (hm : m ≤ 2 * r) :
    (g * g.reverse).coeff (2 * r - m) = (g * g.reverse).coeff m := by
  have hrev : g.reverse = Polynomial.reflect r g := by rw [← hdeg]; rfl
  have href : Polynomial.reflect (2 * r) (g * g.reverse) = g * g.reverse := by
    rw [Nat.two_mul, Polynomial.reflect_mul _ _ hdeg.le (hdeg ▸ Polynomial.reverse_natDegree_le g),
      hrev, Polynomial.reflect_reflect, mul_comm]
  rw [← revAt_le hm, ← Polynomial.coeff_reflect, href]

private lemma cyclicUpperBlock_mul_lowerBlock_transpose_apply {R : Type*} [CommSemiring R]
    {r : ℕ} {g : R[X]} (hdeg : g.natDegree = r) (i j : Fin r) :
    (cyclicUpperBlock r g * (cyclicLowerBlock r g)ᵀ) i j =
      if (i : ℕ) ≤ j then (g * g.reverse).coeff ((j : ℕ) - i) else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cyclicUpperBlock_apply,
    cyclicLowerBlock_apply]
  split_ifs with hij
  · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ g.coeff a * g.reverse.coeff b)]
    rw [show ∑ k : Fin r, (if (i : ℕ) ≤ k then g.coeff ((k : ℕ) - i) else 0) *
          (if (k : ℕ) ≤ j then g.coeff (r + (k : ℕ) - j) else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ (i : ℕ) ≤ k ∧ (k : ℕ) ≤ j),
          g.coeff ((k : ℕ) - i) * g.coeff (r + (k : ℕ) - j) from by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ ↦ by
          by_cases h1 : (i : ℕ) ≤ k <;> by_cases h2 : (k : ℕ) ≤ j <;> simp [h1, h2]]
    refine Finset.sum_nbij (fun k : Fin r ↦ (k : ℕ) - i)
      (fun k hk ↦ Finset.mem_range.mpr (by simp at hk; omega))
      (fun k₁ hk₁ k₂ hk₂ heq ↦ Fin.ext (by simp at hk₁ hk₂; dsimp only at heq; omega))
      (fun s hs ↦ by
        rw [Finset.mem_coe, Finset.mem_range] at hs
        refine ⟨⟨(i : ℕ) + s, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun k hk ↦ by simp at hk; rw [coeff_reverse_eq_of_le hdeg (by omega)]; congr 2; omega)
  · exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases h1 : (i : ℕ) ≤ k
      · simp [h1, show ¬ (k : ℕ) ≤ j by omega]
      · simp [h1]

private lemma eval_one_sq_eq_coeff_mul_reverse_middle {F : Type*} [Field F] [CharP F 2]
    {r : ℕ} {g : F[X]} (hdeg : g.natDegree = r) :
    (g * g.reverse).coeff r = (g.eval 1) ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [show g.eval 1 = ∑ k ∈ Finset.range (r + 1), g.coeff k by
        rw [Polynomial.eval_eq_sum_range, hdeg]; simp,
    sum_pow_char, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ g.coeff a * g.reverse.coeff b)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_reverse_eq_of_le hdeg (Nat.sub_le r k), Nat.sub_sub_self hkr, sq]

/-- Over a field `F` of characteristic `2`, for any monic polynomial `g` of degree `r`,
`U * Lᵀ + L * Uᵀ = 0` if and only if
`g * g.reverse = C (g.coeff 0) + C ((g.eval 1) ^ 2) * X ^ r + C (g.coeff 0) * X ^ (2 * r)`. -/
theorem cyclicUpper_mul_lower_transpose_add_eq_zero_iff
    {F : Type*} [Field F] [CharP F 2] {r : ℕ} {g : F[X]}
    (hmon : g.Monic) (hdeg : g.natDegree = r) :
    cyclicUpperBlock r g * (cyclicLowerBlock r g)ᵀ +
        cyclicLowerBlock r g * (cyclicUpperBlock r g)ᵀ = 0 ↔
      g * g.reverse =
        C (g.coeff 0) + C ((g.eval 1) ^ 2) * X ^ r + C (g.coeff 0) * X ^ (2 * r) := by
  have htr : cyclicLowerBlock r g * (cyclicUpperBlock r g)ᵀ =
      (cyclicUpperBlock r g * (cyclicLowerBlock r g)ᵀ)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hentry : ∀ i j : Fin r,
      (cyclicUpperBlock r g * (cyclicLowerBlock r g)ᵀ +
        cyclicLowerBlock r g * (cyclicUpperBlock r g)ᵀ) i j =
      if (i : ℕ) < j then (g * g.reverse).coeff ((j : ℕ) - i)
      else if (j : ℕ) < i then (g * g.reverse).coeff ((i : ℕ) - j) else 0 := fun i j ↦ by
    rw [Matrix.add_apply, htr, Matrix.transpose_apply,
      cyclicUpperBlock_mul_lowerBlock_transpose_apply hdeg i j,
      cyclicUpperBlock_mul_lowerBlock_transpose_apply hdeg j i]
    rcases lt_trichotomy (i : ℕ) j with hij | hij | hji
    · simp [hij, hij.le, Nat.not_le.mpr hij]
    · simp only [hij, le_refl, lt_self_iff_false, ↓reduceIte]
      exact CharTwo.add_self_eq_zero ((g * g.reverse).coeff ((j : ℕ) - j))
    · simp [hji, hji.le, Nat.not_le.mpr hji, Nat.not_lt.mpr hji.le]
  have hmat_iff : cyclicUpperBlock r g * (cyclicLowerBlock r g)ᵀ +
        cyclicLowerBlock r g * (cyclicUpperBlock r g)ᵀ = 0 ↔
      ∀ d : ℕ, 1 ≤ d → d < r → (g * g.reverse).coeff d = 0 := by
    refine ⟨fun h0 d hd1 hdr ↦ ?_, fun hd ↦ ?_⟩
    · have h := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨d, hdr⟩
      rw [hentry, Matrix.zero_apply] at h; simpa [show (0 : ℕ) < d by omega] using h
    · ext i j; rw [hentry, Matrix.zero_apply]
      split_ifs <;> first | rfl | exact hd _ (by omega) (by omega)
  rw [hmat_iff]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hg1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg; subst hg1
    refine ⟨fun _ ↦ ?_, fun _ d _ hdr ↦ by omega⟩
    have htwo : (1 : F[X]) + 1 = 0 := by
      rw [← C_1, ← map_add, CharTwo.add_self_eq_zero (1 : F), map_zero]
    have hrev1 : (1 : F[X]).reverse = 1 := by rw [← C_1, Polynomial.reverse_C, C_1]
    simp only [hrev1, mul_one, AddMonoidAlgebra.coeff_one_zero, Polynomial.eval_one, one_pow, C_1,
      pow_zero, Nat.mul_zero]; rw [add_assoc, htwo, add_zero]
  · have hc0 : (g * g.reverse).coeff 0 = g.coeff 0 := by
      rw [Polynomial.mul_coeff_zero, coeff_reverse_eq_of_le hdeg (Nat.zero_le r), Nat.sub_zero,
        show g.coeff r = 1 from hdeg ▸ hmon.leadingCoeff, mul_one]
    have hc2r : (g * g.reverse).coeff (2 * r) = g.coeff 0 := by
      simpa only [Nat.sub_zero, hc0] using coeff_mul_reverse_self_symm hdeg (Nat.zero_le (2 * r))
    have hcr := eval_one_sq_eq_coeff_mul_reverse_middle hdeg
    have hgt : ∀ m : ℕ, 2 * r < m → (g * g.reverse).coeff m = 0 := fun m hm ↦
      Polynomial.coeff_eq_zero_of_natDegree_lt (calc
        (g * g.reverse).natDegree ≤ g.natDegree + g.reverse.natDegree := Polynomial.natDegree_mul_le
        _ ≤ r + r := Nat.add_le_add hdeg.le (hdeg ▸ Polynomial.reverse_natDegree_le g)
        _ < m := by omega)
    set rhs : F[X] := C (g.coeff 0) + C ((g.eval 1) ^ 2) * X ^ r + C (g.coeff 0) * X ^ (2 * r)
    have hrhs : ∀ m : ℕ, rhs.coeff m =
        (if m = 0 then g.coeff 0 else 0) + (if m = r then (g.eval 1) ^ 2 else 0) +
        (if m = 2 * r then g.coeff 0 else 0) := fun m ↦ by
      simp only [rhs, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]
    refine ⟨fun hmid ↦ ?_, fun heq d hd1 hdr ↦ ?_⟩
    · ext m
      rw [hrhs]
      by_cases hm0 : m = 0
      · rw [hm0]; simp [hc0, show (0 : ℕ) ≠ r by omega, show (0 : ℕ) ≠ 2 * r by omega]
      · by_cases hmr : m = r
        · rw [hmr]; simp [hcr, show r ≠ 0 by omega, show r ≠ 2 * r by omega]
        · by_cases hm2r : m = 2 * r
          · rw [hm2r]; simp [hc2r, show 2 * r ≠ 0 by omega, show 2 * r ≠ r by omega]
          · simp only [hm0, hmr, hm2r, ↓reduceIte, add_zero]
            by_cases hlt : m < r
            · exact hmid m (by omega) hlt
            · by_cases hlt2 : m < 2 * r
              · rw [← Nat.sub_sub_self hlt2.le, coeff_mul_reverse_self_symm hdeg (by omega)]
                exact hmid (2 * r - m) (by omega) (by omega)
              · exact hgt m (by omega)
    · have h := congrArg (fun p : F[X] ↦ p.coeff d) heq
      rw [hrhs] at h
      simpa [show d ≠ 0 by omega, show d ≠ r by omega, show d ≠ 2 * r by omega] using h

/-- Permutation on `Fin r ⊕ Fin r ⊕ Fin r` swapping the first and third `r`-blocks. -/
def swapOuterBlocksPerm (r : ℕ) : Equiv.Perm (Fin r ⊕ Fin r ⊕ Fin r) where
  toFun
    | Sum.inl x => Sum.inr (Sum.inr x)
    | Sum.inr (Sum.inl x) => Sum.inr (Sum.inl x)
    | Sum.inr (Sum.inr x) => Sum.inl x
  invFun
    | Sum.inl x => Sum.inr (Sum.inr x)
    | Sum.inr (Sum.inl x) => Sum.inr (Sum.inl x)
    | Sum.inr (Sum.inr x) => Sum.inl x
  left_inv := by rintro (x | (x | x)) <;> rfl
  right_inv := by rintro (x | (x | x)) <;> rfl

/-- Block product formula for `G * P * Gᵀ` under `swapOuterBlocksPerm r`. -/
theorem cyclicBlockGenMatrix_mul_swapOuterBlocksPerm_mul_transpose
    {R : Type*} [CommRing R] (r : ℕ) (g : R[X]) :
    cyclicBlockGenMatrix r g *
        Matrix.permMatrixHom (R := R) (swapOuterBlocksPerm r) *
        (cyclicBlockGenMatrix r g)ᵀ =
      Matrix.fromBlocks
        (cyclicLowerBlock r g * (cyclicLowerBlock r g)ᵀ)
        (cyclicUpperBlock r g * (cyclicLowerBlock r g)ᵀ +
          cyclicLowerBlock r g * (cyclicUpperBlock r g)ᵀ)
        (cyclicUpperBlock r g * (cyclicLowerBlock r g)ᵀ +
          cyclicLowerBlock r g * (cyclicUpperBlock r g)ᵀ)
        (cyclicUpperBlock r g * (cyclicUpperBlock r g)ᵀ) := by
  rw [mul_permMatrixHom_eq_submatrix]
  ext (i | i) (j | j) <;>
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply,
      Fintype.sum_sum_type, swapOuterBlocksPerm, Equiv.coe_fn_mk, cyclicBlockGenMatrix,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      Matrix.add_apply]
  · rw [add_comm]
  · rw [add_comm]

/-- Over a field `F` of characteristic `2`, if `g` is a monic polynomial of degree `r` dividing
`X ^ (3 * r) - 1` and satisfying
`g * g.reverse = C (g.coeff 0) + C ((g.eval 1) ^ 2) * X ^ r + C (g.coeff 0) * X ^ (2 * r)`,
then the cyclic `[3r, 2r]`-code `cyclicCodeOfGenPoly (3 * r) g` is LCED. -/
theorem isLCED_cyclicCodeOfGenPoly_three_mul
    {F : Type*} [Field F] [CharP F 2] {r : ℕ} {g : F[X]}
    (hmon : g.Monic) (hdeg : g.natDegree = r) (hg : g ∣ X ^ (3 * r) - 1)
    (hrec : g * g.reverse =
      C (g.coeff 0) + C ((g.eval 1) ^ 2) * X ^ r + C (g.coeff 0) * X ^ (2 * r)) :
    IsLCED (cyclicCodeOfGenPoly (3 * r) g) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [show cyclicCodeOfGenPoly (3 * 0) g = ⊤ by
      ext v; simp [show v = 0 from funext fun i ↦ Fin.elim0 i]]
    exact isLCED_top
  · have : NeZero (3 * r) := ⟨by omega⟩
    have hUL0 := (cyclicUpper_mul_lower_transpose_add_eq_zero_iff hmon hdeg).mpr hrec
    have hdet : (cyclicBlockGenMatrix r g *
        Matrix.permMatrixHom (R := F) (swapOuterBlocksPerm r) *
        (cyclicBlockGenMatrix r g)ᵀ).det ≠ 0 := by
      rw [cyclicBlockGenMatrix_mul_swapOuterBlocksPerm_mul_transpose, hUL0,
        Matrix.det_fromBlocks_zero₂₁, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        Matrix.det_transpose, det_cyclicLowerBlock, det_cyclicUpperBlock,
        show g.coeff r = 1 from hdeg ▸ hmon.leadingCoeff, one_pow, one_mul, one_mul]
      have hg0 : g.coeff 0 ≠ 0 := by
        simpa only [Polynomial.coeff_zero_eq_eval_zero] using
          eval_zero_ne_zero_of_dvd_X_pow_sub_one hg
      exact mul_ne_zero (pow_ne_zero r hg0) (pow_ne_zero r hg0)
    have hGfin_lced : IsLCEDMatrix (cyclicBlockGenMatrixFin r g) :=
      (isLCEDMatrix_submatrix_equiv_iff (cyclicBlockGenMatrix r g)
        (finTwoMulEquiv r) (finThreeMulEquiv r)).mpr
        (isLCEDMatrix_iff_det_ne_zero.mpr ⟨swapOuterBlocksPerm r, hdet⟩)
    exact (isLCED_iff_exists_perm_isUnit_mul_transpose
      (isGeneratorMatrix_cyclicBlockGenMatrixFin hr hdeg hg)
      (linearIndependent_row_cyclicBlockGenMatrixFin
        (ne_zero_of_dvd_X_pow_sub_one hg) hdeg)).mpr hGfin_lced

end ReciprocalCriterion

/-! ### Counterexample to the converse of `Proposition \ref{consta}` (`Example \ref{exre}`) -/

section ExampleExre

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The binary polynomial `X ^ 4 + X ^ 2 + 1` over `ZMod 2`. -/
def exampleExrePoly : (ZMod 2)[X] :=
  X ^ 4 + X ^ 2 + 1

private lemma exampleExrePoly_sq : exampleExrePoly ^ 2 = X ^ 8 + X ^ 4 + 1 := by
  have hdiff : exampleExrePoly ^ 2 - (X ^ 8 + X ^ 4 + 1) = 2 * (X ^ 6 + X ^ 4 + X ^ 2) := by
    simp only [exampleExrePoly]; ring
  rw [CharTwo.two_eq_zero (R := (ZMod 2)[X]), zero_mul] at hdiff; exact sub_eq_zero.mp hdiff

private lemma exampleExrePoly_natDegree : exampleExrePoly.natDegree = 4 := by
  have h1 : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree < (X ^ 4 : (ZMod 2)[X]).natDegree :=
    (Polynomial.natDegree_add_le _ _).trans_lt (by simp)
  rw [show exampleExrePoly = X ^ 4 + (X ^ 2 + 1) by simp only [exampleExrePoly, add_assoc],
    Polynomial.natDegree_add_eq_left_of_natDegree_lt h1]; simp

private lemma exampleExrePoly_monic : exampleExrePoly.Monic := by
  have hlt : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree < 4 :=
    (Polynomial.natDegree_add_le _ _).trans_lt (by simp)
  rw [show exampleExrePoly = X ^ 4 + (X ^ 2 + 1) by simp only [exampleExrePoly, add_assoc]]
  exact (Polynomial.monic_X_pow 4).add_of_left
    ((Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)).trans_eq (by simp))

private lemma exampleExrePoly_reverse : exampleExrePoly.reverse = exampleExrePoly := by
  have hcoeff : ∀ k : ℕ, exampleExrePoly.coeff k = if k = 4 ∨ k = 2 ∨ k = 0 then 1 else 0 := by
    intro k
    simp only [exampleExrePoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases h4 : k = 4 <;> by_cases h2 : k = 2 <;> by_cases h0 : k = 0 <;> simp_all
  ext k; by_cases hk : k ≤ 4
  · rw [coeff_reverse_eq_of_le exampleExrePoly_natDegree hk, hcoeff, hcoeff]
    simp [show (4 - k = 4 ∨ 4 - k = 2 ∨ 4 - k = 0) ↔ (k = 4 ∨ k = 2 ∨ k = 0) by omega]
  · rw [coeff_reverse_eq_zero_of_gt exampleExrePoly_natDegree (Nat.lt_of_not_ge hk), hcoeff]
    simp [show ¬ (k = 4 ∨ k = 2 ∨ k = 0) by omega]

/-- Squared divisibility of `X ^ 4 + X ^ 2 + 1` in `X ^ 12 - 1` over `ZMod 2`. -/
theorem exampleExrePoly_sq_dvd_X_pow_twelve_sub_one : exampleExrePoly ^ 2 ∣ X ^ 12 - 1 :=
  ⟨X ^ 4 - 1, by rw [exampleExrePoly_sq]; ring⟩

/-- Divisibility of `X ^ 4 + X ^ 2 + 1` in `X ^ 12 - 1` over `ZMod 2`. -/
theorem exampleExrePoly_dvd_X_pow_twelve_sub_one : exampleExrePoly ∣ X ^ 12 - 1 :=
  dvd_trans (dvd_pow_self exampleExrePoly (by decide : 2 ≠ 0))
    exampleExrePoly_sq_dvd_X_pow_twelve_sub_one

private lemma exampleExrePoly_quotient :
    (X ^ 12 - 1) / exampleExrePoly = exampleExrePoly * (X ^ 4 - 1) := by
  have hg0 := ne_zero_of_dvd_X_pow_sub_one exampleExrePoly_dvd_X_pow_twelve_sub_one
  rw [show X ^ 12 - 1 = exampleExrePoly * (exampleExrePoly * (X ^ 4 - 1)) by
    rw [← mul_assoc, ← sq, exampleExrePoly_sq]; ring, mul_div_cancel_left₀ _ hg0]

/-- Non-coprimality of `X ^ 4 + X ^ 2 + 1` and `(X ^ 12 - 1) / (X ^ 4 + X ^ 2 + 1)` over `ZMod 2`.
-/
theorem exampleExrePoly_not_isCoprime :
    ¬ IsCoprime exampleExrePoly ((X ^ 12 - 1) / exampleExrePoly) := by
  intro ⟨a, b, hab⟩; rw [exampleExrePoly_quotient] at hab
  have hunit : IsUnit exampleExrePoly := isUnit_iff_dvd_one.mpr
    ⟨a + b * (X ^ 4 - 1), by
      calc (1 : (ZMod 2)[X]) = a * exampleExrePoly + b * (exampleExrePoly * (X ^ 4 - 1)) := hab.symm
        _ = exampleExrePoly * (a + b * (X ^ 4 - 1)) := by ring⟩
  have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hdeg4 := exampleExrePoly_natDegree; omega

/-- Greatest common divisor identity over `ZMod 2`:
`gcd (X ^ 4 + X ^ 2 + 1) ((X ^ 12 - 1) / (X ^ 4 + X ^ 2 + 1)) = X ^ 4 + X ^ 2 + 1`. -/
theorem exampleExrePoly_gcd_eq_self :
    gcd exampleExrePoly ((X ^ 12 - 1) / exampleExrePoly) = exampleExrePoly := by
  have hdvd : gcd exampleExrePoly ((X ^ 12 - 1) / exampleExrePoly) ∣ exampleExrePoly :=
    gcd_dvd_left _ _
  have hdvd' : exampleExrePoly ∣ gcd exampleExrePoly ((X ^ 12 - 1) / exampleExrePoly) :=
    dvd_gcd dvd_rfl (exampleExrePoly_quotient ▸ dvd_mul_right _ _)
  obtain ⟨u, hu⟩ := dvd_dvd_iff_associated.mp ⟨hdvd, hdvd'⟩
  obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hc1 : c = 1 := by
    fin_cases c
    · exact absurd rfl hc.1.ne_zero
    · rfl
  simpa only [← hc.2, hc1, map_one, mul_one] using hu

/-- The binary `[12, 8]` cyclic code generated by `X ^ 4 + X ^ 2 + 1` is LCED via the reciprocal
criterion. -/
theorem example_exre_isLCED : IsLCED (cyclicCodeOfGenPoly 12 exampleExrePoly) := by
  have hrec : exampleExrePoly * exampleExrePoly.reverse =
      C (exampleExrePoly.coeff 0) + C ((exampleExrePoly.eval 1) ^ 2) * X ^ 4 +
        C (exampleExrePoly.coeff 0) * X ^ (2 * 4) := by
    have heval : exampleExrePoly.eval 1 = 1 := by
      simp only [exampleExrePoly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one]; decide
    rw [exampleExrePoly_reverse, ← sq, exampleExrePoly_sq,
      show exampleExrePoly.coeff 0 = 1 by simp [exampleExrePoly], heval, one_pow, C_1, one_mul,
      one_mul]; ring
  exact isLCED_cyclicCodeOfGenPoly_three_mul (r := 4) exampleExrePoly_monic
    exampleExrePoly_natDegree exampleExrePoly_dvd_X_pow_twelve_sub_one hrec

/-- No binary cyclic code `D` of length `12` forms an LCP with
`cyclicCodeOfGenPoly 12 (X ^ 4 + X ^ 2 + 1)`. -/
theorem example_exre_no_cyclic_LCP (D : LinearCode (ZMod 2) (Fin 12)) (hD : IsCyclicCode D) :
    ¬ IsLCP (cyclicCodeOfGenPoly 12 exampleExrePoly) D :=
  fun hLCP ↦ exampleExrePoly_not_isCoprime
    (isCoprime_of_isLCP_cyclicCodeOfGenPoly_of_isCyclicCode
      exampleExrePoly_dvd_X_pow_twelve_sub_one hD hLCP)

end ExampleExre

end Papers.arxiv_2408_05509
