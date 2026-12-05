module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, Bibekananda Maji, "A
   number field analogue of Ramanujan's identity for ζ(2m + 1)", arXiv:2407.03660,
   https://arxiv.org/abs/2407.03660, DOI: https://doi.org/10.1016/j.jmaa.2025.129538. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03660.DedekindZetaTools
public import Papers.arxiv_2407_03660.SteenSeries
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import PaperLib.NumberTheory.Multiquadratic.Signature
import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.IntegralSqrt

/-!
# Quadratic Number Field Discriminants, Zeta Leading Coefficients, and Bessel Series Bounds

This module formalizes under standard Lean axioms the algebraic and analytic specializations to
real and imaginary quadratic number fields required for the quadratic Dedekind-zeta identities:

1. **General degree-`2` invariants**: archimedean places `(r₁, r₂) = (2, 0)` (real quadratic)
   and `(r₁, r₂) = (0, 1)` (imaginary quadratic), discriminant signs, and `C_K = ζ_K'(0)` vs
   `C_K = ζ_K(0)`.
2. **Canonical concrete quadratic fields `ℚ(√m)` and `ℚ(√(-m))`**: realized on
   `QuadraticAlgebra ℚ (m : ℚ) 0` (`1 < m` squarefree) and `QuadraticAlgebra ℚ (-(m : ℚ)) 0`
   (`1 ≤ m` squarefree), with degree `2`, `IsTotallyReal` / `IsTotallyComplex` signatures, exact
   fundamental-discriminant formulas `|D_K| = m` vs `4m`, witnesses `ℚ(√2)` and `ℚ(i)`, and
   `1 mod 4` discriminant fields `ℚ(√5)` and `ℚ(√(-3))`.
3. **Modified Bessel `K_0` series bounds and rescaling**: real-axis evaluation of
   `dedekindSteenSeries K (ℓ : ℂ) Complex.I`, strict inequality when `|D_K| < 4m`, and upper
   half-plane `z / 4` rescaling when `|D_K| = m`.

## Main declarations

* `nrRealPlaces_eq_two_of_isTotallyReal`, `nrComplexPlaces_eq_zero_of_isTotallyReal`,
  `zetaZeroLeadCoeff_eq_deriv_of_isTotallyReal_of_finrank_eq_two`: real quadratic invariants.
* `nrRealPlaces_eq_zero_of_isTotallyComplex`,
  `nrComplexPlaces_eq_one_of_isTotallyComplex_of_finrank_eq_two`,
  `zetaZeroLeadCoeff_eq_eval_zero_of_isTotallyComplex_of_finrank_eq_two`: imaginary quadratic
  invariants.
* `finrank_quadraticAlgebra`, `isTotallyReal_quadraticAlgebra_of_pos`,
  `isTotallyComplex_quadraticAlgebra_of_neg`, `discr_quadraticAlgebra_of_intCast`,
  `natAbs_discr_quadraticAlgebra_natCast`,
  `natAbs_discr_quadraticAlgebra_natCast_of_mod_four_eq_one`,
  `natAbs_discr_quadraticAlgebra_natCast_of_mod_four_eq_two_or_three`,
  `natAbs_discr_quadraticAlgebra_five_ne_four_mul`,
  `natAbs_discr_quadraticAlgebra_neg_natCast`,
  `natAbs_discr_quadraticAlgebra_neg_natCast_of_mod_four_eq_three`,
  `natAbs_discr_quadraticAlgebra_neg_natCast_of_mod_four_eq_one_or_two`,
  `natAbs_discr_quadraticAlgebra_neg_three_ne_four_mul`:
  canonical quadratic fields and discriminants.
* `dedekindSteenSeries_I_of_finrank_eq_two`,
  `tsum_besselK_zero_lt_of_natAbs_discr_lt_four_mul`,
  `dedekindSteenSeries_div_four_of_finrank_eq_two_of_discr_eq`: real-axis `K_0` series, strict
  discriminant comparison, and `z / 4` scaling.

## Source correspondence

* `main.tex` (`arXiv:2407.03660`): Corollaries 2.4
  (`\label{k>0 and quadratic real field}`), 2.7
  (`\label{Transformation formula for quadratic fields}`), 2.9
  (`\label{k>0 and quadratic imaginary field}`), 2.10 (`\label{For k=-1,  r_2=1}`), and Remark 4
  (`\label{when r_2=1}`).

## Formalization notes

* In Corollaries 2.4, 2.7, 2.9, 2.10, and Remark 4 of `arXiv:2407.03660`, the absolute
  discriminant of $\mathbb{Q}(\sqrt{\pm m})$ for squarefree $m$ is specialized as $4m$
  unconditionally, whereas $|D_{\mathbb{Q}(\sqrt{m})}| = m$ when $m \equiv 1 \pmod 4$ and
  $|D_{\mathbb{Q}(\sqrt{-m})}| = m$ when $m \equiv 3 \pmod 4$.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_03660

open Complex Filter Set NumberField NumberField.InfinitePlace TauCeti.LFunctions
open scoped ComplexConjugate NumberField Topology

/-! ### General degree-`2` number field invariants -/

/-- A totally real number field has zero complex archimedean places. -/
theorem nrComplexPlaces_eq_zero_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] : nrComplexPlaces K = 0 :=
  NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K

/-- A totally real quadratic number field has two real archimedean places. -/
theorem nrRealPlaces_eq_two_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (hd : Module.finrank ℚ K = 2) : nrRealPlaces K = 2 := by
  rw [← NumberField.IsTotallyReal.finrank, hd]

/-- A totally real quadratic number field has positive discriminant. -/
theorem discr_pos_of_isTotallyReal_of_finrank_eq_two (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (hd : Module.finrank ℚ K = 2) : 0 < NumberField.discr K :=
  (TauCeti.Multiquadratic.discr_pos_iff_isTotallyReal_of_finrank_eq_two hd).mpr inferInstance

/-- For a totally real quadratic number field `K`, `dedekindZetaC K 0 = 0`. -/
theorem dedekindZetaC_zero_eq_zero_of_isTotallyReal_of_finrank_eq_two (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] (hd : Module.finrank ℚ K = 2) :
    dedekindZetaC K 0 = 0 := by
  simpa using iteratedDeriv_dedekindZetaC_zero_eq_zero K (j := 0) (by
    rw [nrRealPlaces_eq_two_of_isTotallyReal K hd, nrComplexPlaces_eq_zero_of_isTotallyReal K]
    omega)

/-- For a totally real quadratic number field `K`, `zetaZeroLeadCoeff K = deriv ζ_K 0`. -/
theorem zetaZeroLeadCoeff_eq_deriv_of_isTotallyReal_of_finrank_eq_two (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyReal K] (hd : Module.finrank ℚ K = 2) :
    (zetaZeroLeadCoeff K : ℂ) = deriv (dedekindZetaC K) 0 := by
  have h := (iteratedDeriv_dedekindZetaC_zero_div_factorial K).symm
  rwa [nrRealPlaces_eq_two_of_isTotallyReal K hd, nrComplexPlaces_eq_zero_of_isTotallyReal K,
    show 2 + 0 - 1 = 1 by rfl, Nat.factorial_one, Nat.cast_one, div_one, iteratedDeriv_one] at h

/-- For a totally real quadratic number field `K`, `√|discr K| * H_K = -4 * C_K`. -/
theorem sqrt_discr_mul_dedekindZeta_residue_of_isTotallyReal_of_finrank_eq_two (K : Type*)
    [Field K] [NumberField K] [NumberField.IsTotallyReal K] (hd : Module.finrank ℚ K = 2) :
    Real.sqrt ((NumberField.discr K).natAbs : ℝ) * NumberField.dedekindZeta_residue K =
      -4 * zetaZeroLeadCoeff K := by
  have h := sqrt_discr_mul_dedekindZeta_residue K
  rw [show |(NumberField.discr K : ℝ)| = ((NumberField.discr K).natAbs : ℝ) by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast],
    nrRealPlaces_eq_two_of_isTotallyReal K hd, nrComplexPlaces_eq_zero_of_isTotallyReal K] at h
  linarith

/-- A totally complex number field has zero real archimedean places. -/
theorem nrRealPlaces_eq_zero_of_isTotallyComplex (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K] : nrRealPlaces K = 0 :=
  NumberField.IsTotallyComplex.nrRealPlaces_eq_zero K

/-- A totally complex quadratic number field has a unique complex archimedean place. -/
theorem nrComplexPlaces_eq_one_of_isTotallyComplex_of_finrank_eq_two (K : Type*) [Field K]
    [NumberField K] [NumberField.IsTotallyComplex K] (hd : Module.finrank ℚ K = 2) :
    nrComplexPlaces K = 1 := by
  have h := NumberField.IsTotallyComplex.finrank (K := K); omega

/-- A totally complex quadratic number field has negative discriminant. -/
theorem discr_neg_of_isTotallyComplex_of_finrank_eq_two (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K] (hd : Module.finrank ℚ K = 2) : NumberField.discr K < 0 :=
  (TauCeti.Multiquadratic.discr_neg_iff_isTotallyComplex_of_finrank_eq_two hd).mpr inferInstance

/-- For a totally complex quadratic number field `K`, `zetaZeroLeadCoeff K = dedekindZetaC K 0`. -/
theorem zetaZeroLeadCoeff_eq_eval_zero_of_isTotallyComplex_of_finrank_eq_two (K : Type*)
    [Field K] [NumberField K] [NumberField.IsTotallyComplex K] (hd : Module.finrank ℚ K = 2) :
    (zetaZeroLeadCoeff K : ℂ) = dedekindZetaC K 0 := by
  have h := (iteratedDeriv_dedekindZetaC_zero_div_factorial K).symm
  rwa [nrRealPlaces_eq_zero_of_isTotallyComplex K,
    nrComplexPlaces_eq_one_of_isTotallyComplex_of_finrank_eq_two K hd,
    show 0 + 1 - 1 = 0 by rfl, Nat.factorial_zero, Nat.cast_one, div_one,
    iteratedDeriv_zero] at h

/-- For a totally complex quadratic number field `K`, `√|discr K| * H_K = -2 * π * C_K`. -/
theorem sqrt_discr_mul_dedekindZeta_residue_of_isTotallyComplex_of_finrank_eq_two (K : Type*)
    [Field K] [NumberField K] [NumberField.IsTotallyComplex K] (hd : Module.finrank ℚ K = 2) :
    Real.sqrt ((NumberField.discr K).natAbs : ℝ) * NumberField.dedekindZeta_residue K =
      -2 * Real.pi * zetaZeroLeadCoeff K := by
  have h := sqrt_discr_mul_dedekindZeta_residue K
  rw [show |(NumberField.discr K : ℝ)| = ((NumberField.discr K).natAbs : ℝ) by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast],
    nrRealPlaces_eq_zero_of_isTotallyComplex K,
    nrComplexPlaces_eq_one_of_isTotallyComplex_of_finrank_eq_two K hd] at h
  linarith

/-! ### Degree, archimedean signature, and discriminant of `QuadraticAlgebra ℚ a 0` -/

/-- Every rational quadratic algebra `QuadraticAlgebra ℚ a b` has `ℚ`-rank `2`. -/
@[scoped simp]
theorem finrank_quadraticAlgebra (a b : ℚ) : Module.finrank ℚ (QuadraticAlgebra ℚ a b) = 2 := by
  rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis a b), Fintype.card_fin]

private lemma map_omega_sq_eq_ratCast {a : ℚ} [Fact (¬ IsSquare a)]
    (φ : QuadraticAlgebra ℚ a 0 →+* ℂ) : φ QuadraticAlgebra.omega ^ 2 = (a : ℂ) := by
  rw [← map_pow, QuadraticAlgebra.omega_pow_two_eq_add, zero_smul, add_zero, Algebra.smul_def,
    mul_one]
  simp

/-- When `0 < a` and `¬ IsSquare a`, `QuadraticAlgebra ℚ a 0` is totally real. -/
theorem isTotallyReal_quadraticAlgebra_of_pos {a : ℚ} [Fact (¬ IsSquare a)] (ha : 0 < a) :
    NumberField.IsTotallyReal (QuadraticAlgebra ℚ a 0) := by
  refine ⟨fun v ↦ InfinitePlace.isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr ?_)⟩
  ext x; change conj (v.embedding x) = v.embedding x
  have ha_re : 0 ≤ (a : ℝ) := Rat.cast_nonneg.mpr ha.le
  set s : ℝ := Real.sqrt (a : ℝ)
  have hsq : (v.embedding QuadraticAlgebra.omega - (s : ℂ)) *
      (v.embedding QuadraticAlgebra.omega + (s : ℂ)) = 0 := by
    calc (v.embedding QuadraticAlgebra.omega - (s : ℂ)) *
          (v.embedding QuadraticAlgebra.omega + (s : ℂ))
        = v.embedding QuadraticAlgebra.omega ^ 2 - (s : ℂ) ^ 2 := by ring
      _ = (a : ℂ) - ((s ^ 2 : ℝ) : ℂ) := by rw [map_omega_sq_eq_ratCast, ofReal_pow]
      _ = 0 := by rw [Real.sq_sqrt ha_re, Complex.ofReal_ratCast, sub_self]
  have hconj_omega : conj (v.embedding QuadraticAlgebra.omega) =
      v.embedding QuadraticAlgebra.omega := by
    rcases mul_eq_zero.mp hsq with h | h
    · rw [sub_eq_zero.mp h, conj_ofReal]
    · rw [eq_neg_iff_add_eq_zero.mpr h, map_neg, conj_ofReal]
  have hx : x = (x.re : QuadraticAlgebra ℚ a 0) +
      (x.im : QuadraticAlgebra ℚ a 0) * QuadraticAlgebra.omega := by
    simpa [Algebra.smul_def] using (QuadraticAlgebra.re_smul_add_im_smul x).symm
  rw [hx, map_add, map_mul, map_ratCast, map_ratCast, map_add, map_mul,
    hconj_omega, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, conj_ofReal, conj_ofReal]

/-- When `a < 0` and `¬ IsSquare a`, `QuadraticAlgebra ℚ a 0` is totally complex. -/
theorem isTotallyComplex_quadraticAlgebra_of_neg {a : ℚ} [Fact (¬ IsSquare a)] (ha : a < 0) :
    NumberField.IsTotallyComplex (QuadraticAlgebra ℚ a 0) := by
  refine ⟨fun v ↦ InfinitePlace.not_isReal_iff_isComplex.mp fun hr ↦ ?_⟩
  have hreal := ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_iff.mp hr)
  have him : (v.embedding QuadraticAlgebra.omega).im = 0 :=
    Complex.conj_eq_iff_im.mp (RingHom.congr_fun hreal QuadraticAlgebra.omega)
  have hre_eq : v.embedding QuadraticAlgebra.omega =
      ((v.embedding QuadraticAlgebra.omega).re : ℂ) := by apply Complex.ext <;> simp [him]
  have hsq : ((a : ℝ) : ℂ) = (((v.embedding QuadraticAlgebra.omega).re ^ 2 : ℝ) : ℂ) := by
    calc ((a : ℝ) : ℂ) = (a : ℂ) := Complex.ofReal_ratCast a
      _ = v.embedding QuadraticAlgebra.omega ^ 2 := (map_omega_sq_eq_ratCast v.embedding).symm
      _ = ((v.embedding QuadraticAlgebra.omega).re : ℂ) ^ 2 := congrArg (· ^ 2) hre_eq
      _ = (((v.embedding QuadraticAlgebra.omega).re ^ 2 : ℝ) : ℂ) := (ofReal_pow _ 2).symm
  linarith [Rat.cast_lt_zero (K := ℝ).mpr ha, Complex.ofReal_injective hsq,
    sq_nonneg (v.embedding QuadraticAlgebra.omega).re]

/-- If `(d : ℚ) = a` for squarefree `d : ℤ` and `¬ IsSquare a`, then
`NumberField.discr (QuadraticAlgebra ℚ a 0) = fundamentalDiscriminant d`. -/
theorem discr_quadraticAlgebra_of_intCast {a : ℚ} [Fact (¬ IsSquare a)] {d : ℤ}
    (ha : (d : ℚ) = a) (hsf : Squarefree d) :
    NumberField.discr (QuadraticAlgebra ℚ a 0) =
      TauCeti.Multiquadratic.fundamentalDiscriminant d := by
  let K := QuadraticAlgebra ℚ a 0
  have hx : (QuadraticAlgebra.omega : K) ^ 2 = algebraMap ℤ K d := by
    calc (QuadraticAlgebra.omega : K) ^ 2
        = a • (1 : K) + (0 : ℚ) • QuadraticAlgebra.omega :=
          QuadraticAlgebra.omega_pow_two_eq_add
      _ = algebraMap ℚ K a := by rw [zero_smul, add_zero, Algebra.smul_def, mul_one]
      _ = algebraMap ℚ K (algebraMap ℤ ℚ d) := congrArg (algebraMap ℚ K) ha.symm
      _ = algebraMap ℤ K d := (IsScalarTower.algebraMap_apply ℤ ℚ K d).symm
  let θ : 𝓞 K := NumberField.integralSqrt hx
  have hmin : minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C d :=
    NumberField.minpoly_integralSqrt hx (ha ▸ Fact.out)
  have hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤ := by
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt hx]
    exact QuadraticAlgebra.adjoin_omega_eq_top
  exact TauCeti.Multiquadratic.discr_eq_fundamentalDiscriminant hmin hgen hsf

/-! ### Canonical real quadratic fields `ℚ(√m)` and concrete fields `ℚ(√2)`, `ℚ(√5)` -/

/-- A squarefree natural number is not divisible by `4`. -/
theorem not_four_dvd_of_squarefree_nat {m : ℕ} (hsf : Squarefree m) : ¬ 4 ∣ m := fun hdvd ↦
  TauCeti.Int.not_four_dvd_of_squarefree (Int.squarefree_natCast.mpr hsf) (by exact_mod_cast hdvd)

/-- For squarefree `m : ℕ`, `m % 4 = 2 ∨ m % 4 = 3` holds iff `m % 4 ≠ 1`. -/
theorem mod_four_eq_two_or_three_iff_ne_one_of_squarefree {m : ℕ} (hsf : Squarefree m) :
    m % 4 = 2 ∨ m % 4 = 3 ↔ m % 4 ≠ 1 := by have := not_four_dvd_of_squarefree_nat hsf; omega

/-- For squarefree `m : ℕ`, `m % 4 = 1 ∨ m % 4 = 2` holds iff `m % 4 ≠ 3`. -/
theorem mod_four_eq_one_or_two_iff_ne_three_of_squarefree {m : ℕ} (hsf : Squarefree m) :
    m % 4 = 1 ∨ m % 4 = 2 ↔ m % 4 ≠ 3 := by have := not_four_dvd_of_squarefree_nat hsf; omega

/-- A squarefree integer `m > 1` is not a square in `ℤ`. -/
theorem not_isSquare_natCast_int {m : ℕ} (hm1 : 1 < m) (hsf : Squarefree m) :
    ¬ IsSquare (m : ℤ) :=
  (Int.squarefree_natCast.mpr hsf).not_isSquare fun hu ↦ by
    rcases Int.isUnit_iff.mp hu with h | h <;> omega

/-- A squarefree natural number `m > 1` is not a square in `ℚ`. -/
theorem not_isSquare_natCast_rat {m : ℕ} (hm1 : 1 < m) (hsf : Squarefree m) :
    ¬ IsSquare (m : ℚ) := by
  simpa using not_isSquare_intCast_of_squarefree_of_ne_one (Int.squarefree_natCast.mpr hsf)
    (by omega)

/-- For squarefree `m : ℕ`, `(m : ℚ)` is a nonsquare in `ℚ` iff `1 < m`. -/
theorem not_isSquare_natCast_rat_iff {m : ℕ} (hsf : Squarefree m) :
    ¬ IsSquare (m : ℚ) ↔ 1 < m := by
  refine ⟨fun hnsq ↦ ?_, fun hm1 ↦ not_isSquare_natCast_rat hm1 hsf⟩
  by_contra hle; interval_cases m
  · exact hnsq ⟨0, by simp⟩
  · exact hnsq ⟨1, by simp⟩

/-- Package `¬ IsSquare (m : ℚ)` as a `Fact` for squarefree `m > 1`. -/
theorem fact_not_isSquare_natCast_rat {m : ℕ} (hm1 : 1 < m) (hsf : Squarefree m) :
    Fact (¬ IsSquare (m : ℚ)) := ⟨not_isSquare_natCast_rat hm1 hsf⟩

/-- Package `∀ r : ℚ, r ^ 2 ≠ (m : ℚ) + 0 * r` as a `Fact` for squarefree `m > 1`. -/
theorem fact_forall_sq_ne_natCast_rat {m : ℕ} (hm1 : 1 < m) (hsf : Squarefree m) :
    Fact (∀ r : ℚ, r ^ 2 ≠ (m : ℚ) + 0 * r) := by
  let _ := fact_not_isSquare_natCast_rat hm1 hsf; exact inferInstance

/-- Whenever `¬ IsSquare (m : ℚ)`, `QuadraticAlgebra ℚ (m : ℚ) 0` is a number field. -/
theorem numberField_quadraticAlgebra_natCast (m : ℕ) [Fact (¬ IsSquare (m : ℚ))] :
    NumberField (QuadraticAlgebra ℚ (m : ℚ) 0) := inferInstance

/-- Scoped `IsTotallyReal` instance on `QuadraticAlgebra ℚ (m : ℚ) 0`. -/
scoped instance instIsTotallyRealQuadraticAlgebraNatCast (m : ℕ) [Fact (¬ IsSquare (m : ℚ))] :
    NumberField.IsTotallyReal (QuadraticAlgebra ℚ (m : ℚ) 0) := by
  have hm0 : m ≠ 0 := fun h ↦ (Fact.out : ¬ IsSquare (m : ℚ)) ⟨0, by simp [h]⟩
  exact isTotallyReal_quadraticAlgebra_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))

/-- Signed discriminant of `ℚ(√m)` (`QuadraticAlgebra ℚ (m : ℚ) 0`) for squarefree `m`. -/
theorem discr_quadraticAlgebra_natCast (m : ℕ) [Fact (¬ IsSquare (m : ℚ))]
    (hsf : Squarefree m) : NumberField.discr (QuadraticAlgebra ℚ (m : ℚ) 0) =
      if m % 4 = 1 then (m : ℤ) else 4 * (m : ℤ) := by
  rw [discr_quadraticAlgebra_of_intCast (d := (m : ℤ)) (Int.cast_natCast m)
      (Int.squarefree_natCast.mpr hsf), TauCeti.Multiquadratic.fundamentalDiscriminant_def]
  have hmod : ((m : ℤ) % 4 = 1) ↔ m % 4 = 1 := by omega
  by_cases hm4 : m % 4 = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hmod.mpr hm4) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hm4 h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hmod.mp h) hm4,
      ite_eq_right_iff.mpr fun h ↦ absurd h hm4]

/-- Absolute discriminant of `ℚ(√m)` for squarefree `m`: `m` if `m % 4 = 1`, else `4 * m`. -/
theorem natAbs_discr_quadraticAlgebra_natCast (m : ℕ) [Fact (¬ IsSquare (m : ℚ))]
    (hsf : Squarefree m) : (NumberField.discr (QuadraticAlgebra ℚ (m : ℚ) 0)).natAbs =
      if m % 4 = 1 then m else 4 * m := by
  rw [discr_quadraticAlgebra_natCast m hsf]; split_ifs <;> omega

/-- When squarefree `m` satisfies `m % 4 = 1`, `|discr ℚ(√m)| = m`. -/
theorem natAbs_discr_quadraticAlgebra_natCast_of_mod_four_eq_one (m : ℕ)
    [Fact (¬ IsSquare (m : ℚ))] (hsf : Squarefree m) (hm4 : m % 4 = 1) :
    (NumberField.discr (QuadraticAlgebra ℚ (m : ℚ) 0)).natAbs = m := by
  rw [natAbs_discr_quadraticAlgebra_natCast m hsf, ite_eq_left_iff.mpr fun h ↦ absurd hm4 h]

/-- When squarefree `m` satisfies `m % 4 = 2 ∨ m % 4 = 3`, `|discr ℚ(√m)| = 4 * m`. -/
theorem natAbs_discr_quadraticAlgebra_natCast_of_mod_four_eq_two_or_three (m : ℕ)
    [Fact (¬ IsSquare (m : ℚ))] (hsf : Squarefree m) (hm4 : m % 4 = 2 ∨ m % 4 = 3) :
    (NumberField.discr (QuadraticAlgebra ℚ (m : ℚ) 0)).natAbs = 4 * m := by
  have hne := (mod_four_eq_two_or_three_iff_ne_one_of_squarefree hsf).mp hm4
  rw [natAbs_discr_quadraticAlgebra_natCast m hsf, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma squarefree_two : Squarefree (2 : ℕ) := Nat.prime_two.squarefree

private lemma squarefree_five : Squarefree (5 : ℕ) := (by decide : Nat.Prime 5).squarefree

/-- Scoped `Fact (¬ IsSquare (2 : ℚ))` instance for `ℚ(√2)`. -/
scoped instance instFactNotIsSquareTwoRat : Fact (¬ IsSquare (2 : ℚ)) :=
  ⟨by simpa using not_isSquare_natCast_rat (m := 2) (by decide) squarefree_two⟩

/-- Scoped `Fact (¬ IsSquare (5 : ℚ))` instance for `ℚ(√5)`. -/
scoped instance instFactNotIsSquareFiveRat : Fact (¬ IsSquare (5 : ℚ)) :=
  ⟨by simpa using not_isSquare_natCast_rat (m := 5) (by decide) squarefree_five⟩

/-- Scoped `IsTotallyReal` instance for `ℚ(√2)` (`QuadraticAlgebra ℚ 2 0`). -/
scoped instance instIsTotallyRealQuadraticAlgebraTwo :
    NumberField.IsTotallyReal (QuadraticAlgebra ℚ 2 0) :=
  isTotallyReal_quadraticAlgebra_of_pos (by norm_num)

/-- Scoped `IsTotallyReal` instance for `ℚ(√5)` (`QuadraticAlgebra ℚ 5 0`). -/
scoped instance instIsTotallyRealQuadraticAlgebraFive :
    NumberField.IsTotallyReal (QuadraticAlgebra ℚ 5 0) :=
  isTotallyReal_quadraticAlgebra_of_pos (by norm_num)

/-- The field discriminant of `ℚ(√2)` (`QuadraticAlgebra ℚ 2 0`) equals `8`. -/
theorem discr_quadraticAlgebra_two : NumberField.discr (QuadraticAlgebra ℚ 2 0) = 8 := by
  rw [discr_quadraticAlgebra_of_intCast (d := 2) (by norm_num)
      (Int.squarefree_natCast.mpr squarefree_two),
    TauCeti.Multiquadratic.fundamentalDiscriminant_def]; decide

/-- The absolute discriminant of `ℚ(√2)` (`QuadraticAlgebra ℚ 2 0`) equals `8 = 4 * 2`. -/
@[scoped simp] theorem natAbs_discr_quadraticAlgebra_two :
    (NumberField.discr (QuadraticAlgebra ℚ 2 0)).natAbs = 8 := by
  rw [discr_quadraticAlgebra_two]; rfl

/-- The field discriminant of `ℚ(√5)` (`QuadraticAlgebra ℚ 5 0`) equals `5`. -/
theorem discr_quadraticAlgebra_five : NumberField.discr (QuadraticAlgebra ℚ 5 0) = 5 := by
  rw [discr_quadraticAlgebra_of_intCast (d := 5) (by norm_num)
      (Int.squarefree_natCast.mpr squarefree_five),
    TauCeti.Multiquadratic.fundamentalDiscriminant_def]; decide

/-- The absolute discriminant of `ℚ(√5)` (`QuadraticAlgebra ℚ 5 0`) equals `5`. -/
@[scoped simp] theorem natAbs_discr_quadraticAlgebra_five :
    (NumberField.discr (QuadraticAlgebra ℚ 5 0)).natAbs = 5 := by
  rw [discr_quadraticAlgebra_five]; rfl

/-- For `ℚ(√5)` (`m = 5`), the absolute discriminant `5` differs from `4 * 5`. -/
theorem natAbs_discr_quadraticAlgebra_five_ne_four_mul :
    (NumberField.discr (QuadraticAlgebra ℚ 5 0)).natAbs ≠ 4 * 5 := by
  rw [natAbs_discr_quadraticAlgebra_five]; decide

/-! ### Canonical imaginary quadratic fields `ℚ(√(-m))` and concrete fields `ℚ(i)`, `ℚ(√(-3))` -/

/-- For every `m ≥ 1`, `-(m : ℚ)` is negative and hence not a square in `ℚ`. -/
theorem not_isSquare_neg_natCast_rat {m : ℕ} (hm1 : 1 ≤ m) : ¬ IsSquare (-(m : ℚ)) := by
  rintro ⟨r, hr⟩
  have hpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
  linarith [mul_self_nonneg r]

/-- Scoped `Fact (¬ IsSquare (-(m : ℚ)))` instance for nonzero `m : ℕ`. -/
scoped instance instFactNotIsSquareNegNatCastRat (m : ℕ) [NeZero m] :
    Fact (¬ IsSquare (-(m : ℚ))) :=
  ⟨not_isSquare_neg_natCast_rat (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))⟩

/-- Package `¬ IsSquare (-(m : ℚ))` as a `Fact` from `1 ≤ m`. -/
theorem fact_not_isSquare_neg_natCast_rat {m : ℕ} (hm1 : 1 ≤ m) :
    Fact (¬ IsSquare (-(m : ℚ))) := ⟨not_isSquare_neg_natCast_rat hm1⟩

/-- For nonzero `m : ℕ`, `QuadraticAlgebra ℚ (-(m : ℚ)) 0` is a number field. -/
theorem numberField_quadraticAlgebra_neg_natCast (m : ℕ) [NeZero m] :
    NumberField (QuadraticAlgebra ℚ (-(m : ℚ)) 0) := inferInstance

/-- Scoped `IsTotallyComplex` instance on `QuadraticAlgebra ℚ (-(m : ℚ)) 0`. -/
scoped instance instIsTotallyComplexQuadraticAlgebraNegNatCast (m : ℕ) [NeZero m] :
    NumberField.IsTotallyComplex (QuadraticAlgebra ℚ (-(m : ℚ)) 0) :=
  isTotallyComplex_quadraticAlgebra_of_neg (neg_neg_of_pos (Nat.cast_pos.mpr (NeZero.pos m)))

/-- Signed discriminant of `ℚ(√(-m))` for squarefree nonzero `m : ℕ`. -/
theorem discr_quadraticAlgebra_neg_natCast {m : ℕ} [NeZero m] (hsf : Squarefree m) :
    NumberField.discr (QuadraticAlgebra ℚ (-(m : ℚ)) 0) =
      if m % 4 = 3 then -(m : ℤ) else -(4 * (m : ℤ)) := by
  rw [discr_quadraticAlgebra_of_intCast (d := -(m : ℤ)) (by simp)
      (Int.squarefree_natCast.mpr hsf).neg, TauCeti.Multiquadratic.fundamentalDiscriminant_def]
  have hmod : ((-(m : ℤ)) % 4 = 1) ↔ m % 4 = 3 := by omega
  by_cases hm4 : m % 4 = 3
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hmod.mpr hm4) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hm4 h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hmod.mp h) hm4,
      ite_eq_right_iff.mpr fun h ↦ absurd h hm4]; ring

/-- Absolute discriminant of `ℚ(√(-m))` for squarefree nonzero `m`: `m` if `m % 4 = 3`, else
`4 * m`. -/
theorem natAbs_discr_quadraticAlgebra_neg_natCast {m : ℕ} [NeZero m] (hsf : Squarefree m) :
    (NumberField.discr (QuadraticAlgebra ℚ (-(m : ℚ)) 0)).natAbs =
      if m % 4 = 3 then m else 4 * m := by
  rw [discr_quadraticAlgebra_neg_natCast hsf]; split_ifs <;> omega

/-- When squarefree nonzero `m` satisfies `m % 4 = 3`, `|discr ℚ(√(-m))| = m`. -/
theorem natAbs_discr_quadraticAlgebra_neg_natCast_of_mod_four_eq_three {m : ℕ} [NeZero m]
    (hsf : Squarefree m) (hm4 : m % 4 = 3) :
    (NumberField.discr (QuadraticAlgebra ℚ (-(m : ℚ)) 0)).natAbs = m := by
  rw [natAbs_discr_quadraticAlgebra_neg_natCast hsf, ite_eq_left_iff.mpr fun h ↦ absurd hm4 h]

/-- When squarefree nonzero `m` satisfies `m % 4 = 1 ∨ m % 4 = 2`, `|discr ℚ(√(-m))| = 4 * m`. -/
theorem natAbs_discr_quadraticAlgebra_neg_natCast_of_mod_four_eq_one_or_two {m : ℕ} [NeZero m]
    (hsf : Squarefree m) (hm4 : m % 4 = 1 ∨ m % 4 = 2) :
    (NumberField.discr (QuadraticAlgebra ℚ (-(m : ℚ)) 0)).natAbs = 4 * m := by
  have hne := (mod_four_eq_one_or_two_iff_ne_three_of_squarefree hsf).mp hm4
  rw [natAbs_discr_quadraticAlgebra_neg_natCast hsf, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma squarefree_one : Squarefree (1 : ℕ) := _root_.squarefree_one

private lemma squarefree_three : Squarefree (3 : ℕ) := Nat.prime_three.squarefree

/-- Scoped `Fact (¬ IsSquare (-1 : ℚ))` instance for `ℚ(i)`. -/
scoped instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩

/-- Scoped `Fact (¬ IsSquare (-3 : ℚ))` instance for `ℚ(√(-3))`. -/
scoped instance instFactNotIsSquareNegThreeRat : Fact (¬ IsSquare (-3 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith [mul_self_nonneg r]⟩

/-- Scoped `IsTotallyComplex` instance for `ℚ(i)` (`QuadraticAlgebra ℚ (-1) 0`). -/
scoped instance instIsTotallyComplexQuadraticAlgebraNegOne :
    NumberField.IsTotallyComplex (QuadraticAlgebra ℚ (-1) 0) :=
  isTotallyComplex_quadraticAlgebra_of_neg (by norm_num)

/-- Scoped `IsTotallyComplex` instance for `ℚ(√(-3))` (`QuadraticAlgebra ℚ (-3) 0`). -/
scoped instance instIsTotallyComplexQuadraticAlgebraNegThree :
    NumberField.IsTotallyComplex (QuadraticAlgebra ℚ (-3) 0) :=
  isTotallyComplex_quadraticAlgebra_of_neg (by norm_num)

/-- The field discriminant of `ℚ(i)` (`QuadraticAlgebra ℚ (-1) 0`) equals `-4`. -/
theorem discr_quadraticAlgebra_neg_one : NumberField.discr (QuadraticAlgebra ℚ (-1) 0) = -4 := by
  rw [discr_quadraticAlgebra_of_intCast (d := -1) (by norm_num)
      (Int.squarefree_natCast.mpr squarefree_one).neg,
    TauCeti.Multiquadratic.fundamentalDiscriminant_def]; decide

/-- The absolute discriminant of `ℚ(i)` (`QuadraticAlgebra ℚ (-1) 0`) equals `4 = 4 * 1`. -/
@[scoped simp] theorem natAbs_discr_quadraticAlgebra_neg_one :
    (NumberField.discr (QuadraticAlgebra ℚ (-1) 0)).natAbs = 4 := by
  rw [discr_quadraticAlgebra_neg_one]; rfl

/-- The field discriminant of `ℚ(√(-3))` (`QuadraticAlgebra ℚ (-3) 0`) equals `-3`. -/
theorem discr_quadraticAlgebra_neg_three :
    NumberField.discr (QuadraticAlgebra ℚ (-3) 0) = -3 := by
  rw [discr_quadraticAlgebra_of_intCast (d := -3) (by norm_num)
      (Int.squarefree_natCast.mpr squarefree_three).neg,
    TauCeti.Multiquadratic.fundamentalDiscriminant_def]; decide

/-- The absolute discriminant of `ℚ(√(-3))` (`QuadraticAlgebra ℚ (-3) 0`) equals `3`. -/
@[scoped simp] theorem natAbs_discr_quadraticAlgebra_neg_three :
    (NumberField.discr (QuadraticAlgebra ℚ (-3) 0)).natAbs = 3 := by
  rw [discr_quadraticAlgebra_neg_three]; rfl

/-- For `ℚ(√(-3))` (`m = 3`), the absolute discriminant `3` differs from `4 * 3`. -/
theorem natAbs_discr_quadraticAlgebra_neg_three_ne_four_mul :
    (NumberField.discr (QuadraticAlgebra ℚ (-3) 0)).natAbs ≠ 4 * 3 := by
  rw [natAbs_discr_quadraticAlgebra_neg_three]; decide

/-! ### Real-axis `K_0` series at `z = i`, strict inequality, and `z / 4` scaling -/

private lemma sqrt_one_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Along the positive imaginary ray, `((a : ℂ) * I) ^ (1 / 2) * exp (-I * π / 4) = √a`. -/
theorem ofReal_mul_I_cpow_half_mul_exp {a : ℝ} (ha : 0 < a) :
    ((a : ℂ) * Complex.I) ^ (1 / 2 : ℂ) * Complex.exp (-Complex.I * Real.pi / 4) =
      (Real.sqrt a : ℂ) := by
  have hne : (a : ℂ) * Complex.I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ha.ne') I_ne_zero
  have harg : ((a : ℂ) * Complex.I).arg = Real.pi / 2 := by rw [arg_real_mul _ ha, arg_I]
  have hlog : Complex.log ((a : ℂ) * Complex.I) =
      (Real.log a : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [log_re, log_im, Real.norm_of_nonneg ha.le, harg]
  rw [cpow_def_of_ne_zero hne, hlog, ← Complex.exp_add,
    show ((Real.log a : ℂ) + (Real.pi / 2 : ℂ) * Complex.I) * (1 / 2 : ℂ) +
        (-Complex.I * Real.pi / 4) = ((Real.log a / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Real.log_sqrt ha.le, ← ofReal_exp, Real.exp_log (Real.sqrt_pos.mpr ha)]

/-- Evaluation of `Complex.besselK 0` along the rotated ray at `z = Complex.I`. -/
theorem besselK_zero_mul_I_cpow_half {c a : ℝ} (ha : 0 < a) :
    Complex.besselK 0 ((c : ℂ) * ((a : ℂ) * Complex.I) ^ (1 / 2 : ℂ) *
      Complex.exp (-Complex.I * Real.pi / 4)) = (Real.besselK 0 (c * Real.sqrt a) : ℂ) := by
  rw [mul_assoc, ofReal_mul_I_cpow_half_mul_exp ha, ← ofReal_mul, Complex.besselK_ofReal]

/-- For a real exponent `r : ℝ`, `generalizedDivisor K r n` equals the cast of its real part. -/
theorem generalizedDivisor_ofReal_eq_re (K : Type*) [Field K] [NumberField K] (r : ℝ) (n : ℕ) :
    generalizedDivisor K (r : ℂ) n = ((generalizedDivisor K (r : ℂ) n).re : ℂ) := by
  apply Complex.ext <;> simp [(generalizedDivisor_ofReal_im_and_re_nonneg K r n).1]

/-- Real-valued `K_0` series representation of `dedekindSteenSeries K ℓ I` for `ℓ : ℝ`. -/
theorem dedekindSteenSeries_I_of_finrank_eq_two (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (ℓ : ℝ) :
    dedekindSteenSeries K (ℓ : ℂ) Complex.I =
      ((2 * ∑' n : ℕ, (generalizedDivisor K (-(ℓ : ℂ)) (n + 1)).re *
        Real.besselK 0 (4 * Real.pi *
          Real.sqrt (((n + 1 : ℕ) : ℝ) / ((NumberField.discr K).natAbs : ℝ))) : ℝ) : ℂ) := by
  have hD : (0 : ℝ) < ((NumberField.discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  rw [dedekindSteenSeries_of_finrank_eq_two K hd (ℓ : ℂ) (by simp : 0 < Complex.I.im),
    ofReal_mul, ofReal_ofNat, ofReal_tsum]
  congr 1; refine tsum_congr fun n ↦ ?_
  have ha : 0 < ((n + 1 : ℕ) : ℝ) / ((NumberField.discr K).natAbs : ℝ) := by positivity
  have hdiv : ((n + 1 : ℕ) : ℂ) * Complex.I / ((NumberField.discr K).natAbs : ℂ) =
      ((((n + 1 : ℕ) : ℝ) / ((NumberField.discr K).natAbs : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hneg : -(ℓ : ℂ) = ((-ℓ : ℝ) : ℂ) := by push_cast; rfl
  conv_lhs =>
    rw [hdiv, show (4 : ℂ) * (Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      besselK_zero_mul_I_cpow_half ha, hneg, generalizedDivisor_ofReal_eq_re, ← ofReal_mul]
  rw [hneg]

/-- Specialization of `dedekindSteenSeries_I_of_finrank_eq_two` when `|discr K| = 4 * m`. -/
theorem dedekindSteenSeries_I_of_finrank_eq_two_of_discr_eq_four_mul (K : Type*) [Field K]
    [NumberField K] (hd : Module.finrank ℚ K = 2) {m : ℕ}
    (hD : (NumberField.discr K).natAbs = 4 * m) (ℓ : ℝ) :
    dedekindSteenSeries K (ℓ : ℂ) Complex.I =
      ((2 * ∑' n : ℕ, (generalizedDivisor K (-(ℓ : ℂ)) (n + 1)).re *
        Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (m : ℝ))) : ℝ) : ℂ) := by
  rw [dedekindSteenSeries_I_of_finrank_eq_two K hd ℓ]
  congr 2; refine tsum_congr fun n ↦ ?_; congr 2
  rw [hD, Nat.cast_mul, Nat.cast_ofNat,
    show ((n + 1 : ℕ) : ℝ) / (4 * (m : ℝ)) = (1 / 4 : ℝ) * (((n + 1 : ℕ) : ℝ) / (m : ℝ)) by ring,
    Real.sqrt_mul (by norm_num), sqrt_one_quarter]; ring

/-- Summability of `∑ (generalizedDivisor K r (n + 1)).re * Real.besselK 0 (c * √(n + 1))` for
every quadratic number field `K`, `r : ℝ`, and `0 < c`. -/
theorem summable_generalizedDivisor_re_mul_besselK_zero (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ (generalizedDivisor K (r : ℂ) (n + 1)).re *
      Real.besselK 0 (c * Real.sqrt ((n + 1 : ℕ) : ℝ))) := by
  set D : ℝ := ((NumberField.discr K).natAbs : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  set y : ℝ := (c / (4 * Real.pi)) ^ 2 * D
  have hy : 0 < y := by positivity
  have hsumC := summable_dedekindSteenSeriesTerm K (-(r : ℂ))
    (z := Complex.I * (y : ℂ)) (by simpa using hy)
  have hre : Summable (fun n : ℕ ↦ 2 * ((generalizedDivisor K (r : ℂ) (n + 1)).re *
      Real.besselK 0 (c * Real.sqrt ((n + 1 : ℕ) : ℝ)))) := by
    refine (Complex.reCLM.summable hsumC).congr fun n ↦ ?_
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    set u : ℝ := (2 * Real.pi) ^ 2 * ((n + 1 : ℕ) : ℝ) * y / D
    have hu_eq : u = (c / 2) ^ 2 * ((n + 1 : ℕ) : ℝ) := by
      dsimp [u, y]; field_simp [hD.ne', Real.pi_ne_zero]; ring
    have hu_pos : 0 < u := hu_eq ▸ by positivity
    have harg : dedekindSteenArg K (n + 1) (Complex.I * (y : ℂ)) = (u : ℂ) := by
      simpa [hd, u, D] using dedekindSteenArg_mul_I K (n + 1) y
    have hker : steenZero (Module.finrank ℚ K) (u : ℂ) =
        ((2 * Real.besselK 0 (c * Real.sqrt ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
      have h2u : 2 * Real.sqrt u = c * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        rw [hu_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
      rw [hd, steenZero_two (by simpa using hu_pos),
        show (2 : ℂ) * (u : ℂ) ^ (1 / 2 : ℂ) = ((2 * Real.sqrt u : ℝ) : ℂ) by
          rw [Real.sqrt_eq_rpow, ofReal_mul, ofReal_ofNat, ofReal_cpow hu_pos.le]
          push_cast; rfl,
        h2u, Complex.besselK_ofReal, ← ofReal_ofNat, ← ofReal_mul]
    change (generalizedDivisor K (- -(r : ℂ)) (n + 1) *
        steenZero (Module.finrank ℚ K)
          (dedekindSteenArg K (n + 1) (Complex.I * (y : ℂ)))).re = _
    conv_lhs =>
      rw [neg_neg, harg, hker, generalizedDivisor_ofReal_eq_re, ← ofReal_mul, ofReal_re]
    ring
  simpa [mul_assoc] using hre.mul_left (1 / 2 : ℝ)

/-- Summability of the real `K_0` series at `z = i` with scaling `4 * π * √((n + 1) / |discr K|)`.
-/
theorem summable_besselK_zero_div_discr (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) (ℓ : ℝ) :
    Summable (fun n : ℕ ↦ (generalizedDivisor K (-(ℓ : ℂ)) (n + 1)).re *
      Real.besselK 0 (4 * Real.pi *
        Real.sqrt (((n + 1 : ℕ) : ℝ) / ((NumberField.discr K).natAbs : ℝ)))) := by
  set D : ℝ := ((NumberField.discr K).natAbs : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  refine (summable_generalizedDivisor_re_mul_besselK_zero K hd (-ℓ)
    (c := 4 * Real.pi / Real.sqrt D) (by positivity)).congr fun n ↦ ?_
  rw [show (-(ℓ : ℂ)) = ((-ℓ : ℝ) : ℂ) by push_cast; rfl]
  congr 2; rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring

/-- Summability of the real `K_0` series at `z = i` with scaling `2 * π * √((n + 1) / m)`. -/
theorem summable_besselK_zero_div_nat (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) {m : ℕ} (hm : 1 ≤ m) (ℓ : ℝ) :
    Summable (fun n : ℕ ↦ (generalizedDivisor K (-(ℓ : ℂ)) (n + 1)).re *
      Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (m : ℝ)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (summable_generalizedDivisor_re_mul_besselK_zero K hd (-ℓ)
    (c := 2 * Real.pi / Real.sqrt (m : ℝ)) (by positivity)).congr fun n ↦ ?_
  rw [show (-(ℓ : ℂ)) = ((-ℓ : ℝ) : ℂ) by push_cast; rfl]
  congr 2; rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring

/-- Strict inequality between the discriminant-normalized `K_0` series at `z = i` and the
`4 * m`-normalized `K_0` series whenever `(NumberField.discr K).natAbs < 4 * m`. -/
theorem tsum_besselK_zero_lt_of_natAbs_discr_lt_four_mul (K : Type*) [Field K] [NumberField K]
    (hd : Module.finrank ℚ K = 2) {m : ℕ} (hD : (NumberField.discr K).natAbs < 4 * m)
    (ℓ : ℝ) :
    (∑' n : ℕ, (generalizedDivisor K (-(ℓ : ℂ)) (n + 1)).re *
      Real.besselK 0 (4 * Real.pi *
        Real.sqrt (((n + 1 : ℕ) : ℝ) / ((NumberField.discr K).natAbs : ℝ)))) <
      ∑' n : ℕ, (generalizedDivisor K (-(ℓ : ℂ)) (n + 1)).re *
        Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (m : ℝ))) := by
  have hm1 : 1 ≤ m := by omega
  set D : ℝ := ((NumberField.discr K).natAbs : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_lt : D < 4 * (m : ℝ) := by simpa [D] using (Nat.cast_lt (α := ℝ)).mpr hD
  have hbessel_lt : ∀ n : ℕ,
      Real.besselK 0 (4 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / D)) <
        Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (m : ℝ))) := fun n ↦ by
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hsqrt : Real.sqrt (((n + 1 : ℕ) : ℝ) / (4 * (m : ℝ))) <
        Real.sqrt (((n + 1 : ℕ) : ℝ) / D) :=
      Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_left hn hD_pos hD_lt)
    have hrew : 2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (m : ℝ)) =
        4 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (4 * (m : ℝ))) := by
      rw [show ((n + 1 : ℕ) : ℝ) / (4 * (m : ℝ)) =
          (1 / 4 : ℝ) * (((n + 1 : ℕ) : ℝ) / (m : ℝ)) by ring,
        Real.sqrt_mul (by norm_num), sqrt_one_quarter]; ring
    have harg_lt : 2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (m : ℝ)) <
        4 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / D) :=
      hrew ▸ mul_lt_mul_of_pos_left hsqrt (by positivity)
    have hpos : 0 < 2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (m : ℝ)) := by positivity
    exact strictAntiOn_besselK_zero hpos (hpos.trans harg_lt) harg_lt
  have hle : ∀ n : ℕ,
      (generalizedDivisor K (-(ℓ : ℂ)) (n + 1)).re *
          Real.besselK 0 (4 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / D)) ≤
        (generalizedDivisor K (-(ℓ : ℂ)) (n + 1)).re *
          Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / (m : ℝ))) := fun n ↦
    mul_le_mul_of_nonneg_left (hbessel_lt n).le
      (by simpa using (generalizedDivisor_ofReal_im_and_re_nonneg K (-ℓ) (n + 1)).2)
  exact Summable.tsum_lt_tsum hle (i := 0) (by simpa using hbessel_lt 0)
    (summable_besselK_zero_div_discr K hd ℓ) (summable_besselK_zero_div_nat K hd hm1 ℓ)

private lemma ofReal_pos_mul_cpow {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) (s : ℂ) :
    ((r : ℂ) * w) ^ s = (r : ℂ) ^ s * w ^ s := by
  have hrw : (r : ℂ) * w ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hw
  have hlog : Complex.log ((r : ℂ) * w) = (Real.log r : ℂ) + Complex.log w := by
    apply Complex.ext
    · simp [log_re, Real.norm_of_nonneg hr.le, Real.log_mul hr.ne' (norm_ne_zero_iff.mpr hw)]
    · simp [log_im, arg_real_mul w hr]
  rw [cpow_def_of_ne_zero hrw, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hr.ne'),
    cpow_def_of_ne_zero hw, hlog, add_mul, Complex.exp_add, Complex.ofReal_log hr.le]

/-- Upper-half-plane rescaling identity when `|discr K| = m`: the `2 * π * √((n + 1) * z / m)`
modified Bessel series equals `dedekindSteenSeries K ℓ (z / 4)`. -/
theorem dedekindSteenSeries_div_four_of_finrank_eq_two_of_discr_eq (K : Type*) [Field K]
    [NumberField K] (hd : Module.finrank ℚ K = 2) {m : ℕ}
    (hD : (NumberField.discr K).natAbs = m) (ℓ : ℂ) {z : ℂ} (hz : 0 < z.im) :
    2 * ∑' n : ℕ, generalizedDivisor K (-ℓ) (n + 1) *
      Complex.besselK 0 (2 * Real.pi * (((n + 1 : ℕ) : ℂ) * z / (m : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-Complex.I * Real.pi / 4)) =
      dedekindSteenSeries K ℓ (z / 4) := by
  have hz4 : 0 < (z / 4).im := by
    rw [show z / 4 = ((1 / 4 : ℝ) : ℂ) * z by push_cast; ring, im_ofReal_mul]; positivity
  have hm_re : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (hD ▸ Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))
  rw [dedekindSteenSeries_of_finrank_eq_two K hd ℓ hz4, hD]
  congr 1; refine tsum_congr fun n ↦ ?_; congr 2
  set w : ℂ := ((n + 1 : ℕ) : ℂ) * z / (m : ℂ)
  have hw_im : 0 < w.im := by
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [show w = ((((n + 1 : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ) * z by dsimp [w]; push_cast; ring,
      im_ofReal_mul]; positivity
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_im
  have hdiv4 : ((n + 1 : ℕ) : ℂ) * (z / 4) / (m : ℂ) = ((1 / 4 : ℝ) : ℂ) * w := by
    dsimp [w]; push_cast; ring
  have hquarter : ((1 / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 1 / 4), ← Real.sqrt_eq_rpow, sqrt_one_quarter]
  rw [hdiv4, ofReal_pos_mul_cpow (by norm_num) hw0, hquarter]; ring

/-- Concrete strict `K_0`-series inequality at `z = i` for `ℚ(√5)` (`m = 5`). -/
theorem tsum_besselK_zero_lt_quadraticAlgebra_five (ℓ : ℝ) :
    (∑' n : ℕ, (generalizedDivisor (QuadraticAlgebra ℚ 5 0) (-(ℓ : ℂ)) (n + 1)).re *
      Real.besselK 0 (4 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / 5))) <
      ∑' n : ℕ, (generalizedDivisor (QuadraticAlgebra ℚ 5 0) (-(ℓ : ℂ)) (n + 1)).re *
        Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / 5)) := by
  simpa using tsum_besselK_zero_lt_of_natAbs_discr_lt_four_mul (QuadraticAlgebra ℚ 5 0)
    (finrank_quadraticAlgebra 5 0) (m := 5) (by simp) ℓ

/-- Concrete strict `K_0`-series inequality at `z = i` for `ℚ(√(-3))` (`m = 3`). -/
theorem tsum_besselK_zero_lt_quadraticAlgebra_neg_three (ℓ : ℝ) :
    (∑' n : ℕ, (generalizedDivisor (QuadraticAlgebra ℚ (-3) 0) (-(ℓ : ℂ)) (n + 1)).re *
      Real.besselK 0 (4 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / 3))) <
      ∑' n : ℕ, (generalizedDivisor (QuadraticAlgebra ℚ (-3) 0) (-(ℓ : ℂ)) (n + 1)).re *
        Real.besselK 0 (2 * Real.pi * Real.sqrt (((n + 1 : ℕ) : ℝ) / 3)) := by
  simpa using tsum_besselK_zero_lt_of_natAbs_discr_lt_four_mul (QuadraticAlgebra ℚ (-3) 0)
    (finrank_quadraticAlgebra (-3) 0) (m := 3) (by simp) ℓ

end Papers.arxiv_2407_03660

end
