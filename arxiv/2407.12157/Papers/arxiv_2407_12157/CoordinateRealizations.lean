module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. S. Chung, H. Hassanabadi, L. M. Nieto,
   S. Zarrinkamar, "Parity-deformed $sl(2,R)$, $su(2)$ and $so(3)$ Algebras: a Basis for Quantum
   Optics and Quantum Communications Applications", arXiv:2407.12157 (v3),
   https://arxiv.org/abs/2407.12157. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12157.DeformedNumbers
public import Papers.arxiv_2407_12157.SingleModeWigner
public import PaperLib.Analysis.OrthogonalPolynomials.DunklOperator
public import PaperLib.Algebra.Polynomial.Parity
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinate Realizations of the Single-Mode Wigner Algebra

Coordinate realizations on `ℝ[X]` for the ordinary boson and single-mode Wigner algebras:
* Ordinary boson monomial (`a = ∂_x`, `a† = x`, `N = x ∂_x`) and quasi-polynomial
  (`descPochhammer ℝ n`, Gamma ratio identity) realizations.
* Wigner monomial realization (`a = ∂_x + (1 / x)(ν - ν R)`, `a† = x`, `N = x ∂_x`,
  `R = (-1)^{x ∂_x}`).
* `Z₂`-graded quasi-polynomial basis `wignerQuasiPoly ν n`, sharp `ℝ`-linear repair on
  `wignerQuasiPolyBasis ν`, and Erratum 1 refutations for the literal bivariate shift operators.

## Source correspondence

`main.tex` (`arXiv:2407.12157v3`), Section 2 (coordinate
realizations, Subsections 2.1–2.2, labels `finite`, `Gaussian`, `loweringandraising`, `samaholl`).

## Formalization notes

In Subsection 2.2 (`loweringandraising`, `samaholl`), `a = T_ν e^{∂_x} - 1` and
`a† = (x - ν) T_ν e^{-∂_x}` satisfy `[a, a†] F = (1 + 2ν) F` identically, refuting
`[a, a†] ϕ_n^ν = (1 + 2ν R) ϕ_n^ν` and `N = a† a - ν + ν R` on odd `n` whenever `ν ≠ 0`
(`erratum_quasiPoly_comm_false`, `erratum_quasiPoly_num_false`, `wignerQuasi_isSingleModeWigner`).
-/

public section

namespace Papers.arxiv_2407_12157

open Polynomial

section OrdinaryBoson

/-- Defining relations of the ordinary single-mode boson algebra in a unital ring `A`:
`[a, ad] = 1`, `[N, ad] = ad`, and `[N, a] = -a`. -/
structure IsOrdinaryBoson {A : Type*} [Ring A] (a ad N : A) : Prop where
  comm_a_ad : a * ad - ad * a = 1
  comm_N_ad : N * ad - ad * N = ad
  comm_N_a : N * a - a * N = -a

/-- `IsOrdinaryBoson` is preserved under ring homomorphisms. -/
theorem IsOrdinaryBoson.map {A B : Type*} [Ring A] [Ring B] {a ad N : A}
    (h : IsOrdinaryBoson a ad N) (φ : A →+* B) : IsOrdinaryBoson (φ a) (φ ad) (φ N) where
  comm_a_ad := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_a_ad, map_one]
  comm_N_ad := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_N_ad]
  comm_N_a := by rw [← map_mul, ← map_mul, ← map_sub, h.comm_N_a, map_neg]

/-- Setting `ν = 0` in `IsSingleModeWigner` recovers `IsOrdinaryBoson`. -/
theorem IsSingleModeWigner.toIsOrdinaryBoson {𝕜 A : Type*} [CommRing 𝕜] [Ring A] [Algebra 𝕜 A]
    {a ad N R : A} (h : IsSingleModeWigner (0 : 𝕜) a ad N R) : IsOrdinaryBoson a ad N where
  comm_a_ad := by simpa using h.comm_a_ad
  comm_N_ad := h.comm_N_ad
  comm_N_a := h.comm_N_a

private theorem isOrdinaryBoson_of_mul {A : Type*} [Ring A] {a ad N : A}
    (hcomm : a * ad - ad * a = 1) (hN : N = ad * a) : IsOrdinaryBoson a ad N where
  comm_a_ad := hcomm
  comm_N_ad := by subst hN; rw [mul_assoc, ← mul_sub, hcomm, mul_one]
  comm_N_a := by
    subst hN
    have hneg : ad * a - a * ad = -1 := by rw [← hcomm]; abel
    rw [← mul_assoc, ← sub_mul, hneg, neg_mul, one_mul]

end OrdinaryBoson

section BosonMonomial

/-- Monomial-basis annihilation operator `a = ∂_x` on `ℝ[X]`. -/
noncomputable def bosonMonoA : Module.End ℝ ℝ[X] := Polynomial.derivative

/-- Definitional unfolding of `bosonMonoA`. -/
theorem bosonMonoA_def : bosonMonoA = Polynomial.derivative := by rfl

/-- Applying `bosonMonoA` computes the formal polynomial derivative. -/
@[simp] theorem bosonMonoA_apply (p : ℝ[X]) : bosonMonoA p = p.derivative := by rfl

/-- Monomial-basis creation operator `a† = x` on `ℝ[X]`. -/
noncomputable def bosonMonoAd : Module.End ℝ ℝ[X] := LinearMap.mulLeft ℝ (X : ℝ[X])

/-- Definitional unfolding of `bosonMonoAd`. -/
theorem bosonMonoAd_def : bosonMonoAd = LinearMap.mulLeft ℝ (X : ℝ[X]) := by rfl

/-- Applying `bosonMonoAd` multiplies by `X`. -/
@[simp] theorem bosonMonoAd_apply (p : ℝ[X]) : bosonMonoAd p = X * p := by rfl

/-- Monomial-basis number operator `N = x ∂_x` on `ℝ[X]`. -/
noncomputable def bosonMonoN : Module.End ℝ ℝ[X] := bosonMonoAd * bosonMonoA

/-- Definitional unfolding of `bosonMonoN`. -/
theorem bosonMonoN_def : bosonMonoN = bosonMonoAd * bosonMonoA := by rfl

/-- Applying `bosonMonoN` computes `X * p.derivative`. -/
@[simp] theorem bosonMonoN_apply (p : ℝ[X]) : bosonMonoN p = X * p.derivative := by rfl

/-- Ground state condition `a (1) = 0` for the monomial boson realization. -/
theorem bosonMonoA_one : bosonMonoA 1 = 0 := by simp

/-- Action of `bosonMonoA` on `X ^ n`: `∂_x (X^n) = n • X^(n - 1)`. -/
theorem bosonMonoA_X_pow (n : ℕ) : bosonMonoA ((X : ℝ[X]) ^ n) = (n : ℝ) • X ^ (n - 1) := by
  rw [bosonMonoA_apply, derivative_X_pow, smul_eq_C_mul, C_eq_natCast]

/-- Action of `bosonMonoAd` on `X ^ n`: `x (X^n) = X^(n + 1)`. -/
theorem bosonMonoAd_X_pow (n : ℕ) : bosonMonoAd ((X : ℝ[X]) ^ n) = X ^ (n + 1) := by
  rw [bosonMonoAd_apply, pow_succ']

/-- Action of `bosonMonoN` on `X ^ n`: `x ∂_x (X^n) = n • X^n`. -/
theorem bosonMonoN_X_pow (n : ℕ) : bosonMonoN ((X : ℝ[X]) ^ n) = (n : ℝ) • X ^ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [bosonMonoN_apply, derivative_X_pow, Nat.add_sub_cancel, mul_left_comm, ← pow_succ',
      ← smul_eq_C_mul]

/-- The monomial operators `(bosonMonoA, bosonMonoAd, bosonMonoN)` realize `IsOrdinaryBoson`. -/
theorem bosonMono_isOrdinaryBoson : IsOrdinaryBoson bosonMonoA bosonMonoAd bosonMonoN := by
  refine isOrdinaryBoson_of_mul (LinearMap.ext fun p ↦ ?_) rfl
  simp [mul_apply_eq_comp, derivative_mul]

end BosonMonomial

section BosonQuasiPolynomial

/-- Gamma-function representation of `descPochhammer ℝ n` whenever
`Real.Gamma (x + 1 - n) ≠ 0`. -/
theorem quasiPoly_gamma_eval_of_ne_zero {x : ℝ} {n : ℕ} (hx : Real.Gamma (x + 1 - n) ≠ 0) :
    Real.Gamma (x + 1) / Real.Gamma (x + 1 - n) = (descPochhammer ℝ n).eval x := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, descPochhammer_zero, eval_one]
    exact div_self (by simpa using hx)
  | succ k ih =>
    have hsub : x + 1 - ((k + 1 : ℕ) : ℝ) = x - k := by push_cast; ring
    have hxn : x - k ≠ 0 := fun h0 ↦ hx (by rw [hsub, h0, Real.Gamma_zero])
    have hgx : Real.Gamma (x + 1 - k) = (x - k) * Real.Gamma (x + 1 - ((k + 1 : ℕ) : ℝ)) := by
      rw [show x + 1 - k = (x + 1 - ((k + 1 : ℕ) : ℝ)) + 1 by push_cast; ring,
        Real.Gamma_add_one (hsub ▸ hxn), hsub]
    have hih := ih (by rw [hgx]; exact mul_ne_zero hxn hx)
    rw [descPochhammer_succ_eval, ← hih, hgx]; field_simp

/-- Gamma-function representation of `descPochhammer ℝ n` on `0 < x + 1 - n`. -/
theorem quasiPoly_gamma_eval {x : ℝ} (n : ℕ) (hx : 0 < x + 1 - n) :
    Real.Gamma (x + 1) / Real.Gamma (x + 1 - n) = (descPochhammer ℝ n).eval x :=
  quasiPoly_gamma_eval_of_ne_zero (Real.Gamma_pos_of_pos hx).ne'

/-- Forward shift endomorphism `p ↦ p.comp (X + 1)` (`e^{∂_x}`) on `ℝ[X]`. -/
noncomputable def shiftPlusLM : Module.End ℝ ℝ[X] where
  toFun p := p.comp (X + 1)
  map_add' _ _ := add_comp
  map_smul' _ _ := by simp [smul_eq_C_mul, mul_comp]

/-- Definitional unfolding of `shiftPlusLM`. -/
theorem shiftPlusLM_def :
    shiftPlusLM =
      { toFun := fun p : ℝ[X] ↦ p.comp (X + 1)
        map_add' := fun _ _ ↦ add_comp
        map_smul' := fun _ _ ↦ by simp [smul_eq_C_mul, mul_comp] } := by rfl

/-- Applying `shiftPlusLM` shifts `X` to `X + 1`. -/
@[simp] theorem shiftPlusLM_apply (p : ℝ[X]) : shiftPlusLM p = p.comp (X + 1) := by rfl

/-- Backward shift endomorphism `p ↦ p.comp (X - 1)` (`e^{-∂_x}`) on `ℝ[X]`. -/
noncomputable def shiftMinusLM : Module.End ℝ ℝ[X] where
  toFun p := p.comp (X - 1)
  map_add' _ _ := add_comp
  map_smul' _ _ := by simp [smul_eq_C_mul, mul_comp]

/-- Definitional unfolding of `shiftMinusLM`. -/
theorem shiftMinusLM_def :
    shiftMinusLM =
      { toFun := fun p : ℝ[X] ↦ p.comp (X - 1)
        map_add' := fun _ _ ↦ add_comp
        map_smul' := fun _ _ ↦ by simp [smul_eq_C_mul, mul_comp] } := by rfl

/-- Applying `shiftMinusLM` shifts `X` to `X - 1`. -/
@[simp] theorem shiftMinusLM_apply (p : ℝ[X]) : shiftMinusLM p = p.comp (X - 1) := by rfl

/-- Forward and backward shifts satisfy `shiftPlusLM * shiftMinusLM = 1`. -/
theorem shiftPlusLM_mul_shiftMinusLM : shiftPlusLM * shiftMinusLM = 1 :=
  LinearMap.ext fun p ↦ by simp [mul_apply_eq_comp, comp_assoc]

/-- Backward and forward shifts satisfy `shiftMinusLM * shiftPlusLM = 1`. -/
theorem shiftMinusLM_mul_shiftPlusLM : shiftMinusLM * shiftPlusLM = 1 :=
  LinearMap.ext fun p ↦ by simp [mul_apply_eq_comp, comp_assoc]

/-- Quasi-polynomial boson annihilation operator `a = e^{∂_x} - 1` on `ℝ[X]`. -/
noncomputable def bosonQuasiA : Module.End ℝ ℝ[X] := shiftPlusLM - 1

/-- Definitional unfolding of `bosonQuasiA`. -/
theorem bosonQuasiA_def : bosonQuasiA = shiftPlusLM - 1 := by rfl

/-- Applying `bosonQuasiA` computes the forward difference `p(X + 1) - p(X)`. -/
@[simp] theorem bosonQuasiA_apply (p : ℝ[X]) : bosonQuasiA p = p.comp (X + 1) - p := by rfl

/-- Quasi-polynomial boson creation operator `a† = x e^{-∂_x}` on `ℝ[X]`. -/
noncomputable def bosonQuasiAd : Module.End ℝ ℝ[X] :=
  LinearMap.mulLeft ℝ (X : ℝ[X]) * shiftMinusLM

/-- Definitional unfolding of `bosonQuasiAd`. -/
theorem bosonQuasiAd_def :
    bosonQuasiAd = LinearMap.mulLeft ℝ (X : ℝ[X]) * shiftMinusLM := by rfl

/-- Applying `bosonQuasiAd` computes `X * p(X - 1)`. -/
@[simp] theorem bosonQuasiAd_apply (p : ℝ[X]) : bosonQuasiAd p = X * p.comp (X - 1) := by rfl

/-- Quasi-polynomial boson number operator `N = x (1 - e^{-∂_x})` on `ℝ[X]`. -/
noncomputable def bosonQuasiN : Module.End ℝ ℝ[X] :=
  LinearMap.mulLeft ℝ (X : ℝ[X]) * (1 - shiftMinusLM)

/-- Definitional unfolding of `bosonQuasiN`. -/
theorem bosonQuasiN_def :
    bosonQuasiN = LinearMap.mulLeft ℝ (X : ℝ[X]) * (1 - shiftMinusLM) := by rfl

/-- Applying `bosonQuasiN` computes `X * (p - p(X - 1))`. -/
@[simp] theorem bosonQuasiN_apply (p : ℝ[X]) : bosonQuasiN p = X * (p - p.comp (X - 1)) := by rfl

/-- Identity `N = a† a` for the ordinary quasi-polynomial boson operators. -/
theorem bosonQuasiN_eq_ad_mul_a : bosonQuasiN = bosonQuasiAd * bosonQuasiA := by
  rw [bosonQuasiN_def, bosonQuasiAd_def, bosonQuasiA_def, mul_sub, mul_one, mul_sub, mul_one,
    mul_assoc, shiftMinusLM_mul_shiftPlusLM, mul_one]

/-- Ground state condition `a (1) = 0` for `bosonQuasiA`. -/
theorem bosonQuasiA_one : bosonQuasiA 1 = 0 := by simp

/-- Action of `bosonQuasiA` on `descPochhammer ℝ n`: `a ϕ_n = n • ϕ_{n - 1}`. -/
theorem bosonQuasiA_descPochhammer (n : ℕ) :
    bosonQuasiA (descPochhammer ℝ n) = (n : ℝ) • descPochhammer ℝ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hs (q : ℝ[X]) : (q.comp (X - 1)).comp (X + 1) = q := by
      simpa [mul_apply_eq_comp] using LinearMap.congr_fun shiftPlusLM_mul_shiftMinusLM q
    have hcomp := congr_arg (fun q : ℝ[X] ↦ q.comp (X + 1))
      (descPochhammer_succ_comp_X_sub_one ℝ m)
    have h3 : ((m + (1 : ℝ[X])) • (descPochhammer ℝ m).comp (X - 1)).comp (X + 1) =
        ((m + 1 : ℕ) : ℝ) • descPochhammer ℝ m := by
      rw [smul_eq_mul, mul_comp, add_comp, natCast_comp, one_comp, hs, ← C_eq_natCast,
        ← C_1, ← map_add, ← smul_eq_C_mul]; push_cast; rfl
    rw [sub_comp, hs, h3] at hcomp
    rw [bosonQuasiA_apply, Nat.add_sub_cancel, eq_add_of_sub_eq hcomp.symm]; abel

/-- Action of `bosonQuasiAd` on `descPochhammer ℝ n`: `a† ϕ_n = ϕ_{n + 1}`. -/
theorem bosonQuasiAd_descPochhammer (n : ℕ) :
    bosonQuasiAd (descPochhammer ℝ n) = descPochhammer ℝ (n + 1) := by
  rw [bosonQuasiAd_apply, ← descPochhammer_succ_left]

/-- Action of `bosonQuasiN` on `descPochhammer ℝ n`: `N ϕ_n = n • ϕ_n`. -/
theorem bosonQuasiN_descPochhammer (n : ℕ) :
    bosonQuasiN (descPochhammer ℝ n) = (n : ℝ) • descPochhammer ℝ n := by
  rw [bosonQuasiN_eq_ad_mul_a, mul_apply_eq_comp, bosonQuasiA_descPochhammer]
  cases n with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, map_smul, bosonQuasiAd_descPochhammer]

/-- The ordinary quasi-polynomial operators realize `IsOrdinaryBoson` on `ℝ[X]`. -/
theorem bosonQuasi_isOrdinaryBoson :
    IsOrdinaryBoson bosonQuasiA bosonQuasiAd bosonQuasiN := by
  refine isOrdinaryBoson_of_mul (LinearMap.ext fun p ↦ ?_) bosonQuasiN_eq_ad_mul_a
  have hs1 : (p.comp (X - 1)).comp (X + 1) = p := by
    simpa [mul_apply_eq_comp] using LinearMap.congr_fun shiftPlusLM_mul_shiftMinusLM p
  have hs2 : (p.comp (X + 1)).comp (X - 1) = p := by
    simpa [mul_apply_eq_comp] using LinearMap.congr_fun shiftMinusLM_mul_shiftPlusLM p
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self, bosonQuasiA_apply,
    bosonQuasiAd_apply, mul_comp, sub_comp, X_comp, hs1, hs2, mul_sub]
  ring

end BosonQuasiPolynomial

section WignerMonomial

/-- Monomial-basis Wigner annihilation operator `a = ∂_x + (1 / x)(ν - ν R)`
(`Polynomial.dunklOpLM ν`) on `ℝ[X]`. -/
noncomputable def wignerMonoA (ν : ℝ) : Module.End ℝ ℝ[X] := Polynomial.dunklOpLM ν

/-- Definitional unfolding of `wignerMonoA`. -/
theorem wignerMonoA_def (ν : ℝ) : wignerMonoA ν = Polynomial.dunklOpLM ν := by rfl

/-- Applying `wignerMonoA ν` computes `Polynomial.dunklOp ν`. -/
@[simp] theorem wignerMonoA_apply (ν : ℝ) (p : ℝ[X]) : wignerMonoA ν p = dunklOp ν p :=
  Polynomial.dunklOpLM_apply ν p

/-- Monomial-basis Wigner creation operator `a† = x` on `ℝ[X]`. -/
noncomputable def wignerMonoAd : Module.End ℝ ℝ[X] := LinearMap.mulLeft ℝ (X : ℝ[X])

/-- Definitional unfolding of `wignerMonoAd`. -/
theorem wignerMonoAd_def : wignerMonoAd = LinearMap.mulLeft ℝ (X : ℝ[X]) := by rfl

/-- Applying `wignerMonoAd` multiplies by `X`. -/
@[simp] theorem wignerMonoAd_apply (p : ℝ[X]) : wignerMonoAd p = X * p := by rfl

/-- Monomial-basis Wigner number operator `N = x ∂_x` on `ℝ[X]`. -/
noncomputable def wignerMonoN : Module.End ℝ ℝ[X] :=
  LinearMap.mulLeft ℝ (X : ℝ[X]) * Polynomial.derivative

/-- Definitional unfolding of `wignerMonoN`. -/
theorem wignerMonoN_def :
    wignerMonoN = LinearMap.mulLeft ℝ (X : ℝ[X]) * Polynomial.derivative := by rfl

/-- Applying `wignerMonoN` computes `X * p.derivative`. -/
@[simp] theorem wignerMonoN_apply (p : ℝ[X]) : wignerMonoN p = X * p.derivative := by rfl

/-- Monomial-basis Wigner reflection operator `R = (-1)^{x ∂_x}` (`p ↦ p(-X)`) on `ℝ[X]`. -/
noncomputable def wignerMonoR : Module.End ℝ ℝ[X] :=
  (Polynomial.compNegXAlgEquiv : ℝ[X] ≃ₐ[ℝ] ℝ[X]).toLinearMap

/-- Definitional unfolding of `wignerMonoR`. -/
theorem wignerMonoR_def :
    wignerMonoR = (Polynomial.compNegXAlgEquiv : ℝ[X] ≃ₐ[ℝ] ℝ[X]).toLinearMap := by rfl

/-- Applying `wignerMonoR` substitutes `-X` for `X`. -/
@[simp] theorem wignerMonoR_apply (p : ℝ[X]) : wignerMonoR p = p.comp (-X) :=
  Polynomial.compNegXAlgEquiv_apply p

/-- Action of `wignerMonoA ν` on `X ^ n`: `a (X^n) = [n]_ν • X^(n - 1)`. -/
theorem wignerMonoA_X_pow (ν : ℝ) (n : ℕ) :
    wignerMonoA ν ((X : ℝ[X]) ^ n) = dunklGamma ν n • X ^ (n - 1) := by
  ext k
  rw [wignerMonoA_apply, coeff_dunklOp_eq_dunklGamma, smul_eq_C_mul, coeff_C_mul]
  cases n with
  | zero => simp [coeff_one]
  | succ m => rw [Nat.add_sub_cancel, coeff_X_pow, coeff_X_pow]; by_cases hk : k = m <;> simp [hk]

/-- Action of `wignerMonoAd` on `X ^ n`: `a† (X^n) = X^(n + 1)`. -/
theorem wignerMonoAd_X_pow (n : ℕ) : wignerMonoAd ((X : ℝ[X]) ^ n) = X ^ (n + 1) := by
  rw [wignerMonoAd_apply, pow_succ']

/-- Action of `wignerMonoN` on `X ^ n`: `N (X^n) = n • X^n`. -/
theorem wignerMonoN_X_pow (n : ℕ) : wignerMonoN ((X : ℝ[X]) ^ n) = (n : ℝ) • X ^ n := by
  simpa [wignerMonoN_apply] using bosonMonoN_X_pow n

/-- Action of `wignerMonoR` on `X ^ n`: `R (X^n) = (-1)^n • X^n`. -/
theorem wignerMonoR_X_pow (n : ℕ) : wignerMonoR ((X : ℝ[X]) ^ n) = (-1 : ℝ) ^ n • X ^ n := by
  rw [wignerMonoR_apply, pow_comp, X_comp, neg_pow, smul_eq_C_mul, map_pow, map_neg, map_one]

/-- Operator factoring identity `a† a = N + ν (1 - R)` for the monomial Wigner realization. -/
theorem wignerMonoAd_mul_wignerMonoA (ν : ℝ) :
    wignerMonoAd * wignerMonoA ν = wignerMonoN + ν • (1 - wignerMonoR) := by
  refine LinearMap.ext fun p ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    one_apply_eq_self, wignerMonoAd_apply, wignerMonoA_apply, wignerMonoN_apply,
    wignerMonoR_apply, dunklOp_def, mul_add, ← mul_assoc, mul_comm X (C ν), smul_eq_C_mul]
  rw [mul_assoc (C ν), X_mul_divX_sub_comp_neg_X]

/-- The monomial Wigner operators satisfy `IsSingleModeWigner ν` for every `ν : ℝ`. -/
theorem wignerMono_isSingleModeWigner (ν : ℝ) :
    IsSingleModeWigner ν (wignerMonoA ν) wignerMonoAd wignerMonoN wignerMonoR where
  comm_a_ad := LinearMap.ext fun p ↦ by
    simp [mul_apply_eq_comp, dunklOp_X_mul, smul_eq_C_mul]; ring
  comm_N_ad := LinearMap.ext fun p ↦ by simp [mul_apply_eq_comp, derivative_mul]; ring
  comm_N_a := by
    refine (basisMonomials ℝ).ext fun n ↦ ?_
    simp only [coe_basisMonomials, monomial_one_right_eq_X_pow]
    cases n with
    | zero => simp
    | succ m =>
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply,
        wignerMonoA_X_pow, wignerMonoN_X_pow, Nat.add_sub_cancel, map_smul, smul_smul, ← sub_smul,
        ← neg_smul]
      congr 1; push_cast; ring
  R_sq := LinearMap.ext fun p ↦ by simp [mul_apply_eq_comp, comp_assoc]
  anticomm_R_a := LinearMap.ext fun p ↦ by simp [mul_apply_eq_comp, dunklOp_comp_neg_X]
  anticomm_ad_R := LinearMap.ext fun p ↦ by simp [mul_apply_eq_comp, mul_comp]
  comm_N_R := LinearMap.ext fun p ↦ by simp [mul_apply_eq_comp, mul_comp, derivative_comp]

end WignerMonomial

section WignerQuasiPolynomial

/-- `Z₂`-graded quasi-polynomial `ϕ_n^ν(x) = ∏_{k < n} (x - k - ν(-1)^k)` in `ℝ[X]`. -/
noncomputable def wignerQuasiPoly (ν : ℝ) (n : ℕ) : ℝ[X] :=
  ∏ k ∈ Finset.range n, (X - C ((k : ℝ) + ν * (-1 : ℝ) ^ k))

/-- Definitional unfolding of `wignerQuasiPoly`. -/
theorem wignerQuasiPoly_def (ν : ℝ) (n : ℕ) :
    wignerQuasiPoly ν n = ∏ k ∈ Finset.range n, (X - C ((k : ℝ) + ν * (-1 : ℝ) ^ k)) := by rfl

/-- Base value `ϕ_0^ν(x) = 1`. -/
theorem wignerQuasiPoly_zero (ν : ℝ) : wignerQuasiPoly ν 0 = 1 := by simp [wignerQuasiPoly_def]

/-- Linear value `ϕ_1^ν(x) = X - C ν`. -/
theorem wignerQuasiPoly_one (ν : ℝ) : wignerQuasiPoly ν 1 = X - C ν := by
  simp [wignerQuasiPoly_def]

/-- Step recurrence `ϕ_{n + 1}^ν(x) = ϕ_n^ν(x) * (X - C (n + ν (-1)^n))`. -/
theorem wignerQuasiPoly_succ (ν : ℝ) (n : ℕ) :
    wignerQuasiPoly ν (n + 1) = wignerQuasiPoly ν n * (X - C ((n : ℝ) + ν * (-1 : ℝ) ^ n)) := by
  rw [wignerQuasiPoly_def, Finset.prod_range_succ, ← wignerQuasiPoly_def]

/-- Every `wignerQuasiPoly ν n` is monic. -/
theorem wignerQuasiPoly_monic (ν : ℝ) (n : ℕ) : (wignerQuasiPoly ν n).Monic :=
  wignerQuasiPoly_def ν n ▸ monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _

/-- Every `wignerQuasiPoly ν n` is nonzero. -/
theorem wignerQuasiPoly_ne_zero (ν : ℝ) (n : ℕ) : wignerQuasiPoly ν n ≠ 0 :=
  (wignerQuasiPoly_monic ν n).ne_zero

/-- The natural degree of `wignerQuasiPoly ν n` equals `n`. -/
theorem wignerQuasiPoly_natDegree (ν : ℝ) (n : ℕ) : (wignerQuasiPoly ν n).natDegree = n := by
  refine (wignerQuasiPoly_def ν n ▸ natDegree_prod_of_monic _ _ fun _ _ ↦
    monic_X_sub_C _).trans ?_
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

/-- The degree of `wignerQuasiPoly ν n` equals `(n : WithBot ℕ)`. -/
theorem wignerQuasiPoly_degree (ν : ℝ) (n : ℕ) : (wignerQuasiPoly ν n).degree = n := by
  rw [degree_eq_natDegree (wignerQuasiPoly_ne_zero ν n), wignerQuasiPoly_natDegree]

private theorem wignerQuasiPoly_shift_minus (ν : ℝ) (n : ℕ) :
    (X - C ν) * (wignerQuasiPoly (-ν) n).comp (X - 1) = wignerQuasiPoly ν (n + 1) := by
  induction n with
  | zero => rw [wignerQuasiPoly_zero, one_comp, mul_one, wignerQuasiPoly_one]
  | succ k ih =>
    rw [wignerQuasiPoly_succ (-ν) k, mul_comp, ← mul_assoc, ih, wignerQuasiPoly_succ ν (k + 1)]
    congr 1
    rw [sub_comp, X_comp, C_comp, sub_sub, ← C_1, ← map_add C]
    congr 2; rw [pow_succ]; push_cast; ring

private theorem wignerQuasiPoly_shift_plus (ν : ℝ) (n : ℕ) :
    (wignerQuasiPoly (-ν) (n + 1)).comp (X + 1) = (X + C (1 + ν)) * wignerQuasiPoly ν n := by
  induction n with
  | zero =>
    rw [wignerQuasiPoly_one, wignerQuasiPoly_zero, mul_one, sub_comp, X_comp, C_comp, map_neg,
      sub_neg_eq_add, add_assoc, ← C_1, ← map_add C]
  | succ k ih =>
    rw [wignerQuasiPoly_succ (-ν) (k + 1), mul_comp, ih, mul_assoc, wignerQuasiPoly_succ ν k]
    congr 1
    have hC : (1 : ℝ[X]) - C (((k + 1 : ℕ) : ℝ) + (-ν) * (-1 : ℝ) ^ (k + 1)) =
        -C ((k : ℝ) + ν * (-1 : ℝ) ^ k) := by
      rw [← C_1, ← map_sub, ← map_neg]; congr 1; rw [pow_succ]; push_cast; ring
    rw [sub_comp, X_comp, C_comp, add_sub_assoc, hC, ← sub_eq_add_neg]

private noncomputable def wignerQuasiSeq (ν : ℝ) : Polynomial.Sequence ℝ :=
  ⟨wignerQuasiPoly ν, wignerQuasiPoly_degree ν⟩

/-- The `Z₂`-graded quasi-polynomials `{ϕ_n^ν}_{n ∈ ℕ}` form an `ℝ`-basis of `ℝ[X]`. -/
noncomputable def wignerQuasiPolyBasis (ν : ℝ) : Module.Basis ℕ ℝ ℝ[X] :=
  (wignerQuasiSeq ν).basis fun n ↦
    (show (wignerQuasiPoly ν n).leadingCoeff = 1 from (wignerQuasiPoly_monic ν n).leadingCoeff) ▸
      isUnit_one

/-- Evaluation of `wignerQuasiPolyBasis ν` at index `n` returns `wignerQuasiPoly ν n`. -/
@[simp] theorem wignerQuasiPolyBasis_apply (ν : ℝ) (n : ℕ) :
    wignerQuasiPolyBasis ν n = wignerQuasiPoly ν n := Sequence.basis_eq_self _ _ n

/-- Sharp `ℝ`-linear Wigner annihilation operator on `ℝ[X]` (`a ϕ_n^ν = [n]_ν ϕ_{n - 1}^ν`). -/
noncomputable def wignerQuasiA (ν : ℝ) : Module.End ℝ ℝ[X] :=
  (wignerQuasiPolyBasis ν).constr ℝ fun n ↦ dunklGamma ν n • wignerQuasiPoly ν (n - 1)

/-- Definitional unfolding of `wignerQuasiA`. -/
theorem wignerQuasiA_def (ν : ℝ) :
    wignerQuasiA ν =
      (wignerQuasiPolyBasis ν).constr ℝ fun n ↦ dunklGamma ν n • wignerQuasiPoly ν (n - 1) := by
  rfl

/-- Action of `wignerQuasiA ν` on `wignerQuasiPoly ν n`. -/
@[simp] theorem wignerQuasiA_basis (ν : ℝ) (n : ℕ) :
    wignerQuasiA ν (wignerQuasiPoly ν n) = dunklGamma ν n • wignerQuasiPoly ν (n - 1) := by
  simpa [wignerQuasiA_def] using (wignerQuasiPolyBasis ν).constr_basis ℝ _ n

/-- Sharp `ℝ`-linear Wigner creation operator on `ℝ[X]` (`a† ϕ_n^ν = ϕ_{n + 1}^ν`). -/
noncomputable def wignerQuasiAd (ν : ℝ) : Module.End ℝ ℝ[X] :=
  (wignerQuasiPolyBasis ν).constr ℝ fun n ↦ wignerQuasiPoly ν (n + 1)

/-- Definitional unfolding of `wignerQuasiAd`. -/
theorem wignerQuasiAd_def (ν : ℝ) :
    wignerQuasiAd ν =
      (wignerQuasiPolyBasis ν).constr ℝ fun n ↦ wignerQuasiPoly ν (n + 1) := by rfl

/-- Action of `wignerQuasiAd ν` on `wignerQuasiPoly ν n`. -/
@[simp] theorem wignerQuasiAd_basis (ν : ℝ) (n : ℕ) :
    wignerQuasiAd ν (wignerQuasiPoly ν n) = wignerQuasiPoly ν (n + 1) := by
  simpa [wignerQuasiAd_def] using (wignerQuasiPolyBasis ν).constr_basis ℝ _ n

/-- Repeated application of `wignerQuasiAd ν` to `1` generates `ϕ_n^ν = (a†)^n 1`. -/
theorem wignerQuasiAd_pow_one (ν : ℝ) (n : ℕ) :
    (wignerQuasiAd ν ^ n) 1 = wignerQuasiPoly ν n := by
  induction n with
  | zero => simp [wignerQuasiPoly_zero]
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, wignerQuasiAd_basis]

/-- Sharp `ℝ`-linear Wigner number operator on `ℝ[X]` (`N ϕ_n^ν = n ϕ_n^ν`). -/
noncomputable def wignerQuasiN (ν : ℝ) : Module.End ℝ ℝ[X] :=
  (wignerQuasiPolyBasis ν).constr ℝ fun n ↦ (n : ℝ) • wignerQuasiPoly ν n

/-- Definitional unfolding of `wignerQuasiN`. -/
theorem wignerQuasiN_def (ν : ℝ) :
    wignerQuasiN ν =
      (wignerQuasiPolyBasis ν).constr ℝ fun n ↦ (n : ℝ) • wignerQuasiPoly ν n := by rfl

/-- Action of `wignerQuasiN ν` on `wignerQuasiPoly ν n`. -/
@[simp] theorem wignerQuasiN_basis (ν : ℝ) (n : ℕ) :
    wignerQuasiN ν (wignerQuasiPoly ν n) = (n : ℝ) • wignerQuasiPoly ν n := by
  simpa [wignerQuasiN_def] using (wignerQuasiPolyBasis ν).constr_basis ℝ _ n

/-- `Z₂`-grading parity operator `R` on `ℝ[X]` (`R ϕ_n^ν = (-1)^n ϕ_n^ν`). -/
noncomputable def wignerQuasiR (ν : ℝ) : Module.End ℝ ℝ[X] :=
  (wignerQuasiPolyBasis ν).constr ℝ fun n ↦ (-1 : ℝ) ^ n • wignerQuasiPoly ν n

/-- Definitional unfolding of `wignerQuasiR`. -/
theorem wignerQuasiR_def (ν : ℝ) :
    wignerQuasiR ν =
      (wignerQuasiPolyBasis ν).constr ℝ fun n ↦ (-1 : ℝ) ^ n • wignerQuasiPoly ν n := by rfl

/-- Action of `wignerQuasiR ν` on `wignerQuasiPoly ν n`. -/
@[simp] theorem wignerQuasiR_basis (ν : ℝ) (n : ℕ) :
    wignerQuasiR ν (wignerQuasiPoly ν n) = (-1 : ℝ) ^ n • wignerQuasiPoly ν n := by
  simpa [wignerQuasiR_def] using (wignerQuasiPolyBasis ν).constr_basis ℝ _ n

/-- Corrected operator identity `a† a = N + ν (1 - R)` for the sharp quasi-polynomial
operators. -/
theorem wignerQuasiAd_mul_wignerQuasiA (ν : ℝ) :
    wignerQuasiAd ν * wignerQuasiA ν = wignerQuasiN ν + ν • (1 - wignerQuasiR ν) := by
  refine (wignerQuasiPolyBasis ν).ext fun n ↦ ?_; rw [wignerQuasiPolyBasis_apply]
  cases n with
  | zero => simp
  | succ k =>
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      one_apply_eq_self, wignerQuasiA_basis, Nat.add_sub_cancel, map_smul, wignerQuasiAd_basis,
      wignerQuasiN_basis, wignerQuasiR_basis, smul_sub, smul_smul, ← sub_smul, ← add_smul]
    congr 1; rw [dunklGamma_eq_pow]; push_cast; ring

/-- The sharp `ℝ`-linear quasi-polynomial operators satisfy `IsSingleModeWigner ν`. -/
theorem wignerQuasi_isSingleModeWigner (ν : ℝ) :
    IsSingleModeWigner ν (wignerQuasiA ν) (wignerQuasiAd ν) (wignerQuasiN ν)
      (wignerQuasiR ν) where
  comm_a_ad := by
    refine (wignerQuasiPolyBasis ν).ext fun n ↦ ?_; rw [wignerQuasiPolyBasis_apply]
    cases n with
    | zero =>
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self,
        LinearMap.smul_apply, wignerQuasiAd_basis, zero_add, wignerQuasiA_basis, dunklGamma_one,
        dunklGamma_zero, zero_smul, map_zero, sub_zero, wignerQuasiR_basis, pow_zero, one_smul]
      rw [add_smul, one_smul, mul_comm 2 ν]
    | succ k =>
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self,
        LinearMap.smul_apply, wignerQuasiAd_basis, wignerQuasiA_basis, Nat.add_sub_cancel,
        map_smul, wignerQuasiR_basis]
      have hdiff : dunklGamma ν (k + 2) - dunklGamma ν (k + 1) =
          1 + 2 * ν * (-1 : ℝ) ^ (k + 1) := by
        rw [dunklGamma_eq_pow, dunklGamma_eq_pow, pow_succ]; push_cast; ring
      rw [← sub_smul, hdiff, add_smul, one_smul, smul_smul]
  comm_N_ad := by
    refine (wignerQuasiPolyBasis ν).ext fun n ↦ ?_; rw [wignerQuasiPolyBasis_apply]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, wignerQuasiAd_basis, wignerQuasiN_basis,
      map_smul, ← sub_smul]
    rw [show ((n + 1 : ℕ) : ℝ) - n = 1 by push_cast; ring, one_smul]
  comm_N_a := by
    refine (wignerQuasiPolyBasis ν).ext fun n ↦ ?_; rw [wignerQuasiPolyBasis_apply]
    cases n with
    | zero => simp
    | succ k =>
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply,
        wignerQuasiA_basis, Nat.add_sub_cancel, map_smul, wignerQuasiN_basis, smul_smul,
        ← sub_smul, ← neg_smul]
      congr 1; push_cast; ring
  R_sq := by
    refine (wignerQuasiPolyBasis ν).ext fun n ↦ ?_; rw [wignerQuasiPolyBasis_apply]
    simp only [mul_apply_eq_comp, one_apply_eq_self, wignerQuasiR_basis, map_smul, smul_smul]
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  anticomm_R_a := by
    refine (wignerQuasiPolyBasis ν).ext fun n ↦ ?_; rw [wignerQuasiPolyBasis_apply]
    cases n with
    | zero => simp
    | succ k =>
      simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply,
        wignerQuasiA_basis, Nat.add_sub_cancel, map_smul, wignerQuasiR_basis, smul_smul,
        ← add_smul]
      rw [← zero_smul ℝ (wignerQuasiPoly ν k)]; congr 1; rw [pow_succ]; ring
  anticomm_ad_R := by
    refine (wignerQuasiPolyBasis ν).ext fun n ↦ ?_; rw [wignerQuasiPolyBasis_apply]
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply,
      wignerQuasiAd_basis, wignerQuasiR_basis, map_smul, ← add_smul]
    rw [← zero_smul ℝ (wignerQuasiPoly ν (n + 1))]; congr 1; rw [pow_succ]; ring
  comm_N_R := by
    refine (wignerQuasiPolyBasis ν).ext fun n ↦ ?_; rw [wignerQuasiPolyBasis_apply]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply, wignerQuasiR_basis,
      wignerQuasiN_basis, map_smul, smul_smul, mul_comm, sub_self]

/-- Space of parameter-dependent polynomials `F(x, ν)` modeled as `ℝ → ℝ[X]`. -/
abbrev ParamPoly : Type := ℝ → ℝ[X]

/-- Parameter-reflection operator `T_ν F(ν) = F(-ν)` on `ParamPoly`. -/
noncomputable def paramTV : Module.End ℝ ParamPoly where
  toFun F ν := F (-ν)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `paramTV`. -/
theorem paramTV_def :
    paramTV =
      { toFun := fun (F : ParamPoly) ν ↦ F (-ν)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := by rfl

/-- Applying `paramTV` flips the deformation parameter `ν ↦ -ν`. -/
@[simp] theorem paramTV_apply (F : ParamPoly) (ν : ℝ) : paramTV F ν = F (-ν) := by rfl

/-- Literal bivariate annihilation operator `a = T_ν e^{∂_x} - 1` on `ParamPoly`. -/
noncomputable def litQuasiA : Module.End ℝ ParamPoly where
  toFun F ν := (F (-ν)).comp (X + 1) - F ν
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, add_comp]; abel
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_C_mul, mul_comp, C_comp, mul_sub]

/-- Definitional unfolding of `litQuasiA`. -/
theorem litQuasiA_def :
    litQuasiA =
      { toFun := fun (F : ParamPoly) ν ↦ (F (-ν)).comp (X + 1) - F ν
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, add_comp]; abel
        map_smul' := fun _ _ ↦ funext fun _ ↦ by
          simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_C_mul, mul_comp, C_comp,
            mul_sub] } := by rfl

/-- Applying `litQuasiA` computes `(F (-ν)).comp (X + 1) - F ν`. -/
@[simp] theorem litQuasiA_apply (F : ParamPoly) (ν : ℝ) :
    litQuasiA F ν = (F (-ν)).comp (X + 1) - F ν := by rfl

/-- Literal bivariate creation operator `a† = (x - ν) T_ν e^{-∂_x}` on `ParamPoly`. -/
noncomputable def litQuasiAd : Module.End ℝ ParamPoly where
  toFun F ν := (X - C ν) * (F (-ν)).comp (X - 1)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, add_comp, mul_add]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_C_mul, mul_comp, C_comp]; ring

/-- Definitional unfolding of `litQuasiAd`. -/
theorem litQuasiAd_def :
    litQuasiAd =
      { toFun := fun (F : ParamPoly) ν ↦ (X - C ν) * (F (-ν)).comp (X - 1)
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, add_comp, mul_add]
        map_smul' := fun _ _ ↦ funext fun _ ↦ by
          simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_C_mul, mul_comp, C_comp]; ring } :=
  by rfl

/-- Applying `litQuasiAd` computes `(X - C ν) * (F (-ν)).comp (X - 1)`. -/
@[simp] theorem litQuasiAd_apply (F : ParamPoly) (ν : ℝ) :
    litQuasiAd F ν = (X - C ν) * (F (-ν)).comp (X - 1) := by rfl

/-- Fiberwise `Z₂`-grading reflection operator `R` on `ParamPoly`. -/
noncomputable def litQuasiR : Module.End ℝ ParamPoly where
  toFun F ν := wignerQuasiR ν (F ν)
  map_add' _ _ := funext fun _ ↦ by simp [map_add]
  map_smul' _ _ := funext fun _ ↦ by simp [map_smul]

/-- Definitional unfolding of `litQuasiR`. -/
theorem litQuasiR_def :
    litQuasiR =
      { toFun := fun (F : ParamPoly) ν ↦ wignerQuasiR ν (F ν)
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp [map_add]
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [map_smul] } := by rfl

/-- Applying `litQuasiR` evaluates `wignerQuasiR ν (F ν)`. -/
@[simp] theorem litQuasiR_apply (F : ParamPoly) (ν : ℝ) :
    litQuasiR F ν = wignerQuasiR ν (F ν) := by rfl

/-- Literal bivariate number operator `N = a† a - ν + ν R` on `ParamPoly`. -/
noncomputable def litQuasiN : Module.End ℝ ParamPoly where
  toFun F ν := litQuasiAd (litQuasiA F) ν - ν • F ν + ν • litQuasiR F ν
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, map_add, smul_add]; abel
  map_smul' c _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sub, smul_add, smul_comm c]

/-- Definitional unfolding of `litQuasiN`. -/
theorem litQuasiN_def :
    litQuasiN =
      { toFun := fun (F : ParamPoly) ν ↦ litQuasiAd (litQuasiA F) ν - ν • F ν + ν • litQuasiR F ν
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, map_add, smul_add]; abel
        map_smul' := fun c _ ↦ funext fun _ ↦ by
          simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sub, smul_add,
            smul_comm c] } := by rfl

/-- Applying `litQuasiN` computes `litQuasiAd (litQuasiA F) ν - ν • F ν + ν • litQuasiR F ν`. -/
theorem litQuasiN_apply (F : ParamPoly) (ν : ℝ) :
    litQuasiN F ν = litQuasiAd (litQuasiA F) ν - ν • F ν + ν • litQuasiR F ν := by rfl

/-- `litQuasiA` satisfies the lowering action `a ϕ_n^ν = [n]_ν ϕ_{n - 1}^ν`. -/
theorem litQuasiA_wignerQuasiPoly (n : ℕ) (ν : ℝ) :
    litQuasiA (fun μ ↦ wignerQuasiPoly μ n) ν = dunklGamma ν n • wignerQuasiPoly ν (n - 1) := by
  cases n with
  | zero => simp [wignerQuasiPoly_zero]
  | succ k =>
    rw [litQuasiA_apply, Nat.add_sub_cancel, wignerQuasiPoly_shift_plus, wignerQuasiPoly_succ,
      mul_comm (wignerQuasiPoly ν k) (X - C _), ← sub_mul, sub_sub_eq_add_sub,
      add_assoc X, add_sub_cancel_left, ← map_add C, ← smul_eq_C_mul]
    congr 1; rw [dunklGamma_eq_pow, pow_succ]; push_cast; ring

/-- `litQuasiAd` satisfies the raising action `a† ϕ_n^ν = ϕ_{n + 1}^ν`. -/
theorem litQuasiAd_wignerQuasiPoly (n : ℕ) (ν : ℝ) :
    litQuasiAd (fun μ ↦ wignerQuasiPoly μ n) ν = wignerQuasiPoly ν (n + 1) := by
  rw [litQuasiAd_apply, wignerQuasiPoly_shift_minus]

/-- Repeated power `(litQuasiAd ^ n) 1` generates `wignerQuasiPoly ν n`. -/
theorem litQuasiAd_pow_one (n : ℕ) (ν : ℝ) :
    (litQuasiAd ^ n) (fun _ ↦ (1 : ℝ[X])) ν = wignerQuasiPoly ν n := by
  have h : (litQuasiAd ^ n) (fun _ ↦ (1 : ℝ[X])) = fun μ ↦ wignerQuasiPoly μ n := by
    induction n with
    | zero => ext μ; simp [wignerQuasiPoly_zero]
    | succ k ih => ext μ; rw [pow_succ', mul_apply_eq_comp, ih, litQuasiAd_wignerQuasiPoly]
  exact congr_fun h ν

/-- Repeated iteration `litQuasiAd^[n] 1` generates `wignerQuasiPoly ν n`. -/
theorem litQuasiAd_iterate_one (n : ℕ) (ν : ℝ) :
    litQuasiAd^[n] (fun _ ↦ (1 : ℝ[X])) ν = wignerQuasiPoly ν n := by
  have h : litQuasiAd^[n] (fun _ ↦ (1 : ℝ[X])) = fun μ ↦ wignerQuasiPoly μ n := by
    induction n with
    | zero => ext μ; simp [wignerQuasiPoly_zero]
    | succ k ih => ext μ; rw [Function.iterate_succ_apply', ih, litQuasiAd_wignerQuasiPoly]
  exact congr_fun h ν

/-- Action of `litQuasiR` on `wignerQuasiPoly`: `R ϕ_n^ν = (-1)^n ϕ_n^ν`. -/
theorem litQuasiR_wignerQuasiPoly (n : ℕ) (ν : ℝ) :
    litQuasiR (fun μ ↦ wignerQuasiPoly μ n) ν = (-1 : ℝ) ^ n • wignerQuasiPoly ν n := by simp

/-- Lifting `p : ℝ[X]` to `ParamPoly` via its fixed coordinates in `wignerQuasiPolyBasis ν`. -/
noncomputable def wignerQuasiLift (ν : ℝ) (p : ℝ[X]) : ParamPoly :=
  fun μ ↦ ((wignerQuasiPolyBasis ν).repr p).sum fun n c ↦ c • wignerQuasiPoly μ n

/-- Definitional unfolding of `wignerQuasiLift`. -/
theorem wignerQuasiLift_def (ν : ℝ) (p : ℝ[X]) :
    wignerQuasiLift ν p =
      fun μ ↦ ((wignerQuasiPolyBasis ν).repr p).sum fun n c ↦ c • wignerQuasiPoly μ n := by
  rfl

/-- Evaluation of `wignerQuasiLift ν p` at parameter `μ`. -/
@[simp] theorem wignerQuasiLift_apply (ν : ℝ) (p : ℝ[X]) (μ : ℝ) :
    wignerQuasiLift ν p μ =
      ((wignerQuasiPolyBasis ν).repr p).sum fun n c ↦ c • wignerQuasiPoly μ n := by rfl

private theorem wignerQuasiBasis_sum_eq (ν : ℝ) (p : ℝ[X]) :
    p = ∑ n ∈ ((wignerQuasiPolyBasis ν).repr p).support,
      (wignerQuasiPolyBasis ν).repr p n • wignerQuasiPoly ν n := by
  have h := (wignerQuasiPolyBasis ν).linearCombination_repr p
  rw [Finsupp.linearCombination_apply] at h; simpa [Finsupp.sum] using h.symm

private theorem wignerQuasiLift_eq_sum (ν : ℝ) (p : ℝ[X]) :
    wignerQuasiLift ν p =
      ∑ n ∈ ((wignerQuasiPolyBasis ν).repr p).support,
        (wignerQuasiPolyBasis ν).repr p n • (fun μ ↦ wignerQuasiPoly μ n) := by
  ext μ; simp [wignerQuasiLift_apply, Finsupp.sum]

/-- At the base parameter `μ = ν`, `wignerQuasiLift ν p ν` recovers `p`. -/
theorem wignerQuasiLift_self (ν : ℝ) (p : ℝ[X]) : wignerQuasiLift ν p ν = p := by
  simpa [wignerQuasiLift_apply, Finsupp.sum] using (wignerQuasiBasis_sum_eq ν p).symm

private theorem wignerQuasi_eq_lit_of_basis (op : Module.End ℝ ℝ[X])
    (lit : Module.End ℝ ParamPoly) (ν : ℝ)
    (h : ∀ n : ℕ, op (wignerQuasiPoly ν n) = lit (fun μ ↦ wignerQuasiPoly μ n) ν)
    (p : ℝ[X]) : op p = lit (wignerQuasiLift ν p) ν := by
  conv_lhs => rw [wignerQuasiBasis_sum_eq ν p]
  rw [wignerQuasiLift_eq_sum, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, map_smul, Pi.smul_apply, h n]

/-- Explicit action of `wignerQuasiAd ν` via `litQuasiAd` on `wignerQuasiLift ν p`. -/
theorem wignerQuasiAd_eq_litQuasiAd_lift (ν : ℝ) (p : ℝ[X]) :
    wignerQuasiAd ν p = litQuasiAd (wignerQuasiLift ν p) ν :=
  wignerQuasi_eq_lit_of_basis _ _ ν
    (fun n ↦ by rw [wignerQuasiAd_basis, litQuasiAd_wignerQuasiPoly]) p

/-- Explicit polynomial formula for `wignerQuasiAd ν p`. -/
theorem wignerQuasiAd_apply_eq (ν : ℝ) (p : ℝ[X]) :
    wignerQuasiAd ν p = (X - C ν) * (wignerQuasiLift ν p (-ν)).comp (X - 1) := by
  rw [wignerQuasiAd_eq_litQuasiAd_lift, litQuasiAd_apply]

/-- Explicit action of `wignerQuasiA ν` via `litQuasiA` on `wignerQuasiLift ν p`. -/
theorem wignerQuasiA_eq_litQuasiA_lift (ν : ℝ) (p : ℝ[X]) :
    wignerQuasiA ν p = litQuasiA (wignerQuasiLift ν p) ν :=
  wignerQuasi_eq_lit_of_basis _ _ ν
    (fun n ↦ by rw [wignerQuasiA_basis, litQuasiA_wignerQuasiPoly]) p

/-- Explicit polynomial formula for `wignerQuasiA ν p`. -/
theorem wignerQuasiA_apply_eq (ν : ℝ) (p : ℝ[X]) :
    wignerQuasiA ν p = (wignerQuasiLift ν p (-ν)).comp (X + 1) - p := by
  rw [wignerQuasiA_eq_litQuasiA_lift, litQuasiA_apply, wignerQuasiLift_self]

/-- On `wignerQuasiPoly ν n`, `wignerQuasiAd ν` agrees with
`(X - C ν) * (wignerQuasiPoly (-ν) n).comp (X - 1)`. -/
theorem wignerQuasiAd_basis_eq_shift (ν : ℝ) (n : ℕ) :
    wignerQuasiAd ν (wignerQuasiPoly ν n) =
      (X - C ν) * (wignerQuasiPoly (-ν) n).comp (X - 1) := by
  rw [wignerQuasiAd_basis, wignerQuasiPoly_shift_minus]

/-- Exact commutator identity for the literal bivariate operators on `ParamPoly`:
for EVERY `F : ParamPoly` and `ν : ℝ`, `([litQuasiA, litQuasiAd] F) ν = (1 + 2 * ν) • F ν`. -/
theorem litQuasi_comm_a_ad (F : ParamPoly) (ν : ℝ) :
    (litQuasiA * litQuasiAd - litQuasiAd * litQuasiA) F ν = (1 + 2 * ν) • F ν := by
  have hAAd : (litQuasiA * litQuasiAd) F ν =
      (X + 1 + C ν) * F ν - (X - C ν) * (F (-ν)).comp (X - 1) := by
    simp only [mul_apply_eq_comp, litQuasiA_apply, litQuasiAd_apply, mul_comp, sub_comp, X_comp,
      C_comp, neg_neg, comp_assoc, one_comp, add_sub_cancel_right, comp_X]
    rw [map_neg, sub_neg_eq_add]
  have hAdA : (litQuasiAd * litQuasiA) F ν =
      (X - C ν) * F ν - (X - C ν) * (F (-ν)).comp (X - 1) := by
    simp only [mul_apply_eq_comp, litQuasiAd_apply, litQuasiA_apply, sub_comp, neg_neg,
      comp_assoc, add_comp, X_comp, one_comp, sub_add_cancel, comp_X, mul_sub]
  simp only [LinearMap.sub_apply, Pi.sub_apply, hAAd, hAdA, smul_eq_C_mul]
  rw [map_add, map_one, map_mul, map_ofNat]; ring

/-- Action of `litQuasiN` on `wignerQuasiPoly`:
`litQuasiN (fun μ ↦ ϕ_n^μ) ν = ([n]_{-ν} - ν + ν (-1)^n) • ϕ_n^ν`. -/
theorem litQuasiN_wignerQuasiPoly (n : ℕ) (ν : ℝ) :
    litQuasiN (fun μ ↦ wignerQuasiPoly μ n) ν =
      (dunklGamma (-ν) n - ν + ν * (-1 : ℝ) ^ n) • wignerQuasiPoly ν n := by
  rw [litQuasiN_apply, litQuasiR_wignerQuasiPoly]
  have hAdA : litQuasiAd (litQuasiA (fun μ ↦ wignerQuasiPoly μ n)) ν =
      dunklGamma (-ν) n • wignerQuasiPoly ν n := by
    rw [show litQuasiA (fun μ ↦ wignerQuasiPoly μ n) =
        fun μ ↦ dunklGamma μ n • wignerQuasiPoly μ (n - 1) from
      funext fun μ ↦ litQuasiA_wignerQuasiPoly n μ, litQuasiAd_apply]
    cases n with
    | zero => simp [dunklGamma_zero]
    | succ m =>
      rw [Nat.add_sub_cancel, smul_eq_C_mul, mul_comp, C_comp, ← smul_eq_C_mul, mul_smul_comm,
        wignerQuasiPoly_shift_minus]
  rw [hAdA, smul_smul, ← sub_smul, ← add_smul]

private theorem smul_eq_smul_absurd {a b ν : ℝ} {n : ℕ}
    (h : a • wignerQuasiPoly ν n = b • wignerQuasiPoly ν n) : a = b := by
  have h0 : (a - b) • wignerQuasiPoly ν n = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp h0 with hc | hp
  · exact sub_eq_zero.mp hc
  · exact absurd hp (wignerQuasiPoly_ne_zero ν n)

/-- Erratum 1 (commutator, general odd degree): for every `ν ≠ 0` and every odd `n`,
`([litQuasiA, litQuasiAd] (fun μ ↦ ϕ_n^μ)) ν ≠ ((1 + 2ν R) (fun μ ↦ ϕ_n^μ)) ν`. -/
theorem erratum_quasiPoly_comm_false_of_odd {ν : ℝ} (hν : ν ≠ 0) {n : ℕ} (hn : Odd n) :
    (litQuasiA * litQuasiAd - litQuasiAd * litQuasiA) (fun μ ↦ wignerQuasiPoly μ n) ν ≠
      (1 + (2 * ν) • litQuasiR) (fun μ ↦ wignerQuasiPoly μ n) ν := by
  intro heq
  rw [litQuasi_comm_a_ad, LinearMap.add_apply, Pi.add_apply, one_apply_eq_self,
    LinearMap.smul_apply, Pi.smul_apply, litQuasiR_wignerQuasiPoly, hn.neg_one_pow, smul_smul]
    at heq
  nth_rw 2 [← one_smul ℝ (wignerQuasiPoly ν n)] at heq; rw [← add_smul] at heq
  exact hν (by linarith [smul_eq_smul_absurd heq])

/-- Erratum 1 (commutator, `n = 1` witness): for every `ν ≠ 0`, the literal commutator of
`litQuasiA` and `litQuasiAd` on `ϕ_1^ν` disagrees with `(1 + 2ν (-1)^1) • ϕ_1^ν`. -/
theorem erratum_quasiPoly_comm_false {ν : ℝ} (hν : ν ≠ 0) :
    litQuasiA (litQuasiAd (fun μ ↦ wignerQuasiPoly μ 1)) ν -
        litQuasiAd (litQuasiA (fun μ ↦ wignerQuasiPoly μ 1)) ν ≠
      (1 + 2 * ν * (-1 : ℝ) ^ 1) • wignerQuasiPoly ν 1 := by
  have h := litQuasi_comm_a_ad (fun μ ↦ wignerQuasiPoly μ 1) ν
  rw [LinearMap.sub_apply, Pi.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp] at h
  intro heq; rw [h] at heq; exact hν (by linarith [smul_eq_smul_absurd heq])

/-- Erratum 1 (number operator, general odd degree): for every `ν ≠ 0` and every odd `n`,
`litQuasiN (fun μ ↦ ϕ_n^μ) ν ≠ n • ϕ_n^ν`. -/
theorem erratum_quasiPoly_num_false_of_odd {ν : ℝ} (hν : ν ≠ 0) {n : ℕ} (hn : Odd n) :
    litQuasiN (fun μ ↦ wignerQuasiPoly μ n) ν ≠ (n : ℝ) • wignerQuasiPoly ν n := by
  intro heq
  rw [litQuasiN_wignerQuasiPoly, dunklGamma_eq_pow, hn.neg_one_pow] at heq
  exact hν (by linarith [smul_eq_smul_absurd heq])

/-- Erratum 1 (number operator, `n = 1` witness): for every `ν ≠ 0`, the literal formula
`a† a - ν + ν R` evaluated on `ϕ_1^ν` disagrees with `1 • ϕ_1^ν`. -/
theorem erratum_quasiPoly_num_false {ν : ℝ} (hν : ν ≠ 0) :
    litQuasiAd (litQuasiA (fun μ ↦ wignerQuasiPoly μ 1)) ν - ν • wignerQuasiPoly ν 1 +
        ν • ((-1 : ℝ) ^ 1 • wignerQuasiPoly ν 1) ≠
      (1 : ℝ) • wignerQuasiPoly ν 1 := by
  have h := erratum_quasiPoly_num_false_of_odd hν odd_one
  rwa [litQuasiN_apply, litQuasiR_wignerQuasiPoly, Nat.cast_one] at h

/-- No reflection operator `R` on `ParamPoly` satisfying `IsSingleModeWigner ν litQuasiA
litQuasiAd N R` with `ν ≠ 0` can preserve `R ϕ_1^ν = (-1)^1 • ϕ_1^ν`. -/
theorem erratum_quasiPoly_no_graded_R {ν : ℝ} (hν : ν ≠ 0) (N R : Module.End ℝ ParamPoly)
    (hW : IsSingleModeWigner ν litQuasiA litQuasiAd N R) :
    R (fun μ ↦ wignerQuasiPoly μ 1) ν ≠ (-1 : ℝ) ^ 1 • wignerQuasiPoly ν 1 := by
  intro hR
  have hval := congr_fun (LinearMap.congr_fun hW.comm_a_ad (fun μ ↦ wignerQuasiPoly μ 1)) ν
  rw [litQuasi_comm_a_ad, LinearMap.add_apply, Pi.add_apply, one_apply_eq_self,
    LinearMap.smul_apply, Pi.smul_apply, hR, smul_smul] at hval
  nth_rw 2 [← one_smul ℝ (wignerQuasiPoly ν 1)] at hval; rw [← add_smul] at hval
  exact hν (by linarith [smul_eq_smul_absurd hval])

/-- Non-vacuous Erratum 1 witness at `ν = 1` (`-1 / 2 < 1` and `1 ≠ 0`). -/
theorem erratum_quasiPoly_witness :
    (-1 / 2 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧
      (litQuasiA (litQuasiAd (fun μ ↦ wignerQuasiPoly μ 1)) 1 -
          litQuasiAd (litQuasiA (fun μ ↦ wignerQuasiPoly μ 1)) 1 ≠
        (1 + 2 * (1 : ℝ) * (-1 : ℝ) ^ 1) • wignerQuasiPoly 1 1) ∧
      (litQuasiAd (litQuasiA (fun μ ↦ wignerQuasiPoly μ 1)) 1 - (1 : ℝ) • wignerQuasiPoly 1 1 +
          (1 : ℝ) • ((-1 : ℝ) ^ 1 • wignerQuasiPoly 1 1) ≠
        (1 : ℝ) • wignerQuasiPoly 1 1) ∧
      (∀ N R : Module.End ℝ ParamPoly,
        IsSingleModeWigner (1 : ℝ) litQuasiA litQuasiAd N R →
          R (fun μ ↦ wignerQuasiPoly μ 1) 1 ≠ (-1 : ℝ) ^ 1 • wignerQuasiPoly 1 1) :=
  ⟨by norm_num, one_ne_zero, erratum_quasiPoly_comm_false one_ne_zero,
    erratum_quasiPoly_num_false one_ne_zero,
    fun N R hW ↦ erratum_quasiPoly_no_graded_R one_ne_zero N R hW⟩

end WignerQuasiPolynomial

end Papers.arxiv_2407_12157
