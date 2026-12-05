module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Higuera, Armando Reyes, "Uniform
   and couniform dimensions of inverse polynomial modules over skew Ore polynomials",
   arXiv:2408.07073v1, https://arxiv.org/abs/2408.07073v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2408_07073.Compatibility
public import Papers.arxiv_2408_07073.CouniformDimension
public import Papers.arxiv_2408_07073.InversePolyModule
public import Papers.arxiv_2408_07073.UniformDimension

import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Algebraic Examples of Skew Ore Polynomial Rings

This module formalizes Example 2.2 (1)–(6) (`\label{ExampleskewOre}`) and Section 5 Examples
5.1–5.5 of Sebastián Higuera and Armando Reyes, *Uniform and couniform dimensions of inverse
polynomial modules over skew Ore polynomials*, `arXiv:2408.07073` (`math.RA`). See
`Papers.«arxiv-2408.07073».DualAndErrata` for joint non-vacuity witnesses and compiling
counterexamples for the three source discrepancies.

## Main declarations

- `Papers.«arxiv-2408.07073».example_2_2_1_delta_zero`: skew polynomial rings $R[x;\sigma]$ when
  $\delta = 0$ (Example 2.2 (1)).
- `Papers.«arxiv-2408.07073».quantumPlaneAut`, `quantumPlaneSkewOre`: quantum plane
  $\Bbbk_q[x, y] \cong \Bbbk[y](x; \sigma_q, 0)$ (Example 2.2 (2)).
- `Papers.«arxiv-2408.07073».jordanPlaneDerivation`, `jordanPlaneSkewOre`: Jordan plane
  $\mathcal{J}(\Bbbk) \cong \Bbbk[x](y; \mathrm{id}, d/dx)$ (Example 2.2 (3)).
- `Papers.«arxiv-2408.07073».meromorphicWeylAut`, `meromorphicWeylSkewOre`: $q$-meromorphic Weyl
  algebra $MW_q$ via Lopes's change of variables $Y = y + (q - 1)^{-1}x$ (Example 2.2 (4)).
- `Papers.«arxiv-2408.07073».golovashkinMaksimovAut`, `golovashkinMaksimovDerivation`,
  `golovashkinMaksimovSkewOre`: Golovashkin–Maksimov algebra $Q(0, b, c)$ (Example 2.2 (5)).
- `Papers.«arxiv-2408.07073».smitsSkewOre`: Smits's higher-order skew Ore polynomial ring
  $D(x; \delta_1, \delta)$ (Example 2.2 (6)).
- `Papers.«arxiv-2408.07073».example_5_1_jordanPlane` through
  `Papers.«arxiv-2408.07073».example_5_5_trimmedDoubleOre_couniformDim_zero`: Section 5
  applications of Theorems 3.3 and 4.7 (with couniform equality proved for $MW_q$, Smits's ring
  over a division ring $D$, and the $\delta = 0$ cases of $Q(0, b, c)$ and trimmed double Ore
  extensions; see `README.md#formalization-notes` #3 for the $\delta \neq 0$ couniform
  counterexamples).
-/

@[expose] public section

namespace Papers.arxiv_2408_07073

open MulOpposite Polynomial

universe u v

/-! ### 1. Skew Ore polynomial helpers and Example 2.2 (1)–(6) -/

section SkewOreHelpers

variable {R : Type u} [Ring R] {σ : R ≃+* R}
  {δ : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom}

private lemma skewOre_C_zero : (SkewOrePoly.C (0 : R) : SkewOrePoly R σ δ) = 0 := by
  change (SkewOrePoly.monomial 0 (0 : R) : SkewOrePoly R σ δ) = 0
  exact SkewOrePoly.monomial_zero_right 0

private lemma skewOre_C_mul_X_pow (hδ : IsLocallyNilpotent δ) (hcompat : IsSkewOreCompatible σ δ)
    (a : R) (n : ℕ) :
    let _ := SkewOrePoly.ringInstance hδ hcompat
    SkewOrePoly.C a * SkewOrePoly.X ^ n =
      (SkewOrePoly.monomial n a : SkewOrePoly R σ δ) := by
  let _ := SkewOrePoly.ringInstance hδ hcompat
  have hXPow : ∀ m : ℕ, SkewOrePoly.mulXPow hδ m (SkewOrePoly.X : SkewOrePoly R σ δ) =
      SkewOrePoly.monomial (m + 1) (1 : R) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [SkewOrePoly.mulXPow_succ, ih, SkewOrePoly.mulX_monomial,
        SkewOrePoly.mulXMonomial_eq_of_le hδ (m + 1) 1 (le_refl _),
        nilIndex_eq_one_of_apply_eq_zero hδ δ.map_one, Finset.sum_range_one]
      simp [show 1 + (m + 1) = m + 1 + 1 by omega]
  have hpow : ∀ m : ℕ, (SkewOrePoly.X : SkewOrePoly R σ δ) ^ (m + 1) =
      SkewOrePoly.mulXPow hδ m SkewOrePoly.X := by
    intro m
    induction m with
    | zero =>
      rw [pow_one, SkewOrePoly.mulXPow_zero]
    | succ k ihk =>
      rw [pow_succ', ihk]
      change SkewOrePoly.mul hδ (SkewOrePoly.monomial 1 1)
        (SkewOrePoly.mulXPow hδ k SkewOrePoly.X) = _
      rw [SkewOrePoly.monomial_mul hδ 1 1 (SkewOrePoly.mulXPow hδ k SkewOrePoly.X),
        SkewOrePoly.lsmul_one_left, SkewOrePoly.mulXPow_succ, SkewOrePoly.mulXPow_zero,
        SkewOrePoly.mulXPow_succ]
  induction n with
  | zero =>
    change SkewOrePoly.mul hδ (SkewOrePoly.C a) (SkewOrePoly.C 1) = SkewOrePoly.monomial 0 a
    rw [SkewOrePoly.mul_one]
    rfl
  | succ n _ =>
    change SkewOrePoly.mul hδ (SkewOrePoly.monomial 0 a) (SkewOrePoly.X ^ (n + 1)) = _
    rw [hpow n, SkewOrePoly.monomial_mul, SkewOrePoly.mulXPow_zero, hXPow,
      SkewOrePoly.lsmul_monomial, _root_.mul_one]

private lemma sum_range_eq_of_vanish {M : Type*} [AddCommMonoid M] (f : ℕ → M) {A B : ℕ}
    (hA : ∀ n, A ≤ n → f n = 0) (hB : ∀ n, B ≤ n → f n = 0) :
    ∑ n ∈ Finset.range A, f n = ∑ n ∈ Finset.range B, f n := by
  have hmaxA : ∑ n ∈ Finset.range (max A B), f n = ∑ n ∈ Finset.range A, f n := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left A B)
    rw [hd, Finset.sum_range_add, Finset.sum_eq_zero fun i _ ↦ hA (A + i) (Nat.le_add_right A i),
      add_zero]
  have hmaxB : ∑ n ∈ Finset.range (max A B), f n = ∑ n ∈ Finset.range B, f n := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right A B)
    rw [hd, Finset.sum_range_add, Finset.sum_eq_zero fun i _ ↦ hB (B + i) (Nat.le_add_right B i),
      add_zero]
  exact hmaxA.symm.trans hmaxB

end SkewOreHelpers

/-- Example 2.2 (1) (`\label{ExampleskewOre}`): when `δ = 0`, `SkewOrePoly R σ 0` is the skew
polynomial ring `R[x; σ]` satisfying `X * C r = C (σ r) * X`. -/
theorem example_2_2_1_delta_zero {R : Type u} [Ring R] (σ : R ≃+* R) (r : R) :
    let _ := SkewOrePoly.ringInstance (σ := σ)
      (δ := (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom))
      (fun _ ↦ ⟨1, le_rfl, rfl⟩) (isSkewOreCompatible_of_delta_eq_zero σ)
    (SkewOrePoly.X : SkewOrePoly R σ 0) * SkewOrePoly.C r =
      SkewOrePoly.C (σ r) * SkewOrePoly.X := by
  let hδ0 : IsLocallyNilpotent (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) :=
    fun _ ↦ ⟨1, le_rfl, rfl⟩
  let hcomp0 := isSkewOreCompatible_of_delta_eq_zero σ
  let _ := SkewOrePoly.ringInstance hδ0 hcomp0
  rw [SkewOrePoly.X_mul_C hδ0 hcomp0 r]
  have hz : (0 : TauCeti.SigmaDerivation σ.toRingHom.toIntAlgHom) r = 0 := rfl
  rw [hz, skewOre_C_zero, mul_zero, zero_mul, add_zero]

/-- The automorphism `σ_q : K[X] ≃+* K[X]` sending `X ↦ C (q : K) * X` for `q : Kˣ`. -/
noncomputable def quantumPlaneAut {K : Type u} [CommRing K] (q : Kˣ) : K[X] ≃+* K[X] where
  toFun := Polynomial.aeval (Polynomial.C (q : K) * Polynomial.X)
  invFun := Polynomial.aeval (Polynomial.C ((q⁻¹ : Kˣ) : K) * Polynomial.X)
  left_inv p := by
    induction p using Polynomial.induction_on' with
    | add p r ihp ihr =>
      rw [map_add, map_add, ihp, ihr]
    | monomial n a =>
      simp only [aeval_monomial, algebraMap_eq, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
      rw [C_mul_X_pow_eq_monomial]
      simp only [aeval_monomial, algebraMap_eq, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
      rw [mul_assoc a, ← mul_pow, Units.mul_inv, one_pow, mul_one, C_mul_X_pow_eq_monomial]
  right_inv p := by
    induction p using Polynomial.induction_on' with
    | add p r ihp ihr =>
      rw [map_add, map_add, ihp, ihr]
    | monomial n a =>
      simp only [aeval_monomial, algebraMap_eq, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
      rw [C_mul_X_pow_eq_monomial]
      simp only [aeval_monomial, algebraMap_eq, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
      rw [mul_assoc a, ← mul_pow, Units.inv_mul, one_pow, mul_one, C_mul_X_pow_eq_monomial]
  map_mul' p r := map_mul (Polynomial.aeval (Polynomial.C (q : K) * Polynomial.X)) p r
  map_add' p r := map_add (Polynomial.aeval (Polynomial.C (q : K) * Polynomial.X)) p r

@[simp]
lemma quantumPlaneAut_X {K : Type u} [CommRing K] (q : Kˣ) :
    quantumPlaneAut q Polynomial.X = Polynomial.C (q : K) * Polynomial.X := by
  change Polynomial.aeval (Polynomial.C (q : K) * Polynomial.X) Polynomial.X = _
  simp

@[simp]
lemma quantumPlaneAut_C {K : Type u} [CommRing K] (q : Kˣ) (a : K) :
    quantumPlaneAut q (Polynomial.C a) = Polynomial.C a := by
  change Polynomial.aeval (Polynomial.C (q : K) * Polynomial.X) (Polynomial.C a) = _
  simp

@[simp]
lemma quantumPlaneAut_monomial {K : Type u} [CommRing K] (q : Kˣ) (n : ℕ) (a : K) :
    quantumPlaneAut q (Polynomial.monomial n a) = Polynomial.monomial n ((q : K) ^ n * a) := by
  change Polynomial.aeval (Polynomial.C (q : K) * Polynomial.X) (Polynomial.monomial n a) = _
  simp only [aeval_monomial, algebraMap_eq, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
  rw [mul_comm a, C_mul_X_pow_eq_monomial]

/-- Example 2.2 (2) (`\label{ExampleskewOre}`): over a field `K` with `q : Kˣ` (`q ≠ 1`),
`SkewOrePoly K[X] (quantumPlaneAut q) 0` realizes the quantum plane with
`X * C Polynomial.X = C (Polynomial.C (q : K) * Polynomial.X) * X`. -/
theorem quantumPlaneSkewOre {K : Type u} [Field K] (q : Kˣ) (_hq : q ≠ 1) :
    let _ := SkewOrePoly.ringInstance (σ := quantumPlaneAut q)
      (δ := (0 : TauCeti.SigmaDerivation (quantumPlaneAut q).toRingHom.toIntAlgHom))
      (fun _ ↦ ⟨1, le_rfl, rfl⟩) (isSkewOreCompatible_of_delta_eq_zero _)
    (SkewOrePoly.X : SkewOrePoly K[X] (quantumPlaneAut q) 0) * SkewOrePoly.C Polynomial.X =
      SkewOrePoly.C (Polynomial.C (q : K) * Polynomial.X) * SkewOrePoly.X := by
  let _ := SkewOrePoly.ringInstance (σ := quantumPlaneAut q)
    (δ := (0 : TauCeti.SigmaDerivation (quantumPlaneAut q).toRingHom.toIntAlgHom))
    (fun _ ↦ ⟨1, le_rfl, rfl⟩) (isSkewOreCompatible_of_delta_eq_zero _)
  rw [example_2_2_1_delta_zero (quantumPlaneAut q) Polynomial.X, quantumPlaneAut_X]

/-- Ordinary polynomial derivative `d/dx` as a `RingEquiv.refl`-derivation on `K[X]`. -/
noncomputable def jordanPlaneDerivation (K : Type u) [CommRing K] :
    TauCeti.SigmaDerivation (RingEquiv.refl K[X]).toRingHom.toIntAlgHom where
  toLinearMap := Polynomial.derivative.restrictScalars ℤ
  leibniz' p r := by
    change Polynomial.derivative (p * r) = p * Polynomial.derivative r + Polynomial.derivative p * r
    rw [derivative_mul, add_comm]
  map_one' := by simp

@[simp]
lemma jordanPlaneDerivation_apply {K : Type u} [CommRing K] (p : K[X]) :
    jordanPlaneDerivation K p = Polynomial.derivative p := rfl

/-- Local nilpotency of `jordanPlaneDerivation K` (`(d/dx)^[p.natDegree + 1] p = 0`). -/
theorem isLocallyNilpotent_jordanPlaneDerivation (K : Type u) [CommRing K] :
    IsLocallyNilpotent (jordanPlaneDerivation K) := by
  intro p
  refine ⟨p.natDegree + 1, Nat.le_add_left 1 p.natDegree, ?_⟩
  exact Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self p.natDegree)

/-- `IsSkewOreCompatible` for the Jordan plane `(RingEquiv.refl K[X], jordanPlaneDerivation K)`. -/
theorem isSkewOreCompatible_jordanPlane (K : Type u) [CommRing K] :
    IsSkewOreCompatible (RingEquiv.refl K[X]) (jordanPlaneDerivation K) :=
  isSkewOreCompatible_of_sigma_eq_refl (jordanPlaneDerivation K)

/-- Higher-order commutation expansion `X * C p = ∑ n ≤ deg p, C (p^{(n)}) * X^{n+1}` in the
Jordan plane. -/
theorem jordanPlaneSkewOre_X_mul_C {K : Type u} [Field K] (p : K[X]) :
    let _ := SkewOrePoly.ringInstance (isLocallyNilpotent_jordanPlaneDerivation K)
      (isSkewOreCompatible_jordanPlane K)
    (SkewOrePoly.X : SkewOrePoly K[X] (RingEquiv.refl K[X]) (jordanPlaneDerivation K)) *
        SkewOrePoly.C p =
      ∑ n ∈ Finset.range (p.natDegree + 1),
        SkewOrePoly.C ((Polynomial.derivative^[n]) p) * SkewOrePoly.X ^ (n + 1) := by
  let hδ := isLocallyNilpotent_jordanPlaneDerivation K
  let hcomp := isSkewOreCompatible_jordanPlane K
  let _ := SkewOrePoly.ringInstance hδ hcomp
  rw [SkewOrePoly.X_mul_C_eq_sum hδ hcomp p]
  have hterm : ∀ n : ℕ,
      (SkewOrePoly.monomial (n + 1)
        ((RingEquiv.refl K[X]) (((jordanPlaneDerivation K)^[n]) p)) :
        SkewOrePoly K[X] (RingEquiv.refl K[X]) (jordanPlaneDerivation K)) =
      SkewOrePoly.C ((Polynomial.derivative^[n]) p) * SkewOrePoly.X ^ (n + 1) := by
    intro n
    rw [skewOre_C_mul_X_pow hδ hcomp]
    rfl
  simp_rw [hterm]
  refine sum_range_eq_of_vanish
    (fun n ↦ SkewOrePoly.C ((Polynomial.derivative^[n]) p) * SkewOrePoly.X ^ (n + 1))
    (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · have hz : ((jordanPlaneDerivation K)^[n]) p = 0 :=
      iterate_eq_zero_of_nilIndex_le hδ (jordanPlaneDerivation K).map_zero p hn
    change SkewOrePoly.C (((jordanPlaneDerivation K)^[n]) p) * SkewOrePoly.X ^ (n + 1) = 0
    rw [hz, skewOre_C_zero, zero_mul]
  · have hz : (Polynomial.derivative^[n]) p = 0 := Polynomial.iterate_derivative_eq_zero hn
    rw [hz, skewOre_C_zero, zero_mul]

/-- Example 2.2 (3) (`\label{ExampleskewOre}`): over a field `K`, the Jordan plane
`SkewOrePoly K[X] (RingEquiv.refl K[X]) (jordanPlaneDerivation K)` satisfies
`X * C Polynomial.X = C Polynomial.X * X + X ^ 2`. -/
theorem jordanPlaneSkewOre {K : Type u} [Field K] :
    let _ := SkewOrePoly.ringInstance (isLocallyNilpotent_jordanPlaneDerivation K)
      (isSkewOreCompatible_jordanPlane K)
    (SkewOrePoly.X : SkewOrePoly K[X] (RingEquiv.refl K[X]) (jordanPlaneDerivation K)) *
        SkewOrePoly.C Polynomial.X =
      SkewOrePoly.C Polynomial.X * SkewOrePoly.X + SkewOrePoly.X ^ 2 := by
  let _ := SkewOrePoly.ringInstance (isLocallyNilpotent_jordanPlaneDerivation K)
    (isSkewOreCompatible_jordanPlane K)
  rw [jordanPlaneSkewOre_X_mul_C Polynomial.X, Polynomial.natDegree_X,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Function.iterate_zero_apply, Function.iterate_one, derivative_X,
    Nat.zero_add, Nat.reduceAdd, pow_one]
  have hC1 : (SkewOrePoly.C (1 : K[X]) :
      SkewOrePoly K[X] (RingEquiv.refl K[X]) (jordanPlaneDerivation K)) = 1 := rfl
  rw [hC1, one_mul]

/-- Lopes's change-of-variables identity `1 + (q - 1)⁻¹ = q * (q - 1)⁻¹` behind `Y = y + (q-1)⁻¹ x`
in the $q$-meromorphic Weyl algebra $MW_q$. -/
lemma lopes_change_of_variables_coeff {K : Type u} [Field K] (q : Kˣ) (hq : q ≠ 1) :
    1 + ((q : K) - 1)⁻¹ = (q : K) * ((q : K) - 1)⁻¹ := by
  have hq1 : (q : K) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hq (Units.ext h)
  field_simp
  ring

/-- Automorphism `σ_{q⁻¹}` realizing $MW_q \cong K[Y](x; \sigma_{q^{-1}}, 0)$ under Lopes's change
of variables `Y = y + (q - 1)⁻¹ x`. -/
noncomputable def meromorphicWeylAut {K : Type u} [Field K] (q : Kˣ) : K[X] ≃+* K[X] :=
  quantumPlaneAut q⁻¹

/-- Example 2.2 (4) (`\label{ExampleskewOre}`): under Lopes's generator `Y = y + (q - 1)⁻¹ x`,
the $q$-meromorphic Weyl algebra $MW_q$ is realized as `SkewOrePoly K[X] (meromorphicWeylAut q) 0`
with `X * C Polynomial.X = C (Polynomial.C ((q⁻¹ : Kˣ) : K) * Polynomial.X) * X`. -/
theorem meromorphicWeylSkewOre {K : Type u} [Field K] (q : Kˣ) (hq : q ≠ 1) :
    let _ := SkewOrePoly.ringInstance (σ := meromorphicWeylAut q)
      (δ := (0 : TauCeti.SigmaDerivation (meromorphicWeylAut q).toRingHom.toIntAlgHom))
      (fun _ ↦ ⟨1, le_rfl, rfl⟩) (isSkewOreCompatible_of_delta_eq_zero _)
    (SkewOrePoly.X : SkewOrePoly K[X] (meromorphicWeylAut q) 0) * SkewOrePoly.C Polynomial.X =
      SkewOrePoly.C (Polynomial.C ((q⁻¹ : Kˣ) : K) * Polynomial.X) * SkewOrePoly.X :=
  quantumPlaneSkewOre q⁻¹ (inv_ne_one.mpr hq)

/-- Automorphism `σ(X) = b X` for the Golovashkin–Maksimov algebra $Q(0, b, c)$. -/
noncomputable def golovashkinMaksimovAut {K : Type u} [CommRing K] (b : Kˣ) : K[X] ≃+* K[X] :=
  quantumPlaneAut b

/-- Partial geometric series `∑_{k < n} b^k` used in the Golovashkin–Maksimov
$\sigma_b$-derivation. -/
def geomSum {K : Type u} [CommRing K] (b : K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range n, b ^ k

private lemma geomSum_zero {K : Type u} [CommRing K] (b : K) : geomSum b 0 = 0 := by
  simp [geomSum]

private lemma geomSum_one {K : Type u} [CommRing K] (b : K) : geomSum b 1 = 1 := by
  simp [geomSum]

private lemma geomSum_add {K : Type u} [CommRing K] (b : K) (m n : ℕ) :
    geomSum b (m + n) = b ^ m * geomSum b n + geomSum b m := by
  simp only [geomSum, Finset.sum_range_add, Finset.mul_sum, pow_add]
  rw [add_comm]

private lemma sub_one_mul_geomSum {K : Type u} [CommRing K] (b : K) (n : ℕ) :
    (b - 1) * geomSum b n = b ^ n - 1 := by
  induction n with
  | zero => simp [geomSum]
  | succ n ih =>
    simp only [geomSum, Finset.sum_range_succ, mul_add] at ih ⊢
    rw [ih, pow_succ']
    ring

/-- Underlying linear map for the Golovashkin–Maksimov $\sigma_b$-derivation on `K[X]`. -/
noncomputable def gmDerivFun {K : Type u} [CommRing K] (b : Kˣ) (c : K) (p : K[X]) :
    K[X] :=
  ∑ n ∈ Finset.range (p.natDegree + 1),
    Polynomial.monomial (n - 1) (c * p.coeff n * geomSum (b : K) n)

private lemma gmDerivFun_eq_sum_of_natDegree_lt {K : Type u} [CommRing K] (b : Kˣ) (c : K)
    (p : K[X]) {N : ℕ} (hN : p.natDegree < N) :
    gmDerivFun b c p =
      ∑ n ∈ Finset.range N, Polynomial.monomial (n - 1) (c * p.coeff n * geomSum (b : K) n) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hN)
  rw [gmDerivFun, hd, Nat.succ_eq_add_one,
    Finset.sum_range_add (fun n ↦ Polynomial.monomial (n - 1) (c * p.coeff n * geomSum (b : K) n))
      (p.natDegree + 1) d]
  have hzero : (∑ i ∈ Finset.range d,
      Polynomial.monomial (p.natDegree + 1 + i - 1)
        (c * p.coeff (p.natDegree + 1 + i) * geomSum (b : K) (p.natDegree + 1 + i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hlt : p.natDegree < p.natDegree + 1 + i := by omega
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  rw [hzero, add_zero]

/-- Additivity of `gmDerivFun`. -/
lemma gmDerivFun_add {K : Type u} [CommRing K] (b : Kˣ) (c : K) (p r : K[X]) :
    gmDerivFun b c (p + r) = gmDerivFun b c p + gmDerivFun b c r := by
  have h1 : (p + r).natDegree < max (p + r).natDegree (max p.natDegree r.natDegree) + 1 :=
    Nat.lt_succ_of_le (le_max_left _ _)
  have h2 : p.natDegree < max (p + r).natDegree (max p.natDegree r.natDegree) + 1 :=
    Nat.lt_succ_of_le (le_trans (le_max_left _ _) (le_max_right _ _))
  have h3 : r.natDegree < max (p + r).natDegree (max p.natDegree r.natDegree) + 1 :=
    Nat.lt_succ_of_le (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [gmDerivFun_eq_sum_of_natDegree_lt b c (p + r) h1,
    gmDerivFun_eq_sum_of_natDegree_lt b c p h2,
    gmDerivFun_eq_sum_of_natDegree_lt b c r h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hadd : c * (p + r).coeff n * geomSum (b : K) n =
      c * p.coeff n * geomSum (b : K) n + c * r.coeff n * geomSum (b : K) n := by
    rw [coeff_add]; ring
  rw [hadd, map_add]

private lemma gmDerivFun_monomial {K : Type u} [CommRing K] (b : Kˣ) (c : K) (n : ℕ) (a : K) :
    gmDerivFun b c (Polynomial.monomial n a) =
      Polynomial.monomial (n - 1) (c * a * geomSum (b : K) n) := by
  have hlt : (Polynomial.monomial n a).natDegree < max (Polynomial.monomial n a).natDegree n + 1 :=
    Nat.lt_succ_of_le (le_max_left _ _)
  have hnmem : n ∈ Finset.range (max (Polynomial.monomial n a).natDegree n + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))
  rw [gmDerivFun_eq_sum_of_natDegree_lt b c (Polynomial.monomial n a) hlt,
    Finset.sum_eq_single n]
  · simp
  · intro m _ hm
    simp [coeff_monomial, Ne.symm hm]
  · intro hnot
    exact absurd hnmem hnot

private lemma gmDerivFun_monomial_mul {K : Type u} [CommRing K] (b : Kˣ) (c : K)
    (m n : ℕ) (u v : K) :
    gmDerivFun b c (Polynomial.monomial m u * Polynomial.monomial n v) =
      golovashkinMaksimovAut b (Polynomial.monomial m u) *
        gmDerivFun b c (Polynomial.monomial n v) +
      gmDerivFun b c (Polynomial.monomial m u) * Polynomial.monomial n v := by
  rw [Polynomial.monomial_mul_monomial, gmDerivFun_monomial, golovashkinMaksimovAut,
    quantumPlaneAut_monomial, gmDerivFun_monomial, gmDerivFun_monomial,
    Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial]
  cases m with
  | zero =>
    simp only [geomSum_zero, mul_zero, zero_mul, zero_add]
    ext k
    simp only [coeff_add, coeff_monomial, Finsupp.single_apply]
    split_ifs <;> ring
  | succ m =>
    cases n with
    | zero =>
      simp only [geomSum_zero, mul_zero, add_zero]
      ext k
      simp only [coeff_add, coeff_monomial, Finsupp.single_apply]
      split_ifs <;> ring
    | succ n =>
      have hexp1 : m + 1 + (n + 1) - 1 = m + 1 + n := by omega
      have hexp2 : m + 1 + (n + 1 - 1) = m + 1 + n := by omega
      have hexp3 : m + 1 - 1 + (n + 1) = m + 1 + n := by omega
      rw [hexp1, hexp2, hexp3]
      ext k
      simp only [coeff_add, coeff_monomial, Finsupp.single_apply]
      split_ifs <;> first | (rw [geomSum_add]; ring) | simp

/-- The `σ_b`-derivation `δ` on `K[X]` sending `X ↦ C c` for the Golovashkin–Maksimov algebra
$Q(0, b, c)$ (`δ(p(X)) = c ∑_{n ≥ 1} p_n (∑_{k < n} b^k) X^{n-1}`). -/
noncomputable def golovashkinMaksimovDerivation {K : Type u} [CommRing K] (b : Kˣ) (c : K) :
    TauCeti.SigmaDerivation (golovashkinMaksimovAut b).toRingHom.toIntAlgHom where
  toLinearMap :=
    { toFun := gmDerivFun b c
      map_add' := gmDerivFun_add b c
      map_smul' := fun z p ↦ by
        rw [RingHom.id_apply]
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ =>
          rw [smul_add, gmDerivFun_add, ih₁, ih₂, gmDerivFun_add, smul_add]
        | monomial n a =>
          rw [smul_monomial, gmDerivFun_monomial, gmDerivFun_monomial, smul_monomial,
            zsmul_eq_mul, zsmul_eq_mul]
          congr 1
          ring }
  leibniz' p r := by
    change gmDerivFun b c (p * r) =
      golovashkinMaksimovAut b p * gmDerivFun b c r + gmDerivFun b c p * r
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [add_mul, gmDerivFun_add, ih₁, ih₂, map_add, gmDerivFun_add]
      ring
    | monomial m u =>
      induction r using Polynomial.induction_on' with
      | add r₁ r₂ ih₁ ih₂ =>
        rw [mul_add, gmDerivFun_add, ih₁, ih₂, gmDerivFun_add, mul_add]
        ring
      | monomial n v =>
        exact gmDerivFun_monomial_mul b c m n u v
  map_one' := by
    change gmDerivFun b c (Polynomial.monomial 0 1) = 0
    rw [gmDerivFun_monomial, geomSum_zero]
    simp

private lemma golovashkinMaksimovDerivation_apply {K : Type u} [CommRing K]
    (b : Kˣ) (c : K) (p : K[X]) :
    golovashkinMaksimovDerivation b c p = gmDerivFun b c p := rfl

@[simp]
lemma golovashkinMaksimovDerivation_X {K : Type u} [CommRing K] (b : Kˣ) (c : K) :
    golovashkinMaksimovDerivation b c Polynomial.X = Polynomial.C c := by
  rw [golovashkinMaksimovDerivation_apply, ← Polynomial.monomial_one_one_eq_X,
    gmDerivFun_monomial, geomSum_one]
  simp

@[simp]
lemma golovashkinMaksimovDerivation_C {K : Type u} [CommRing K] (b : Kˣ) (c a : K) :
    golovashkinMaksimovDerivation b c (Polynomial.C a) = 0 := by
  rw [golovashkinMaksimovDerivation_apply, ← Polynomial.monomial_zero_left,
    gmDerivFun_monomial, geomSum_zero]
  simp

/-- Local nilpotency of `golovashkinMaksimovDerivation b c`. -/
theorem isLocallyNilpotent_golovashkinMaksimovDerivation {K : Type u} [CommRing K]
    (b : Kˣ) (c : K) :
    IsLocallyNilpotent (golovashkinMaksimovDerivation b c) := by
  have hdeg : ∀ (d : ℕ) (p : K[X]), (∀ n, d < n → p.coeff n = 0) →
      ((golovashkinMaksimovDerivation b c)^[d + 1]) p = 0 := by
    intro d
    induction d with
    | zero =>
      intro p hp
      rw [Function.iterate_one]
      have hpC : p = Polynomial.C (p.coeff 0) := by
        ext n
        cases n with
        | zero => simp
        | succ n => simp [hp (n + 1) (Nat.zero_lt_succ n)]
      rw [hpC, golovashkinMaksimovDerivation_C]
    | succ d ih =>
      intro p hp
      rw [Function.iterate_succ_apply]
      apply ih
      intro n hn
      have hsub : ∀ q : K[X],
          (golovashkinMaksimovDerivation b c q).coeff n =
            c * q.coeff (n + 1) * geomSum (b : K) (n + 1) := by
        intro q
        rw [golovashkinMaksimovDerivation_apply]
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ =>
          rw [gmDerivFun_add, coeff_add, ih₁, ih₂, coeff_add]
          ring
        | monomial m a =>
          rw [gmDerivFun_monomial, coeff_monomial, coeff_monomial]
          simp only [Finsupp.single_apply]
          cases m with
          | zero => simp [geomSum_zero]
          | succ m =>
            split_ifs with h1 h2
            · rw [h2]
            · omega
            · omega
            · simp
      rw [hsub p, hp (n + 1) (Nat.succ_lt_succ hn)]
      simp
  intro p
  refine ⟨p.natDegree + 1, Nat.le_add_left 1 p.natDegree, ?_⟩
  exact hdeg p.natDegree p fun n hn ↦ Polynomial.coeff_eq_zero_of_natDegree_lt hn

/-- `IsSkewOreCompatible` for `golovashkinMaksimovAut b` and `golovashkinMaksimovDerivation b c`. -/
theorem isSkewOreCompatible_golovashkinMaksimov {K : Type u} [CommRing K] (b : Kˣ) (c : K) :
    IsSkewOreCompatible (golovashkinMaksimovAut b) (golovashkinMaksimovDerivation b c) := by
  refine isSkewOreCompatible_of_comm_skew _ _ fun p r ↦ ?_
  simp only [golovashkinMaksimovDerivation_apply]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    have hsub : golovashkinMaksimovAut b (p₁ + p₂) - (p₁ + p₂) =
        (golovashkinMaksimovAut b p₁ - p₁) + (golovashkinMaksimovAut b p₂ - p₂) := by
      rw [map_add]
      ring
    rw [hsub, add_mul, ih₁, ih₂, gmDerivFun_add, add_mul]
  | monomial m u =>
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ ih₁ ih₂ =>
      have hsub : golovashkinMaksimovAut b (r₁ + r₂) - (r₁ + r₂) =
          (golovashkinMaksimovAut b r₁ - r₁) + (golovashkinMaksimovAut b r₂ - r₂) := by
        rw [map_add]
        ring
      rw [gmDerivFun_add, mul_add, ih₁, ih₂, hsub, mul_add]
    | monomial n v =>
      rw [golovashkinMaksimovAut, quantumPlaneAut_monomial, quantumPlaneAut_monomial,
        ← map_sub (Polynomial.monomial m), ← map_sub (Polynomial.monomial n), gmDerivFun_monomial,
        gmDerivFun_monomial, Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial]
      cases m with
      | zero => simp [geomSum_zero]
      | succ m =>
        cases n with
        | zero => simp [geomSum_zero]
        | succ n =>
          have hexp : m + 1 + (n + 1 - 1) = m + 1 - 1 + (n + 1) := by omega
          rw [hexp]
          congr 1
          have hgeom :
              ((b : K) ^ (m + 1) - 1) * geomSum (b : K) (n + 1) =
                geomSum (b : K) (m + 1) * ((b : K) ^ (n + 1) - 1) := by
            rw [← sub_one_mul_geomSum (b : K) (m + 1), ← sub_one_mul_geomSum (b : K) (n + 1)]
            ring
          calc ((b : K) ^ (m + 1) * u - u) * (c * v * geomSum (b : K) (n + 1))
              = c * u * v * (((b : K) ^ (m + 1) - 1) * geomSum (b : K) (n + 1)) := by ring
            _ = c * u * v * (geomSum (b : K) (m + 1) * ((b : K) ^ (n + 1) - 1)) := by rw [hgeom]
            _ = c * u * geomSum (b : K) (m + 1) * ((b : K) ^ (n + 1) * v - v) := by ring

/-- Example 2.2 (5) (`\label{ExampleskewOre}`): over a field `K` with `b : Kˣ` and `c : K`,
`SkewOrePoly K[X] (golovashkinMaksimovAut b) (golovashkinMaksimovDerivation b c)` realizes the
Golovashkin–Maksimov algebra $Q(0, b, c)$ with
`X * C Polynomial.X = C (Polynomial.C (b : K) * Polynomial.X) * X + C (Polynomial.C c) * X ^ 2`. -/
theorem golovashkinMaksimovSkewOre {K : Type u} [Field K] (b : Kˣ) (c : K) :
    let _ := SkewOrePoly.ringInstance
      (isLocallyNilpotent_golovashkinMaksimovDerivation b c)
      (isSkewOreCompatible_golovashkinMaksimov b c)
    (SkewOrePoly.X :
        SkewOrePoly K[X] (golovashkinMaksimovAut b) (golovashkinMaksimovDerivation b c)) *
      SkewOrePoly.C Polynomial.X =
      SkewOrePoly.C (Polynomial.C (b : K) * Polynomial.X) * SkewOrePoly.X +
        SkewOrePoly.C (Polynomial.C c) * SkewOrePoly.X ^ 2 := by
  let hδ := isLocallyNilpotent_golovashkinMaksimovDerivation b c
  let hcomp := isSkewOreCompatible_golovashkinMaksimov b c
  let _ := SkewOrePoly.ringInstance hδ hcomp
  rw [SkewOrePoly.X_mul_C hδ hcomp Polynomial.X]
  have hσX : golovashkinMaksimovAut b Polynomial.X = Polynomial.C (b : K) * Polynomial.X :=
    quantumPlaneAut_X b
  have hδX : golovashkinMaksimovDerivation b c Polynomial.X = Polynomial.C c :=
    golovashkinMaksimovDerivation_X b c
  have hXCc :
      (SkewOrePoly.X :
          SkewOrePoly K[X] (golovashkinMaksimovAut b) (golovashkinMaksimovDerivation b c)) *
        SkewOrePoly.C (Polynomial.C c) =
      SkewOrePoly.C (Polynomial.C c) * SkewOrePoly.X := by
    rw [SkewOrePoly.X_mul_C hδ hcomp (Polynomial.C c), golovashkinMaksimovDerivation_C,
      skewOre_C_zero, mul_zero, zero_mul, add_zero]
    have hσC : golovashkinMaksimovAut b (Polynomial.C c) = Polynomial.C c :=
      quantumPlaneAut_C b c
    rw [hσC]
  rw [hσX, hδX, hXCc, mul_assoc, ← sq]

/-- Example 2.2 (6) (`\label{ExampleskewOre}`): over a division ring `D` with automorphism `δ₁`
and locally nilpotent `δ₁`-derivation `δ` (`δ^[k] = 0`) satisfying `IsSkewOreCompatible δ₁ δ`,
`SkewOrePoly D δ₁ δ` recovers Smits's higher-order relation
`X * C r = ∑ i ∈ Finset.range k, C (δ₁ ((δ^[i]) r)) * X ^ (i + 1)`. -/
theorem smitsSkewOre {D : Type u} [DivisionRing D] (δ₁ : D ≃+* D)
    (δ : TauCeti.SigmaDerivation δ₁.toRingHom.toIntAlgHom)
    (k : ℕ) (hk : 1 ≤ k) (hδk : ∀ r : D, (δ^[k]) r = 0)
    (hcompat : IsSkewOreCompatible δ₁ δ) (r : D) :
    let _ := SkewOrePoly.ringInstance (fun x ↦ ⟨k, hk, hδk x⟩) hcompat
    (SkewOrePoly.X : SkewOrePoly D δ₁ δ) * SkewOrePoly.C r =
      ∑ i ∈ Finset.range k, SkewOrePoly.C (δ₁ ((δ^[i]) r)) * SkewOrePoly.X ^ (i + 1) := by
  let hδ : IsLocallyNilpotent δ := fun x ↦ ⟨k, hk, hδk x⟩
  let _ := SkewOrePoly.ringInstance hδ hcompat
  rw [SkewOrePoly.X_mul_C_eq_sum hδ hcompat r]
  have hterm : ∀ i : ℕ,
      (SkewOrePoly.monomial (i + 1) (δ₁ ((δ^[i]) r)) : SkewOrePoly D δ₁ δ) =
        SkewOrePoly.C (δ₁ ((δ^[i]) r)) * SkewOrePoly.X ^ (i + 1) := by
    intro i
    rw [skewOre_C_mul_X_pow hδ hcompat]
  simp_rw [hterm]
  refine sum_range_eq_of_vanish
    (fun i ↦ SkewOrePoly.C (δ₁ ((δ^[i]) r)) * SkewOrePoly.X ^ (i + 1))
    (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · have hz := iterate_eq_zero_of_nilIndex_le hδ δ.map_zero r hi
    rw [hz, map_zero, skewOre_C_zero, zero_mul]
  · have hz := iterate_eq_zero_of_le (R := D) (δ := δ) δ.map_zero (hδk r) hi
    rw [hz, map_zero, skewOre_C_zero, zero_mul]

/-! ### 2. Section 5 Examples 5.1–5.5 -/

/-- Example 5.1 (`main.tex:360-362`): uniform dimension preservation for completely
`(id, d/dx)`-compatible modules over the Jordan plane $\mathcal{J}(\Bbbk)$.

*Erratum note (`README.md#formalization-notes` #3)*: because `(d/dx)(X) = 1 ∉ Ring.jacobson K[X]`,
the companion
couniform equality claimed in Example 5.1 via Theorem 4.7 fails in general for $\delta \neq 0$
(for instance over $K = \mathbb{F}_2$ on $M = \mathbb{F}_2[X]/(X^2)$, where $M[y^{-1}]_{K[X]}$ is
Bass; see `erratum_theorem4_7_counterexample` in `DualAndErrata.lean`), while the lower bound
${\rm corank}(M_{K[X]}) \le {\rm corank}(M[y^{-1}]_{\mathcal{J}(K)})$ holds unconditionally by
`couniformDim_le_couniformDim_inversePolyModule`. -/
theorem example_5_1_jordanPlane {K : Type u} [Field K]
    {M : Type v} [AddCommGroup M] [Module K[X]ᵐᵒᵖ M]
    (hM : IsCompletelyCompatible (RingEquiv.refl K[X]) (jordanPlaneDerivation K) M) :
    let _ := SkewOrePoly.ringInstance (isLocallyNilpotent_jordanPlaneDerivation K)
      (isSkewOreCompatible_jordanPlane K)
    let _ := InversePolyModule.moduleOpSkewOre (M := M) (RingEquiv.refl K[X])
      (jordanPlaneDerivation K) (isLocallyNilpotent_jordanPlaneDerivation K)
      (isSkewOreCompatible_jordanPlane K)
    rightUniformDim
        (SkewOrePoly K[X] (RingEquiv.refl K[X]) (jordanPlaneDerivation K))
        (InversePolyModule K[X] M) =
      rightUniformDim K[X] M :=
  rightUniformDim_inversePolyModule (RingEquiv.refl K[X]) (jordanPlaneDerivation K)
    (isLocallyNilpotent_jordanPlaneDerivation K) (isSkewOreCompatible_jordanPlane K) hM

/-- Example 5.2 (`main.tex:366-370`, uniform dimension): uniform dimension preservation for
completely `(σ_{q⁻¹}, 0)`-compatible modules over the $q$-meromorphic Weyl algebra $MW_q$. -/
theorem example_5_2_meromorphicWeyl {K : Type u} [Field K] (q : Kˣ) (_hq : q ≠ 1)
    {M : Type v} [AddCommGroup M] [Module K[X]ᵐᵒᵖ M]
    (hM : IsCompletelyCompatible (meromorphicWeylAut q)
      (0 : TauCeti.SigmaDerivation (meromorphicWeylAut q).toRingHom.toIntAlgHom) M) :
    let _ := SkewOrePoly.ringInstance (σ := meromorphicWeylAut q)
      (δ := (0 : TauCeti.SigmaDerivation (meromorphicWeylAut q).toRingHom.toIntAlgHom))
      (fun _ ↦ ⟨1, le_rfl, rfl⟩) (isSkewOreCompatible_of_delta_eq_zero _)
    let _ := InversePolyModule.moduleOpSkewOre (M := M) (meromorphicWeylAut q)
      (0 : TauCeti.SigmaDerivation (meromorphicWeylAut q).toRingHom.toIntAlgHom)
      (fun _ ↦ ⟨1, le_rfl, rfl⟩) (isSkewOreCompatible_of_delta_eq_zero _)
    rightUniformDim (SkewOrePoly K[X] (meromorphicWeylAut q) 0) (InversePolyModule K[X] M) =
      rightUniformDim K[X] M :=
  rightUniformDim_inversePolyModule (meromorphicWeylAut q) 0
    (fun _ ↦ ⟨1, le_rfl, rfl⟩) (isSkewOreCompatible_of_delta_eq_zero _) hM

/-- Example 5.2 (`main.tex:366-370`, couniform dimension): under Lopes's generator
`Y = y + (q - 1)⁻¹ x`, the $q$-meromorphic Weyl algebra $MW_q \cong K[Y](x; \sigma_{q^{-1}}, 0)$
has $\delta = 0$, so if $M[x^{-1}]_{K[Y]}$ is a right Bass module, then
${\rm corank}(M[x^{-1}]_{MW_q}) = {\rm corank}(M_{K[Y]})$. -/
theorem example_5_2_meromorphicWeyl_couniformDim {K : Type u} [Field K] (q : Kˣ) (_hq : q ≠ 1)
    {M : Type v} [AddCommGroup M] [Module K[X]ᵐᵒᵖ M]
    (hBass :
      let _ := InversePolyModule.moduleOpR (M := M) (meromorphicWeylAut q)
        (0 : TauCeti.SigmaDerivation (meromorphicWeylAut q).toRingHom.toIntAlgHom)
        (isSkewOreCompatible_of_delta_eq_zero _)
      IsBassModule K[X] (InversePolyModule K[X] M)) :
    let hδ0 := isLocallyNilpotent_zero (meromorphicWeylAut q)
    let hcomp0 := isSkewOreCompatible_of_delta_eq_zero (meromorphicWeylAut q)
    let _ := SkewOrePoly.ringInstance hδ0 hcomp0
    let _ := InversePolyModule.moduleOpSkewOre (M := M) (meromorphicWeylAut q) 0 hδ0 hcomp0
    couniformDim (SkewOrePoly K[X] (meromorphicWeylAut q) 0) (InversePolyModule K[X] M) =
      couniformDim K[X] M :=
  couniformDim_inversePolyModule_of_delta_eq_zero (meromorphicWeylAut q) hBass

/-- Example 5.3 (`main.tex:372-374`, uniform dimension): uniform dimension preservation for
completely `(σ, δ)`-compatible modules over the Golovashkin–Maksimov algebra $Q(0, b, c)$.

*Erratum note (`README.md#formalization-notes` #3)*: when $c \neq 0$,
$\delta(X) = c \notin \mathrm{Ring.jacobson}\ K[X]$, so the general Bass couniform equality
invoked from Theorem 4.7 fails (see `erratum_theorem4_7_counterexample`); for $c = 0$ ($\delta = 0$)
it holds via `example_5_3_golovashkinMaksimov_couniformDim_zero`. -/
theorem example_5_3_golovashkinMaksimov {K : Type u} [Field K] (b : Kˣ) (c : K)
    {M : Type v} [AddCommGroup M] [Module K[X]ᵐᵒᵖ M]
    (hM : IsCompletelyCompatible (golovashkinMaksimovAut b)
      (golovashkinMaksimovDerivation b c) M) :
    let _ := SkewOrePoly.ringInstance
      (isLocallyNilpotent_golovashkinMaksimovDerivation b c)
      (isSkewOreCompatible_golovashkinMaksimov b c)
    let _ := InversePolyModule.moduleOpSkewOre (M := M) (golovashkinMaksimovAut b)
      (golovashkinMaksimovDerivation b c)
      (isLocallyNilpotent_golovashkinMaksimovDerivation b c)
      (isSkewOreCompatible_golovashkinMaksimov b c)
    rightUniformDim
        (SkewOrePoly K[X] (golovashkinMaksimovAut b) (golovashkinMaksimovDerivation b c))
        (InversePolyModule K[X] M) =
      rightUniformDim K[X] M :=
  rightUniformDim_inversePolyModule (golovashkinMaksimovAut b)
    (golovashkinMaksimovDerivation b c)
    (isLocallyNilpotent_golovashkinMaksimovDerivation b c)
    (isSkewOreCompatible_golovashkinMaksimov b c) hM

/-- Example 5.3 (`main.tex:372-374`, couniform dimension at $c = 0$): over $Q(0, b, 0)$
($\delta = 0$), if $M[y^{-1}]_{K[X]}$ is a right Bass module, then
${\rm corank}(M[y^{-1}]_{Q(0, b, 0)}) = {\rm corank}(M_{K[X]})$. -/
theorem example_5_3_golovashkinMaksimov_couniformDim_zero {K : Type u} [Field K] (b : Kˣ)
    {M : Type v} [AddCommGroup M] [Module K[X]ᵐᵒᵖ M]
    (hBass :
      let _ := InversePolyModule.moduleOpR (M := M) (golovashkinMaksimovAut b)
        (golovashkinMaksimovDerivation b 0) (isSkewOreCompatible_golovashkinMaksimov b 0)
      IsBassModule K[X] (InversePolyModule K[X] M)) :
    let hδ := isLocallyNilpotent_golovashkinMaksimovDerivation b (0 : K)
    let hcomp := isSkewOreCompatible_golovashkinMaksimov b (0 : K)
    let _ := SkewOrePoly.ringInstance hδ hcomp
    let _ := InversePolyModule.moduleOpSkewOre (M := M) (golovashkinMaksimovAut b)
      (golovashkinMaksimovDerivation b 0) hδ hcomp
    couniformDim
        (SkewOrePoly K[X] (golovashkinMaksimovAut b) (golovashkinMaksimovDerivation b 0))
        (InversePolyModule K[X] M) =
      couniformDim K[X] M := by
  refine couniformDim_inversePolyModule_of_delta_mem_jacobson (golovashkinMaksimovAut b)
    (golovashkinMaksimovDerivation b 0)
    (isLocallyNilpotent_golovashkinMaksimovDerivation b 0)
    (isSkewOreCompatible_golovashkinMaksimov b 0) (fun p ↦ ?_) hBass
  rw [golovashkinMaksimovDerivation_apply]
  simp [gmDerivFun]

private lemma isSemisimpleRing_of_divisionRing {D : Type u} [DivisionRing D] :
    IsSemisimpleRing D := by
  rw [IsSemisimpleRing, isSemisimpleModule_iff]
  refine ⟨fun I ↦ ?_⟩
  by_cases hI : I = ⊥
  · subst hI
    exact ⟨⊤, isCompl_bot_top⟩
  · have htop : I = ⊤ := by
      obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hI
      rw [eq_top_iff]
      intro y _
      have h1 : (1 : D) ∈ I := by simpa [inv_mul_cancel₀ hx0] using I.smul_mem x⁻¹ hxI
      simpa using I.smul_mem y h1
    subst htop
    exact ⟨⊥, isCompl_top_bot⟩

/-- Example 5.4 (`main.tex:376-378`, uniform dimension): uniform dimension preservation for
completely `(δ₁, δ)`-compatible modules over Smits's higher-order skew Ore polynomial ring
$D(x; \delta_1, \delta)$. -/
theorem example_5_4_smits {D : Type u} [DivisionRing D] (δ₁ : D ≃+* D)
    (δ : TauCeti.SigmaDerivation δ₁.toRingHom.toIntAlgHom)
    (k : ℕ) (hk : 1 ≤ k) (hδk : ∀ r : D, (δ^[k]) r = 0)
    (hcompat : IsSkewOreCompatible δ₁ δ)
    {M : Type v} [AddCommGroup M] [Module Dᵐᵒᵖ M]
    (hM : IsCompletelyCompatible δ₁ δ M) :
    let _ := SkewOrePoly.ringInstance (fun x ↦ ⟨k, hk, hδk x⟩) hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) δ₁ δ (fun x ↦ ⟨k, hk, hδk x⟩) hcompat
    rightUniformDim (SkewOrePoly D δ₁ δ) (InversePolyModule D M) = rightUniformDim D M :=
  rightUniformDim_inversePolyModule δ₁ δ (fun x ↦ ⟨k, hk, hδk x⟩) hcompat hM

/-- Example 5.4 (`main.tex:376-378`, couniform dimension): over a division ring `D`, every right
`D`-module is semisimple, so ${\rm corank}(M[x^{-1}]_{D(x; \delta_1, \delta)}) = {\rm corank}(M_D)$
holds unconditionally for every right `D`-module `M` (even when $\delta \neq 0$).

*Erratum note (`README.md#formalization-notes` #3)*: the source deduces Example 5.4 from the general
statements of
Theorem 4.7 and Corollary 4.8, which fail over non-semisimple right perfect rings when
$\delta(R) \nsubseteq J(R)$ (see `erratum_theorem4_7_counterexample` and
`erratum_corollary4_8_counterexample`); over a division ring `D`, every hollow `D`-module is simple
so Lemma 4.5 (`isHollowModule_inversePolyModule_of_isSimpleModule`) yields the equality
directly via `couniformDim_inversePolyModule_of_isSemisimpleRing`. -/
theorem example_5_4_smits_couniformDim {D : Type u} [DivisionRing D] (δ₁ : D ≃+* D)
    (δ : TauCeti.SigmaDerivation δ₁.toRingHom.toIntAlgHom)
    (k : ℕ) (hk : 1 ≤ k) (hδk : ∀ r : D, (δ^[k]) r = 0)
    (hcompat : IsSkewOreCompatible δ₁ δ)
    {M : Type v} [AddCommGroup M] [Module Dᵐᵒᵖ M] :
    let _ := SkewOrePoly.ringInstance (fun x ↦ ⟨k, hk, hδk x⟩) hcompat
    let _ := InversePolyModule.moduleOpSkewOre (M := M) δ₁ δ (fun x ↦ ⟨k, hk, hδk x⟩) hcompat
    couniformDim (SkewOrePoly D δ₁ δ) (InversePolyModule D M) = couniformDim D M := by
  have : IsSemisimpleRing D := isSemisimpleRing_of_divisionRing
  exact couniformDim_inversePolyModule_of_isSemisimpleRing δ₁ δ (fun x ↦ ⟨k, hk, hδk x⟩) hcompat

/-- Example 5.5 (`main.tex:380-422`): a trimmed double Ore extension $R_P[y_1, y_2; \sigma]$ with
$p_{12} \in K^\times$ and $p_{11} \in K$ realizes $Q(0, p_{12}^{-1}, -p_{12}^{-1}p_{11})$,
satisfying the commutation relation `y₁ y₂ = p₁₂⁻¹ y₂ y₁ - p₁₂⁻¹ p₁₁ y₁²` and preserving right
uniform dimension.

*Erratum note (`README.md#formalization-notes` #3)*: when $p_{11} \neq 0$, the derivation has
$\delta(y_2) = -p_{12}^{-1} p_{11} \notin \mathrm{Ring.jacobson}\ K[y_2]$, so the general Bass
couniform equality invoked from Theorem 4.7 fails (`erratum_theorem4_7_counterexample`); when
$p_{11} = 0$ ($\delta = 0$), it holds via `example_5_5_trimmedDoubleOre_couniformDim_zero`. -/
theorem example_5_5_trimmedDoubleOre {K : Type u} [Field K] (p₁₂ : Kˣ) (p₁₁ : K)
    {M : Type v} [AddCommGroup M] [Module K[X]ᵐᵒᵖ M]
    (hM : IsCompletelyCompatible (golovashkinMaksimovAut p₁₂⁻¹)
      (golovashkinMaksimovDerivation p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * p₁₁)) M) :
    let _ := SkewOrePoly.ringInstance
      (isLocallyNilpotent_golovashkinMaksimovDerivation p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * p₁₁))
      (isSkewOreCompatible_golovashkinMaksimov p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * p₁₁))
    let _ := InversePolyModule.moduleOpSkewOre (M := M) (golovashkinMaksimovAut p₁₂⁻¹)
      (golovashkinMaksimovDerivation p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * p₁₁))
      (isLocallyNilpotent_golovashkinMaksimovDerivation p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * p₁₁))
      (isSkewOreCompatible_golovashkinMaksimov p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * p₁₁))
    (SkewOrePoly.X :
        SkewOrePoly K[X] (golovashkinMaksimovAut p₁₂⁻¹)
          (golovashkinMaksimovDerivation p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * p₁₁))) *
      SkewOrePoly.C Polynomial.X =
      SkewOrePoly.C (Polynomial.C ((p₁₂⁻¹ : Kˣ) : K) * Polynomial.X) * SkewOrePoly.X +
        SkewOrePoly.C (Polynomial.C (-((p₁₂⁻¹ : Kˣ) : K) * p₁₁)) * SkewOrePoly.X ^ 2 ∧
    rightUniformDim
        (SkewOrePoly K[X] (golovashkinMaksimovAut p₁₂⁻¹)
          (golovashkinMaksimovDerivation p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * p₁₁)))
        (InversePolyModule K[X] M) =
      rightUniformDim K[X] M :=
  ⟨golovashkinMaksimovSkewOre p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * p₁₁),
   example_5_3_golovashkinMaksimov p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * p₁₁) hM⟩

/-- Example 5.5 (`main.tex:380-422`, couniform dimension at $p_{11} = 0$): for a trimmed double Ore
extension with $p_{11} = 0$ ($\delta = 0$), if $M[y_1^{-1}]_{K[y_2]}$ is a right Bass module, then
${\rm corank}(M[y_1^{-1}]_A) = {\rm corank}(M_{K[y_2]})$. -/
theorem example_5_5_trimmedDoubleOre_couniformDim_zero {K : Type u} [Field K] (p₁₂ : Kˣ)
    {M : Type v} [AddCommGroup M] [Module K[X]ᵐᵒᵖ M]
    (hBass :
      let _ := InversePolyModule.moduleOpR (M := M) (golovashkinMaksimovAut p₁₂⁻¹)
        (golovashkinMaksimovDerivation p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * 0))
        (isSkewOreCompatible_golovashkinMaksimov p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * 0))
      IsBassModule K[X] (InversePolyModule K[X] M)) :
    let hδ := isLocallyNilpotent_golovashkinMaksimovDerivation p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * 0)
    let hcomp := isSkewOreCompatible_golovashkinMaksimov p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * 0)
    let _ := SkewOrePoly.ringInstance hδ hcomp
    let _ := InversePolyModule.moduleOpSkewOre (M := M) (golovashkinMaksimovAut p₁₂⁻¹)
      (golovashkinMaksimovDerivation p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * 0)) hδ hcomp
    couniformDim
        (SkewOrePoly K[X] (golovashkinMaksimovAut p₁₂⁻¹)
          (golovashkinMaksimovDerivation p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * 0)))
        (InversePolyModule K[X] M) =
      couniformDim K[X] M := by
  refine couniformDim_inversePolyModule_of_delta_mem_jacobson (golovashkinMaksimovAut p₁₂⁻¹)
    (golovashkinMaksimovDerivation p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * 0))
    (isLocallyNilpotent_golovashkinMaksimovDerivation p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * 0))
    (isSkewOreCompatible_golovashkinMaksimov p₁₂⁻¹ (-((p₁₂⁻¹ : Kˣ) : K) * 0))
    (fun p ↦ ?_) hBass
  rw [golovashkinMaksimovDerivation_apply]
  simp [gmDerivFun]

end Papers.arxiv_2408_07073
