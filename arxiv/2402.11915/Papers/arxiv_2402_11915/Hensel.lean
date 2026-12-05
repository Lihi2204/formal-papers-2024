module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Dwivedi, Zeyu Guo, Ben Lee Volk,
   "Optimal Pseudorandom Generators for Low-Degree Polynomials Over Moderately Large Fields",
   arXiv:2402.11915, https://arxiv.org/abs/2402.11915. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11915.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Hensel Lifting in Multivariate Power Series and Ray Specialization (`arXiv:2402.11915` §2, §4)

This module proves Hensel's lifting lemma (`lem:hensel`, `main.tex:284-291`) for multivariate formal
power series $\mathbb{F}[[\mathbf{x}]]$, together with the resulting linear factorization of any
polynomial satisfying Hypothesis (H) over an algebraically closed field $\mathbb{K}$ and its ray
specialization $\lambda_i(z_1 x, \dots, z_n x) \in \mathbb{K}[\mathbf{z}][[x]]$
(`main.tex:393-411`).

## Main results

* `lem_hensel` (`lem:hensel`, `main.tex:284-291`): a simple root $\bar\lambda \in \mathbb{F}$ of
  $f(\mathbf{0}, y)$ lifts uniquely to a formal power series $\lambda \in \mathbb{F}[[\mathbf{x}]]$
  with $f(\mathbf{x}, \lambda) = 0$ and $\lambda(\mathbf{0}) = \bar\lambda$.
* `substRay`: the $\mathbb{K}$-algebra homomorphism
  $\mathbb{K}[[\mathbf{x}]] \to \mathbb{K}[\mathbf{z}][[x]]$ sending $\lambda(\mathbf{x})$ to
  $\lambda(z_1 x, \dots, z_n x)$, whose $x^m$-coefficient is homogeneous of degree $m$ in
  $\mathbf{z}$.
* `exists_henselFactorization`: for $f \in \mathbb{K}[\mathbf{x}, y]$ of degree $d \ge 1$
  satisfying Hypothesis (H) over algebraically closed $\mathbb{K}$, $f$ lifts to $d$ distinct
  power-series roots $\lambda_1, \dots, \lambda_d \in \mathbb{K}[[\mathbf{x}]]$ with
  $f = \prod_{i=1}^d (y - \lambda_i)$.
-/

public section

namespace Papers.arxiv_2402_11915

/-! ### 1. Taylor Remainder and Homogeneous-Degree Hensel Lifting (`lem:hensel`) -/

/-- Embedding `MvPolynomial (Fin (n + 1)) R` into `Polynomial (MvPowerSeries (Fin n) R)`. -/
@[expose] noncomputable def toMvPowerSeriesPoly {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) : Polynomial (MvPowerSeries (Fin n) R) :=
  (finLastEquiv R n f).map MvPolynomial.coeToMvPowerSeries.ringHom

/-- Explicit map characterization of `toMvPowerSeriesPoly f`. -/
theorem toMvPowerSeriesPoly_eq_map {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) :
    toMvPowerSeriesPoly f =
      (finLastEquiv R n f).map MvPolynomial.coeToMvPowerSeries.ringHom := rfl

/-- Constant term of evaluating `toMvPowerSeriesPoly f` at `λ` equals
`(evalZeroY f).eval (λ(0))`. -/
theorem constantCoeff_eval_toMvPowerSeriesPoly {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (lam : MvPowerSeries (Fin n) R) :
    MvPowerSeries.constantCoeff ((toMvPowerSeriesPoly f).eval lam) =
      (evalZeroY f).eval (MvPowerSeries.constantCoeff lam) := by
  have hcomp : MvPowerSeries.constantCoeff.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      MvPolynomial.eval (0 : Fin n → R) := by
    ext r
    · simp
    · simp
  rw [toMvPowerSeriesPoly, evalZeroY_eq_map_finLastEquiv, ← Polynomial.eval_map_apply,
    Polynomial.map_map, hcomp]

/-- Constant term of the derivative of `toMvPowerSeriesPoly f` at `λ`. -/
theorem constantCoeff_eval_derivative_toMvPowerSeriesPoly {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) (lam : MvPowerSeries (Fin n) R) :
    MvPowerSeries.constantCoeff ((toMvPowerSeriesPoly f).derivative.eval lam) =
      (evalZeroY f).derivative.eval (MvPowerSeries.constantCoeff lam) := by
  have hcomp : MvPowerSeries.constantCoeff.comp MvPolynomial.coeToMvPowerSeries.ringHom =
      MvPolynomial.eval (0 : Fin n → R) := by
    ext r
    · simp
    · simp
  rw [toMvPowerSeriesPoly, evalZeroY_eq_map_finLastEquiv, Polynomial.derivative_map,
    ← Polynomial.eval_map_apply, Polynomial.map_map, hcomp, ← Polynomial.derivative_map]

private lemma sq_dvd_add_pow_sub_linear {S : Type*} [CommRing S] (a b : S) :
    ∀ k : ℕ, b ^ 2 ∣ ((a + b) ^ k - (a ^ k + (k : S) * a ^ (k - 1) * b))
  | 0 => by simp
  | 1 => by convert dvd_zero (b ^ 2) using 1; ring
  | m + 2 => by
    obtain ⟨r, hr⟩ := sq_dvd_add_pow_sub_linear a b (m + 1)
    have hpow : (a + b) ^ (m + 1) = a ^ (m + 1) + ((m + 1 : ℕ) : S) * a ^ m * b + b ^ 2 * r := by
      simpa [Nat.add_sub_cancel] using eq_add_of_sub_eq' hr
    refine ⟨((m + 1 : ℕ) : S) * a ^ m + r * (a + b), ?_⟩
    rw [pow_succ (a + b) (m + 1), hpow]
    push_cast
    ring

private lemma sq_dvd_eval_add_sub {S : Type*} [CommRing S] (P : Polynomial S) (a b : S) :
    b ^ 2 ∣ (P.eval (a + b) - (P.eval a + P.derivative.eval a * b)) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    convert dvd_add h₁ h₂ using 1
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    ring
  | monomial k c =>
    obtain ⟨r, hr⟩ := sq_dvd_add_pow_sub_linear a b k
    refine ⟨c * r, ?_⟩
    simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial]
    linear_combination c * hr

private lemma coeff_mul_of_le_order {R : Type*} [CommRing R] {n : ℕ}
    {g h : MvPowerSeries (Fin n) R} {k : ℕ} (hk : (k : ℕ∞) ≤ h.order)
    {m : Fin n →₀ ℕ} (hm : m.degree ≤ k) :
    MvPowerSeries.coeff m (g * h) = MvPowerSeries.constantCoeff g * MvPowerSeries.coeff m h := by
  classical
  rw [MvPowerSeries.coeff_mul]
  have hzero : ∀ p ∈ Finset.antidiagonal m, p ≠ (0, m) →
      MvPowerSeries.coeff p.1 g * MvPowerSeries.coeff p.2 h = 0 := by
    intro p hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hp1_ne : p.1 ≠ 0 := by
      intro h1
      exact hne (Prod.ext h1 (by simpa [h1] using hp))
    have hp1_deg : 0 < p.1.degree := by
      rw [Nat.pos_iff_ne_zero]
      intro hd0
      apply hp1_ne
      ext i
      by_contra hpi
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hpi
      have hmem : i ∈ p.1.support := Finsupp.mem_support_iff.mpr hpi
      have hle := Finset.single_le_sum (f := fun j ↦ p.1 j) (fun _ _ ↦ Nat.zero_le _) hmem
      have hdeg : p.1.degree = ∑ j ∈ p.1.support, p.1 j := rfl
      omega
    have hadd_deg : p.1.degree + p.2.degree = m.degree := by
      rw [← map_add Finsupp.degree, hp]
    have hp2_lt : (p.2.degree : ℕ∞) < (k : ℕ∞) := by
      exact_mod_cast (show p.2.degree < k by omega)
    have hcoeff_h : MvPowerSeries.coeff p.2 h = 0 :=
      (MvPowerSeries.le_order_iff.mp hk) p.2 hp2_lt
    rw [hcoeff_h, mul_zero]
  rw [Finset.sum_eq_single (0, m) hzero (by simp)]
  rfl

private lemma coeff_eq_zero_of_lt_order_mul {R : Type*} [CommRing R] {n : ℕ}
    {g h : MvPowerSeries (Fin n) R} {k : ℕ} (hk : (k : ℕ∞) ≤ h.order)
    {m : Fin n →₀ ℕ} (hm : m.degree < k) :
    MvPowerSeries.coeff m (g * h) = 0 := by
  rw [coeff_mul_of_le_order hk hm.le]
  have h0 : MvPowerSeries.coeff m h = 0 :=
    (MvPowerSeries.le_order_iff.mp hk) m (by exact_mod_cast hm)
  rw [h0, mul_zero]

private lemma coeff_eval_add_of_le_order {R : Type*} [CommRing R] {n : ℕ}
    (P : Polynomial (MvPowerSeries (Fin n) R))
    {a b : MvPowerSeries (Fin n) R} {k : ℕ} (hk1 : 1 ≤ k) (hb : (k : ℕ∞) ≤ b.order)
    {m : Fin n →₀ ℕ} (hm : m.degree ≤ k) :
    MvPowerSeries.coeff m (P.eval (a + b)) =
      MvPowerSeries.coeff m (P.eval a) +
        MvPowerSeries.constantCoeff (P.derivative.eval a) * MvPowerSeries.coeff m b := by
  obtain ⟨r, hr⟩ := sq_dvd_eval_add_sub P a b
  have heq : P.eval (a + b) = P.eval a + P.derivative.eval a * b + r * b ^ 2 := by
    linear_combination hr
  rw [heq, map_add, map_add, coeff_mul_of_le_order hb hm]
  have hsq_ord : ((2 * k : ℕ) : ℕ∞) ≤ (b ^ 2).order := by
    rw [sq]
    have hmul := MvPowerSeries.le_order_mul (f := b) (g := b)
    have h2 : ((2 * k : ℕ) : ℕ∞) = (k : ℕ∞) + (k : ℕ∞) := by
      push_cast; ring
    rw [h2]
    exact (add_le_add hb hb).trans hmul
  have hr0 : MvPowerSeries.coeff m (r * b ^ 2) = 0 :=
    coeff_eq_zero_of_lt_order_mul hsq_ord (by omega)
  rw [hr0, add_zero]

private lemma coeff_eval_congr_of_le_order {R : Type*} [CommRing R] {n : ℕ}
    (P : Polynomial (MvPowerSeries (Fin n) R))
    {a b : MvPowerSeries (Fin n) R} {k : ℕ} (hba : (k : ℕ∞) ≤ (b - a).order)
    {m : Fin n →₀ ℕ} (hm : m.degree < k) :
    MvPowerSeries.coeff m (P.eval b) = MvPowerSeries.coeff m (P.eval a) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · omega
  · have h := coeff_eval_add_of_le_order P (a := a) hkpos hba hm.le
    rw [add_sub_cancel] at h
    have h0 : MvPowerSeries.coeff m (b - a) = 0 :=
      (MvPowerSeries.le_order_iff.mp hba) m (by exact_mod_cast hm)
    rw [h, h0, mul_zero, add_zero]

private noncomputable def henselStep {F : Type*} [Field F] {n : ℕ}
    (P : Polynomial (MvPowerSeries (Fin n) F)) (c₀ : F) (k : ℕ)
    (prev : MvPowerSeries (Fin n) F) : MvPowerSeries (Fin n) F :=
  fun m ↦ if m.degree = k + 1 then -c₀⁻¹ * MvPowerSeries.coeff m (P.eval prev) else 0

/-- Degree-by-degree Hensel lifting step for `P : Polynomial (MvPowerSeries (Fin n) F)` around a
simple constant root `r₀ : F`. -/
private noncomputable def henselApprox {F : Type*} [Field F] {n : ℕ}
    (P : Polynomial (MvPowerSeries (Fin n) F)) (r₀ c₀ : F) : ℕ → MvPowerSeries (Fin n) F
  | 0 => MvPowerSeries.C r₀
  | k + 1 => henselApprox P r₀ c₀ k + henselStep P c₀ k (henselApprox P r₀ c₀ k)

private lemma henselApprox_step_order {F : Type*} [Field F] {n : ℕ}
    (P : Polynomial (MvPowerSeries (Fin n) F)) (r₀ c₀ : F) (k : ℕ) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (henselApprox P r₀ c₀ (k + 1) - henselApprox P r₀ c₀ k).order := by
  rw [MvPowerSeries.le_order_iff]
  intro m hm
  have hlt : m.degree < k + 1 := by exact_mod_cast hm
  rw [henselApprox, add_sub_cancel_left]
  change (if m.degree = k + 1 then _ else 0) = 0
  simp [hlt.ne]

private lemma henselApprox_constantCoeff {F : Type*} [Field F] {n : ℕ}
    (P : Polynomial (MvPowerSeries (Fin n) F)) (r₀ c₀ : F) :
    ∀ k : ℕ, MvPowerSeries.constantCoeff (henselApprox P r₀ c₀ k) = r₀
  | 0 => by simp [henselApprox]
  | k + 1 => by
    rw [henselApprox, map_add, henselApprox_constantCoeff P r₀ c₀ k]
    have h0 : MvPowerSeries.constantCoeff (henselStep P c₀ k (henselApprox P r₀ c₀ k)) = 0 := by
      change (if (0 : Fin n →₀ ℕ).degree = k + 1 then
        -c₀⁻¹ * MvPowerSeries.coeff 0 (P.eval (henselApprox P r₀ c₀ k)) else 0) = 0
      simp
    rw [h0, add_zero]

private lemma henselApprox_coeff_eq {F : Type*} [Field F] {n : ℕ}
    (P : Polynomial (MvPowerSeries (Fin n) F)) (r₀ c₀ : F)
    {k j : ℕ} (hkj : k ≤ j) {m : Fin n →₀ ℕ} (hm : m.degree ≤ k) :
    MvPowerSeries.coeff m (henselApprox P r₀ c₀ j) =
      MvPowerSeries.coeff m (henselApprox P r₀ c₀ k) := by
  induction j with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hkj with rfl | hlt
    · rfl
    · have hle : k ≤ j := Nat.lt_succ_iff.mp hlt
      rw [← ih hle, henselApprox, map_add]
      have h0 : MvPowerSeries.coeff m (henselStep P c₀ j (henselApprox P r₀ c₀ j)) = 0 := by
        change (if m.degree = j + 1 then _ else 0) = 0
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      rw [h0, add_zero]

private lemma henselApprox_eval_coeff_zero {F : Type*} [Field F] {n : ℕ}
    (P : Polynomial (MvPowerSeries (Fin n) F)) {r₀ c₀ : F}
    (hroot : MvPowerSeries.constantCoeff (P.eval (MvPowerSeries.C r₀)) = 0)
    (hderiv : ∀ a : MvPowerSeries (Fin n) F, MvPowerSeries.constantCoeff a = r₀ →
      MvPowerSeries.constantCoeff (P.derivative.eval a) = c₀)
    (hc₀ : c₀ ≠ 0) :
    ∀ k : ℕ, ∀ m : Fin n →₀ ℕ, m.degree ≤ k →
      MvPowerSeries.coeff m (P.eval (henselApprox P r₀ c₀ k)) = 0
  | 0 => by
    intro m hm
    have hm0 : m = 0 := by
      ext i
      by_contra hne
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hne
      have hmem : i ∈ m.support := Finsupp.mem_support_iff.mpr hne
      have hle := Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) hmem
      have hdeg : m.degree = ∑ j ∈ m.support, m j := rfl
      omega
    subst hm0
    simpa [henselApprox] using hroot
  | k + 1 => by
    intro m hm
    set prev := henselApprox P r₀ c₀ k
    set δ : MvPowerSeries (Fin n) F := henselStep P c₀ k prev
    have hδ_ord : ((k + 1 : ℕ) : ℕ∞) ≤ δ.order := by
      rw [MvPowerSeries.le_order_iff]
      intro s hs
      have hlt : s.degree < k + 1 := by exact_mod_cast hs
      change (if s.degree = k + 1 then _ else 0) = 0
      simp [hlt.ne]
    have hstep := coeff_eval_add_of_le_order P (a := prev) (k := k + 1) (by omega) hδ_ord hm
    rw [henselApprox]
    change MvPowerSeries.coeff m (P.eval (prev + δ)) = 0
    rw [hstep, hderiv prev (henselApprox_constantCoeff P r₀ c₀ k)]
    change MvPowerSeries.coeff m (P.eval prev) +
      c₀ * (if m.degree = k + 1 then -c₀⁻¹ * MvPowerSeries.coeff m (P.eval prev) else 0) = 0
    split_ifs with hmd
    · field_simp [hc₀]
      ring
    · have hle : m.degree ≤ k := by omega
      rw [henselApprox_eval_coeff_zero P hroot hderiv hc₀ k m hle, mul_zero, add_zero]

/-- Lemma 2.9 (`lem:hensel`, Hensel's lifting lemma, `main.tex:284-291`): let
$f \in \mathbb{F}[\mathbf{x}, y]$ be a polynomial over a field $\mathbb{F}$, and suppose
$\bar{\lambda} \in \mathbb{F}$ is a simple root of $f(\mathbf{0}, y) \in \mathbb{F}[y]$.
Then there exists a unique formal power series $\lambda \in \mathbb{F}[[\mathbf{x}]]$ such that
$f(\mathbf{x}, \lambda) = 0$ and $\lambda(\mathbf{0}) = \bar{\lambda}$. -/
theorem lem_hensel {F : Type*} [Field F] {n : ℕ} (f : MvPolynomial (Fin (n + 1)) F)
    {r₀ : F} (hroot : (evalZeroY f).eval r₀ = 0)
    (hsimple : (evalZeroY f).derivative.eval r₀ ≠ 0) :
    ∃! lam : MvPowerSeries (Fin n) F,
      (toMvPowerSeriesPoly f).eval lam = 0 ∧ MvPowerSeries.constantCoeff lam = r₀ := by
  set P := toMvPowerSeriesPoly f
  set c₀ := (evalZeroY f).derivative.eval r₀
  have hP0 : MvPowerSeries.constantCoeff (P.eval (MvPowerSeries.C r₀)) = 0 := by
    rw [constantCoeff_eval_toMvPowerSeriesPoly, MvPowerSeries.constantCoeff_C, hroot]
  have hPderiv : ∀ a : MvPowerSeries (Fin n) F, MvPowerSeries.constantCoeff a = r₀ →
      MvPowerSeries.constantCoeff (P.derivative.eval a) = c₀ := by
    intro a ha
    rw [constantCoeff_eval_derivative_toMvPowerSeriesPoly, ha]
  let lam : MvPowerSeries (Fin n) F := fun m ↦ MvPowerSeries.coeff m (henselApprox P r₀ c₀ m.degree)
  have hlam_const : MvPowerSeries.constantCoeff lam = r₀ := by
    change MvPowerSeries.coeff 0 (henselApprox P r₀ c₀ (0 : Fin n →₀ ℕ).degree) = r₀
    simp [henselApprox]
  have hlam_agree : ∀ k : ℕ, ((k + 1 : ℕ) : ℕ∞) ≤ (lam - henselApprox P r₀ c₀ k).order := by
    intro k
    rw [MvPowerSeries.le_order_iff]
    intro m hm
    have hlt : m.degree ≤ k := Nat.lt_succ_iff.mp (by exact_mod_cast hm)
    rw [map_sub]
    change MvPowerSeries.coeff m (henselApprox P r₀ c₀ m.degree) -
      MvPowerSeries.coeff m (henselApprox P r₀ c₀ k) = 0
    rw [henselApprox_coeff_eq P r₀ c₀ hlt le_rfl, sub_self]
  have hlam_root : P.eval lam = 0 := by
    ext m
    rw [map_zero]
    rw [coeff_eval_congr_of_le_order P (hlam_agree m.degree) (Nat.lt_succ_self m.degree)]
    exact henselApprox_eval_coeff_zero P hP0 hPderiv hsimple m.degree m le_rfl
  refine ⟨lam, ⟨hlam_root, hlam_const⟩, ?_⟩
  intro mu ⟨hmu_root, hmu_const⟩
  -- Uniqueness by induction on total degree `k`.
  have huniq : ∀ k : ℕ, ∀ m : Fin n →₀ ℕ, m.degree ≤ k →
      MvPowerSeries.coeff m mu = MvPowerSeries.coeff m lam := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have hm0 : m = 0 := by
        ext i
        by_contra hne
        simp only [Finsupp.coe_zero, Pi.zero_apply] at hne
        have hmem : i ∈ m.support := Finsupp.mem_support_iff.mpr hne
        have hle := Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _) hmem
        have hdeg : m.degree = ∑ j ∈ m.support, m j := rfl
        omega
      subst hm0
      change MvPowerSeries.constantCoeff mu = MvPowerSeries.constantCoeff lam
      rw [hmu_const, hlam_const]
    | succ k ih =>
      intro m hm
      have hord : ((k + 1 : ℕ) : ℕ∞) ≤ (mu - lam).order := by
        rw [MvPowerSeries.le_order_iff]
        intro s hs
        have hle : s.degree ≤ k := Nat.lt_succ_iff.mp (by exact_mod_cast hs)
        rw [map_sub, ih s hle, sub_self]
      have hstep := coeff_eval_add_of_le_order P (a := lam) (k := k + 1) (by omega) hord hm
      rw [add_sub_cancel, hmu_root, hlam_root, map_zero, zero_add,
        hPderiv lam hlam_const] at hstep
      have hdiff0 : MvPowerSeries.coeff m (mu - lam) = 0 :=
        (mul_eq_zero.mp hstep.symm).resolve_left hsimple
      rw [map_sub, sub_eq_zero] at hdiff0
      exact hdiff0
  ext m
  exact huniq m.degree m le_rfl

/-! ### 2. Ray Specialization $\lambda(\mathbf{x}) \mapsto \lambda(z_1 x, \dots, z_n x)$ -/

private lemma coeff_homogeneousComponentPolynomial' {R : Type*} [CommSemiring R] {n : ℕ}
    (m : ℕ) (f : MvPowerSeries (Fin n) R) (d : Fin n →₀ ℕ) :
    (MvPowerSeries.homogeneousComponentPolynomial m f).coeff d =
      if d.degree = m then MvPowerSeries.coeff d f else 0 := by
  have h1 : (MvPowerSeries.homogeneousComponentPolynomial m f).coeff d =
      MvPowerSeries.coeff d (MvPowerSeries.homogeneousComponentPolynomial m f :
        MvPowerSeries (Fin n) R) := rfl
  rw [h1, MvPowerSeries.coe_homogeneousComponentPolynomial,
    MvPowerSeries.coeff_homogeneousComponent]

/-- The ray specialization homomorphism
$\mathbb{K}[[\mathbf{x}]] \to \mathbb{K}[\mathbf{z}][[x]]$ sending
$\lambda(\mathbf{x}) = \sum_m \lambda_m(\mathbf{x})$ to
$\sum_m \lambda_m(\mathbf{z}) x^m = \lambda(z_1 x, \dots, z_n x)$ (`main.tex:406-410`). -/
noncomputable def substRay {R : Type*} [CommRing R] {n : ℕ} :
    MvPowerSeries (Fin n) R →+* PowerSeries (MvPolynomial (Fin n) R) where
  toFun f := PowerSeries.mk fun m ↦ MvPowerSeries.homogeneousComponentPolynomial m f
  map_one' := by
    apply PowerSeries.ext; intro m
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    apply MvPolynomial.ext; intro d
    simp only [coeff_homogeneousComponentPolynomial']
    split_ifs with h1 h2 h3
    · subst h2
      have hd0 : d = 0 := by
        ext i; by_contra hne
        simp only [Finsupp.coe_zero, Pi.zero_apply] at hne
        have hle := Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hne)
        have hdeg : d.degree = ∑ j ∈ d.support, d j := rfl
        omega
      subst hd0; simp
    · simp only [MvPowerSeries.coeff_one, AddMonoidAlgebra.coeff_zero]
      split_ifs with hd0
      · subst hd0; simp at h1; exact absurd h1.symm h2
      · rfl
    · simp only [MvPolynomial.coeff_one]
      subst h3
      split_ifs with hd0
      · subst hd0; simp at h1
      · rfl
    · simp
  map_mul' f g := by
    apply PowerSeries.ext; intro m
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    apply MvPolynomial.ext; intro d
    simp only [coeff_homogeneousComponentPolynomial', MvPolynomial.coeff_sum]
    by_cases hdm : d.degree = m
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdm h), MvPowerSeries.coeff_mul]
      have hconv : ∀ p ∈ Finset.antidiagonal d,
          MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g =
            ∑ q ∈ Finset.antidiagonal m,
              (if p.1.degree = q.1 then MvPowerSeries.coeff p.1 f else 0) *
                (if p.2.degree = q.2 then MvPowerSeries.coeff p.2 g else 0) := by
        intro p hp
        rw [Finset.mem_antidiagonal] at hp
        have hsum_deg : p.1.degree + p.2.degree = m := by
          rw [← map_add Finsupp.degree, hp, hdm]
        rw [Finset.sum_eq_single (p.1.degree, p.2.degree)]
        · simp
        · intro q hq hne
          by_cases h1 : p.1.degree = q.1
          · have h2 : p.2.degree ≠ q.2 := by
              intro h2; apply hne; exact Prod.ext h1.symm h2.symm
            simp [h1, h2]
          · simp [h1]
        · intro hnot
          exact absurd (Finset.mem_antidiagonal.mpr hsum_deg) hnot
      rw [Finset.sum_congr rfl hconv, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [coeff_homogeneousComponentPolynomial']
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdm)]
      symm
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [Finset.mem_antidiagonal] at hq
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      simp only [coeff_homogeneousComponentPolynomial']
      by_cases h1 : p.1.degree = q.1
      · have h2 : p.2.degree ≠ q.2 := by
          intro h2
          apply hdm
          rw [← hp, map_add Finsupp.degree, h1, h2, hq]
        simp [h1, h2]
      · simp [h1]
  map_zero' := by
    apply PowerSeries.ext; intro m
    apply MvPolynomial.ext; intro d
    simp [coeff_homogeneousComponentPolynomial']
  map_add' f g := by
    apply PowerSeries.ext; intro m
    apply MvPolynomial.ext; intro d
    simp only [PowerSeries.coeff_mk, map_add]
    rw [show (MvPowerSeries.homogeneousComponentPolynomial m f +
        MvPowerSeries.homogeneousComponentPolynomial m g).coeff d =
        (MvPowerSeries.homogeneousComponentPolynomial m f).coeff d +
          (MvPowerSeries.homogeneousComponentPolynomial m g).coeff d from rfl]
    simp only [coeff_homogeneousComponentPolynomial', map_add]
    split_ifs <;> simp

/-- The `e`-th monomial coefficient of the `x^m`-coefficient of `substRay lam` is
`MvPowerSeries.coeff e lam` if `e.degree = m`, and `0` otherwise. -/
theorem coeff_coeff_substRay {R : Type*} [CommRing R] {n : ℕ}
    (lam : MvPowerSeries (Fin n) R) (m : ℕ) (e : Fin n →₀ ℕ) :
    (PowerSeries.coeff m (substRay lam)).coeff e =
      if e.degree = m then MvPowerSeries.coeff e lam else 0 := by
  simp only [substRay, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    coeff_homogeneousComponentPolynomial']

/-- The constant term of `substRay lam` is the constant polynomial
`MvPolynomial.C (constantCoeff lam)`. -/
theorem constantCoeff_substRay {R : Type*} [CommRing R] {n : ℕ}
    (lam : MvPowerSeries (Fin n) R) :
    PowerSeries.constantCoeff (substRay lam) =
      MvPolynomial.C (MvPowerSeries.constantCoeff lam) := by
  apply MvPolynomial.ext; intro d
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp only [substRay, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    coeff_homogeneousComponentPolynomial', MvPolynomial.coeff_C]
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hdeg_ne : d.degree ≠ 0 := by
      intro h0
      apply hd0
      ext i
      have hi : i ∉ d.support := by
        intro hmem
        have hle := Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _) hmem
        have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
        have hdeg : d.degree = ∑ j ∈ d.support, d j := rfl
        omega
      exact Finsupp.notMem_support_iff.mp hi
    simp [hd0, hdeg_ne, eq_comm]

/-- Every coefficient `PowerSeries.coeff j (substRay λ)` is a polynomial in `R[z]` of total
degree at most `j`. -/
theorem totalDegree_coeff_substRay_le {R : Type*} [CommRing R] {n : ℕ}
    (lam : MvPowerSeries (Fin n) R) (j : ℕ) :
    (PowerSeries.coeff j (substRay lam)).totalDegree ≤ j := by
  simp only [substRay, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun d hd ↦ ?_
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponentPolynomial'] at hd
  by_cases h : d.degree = j
  · exact h.le
  · simp [h] at hd

/-- `substRay` applied to a constant power series `C r` is `PowerSeries.C (MvPolynomial.C r)`. -/
@[simp]
theorem substRay_C {R : Type*} [CommRing R] {n : ℕ} (r : R) :
    substRay (MvPowerSeries.C r : MvPowerSeries (Fin n) R) =
      PowerSeries.C (MvPolynomial.C r) := by
  apply PowerSeries.ext; intro m
  apply MvPolynomial.ext; intro d
  simp only [substRay, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    coeff_homogeneousComponentPolynomial', PowerSeries.coeff_C]
  split_ifs with h1 h2 h3
  · subst h2
    have hd0 : d = 0 := by
      ext i; by_contra hne
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hne
      have hle := Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hne)
      have hdeg : d.degree = ∑ j ∈ d.support, d j := rfl
      omega
    subst hd0; simp
  · simp only [MvPowerSeries.coeff_C, AddMonoidAlgebra.coeff_zero]
    split_ifs with hd0
    · subst hd0; simp at h1; exact absurd h1.symm h2
    · rfl
  · simp only [MvPolynomial.coeff_C]
    subst h3
    split_ifs with hd0
    · subst hd0; simp at h1
    · rfl
  · simp

/-- `substRay` sends `MvPowerSeries.X i` to `PowerSeries.C (MvPolynomial.X i) * PowerSeries.X`. -/
@[simp]
theorem substRay_X {R : Type*} [CommRing R] {n : ℕ} (i : Fin n) :
    substRay (MvPowerSeries.X i : MvPowerSeries (Fin n) R) =
      PowerSeries.C (MvPolynomial.X i) * PowerSeries.X := by
  apply PowerSeries.ext; intro m
  apply MvPolynomial.ext; intro d
  simp only [substRay, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    coeff_homogeneousComponentPolynomial']
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs with h1 h2 h3
  · subst h2
    simp [MvPowerSeries.coeff_X, MvPolynomial.coeff_X, eq_comm]
  · simp only [MvPowerSeries.coeff_X, mul_zero, AddMonoidAlgebra.coeff_zero]
    split_ifs with hd
    · subst hd; simp at h1; exact absurd h1.symm h2
    · rfl
  · subst h3
    simp only [mul_one, MvPolynomial.coeff_X]
    split_ifs with hd
    · subst hd; simp at h1
    · rfl
  · simp

/-- Evaluating `z ↦ a` on `substRay` sends `MvPolynomial.X i` to `C (a i) * X` in
`PowerSeries R`. -/
@[expose] noncomputable def evalRay {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    PowerSeries (MvPolynomial (Fin n) R) →+* PowerSeries R :=
  PowerSeries.map (MvPolynomial.eval a)

/-- Explicit `PowerSeries.map` formula for `evalRay a`. -/
theorem evalRay_eq_map {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    evalRay a = PowerSeries.map (MvPolynomial.eval a) := rfl

/-- Specialization of `toMvPowerSeriesPoly f` along `substRay`: equals
$g = f(z_1 x, \dots, z_n x, y) \in R[\mathbf{z}][[x]][y]$ (`main.tex:406-409`). -/
@[expose] noncomputable def rayPoly {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) : Polynomial (PowerSeries (MvPolynomial (Fin n) R)) :=
  (toMvPowerSeriesPoly f).map substRay

/-- Explicit `Polynomial.map` formula for `rayPoly f`. -/
theorem rayPoly_eq_map {R : Type*} [CommRing R] {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) R) :
    rayPoly f = (toMvPowerSeriesPoly f).map substRay := rfl

/-- Evaluating `rayPoly f` at `z ↦ a` agrees with embedding `restrictLine a f` into
`Polynomial (PowerSeries R)`. -/
theorem map_evalRay_rayPoly {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R)
    (f : MvPolynomial (Fin (n + 1)) R) :
    (rayPoly f).map (evalRay a) =
      (finLastEquiv R 1 (restrictLine a f)).map
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ (PowerSeries.X : PowerSeries R))).toRingHom := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    have h1 : finLastEquiv R n (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      simpa [MvPolynomial.algebraMap_eq] using AlgEquiv.commutes (finLastEquiv R n) r
    have h2 : finLastEquiv R 1 (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      simpa [MvPolynomial.algebraMap_eq] using AlgEquiv.commutes (finLastEquiv R 1) r
    simp [rayPoly, toMvPowerSeriesPoly, evalRay, h1, h2]
  | add p q hp hq =>
    simp only [rayPoly, toMvPowerSeriesPoly, map_add, Polynomial.map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j hp =>
    simp only [rayPoly, toMvPowerSeriesPoly, map_mul, Polynomial.map_mul] at hp ⊢
    rw [hp]
    congr 1
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [finLastEquiv_X_last, restrictLine_X_last, show (1 : Fin 2) = Fin.last 1 from rfl,
        finLastEquiv_X_last]
      simp
    · rw [finLastEquiv_X_castSucc, restrictLine_X_castSucc, map_mul,
        show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, finLastEquiv_X_castSucc]
      have hC : finLastEquiv R 1 (MvPolynomial.C (a i)) = Polynomial.C (MvPolynomial.C (a i)) := by
        simpa [MvPolynomial.algebraMap_eq] using AlgEquiv.commutes (finLastEquiv R 1) (a i)
      rw [hC]
      simp [evalRay]

/-! ### 3. Complete Hensel Factorization Under Hypothesis (H) (`main.tex:393-411`) -/

/-- Under Hypothesis (H) over an algebraically closed field $\mathbb{K}$,
$f \in \mathbb{K}[\mathbf{x}, y]$ of degree $d \ge 1$ admits $d$ pairwise distinct power-series
roots $\lambda_1, \dots, \lambda_d \in \mathbb{K}[[\mathbf{x}]]$ whose constant terms are the $d$
distinct roots of $f(\mathbf{0}, y)$ and such that
$f(\mathbf{x}, y) = \prod_{i=1}^d (y - \lambda_i(\mathbf{x}))$ in
$\mathbb{K}[[\mathbf{x}]][y]$ (`main.tex:393-405`). -/
theorem exists_henselFactorization {K : Type*} [Field K] [IsAlgClosed K] {n d : ℕ}
    {f : MvPolynomial (Fin (n + 1)) K} (hdeg : f.totalDegree = d) (hH : SatisfiesHypH f) :
    ∃ lam : Fin d → MvPowerSeries (Fin n) K,
      Function.Injective (fun i ↦ MvPowerSeries.constantCoeff (lam i)) ∧
      toMvPowerSeriesPoly f = ∏ i : Fin d, (Polynomial.X - Polynomial.C (lam i)) := by
  classical
  have hbar_monic : (evalZeroY f).Monic := hH.monic_y.map _
  have hbar_deg : (evalZeroY f).natDegree = d := by
    rw [evalZeroY_eq_map_finLastEquiv, hH.monic_y.natDegree_map, natDegree_finLastEquiv,
      hH.degreeOf_y_eq_totalDegree, hdeg]
  have hbar_sep : (evalZeroY f).Separable := by
    have hres := hH.resultant_ne_zero
    by_contra hnot
    -- If `evalZeroY f` is not separable, `evalZeroY f` and its derivative share a root in `K`.
    have hnot_cop : ¬ IsCoprime (evalZeroY f) (evalZeroY f).derivative := hnot
    -- Use `TauCeti` / `Mathlib` resultant characterization of separability.
    by_cases hder0 : (evalZeroY f).derivative = 0
    · rw [hder0, Polynomial.natDegree_zero, Polynomial.resultant_zero_right] at hres
      have hd1 : 1 ≤ d := hdeg ▸ hH.one_le_totalDegree
      rw [hbar_deg, zero_pow (by omega), zero_mul] at hres
      exact hres rfl
    · have hgcd : ¬ IsUnit (EuclideanDomain.gcd (evalZeroY f) (evalZeroY f).derivative) := by
        intro hu
        apply hnot_cop
        obtain ⟨u, hu_eq⟩ := hu
        refine ⟨(u⁻¹ : (Polynomial K)ˣ) *
            EuclideanDomain.gcdA (evalZeroY f) (evalZeroY f).derivative,
          (u⁻¹ : (Polynomial K)ˣ) *
            EuclideanDomain.gcdB (evalZeroY f) (evalZeroY f).derivative, ?_⟩
        have hbez := EuclideanDomain.gcd_eq_gcd_ab (evalZeroY f) (evalZeroY f).derivative
        calc (u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdA (evalZeroY f) (evalZeroY f).derivative *
              evalZeroY f +
            (u⁻¹ : (Polynomial K)ˣ) * EuclideanDomain.gcdB (evalZeroY f) (evalZeroY f).derivative *
              (evalZeroY f).derivative
            = (u⁻¹ : (Polynomial K)ˣ) * (evalZeroY f *
                EuclideanDomain.gcdA (evalZeroY f) (evalZeroY f).derivative +
                (evalZeroY f).derivative *
                EuclideanDomain.gcdB (evalZeroY f) (evalZeroY f).derivative) := by ring
          _ = (u⁻¹ : (Polynomial K)ˣ) * (u : Polynomial K) := by rw [← hbez, ← hu_eq]
          _ = 1 := Units.inv_mul u
      -- Any common root in algebraically closed `K` makes `resultant = 0`!
      have hgcd_deg :
          0 < (EuclideanDomain.gcd (evalZeroY f) (evalZeroY f).derivative).natDegree := by
        by_contra h0
        push Not at h0
        have hle0 : (EuclideanDomain.gcd (evalZeroY f) (evalZeroY f).derivative).natDegree = 0 :=
          Nat.eq_zero_of_le_zero h0
        have hne0 : EuclideanDomain.gcd (evalZeroY f) (evalZeroY f).derivative ≠ 0 := by
          intro hz
          exact hbar_monic.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp hz).1
        have hC := Polynomial.eq_C_of_natDegree_eq_zero hle0
        rw [hC] at hne0 hgcd
        exact hgcd (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.C_ne_zero.mp hne0)))
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root
          (EuclideanDomain.gcd (evalZeroY f) (evalZeroY f).derivative) (by
        rw [Polynomial.degree_eq_natDegree (by
          intro hz; exact hbar_monic.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp hz).1)]
        exact_mod_cast hgcd_deg.ne')
      have hr1 : (evalZeroY f).IsRoot r := by
        obtain ⟨t, ht⟩ := EuclideanDomain.gcd_dvd_left (evalZeroY f) (evalZeroY f).derivative
        rw [Polynomial.IsRoot, ht, Polynomial.eval_mul, hr.eq_zero, zero_mul]
      have hr2 : (evalZeroY f).derivative.IsRoot r := by
        obtain ⟨t, ht⟩ := EuclideanDomain.gcd_dvd_right (evalZeroY f) (evalZeroY f).derivative
        rw [Polynomial.IsRoot, ht, Polynomial.eval_mul, hr.eq_zero, zero_mul]
      have h1 : (Polynomial.X - Polynomial.C r) ∣ evalZeroY f := Polynomial.dvd_iff_isRoot.mpr hr1
      have h2 : (Polynomial.X - Polynomial.C r) ∣ (evalZeroY f).derivative :=
        Polynomial.dvd_iff_isRoot.mpr hr2
      obtain ⟨q₁, hq₁⟩ := h1
      obtain ⟨q₂, hq₂⟩ := h2
      have hq₁_ne : q₁ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq₁; exact hbar_monic.ne_zero hq₁
      have hq₂_ne : q₂ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hq₂; exact hder0 hq₂
      have hdeg1 : (evalZeroY f).natDegree = 1 + q₁.natDegree := by
        rw [hq₁, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq₁_ne,
          Polynomial.natDegree_X_sub_C]
      have hdeg2 : (evalZeroY f).derivative.natDegree = 1 + q₂.natDegree := by
        rw [hq₂, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq₂_ne,
          Polynomial.natDegree_X_sub_C]
      change Polynomial.resultant (evalZeroY f) (evalZeroY f).derivative
          (evalZeroY f).natDegree (evalZeroY f).derivative.natDegree ≠ 0 at hres
      rw [hdeg1, hdeg2, hq₂, hq₁] at hres
      rw [show (1 : ℕ) = (Polynomial.X - Polynomial.C r).natDegree from
        (Polynomial.natDegree_X_sub_C r).symm] at hres
      rw [Polynomial.resultant_mul_left _ _ _ _ (by rw [← hq₂, hdeg2]; simp)] at hres
      rw [Polynomial.natDegree_X_sub_C,
        Polynomial.resultant_X_sub_C_left ((Polynomial.X - Polynomial.C r) * q₂)
          (1 + q₂.natDegree) r (by rw [← hq₂, hdeg2])] at hres
      rw [← hq₂, hr2.eq_zero, zero_mul] at hres
      exact hres rfl
  have hsplits : (evalZeroY f).Splits := IsAlgClosed.splits _
  have hnodup : (evalZeroY f).roots.Nodup := Polynomial.nodup_roots hbar_sep
  have hcard : (evalZeroY f).roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp hsplits, hbar_deg]
  let e : Fin d ≃ {r : K // r ∈ (evalZeroY f).roots} :=
    (Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hcard]))
      |>.trans (Equiv.subtypeEquivRight fun _ ↦ Multiset.mem_toFinset)
  have hsimple : ∀ i : Fin d,
      (evalZeroY f).eval (e i).1 = 0 ∧ (evalZeroY f).derivative.eval (e i).1 ≠ 0 := by
    intro i
    have hmem : (e i).1 ∈ (evalZeroY f).roots := (e i).2
    have hrt : (evalZeroY f).IsRoot (e i).1 := (Polynomial.mem_roots hbar_monic.ne_zero).mp hmem
    refine ⟨hrt, ?_⟩
    intro hder
    have hcop := hbar_sep
    obtain ⟨u, v, huv⟩ := hcop
    have hev := congr_arg (Polynomial.eval (e i).1) huv
    simp [hrt.eq_zero, hder] at hev
  have hlifts : ∀ i : Fin d, ∃ lam : MvPowerSeries (Fin n) K,
      (toMvPowerSeriesPoly f).eval lam = 0 ∧ MvPowerSeries.constantCoeff lam = (e i).1 :=
    fun i ↦ let ⟨lam, hlam, _⟩ := lem_hensel f (hsimple i).1 (hsimple i).2; ⟨lam, hlam⟩
  choose lam hlam_root hlam_const using hlifts
  have hinj : Function.Injective (fun i ↦ MvPowerSeries.constantCoeff (lam i)) := by
    intro i j hij
    dsimp only at hij
    rw [hlam_const i, hlam_const j] at hij
    exact e.injective (Subtype.ext hij)
  refine ⟨lam, hinj, ?_⟩
  -- Since `lam i - lam j` has nonzero constant term for `i ≠ j`, it is a unit in `K[[x]]`,
  -- so the monic factors `X - C (lam i)` are pairwise coprime and divide `toMvPowerSeriesPoly f`.
  have hmon_f : (toMvPowerSeriesPoly f).Monic := hH.monic_y.map _
  have hdeg_f : (toMvPowerSeriesPoly f).natDegree = d := by
    rw [toMvPowerSeriesPoly, hH.monic_y.natDegree_map, natDegree_finLastEquiv,
      hH.degreeOf_y_eq_totalDegree, hdeg]
  have hdvd_prod : ∀ s : Finset (Fin d),
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (lam i))) ∣ toMvPowerSeriesPoly f := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have hdvd_i : (Polynomial.X - Polynomial.C (lam i)) ∣ toMvPowerSeriesPoly f :=
        Polynomial.dvd_iff_isRoot.mpr (hlam_root i)
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (lam i))
          (∏ j ∈ s, (Polynomial.X - Polynomial.C (lam j))) := by
        refine IsCoprime.prod_right fun j hj ↦ ?_
        have hne : MvPowerSeries.constantCoeff (lam i - lam j) ≠ 0 := by
          rw [map_sub, sub_ne_zero]
          intro heq
          exact hi (hinj heq ▸ hj)
        have hu : IsUnit (lam i - lam j) :=
          (MvPowerSeries.isUnit_iff_constantCoeff).mpr (isUnit_iff_ne_zero.mpr hne)
        obtain ⟨u, hu_eq⟩ := hu
        let uinv : MvPowerSeries (Fin n) K := ↑(u⁻¹)
        refine ⟨-Polynomial.C uinv, Polynomial.C uinv, ?_⟩
        calc -Polynomial.C uinv * (Polynomial.X - Polynomial.C (lam i)) +
              Polynomial.C uinv * (Polynomial.X - Polynomial.C (lam j))
            = Polynomial.C (uinv * (lam i - lam j)) := by
                simp only [map_mul, map_sub]; ring
          _ = 1 := by
              rw [← hu_eq]
              have h1 : uinv * (u : MvPowerSeries (Fin n) K) = 1 := by
                simp only [uinv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
              rw [h1, map_one]
      exact hcop.mul_dvd hdvd_i ih
  obtain ⟨q, hq⟩ := hdvd_prod Finset.univ
  have hprod_monic : (∏ i : Fin d, (Polynomial.X - Polynomial.C (lam i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hprod_deg : (∏ i : Fin d, (Polynomial.X - Polynomial.C (lam i))).natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hq_ne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hmon_f.ne_zero hq
  have hq_deg : q.natDegree = 0 := by
    have hmul := hprod_monic.natDegree_mul' hq_ne
    rw [← hq, hdeg_f, hprod_deg] at hmul
    omega
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congr_arg Polynomial.leadingCoeff hq
    have hmul_lc : ((∏ i : Fin d, (Polynomial.X - Polynomial.C (lam i))) * q).leadingCoeff =
        (∏ i : Fin d, (Polynomial.X - Polynomial.C (lam i))).leadingCoeff * q.leadingCoeff := by
      apply Polynomial.leadingCoeff_mul'
      rw [hprod_monic.leadingCoeff, one_mul]
      exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    rw [hmon_f.leadingCoeff, hmul_lc, hprod_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq_one : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    have hc0 : q.coeff 0 = 1 := by rw [← hq_deg]; exact hq_lc
    rw [hc0, map_one]
  simpa [hq_one] using hq

end Papers.arxiv_2402_11915
