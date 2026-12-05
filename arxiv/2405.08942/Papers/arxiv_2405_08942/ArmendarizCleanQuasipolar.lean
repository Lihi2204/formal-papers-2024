module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tugce Pekacar Calci, Serhat Emirhan Soycan,
   "Reversibility of rings with respect to the Zhou Radical", arXiv:2405.08942,
   https://arxiv.org/abs/2405.08942v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08942/README.md.
-/

public import PaperLib.RingTheory.Jacobson.DeltaRadical.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.LocalRing.Defs
public import Papers.arxiv_2405_08942.Basic

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Basic
import TauCeti.Data.Rat.NumDenDvd

/-!
# $\delta$-Armendariz, $\delta$-Clean, and $\delta$-Quasipolar Rings

This module formalizes Definition 2.20 through Example 2.25 of
Tugce Pekacar Calci and Serhat Emirhan Soycan,
*"Reversibility of rings with respect to the Zhou Radical"* (`arXiv:2405.08942v1`),
under standard Lean axioms:

1. **Definition 2.20 and Proposition 2.21**: $\delta$-Armendariz (`IsDeltaArmendariz`) and
   $\delta$-linear Armendariz (`IsDeltaLinearArmendariz`) rings, the inclusion
   `isDeltaLinearArmendariz_of_isDeltaArmendariz`, and the proof that every $\delta$-reversible
   ring is $\delta$-linear Armendariz (`isDeltaLinearArmendariz_of_isDeltaReversible`).
2. **Theorem 2.22**: $\delta$-clean rings (`IsDeltaClean`) and the proof that every
   $\delta$-clean ring is $\delta$-reversible (`isDeltaReversible_of_isDeltaClean`).
3. **Lemma 2.23 and Corollary 2.24**: $\delta$-spectral idempotents (`IsDeltaSpectralIdempotent`),
   $\delta$-quasipolar rings (`IsDeltaQuasipolar`), the implication
   `isDeltaClean_of_isDeltaQuasipolar`, Lemma 2.23
   (`mem_zhouRadical_of_isNilpotent_of_isDeltaSpectralIdempotent`), and both proofs of
   Corollary 2.24 (`isDeltaReversible_of_isDeltaQuasipolar` and
   `isDeltaReversible_of_isDeltaQuasipolar_via_lemma`).
4. **Example 2.25 (discrepancy analysis and sharp repair)**: the eventually-constant tail subring
   `eventuallyConstTailSubring p hp` of `ℕ → ℚ` with tail in the localization `ratLocAtPrime p hp`
   of `ℤ` at a prime `p`, the characterization of its right socle and Zhou radical
   (`ker_tailHom_eq_rightSocleIdeal`, `mem_zhouRadical_eventuallyConstTailSubring_iff`), the
   disproof of the $p = 2$ reading (`isDeltaQuasipolar_eventuallyConstTailSubring_two`), the
   repaired Example 2.25 at $p = 3$ (`example_2_25_repaired_three`), and the elementary witness `ℤ`
   (`isDeltaReversible_and_not_isDeltaQuasipolar_int`).
-/

public section

namespace Papers.arxiv_2405_08942

open MulOpposite PaperLib

variable {R : Type*} [Ring R]

/-! ### 1. $\delta$-Armendariz and $\delta$-linear Armendariz rings (Def. 2.20, Prop. 2.21) -/

variable (R) in
/-- Definition 2.20 (`main.tex:358-362`): a ring $R$ is *$\delta$-Armendariz* if whenever
$f(x) g(x) = 0$ in $R[x]$, every coefficient product $a_i b_j$ lies in $\delta(R)$. -/
def IsDeltaArmendariz : Prop :=
  ∀ f g : Polynomial R, f * g = 0 → ∀ i j : ℕ, f.coeff i * g.coeff j ∈ zhouRadical R

variable (R) in
/-- Definitional unfolding of `IsDeltaArmendariz`. -/
theorem isDeltaArmendariz_def :
    IsDeltaArmendariz R =
      (∀ f g : Polynomial R, f * g = 0 → ∀ i j : ℕ, f.coeff i * g.coeff j ∈ zhouRadical R) := by
  rfl

/-- Elementwise characterization of `IsDeltaArmendariz R`. -/
@[simp]
theorem isDeltaArmendariz_iff :
    IsDeltaArmendariz R ↔
      ∀ f g : Polynomial R, f * g = 0 → ∀ i j : ℕ, f.coeff i * g.coeff j ∈ zhouRadical R := by
  rfl

variable (R) in
/-- Definition 2.20 (`main.tex:362-365`): a ring $R$ is *$\delta$-linear Armendariz* if whenever
$(a_0 + a_1 x)(b_0 + b_1 x) = 0$ in $R[x]$, all four products $a_i b_j$ ($0 \le i, j \le 1$) lie
in $\delta(R)$. -/
def IsDeltaLinearArmendariz : Prop :=
  ∀ a₀ a₁ b₀ b₁ : R,
    (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X) *
        (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X) = 0 →
      a₀ * b₀ ∈ zhouRadical R ∧ a₀ * b₁ ∈ zhouRadical R ∧
        a₁ * b₀ ∈ zhouRadical R ∧ a₁ * b₁ ∈ zhouRadical R

variable (R) in
/-- Definitional unfolding of `IsDeltaLinearArmendariz`. -/
theorem isDeltaLinearArmendariz_def :
    IsDeltaLinearArmendariz R =
      (∀ a₀ a₁ b₀ b₁ : R,
        (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X) *
            (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X) = 0 →
          a₀ * b₀ ∈ zhouRadical R ∧ a₀ * b₁ ∈ zhouRadical R ∧
            a₁ * b₀ ∈ zhouRadical R ∧ a₁ * b₁ ∈ zhouRadical R) := by
  rfl

/-- Elementwise characterization of `IsDeltaLinearArmendariz R`. -/
@[simp]
theorem isDeltaLinearArmendariz_iff :
    IsDeltaLinearArmendariz R ↔
      ∀ a₀ a₁ b₀ b₁ : R,
        (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X) *
            (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X) = 0 →
          a₀ * b₀ ∈ zhouRadical R ∧ a₀ * b₁ ∈ zhouRadical R ∧
            a₁ * b₀ ∈ zhouRadical R ∧ a₁ * b₁ ∈ zhouRadical R := by
  rfl

private theorem coeff_linear_zero (a₀ a₁ : R) :
    (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X).coeff 0 = a₀ := by
  simp

private theorem coeff_linear_one (a₀ a₁ : R) :
    (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X).coeff 1 = a₁ := by
  simp

/-- Every $\delta$-Armendariz ring is $\delta$-linear Armendariz. -/
theorem isDeltaLinearArmendariz_of_isDeltaArmendariz (h : IsDeltaArmendariz R) :
    IsDeltaLinearArmendariz R := by
  intro a₀ a₁ b₀ b₁ hfg
  have h00 := h _ _ hfg 0 0
  have h01 := h _ _ hfg 0 1
  have h10 := h _ _ hfg 1 0
  have h11 := h _ _ hfg 1 1
  rw [coeff_linear_zero, coeff_linear_zero] at h00
  rw [coeff_linear_zero, coeff_linear_one] at h01
  rw [coeff_linear_one, coeff_linear_zero] at h10
  rw [coeff_linear_one, coeff_linear_one] at h11
  exact ⟨h00, h01, h10, h11⟩

/-- Unconditional witness for `IsDeltaArmendariz`: `ℤ` is $\delta$-Armendariz. -/
theorem isDeltaArmendariz_int : IsDeltaArmendariz ℤ := by
  intro f g hfg i j
  rcases mul_eq_zero.mp hfg with rfl | rfl
  · simp [(zhouRadical ℤ).zero_mem]
  · simp [(zhouRadical ℤ).zero_mem]

/-- Proposition 2.21 (`main.tex:368-384`): every $\delta$-reversible ring is
$\delta$-linear Armendariz. -/
theorem isDeltaLinearArmendariz_of_isDeltaReversible (h : IsDeltaReversible R) :
    IsDeltaLinearArmendariz R := by
  intro a₀ a₁ b₀ b₁ hfg
  have hexpand :
      (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X) *
          (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X) =
        Polynomial.C (a₀ * b₀) + Polynomial.C (a₀ * b₁ + a₁ * b₀) * Polynomial.X +
          Polynomial.C (a₁ * b₁) * Polynomial.X ^ 2 := by
    have hXC : Polynomial.X * Polynomial.C b₀ = Polynomial.C b₀ * Polynomial.X :=
      Polynomial.X_mul_C b₀
    have hXC1 : Polynomial.X * Polynomial.C b₁ = Polynomial.C b₁ * Polynomial.X :=
      Polynomial.X_mul_C b₁
    calc
      (Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X) *
          (Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X)
        = Polynomial.C a₀ * Polynomial.C b₀ + Polynomial.C a₀ * (Polynomial.C b₁ * Polynomial.X) +
            (Polynomial.C a₁ * Polynomial.X * Polynomial.C b₀ +
              Polynomial.C a₁ * Polynomial.X * (Polynomial.C b₁ * Polynomial.X)) := by
          rw [add_mul, mul_add, mul_add]
      _ = Polynomial.C (a₀ * b₀) + Polynomial.C (a₀ * b₁) * Polynomial.X +
            (Polynomial.C (a₁ * b₀) * Polynomial.X +
              Polynomial.C (a₁ * b₁) * Polynomial.X ^ 2) := by
          rw [← map_mul, ← mul_assoc, ← map_mul, mul_assoc (Polynomial.C a₁), hXC, ← mul_assoc,
            ← map_mul, mul_assoc (Polynomial.C a₁), ← mul_assoc Polynomial.X, hXC1, mul_assoc,
            ← sq, ← mul_assoc, ← map_mul]
      _ = Polynomial.C (a₀ * b₀) + Polynomial.C (a₀ * b₁ + a₁ * b₀) * Polynomial.X +
            Polynomial.C (a₁ * b₁) * Polynomial.X ^ 2 := by
          rw [map_add, add_mul]
          abel
  rw [hexpand] at hfg
  have hc0 : a₀ * b₀ = 0 := by
    have := congrArg (fun p : Polynomial R ↦ p.coeff 0) hfg
    simpa [-map_mul, Polynomial.coeff_C_mul_X_pow] using this
  have hc1 : a₀ * b₁ + a₁ * b₀ = 0 := by
    have := congrArg (fun p : Polynomial R ↦ p.coeff 1) hfg
    simpa [-map_mul, Polynomial.coeff_C_mul_X_pow] using this
  have hc2 : a₁ * b₁ = 0 := by
    have := congrArg (fun p : Polynomial R ↦ p.coeff 2) hfg
    simpa [-map_mul, Polynomial.coeff_C_mul_X_pow] using this
  have ha0b0 : a₀ * b₀ ∈ zhouRadical R := hc0 ▸ (zhouRadical R).zero_mem
  have ha1b1 : a₁ * b₁ ∈ zhouRadical R := hc2 ▸ (zhouRadical R).zero_mem
  have ha0b1 : a₀ * b₁ ∈ zhouRadical R := by
    apply mem_zhouRadical_of_forall_mul_mul_mem
    intro r
    have h_zero : a₀ * (b₀ * r) = 0 := by
      rw [← mul_assoc, hc0, zero_mul]
    have hb0ra0 : b₀ * r * a₀ ∈ zhouRadical R := isDeltaReversible_iff.mp h h_zero
    have ha1b0ra0 : a₁ * (b₀ * r * a₀) ∈ zhouRadical R :=
      (zhouRadical R).mul_mem_left a₁ hb0ra0
    have hsum0 : a₀ * b₁ * r * a₀ + a₁ * (b₀ * r * a₀) = 0 := by
      calc a₀ * b₁ * r * a₀ + a₁ * (b₀ * r * a₀)
          = (a₀ * b₁ + a₁ * b₀) * (r * a₀) := by
            rw [add_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
        _ = 0 * (r * a₀) := by rw [hc1]
        _ = 0 := zero_mul _
    have ha0b1ra0 : a₀ * b₁ * r * a₀ ∈ zhouRadical R := by
      have heq : a₀ * b₁ * r * a₀ = -(a₁ * (b₀ * r * a₀)) := eq_neg_of_add_eq_zero_left hsum0
      rw [heq]
      exact (zhouRadical R).neg_mem ha1b0ra0
    have hmul := Ideal.mul_mem_right b₁ (zhouRadical R) ha0b1ra0
    simpa [mul_assoc] using hmul
  have ha1b0 : a₁ * b₀ ∈ zhouRadical R := by
    have heq : a₁ * b₀ = -(a₀ * b₁) := eq_neg_of_add_eq_zero_right hc1
    rw [heq]
    exact (zhouRadical R).neg_mem ha0b1
  exact ⟨ha0b0, ha0b1, ha1b0, ha1b1⟩

/-! ### 2. $\delta$-clean rings and Theorem 2.22 -/

variable (R) in
/-- A ring $R$ is *$\delta$-clean* (`main.tex:387`) if every element $x \in R$ can be written as
$x = e + d$ with $e^2 = e$ and $d \in \delta(R)$. -/
def IsDeltaClean : Prop :=
  ∀ x : R, ∃ e d : R, IsIdempotentElem e ∧ d ∈ zhouRadical R ∧ x = e + d

variable (R) in
/-- Definitional unfolding of `IsDeltaClean`. -/
theorem isDeltaClean_def :
    IsDeltaClean R =
      (∀ x : R, ∃ e d : R, IsIdempotentElem e ∧ d ∈ zhouRadical R ∧ x = e + d) := by
  rfl

/-- Elementwise characterization of `IsDeltaClean R`. -/
@[simp]
theorem isDeltaClean_iff :
    IsDeltaClean R ↔
      ∀ x : R, ∃ e d : R, IsIdempotentElem e ∧ d ∈ zhouRadical R ∧ x = e + d := by
  rfl

/-- Theorem 2.22 (`\label{deltaclean}`, `main.tex:389-395`): every $\delta$-clean ring is
$\delta$-reversible. -/
theorem isDeltaReversible_of_isDeltaClean (h : IsDeltaClean R) : IsDeltaReversible R := by
  rw [isDeltaReversible_iff]
  intro a b hab
  obtain ⟨e, d, he, hd, hba⟩ := h (b * a)
  have hba2 : (b * a) * (b * a) = 0 := by
    calc (b * a) * (b * a) = b * (a * b) * a := by rw [mul_assoc, mul_assoc, ← mul_assoc a]
    _ = b * 0 * a := by rw [hab]
    _ = 0 := by rw [mul_zero, zero_mul]
  have hed2 : e + e * d + d * e + d * d = 0 := by
    have hmul : (e + d) * (e + d) = 0 := hba ▸ hba2
    rw [add_mul, mul_add, mul_add, he.eq] at hmul
    simpa [add_assoc] using hmul
  have hba_eq : b * a = d - e * d - d * e - d * d := by
    have he_eq : e = -(e * d) - d * e - d * d := by
      apply eq_of_sub_eq_zero
      calc e - (-(e * d) - d * e - d * d)
          = e + e * d + d * e + d * d := by abel
        _ = 0 := hed2
    calc b * a = e + d := hba
      _ = (-(e * d) - d * e - d * d) + d := congrArg (· + d) he_eq
      _ = d - e * d - d * e - d * d := by abel
  have hed : e * d ∈ zhouRadical R := (zhouRadical R).mul_mem_left e hd
  have hde : d * e ∈ zhouRadical R := Ideal.mul_mem_right e (zhouRadical R) hd
  have hdd : d * d ∈ zhouRadical R := (zhouRadical R).mul_mem_left d hd
  rw [hba_eq]
  exact (zhouRadical R).sub_mem
    ((zhouRadical R).sub_mem ((zhouRadical R).sub_mem hd hed) hde) hdd

/-! ### 3. $\delta$-quasipolar rings, Lemma 2.23, and Corollary 2.24 -/

/-- An idempotent $p \in R$ is a *$\delta$-spectral idempotent* of $a \in R$
(`main.tex:398-405`) if $p^2 = p$, $p \in \mathrm{comm}^2(a)$, and $a + p \in \delta(R)$. -/
def IsDeltaSpectralIdempotent (a p : R) : Prop :=
  IsIdempotentElem p ∧ p ∈ Ring.doubleCommutant a ∧ a + p ∈ zhouRadical R

/-- Definitional unfolding of `IsDeltaSpectralIdempotent`. -/
theorem isDeltaSpectralIdempotent_def (a p : R) :
    IsDeltaSpectralIdempotent a p =
      (IsIdempotentElem p ∧ p ∈ Ring.doubleCommutant a ∧ a + p ∈ zhouRadical R) := by
  rfl

/-- Characterization of `IsDeltaSpectralIdempotent a p`. -/
@[simp]
theorem isDeltaSpectralIdempotent_iff {a p : R} :
    IsDeltaSpectralIdempotent a p ↔
      IsIdempotentElem p ∧ p ∈ Ring.doubleCommutant a ∧ a + p ∈ zhouRadical R := by
  rfl

variable (R) in
/-- A ring $R$ is *$\delta$-quasipolar* (`main.tex:398-405`) if every element $a \in R$ admits a
$\delta$-spectral idempotent $p \in R$. -/
def IsDeltaQuasipolar : Prop :=
  ∀ a : R, ∃ p : R, IsDeltaSpectralIdempotent a p

variable (R) in
/-- Definitional unfolding of `IsDeltaQuasipolar`. -/
theorem isDeltaQuasipolar_def :
    IsDeltaQuasipolar R = (∀ a : R, ∃ p : R, IsDeltaSpectralIdempotent a p) := by
  rfl

/-- Characterization of `IsDeltaQuasipolar R`. -/
@[simp]
theorem isDeltaQuasipolar_iff :
    IsDeltaQuasipolar R ↔ ∀ a : R, ∃ p : R, IsDeltaSpectralIdempotent a p := by
  rfl

/-- Every $\delta$-quasipolar ring is $\delta$-clean. -/
theorem isDeltaClean_of_isDeltaQuasipolar (h : IsDeltaQuasipolar R) : IsDeltaClean R := by
  intro x
  obtain ⟨p, hp_idem, _, hxp⟩ := h (-x)
  refine ⟨p, -((-x) + p), hp_idem, (zhouRadical R).neg_mem hxp, ?_⟩
  abel

/-- Lemma 2.23 (`\label{deltaquasi}`, `main.tex:397-456`): if $a \in R$ is nilpotent and $p \in R$
is a $\delta$-spectral idempotent of $a$, then $p \in \delta(R)$. -/
theorem mem_zhouRadical_of_isNilpotent_of_isDeltaSpectralIdempotent {a p : R}
    (ha : IsNilpotent a) (hp : IsDeltaSpectralIdempotent a p) :
    p ∈ zhouRadical R := by
  obtain ⟨n, han⟩ := ha
  rcases hp with ⟨hp_idem, hp_dc, hap⟩
  have hp_comm : a * p = p * a :=
    Ring.mem_commutant_iff.mp (Ring.doubleCommutant_le_commutant a hp_dc)
  have hstep : ∀ k : ℕ, k ≤ n → a ^ (n - k) * p ∈ zhouRadical R := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, han, zero_mul]
      exact (zhouRadical R).zero_mem
    | succ k ih =>
      intro hk
      have hprev : a ^ (n - k) * p ∈ zhouRadical R := ih (Nat.le_of_succ_le hk)
      set m : ℕ := n - (k + 1)
      have hm1 : m + 1 = n - k := by omega
      have hmul : a ^ m * p * (a + p) ∈ zhouRadical R :=
        (zhouRadical R).mul_mem_left (a ^ m * p) hap
      have hid : a ^ m * p = a ^ m * p * (a + p) - a ^ (m + 1) * p := by
        have hpa : a ^ m * p * a = a ^ (m + 1) * p := by
          rw [mul_assoc, ← hp_comm, ← mul_assoc, ← pow_succ]
        have hpp : a ^ m * p * p = a ^ m * p := by
          rw [mul_assoc, hp_idem.eq]
        rw [mul_add, hpa, hpp, add_sub_cancel_left]
      rw [hid, hm1]
      exact (zhouRadical R).sub_mem hmul hprev
  have hfinal := hstep n le_rfl
  simpa using hfinal

/-- Corollary 2.24 (`\label{quasi-revers}`, `main.tex:460-465`): every $\delta$-quasipolar ring
is $\delta$-reversible (via Theorem 2.22). -/
theorem isDeltaReversible_of_isDeltaQuasipolar (h : IsDeltaQuasipolar R) :
    IsDeltaReversible R :=
  isDeltaReversible_of_isDeltaClean (isDeltaClean_of_isDeltaQuasipolar h)

/-- Corollary 2.24 (`\label{quasi-revers}`, `main.tex:465-469`): second proof of Corollary 2.24
directly via Lemma 2.23. -/
theorem isDeltaReversible_of_isDeltaQuasipolar_via_lemma (h : IsDeltaQuasipolar R) :
    IsDeltaReversible R := by
  rw [isDeltaReversible_iff]
  intro a b hab
  have hnil : IsNilpotent (b * a) := by
    refine ⟨2, ?_⟩
    rw [sq]
    calc (b * a) * (b * a) = b * (a * b) * a := by rw [mul_assoc, mul_assoc, ← mul_assoc a]
    _ = b * 0 * a := by rw [hab]
    _ = 0 := by rw [mul_zero, zero_mul]
  obtain ⟨p, hp⟩ := h (b * a)
  have hp_mem : p ∈ zhouRadical R :=
    mem_zhouRadical_of_isNilpotent_of_isDeltaSpectralIdempotent hnil hp
  have hsum_mem : b * a + p ∈ zhouRadical R := hp.2.2
  have hba_eq : b * a = (b * a + p) - p := (add_sub_cancel_right (b * a) p).symm
  rw [hba_eq]
  exact (zhouRadical R).sub_mem hsum_mem hp_mem

/-! ### 4. Example 2.25: discrepancy analysis, sharp repair, and elementary witness -/

private theorem rat_den_add_dvd (q₁ q₂ : ℚ) :
    ((q₁ + q₂).den : ℤ) ∣ ((q₁.den * q₂.den : ℕ) : ℤ) := by
  apply Rat.den_dvd_of_intCast_eq_mul_intCast (q₁ + q₂)
    (a' := q₁.num * q₂.den + q₂.num * q₁.den)
  have h1 : q₁ * (q₁.den : ℚ) = (q₁.num : ℚ) := Rat.mul_den_eq_num q₁
  have h2 : q₂ * (q₂.den : ℚ) = (q₂.num : ℚ) := Rat.mul_den_eq_num q₂
  push_cast
  calc (q₁.num : ℚ) * (q₂.den : ℚ) + (q₂.num : ℚ) * (q₁.den : ℚ)
      = q₁ * (q₁.den : ℚ) * (q₂.den : ℚ) + q₂ * (q₂.den : ℚ) * (q₁.den : ℚ) := by
        rw [h1, h2]
    _ = (q₁ + q₂) * ((q₁.den : ℚ) * (q₂.den : ℚ)) := by ring

private theorem rat_den_mul_dvd (q₁ q₂ : ℚ) :
    ((q₁ * q₂).den : ℤ) ∣ ((q₁.den * q₂.den : ℕ) : ℤ) := by
  apply Rat.den_dvd_of_intCast_eq_mul_intCast (q₁ * q₂) (a' := q₁.num * q₂.num)
  have h1 : q₁ * (q₁.den : ℚ) = (q₁.num : ℚ) := Rat.mul_den_eq_num q₁
  have h2 : q₂ * (q₂.den : ℚ) = (q₂.num : ℚ) := Rat.mul_den_eq_num q₂
  push_cast
  calc (q₁.num : ℚ) * (q₂.num : ℚ)
      = (q₁ * (q₁.den : ℚ)) * (q₂ * (q₂.den : ℚ)) := by rw [h1, h2]
    _ = q₁ * q₂ * ((q₁.den : ℚ) * (q₂.den : ℚ)) := by ring

private theorem rat_den_inv_dvd {q : ℚ} (hq : q ≠ 0) :
    ((q⁻¹).den : ℤ) ∣ q.num := by
  apply Rat.den_dvd_of_intCast_eq_mul_intCast q⁻¹ (a' := (q.den : ℤ))
  have h1 : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  push_cast
  calc (q.den : ℚ) = q⁻¹ * (q * (q.den : ℚ)) := by rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul]
    _ = q⁻¹ * (q.num : ℚ) := by rw [h1]

/-- The localization $\mathbb{Z}_{(p)} = \{q \in \mathbb{Q} : p \nmid \mathrm{den}(q)\}$ as a
subring of $\mathbb{Q}$ for a prime $p$. -/
def ratLocAtPrime (p : ℕ) (hp : p.Prime) : Subring ℚ where
  carrier := {q : ℚ | ¬ (p ∣ q.den)}
  zero_mem' := by simpa using hp.not_dvd_one
  one_mem' := by simpa using hp.not_dvd_one
  neg_mem' := by
    intro q hq
    simpa [Rat.neg_den] using hq
  add_mem' := by
    intro q₁ q₂ h₁ h₂ hdvd
    have hdvd' : ((p : ℕ) : ℤ) ∣ ((q₁.den * q₂.den : ℕ) : ℤ) :=
      (Int.natCast_dvd_natCast.mpr hdvd).trans (rat_den_add_dvd q₁ q₂)
    have hmul : p ∣ q₁.den * q₂.den := Int.natCast_dvd_natCast.mp hdvd'
    exact (hp.dvd_mul.mp hmul).elim h₁ h₂
  mul_mem' := by
    intro q₁ q₂ h₁ h₂ hdvd
    have hdvd' : ((p : ℕ) : ℤ) ∣ ((q₁.den * q₂.den : ℕ) : ℤ) :=
      (Int.natCast_dvd_natCast.mpr hdvd).trans (rat_den_mul_dvd q₁ q₂)
    have hmul : p ∣ q₁.den * q₂.den := Int.natCast_dvd_natCast.mp hdvd'
    exact (hp.dvd_mul.mp hmul).elim h₁ h₂

/-- Membership characterization for `ratLocAtPrime p hp`. -/
@[simp]
theorem mem_ratLocAtPrime_iff {p : ℕ} (hp : p.Prime) {q : ℚ} :
    q ∈ ratLocAtPrime p hp ↔ ¬ (p ∣ q.den) := by
  rfl

private theorem int_prime_of_nat_prime {p : ℕ} (hp : p.Prime) : Prime (p : ℤ) :=
  Nat.prime_iff_prime_int.mp hp

/-- An element of `ratLocAtPrime p hp` is a unit if and only if $p$ does not divide its
numerator. -/
theorem isUnit_ratLocAtPrime_iff {p : ℕ} (hp : p.Prime) {x : ratLocAtPrime p hp} :
    IsUnit x ↔ ¬ ((p : ℤ) ∣ (x : ℚ).num) := by
  refine ⟨fun hx hdvd ↦ ?_, fun hndvd ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hx
    let y : ratLocAtPrime p hp := ↑u⁻¹
    have hxy : (x : ℚ) * (y : ℚ) = 1 := by
      have hmul : x * y = 1 := by rw [← hu]; exact Units.mul_inv u
      exact congrArg Subtype.val hmul
    have hnum : (x : ℚ).num * (y : ℚ).num = ((x : ℚ).den * (y : ℚ).den : ℕ) := by
      have hq : ((x : ℚ).num : ℚ) * ((y : ℚ).num : ℚ) =
          (((x : ℚ).den * (y : ℚ).den : ℕ) : ℚ) := by
        have h1 : (x : ℚ) * ((x : ℚ).den : ℚ) = ((x : ℚ).num : ℚ) := Rat.mul_den_eq_num _
        have h2 : (y : ℚ) * ((y : ℚ).den : ℚ) = ((y : ℚ).num : ℚ) := Rat.mul_den_eq_num _
        push_cast
        calc ((x : ℚ).num : ℚ) * ((y : ℚ).num : ℚ)
            = ((x : ℚ) * ((x : ℚ).den : ℚ)) * ((y : ℚ) * ((y : ℚ).den : ℚ)) := by rw [h1, h2]
          _ = ((x : ℚ) * (y : ℚ)) * (((x : ℚ).den : ℚ) * ((y : ℚ).den : ℚ)) := by ring
          _ = ((x : ℚ).den : ℚ) * ((y : ℚ).den : ℚ) := by rw [hxy, one_mul]
      exact_mod_cast hq
    have hpdvd : (p : ℤ) ∣ ((x : ℚ).den * (y : ℚ).den : ℕ) := by
      rw [← hnum]
      exact dvd_mul_of_dvd_left hdvd _
    have hpdvd_nat : p ∣ (x : ℚ).den * (y : ℚ).den := Int.natCast_dvd_natCast.mp hpdvd
    exact (hp.dvd_mul.mp hpdvd_nat).elim x.2 y.2
  · have hx0 : (x : ℚ) ≠ 0 := by
      intro h0
      apply hndvd
      rw [h0]
      exact dvd_zero _
    have hinv_mem : (x : ℚ)⁻¹ ∈ ratLocAtPrime p hp := by
      rw [mem_ratLocAtPrime_iff]
      intro hdvd
      exact hndvd ((Int.natCast_dvd_natCast.mpr hdvd).trans (rat_den_inv_dvd hx0))
    let y : ratLocAtPrime p hp := ⟨(x : ℚ)⁻¹, hinv_mem⟩
    refine isUnit_iff_exists_inv.mpr ⟨y, Subtype.ext ?_⟩
    exact mul_inv_cancel₀ hx0

private theorem ratLocAtPrime_dvd_num_add {p : ℕ} (hp : p.Prime)
    {x y : ratLocAtPrime p hp}
    (hx : (p : ℤ) ∣ (x : ℚ).num) (hy : (p : ℤ) ∣ (y : ℚ).num) :
    (p : ℤ) ∣ ((x + y : ratLocAtPrime p hp) : ℚ).num := by
  have heq : ((x + y : ratLocAtPrime p hp) : ℚ).num *
      (((x : ℚ).den * (y : ℚ).den : ℕ) : ℤ) =
      ((x : ℚ).num * (y : ℚ).den + (y : ℚ).num * (x : ℚ).den) *
        (((x + y : ratLocAtPrime p hp) : ℚ).den : ℤ) := by
    have hq : (((x + y : ratLocAtPrime p hp) : ℚ).num : ℚ) *
        ((((x : ℚ).den * (y : ℚ).den : ℕ) : ℤ) : ℚ) =
        (((x : ℚ).num * (y : ℚ).den + (y : ℚ).num * (x : ℚ).den : ℤ) : ℚ) *
          ((((x + y : ratLocAtPrime p hp) : ℚ).den : ℤ) : ℚ) := by
      have hxy : ((x + y : ratLocAtPrime p hp) : ℚ) = (x : ℚ) + (y : ℚ) := rfl
      have h1 : (x : ℚ) * ((x : ℚ).den : ℚ) = ((x : ℚ).num : ℚ) := Rat.mul_den_eq_num _
      have h2 : (y : ℚ) * ((y : ℚ).den : ℚ) = ((y : ℚ).num : ℚ) := Rat.mul_den_eq_num _
      have h3 : ((x : ℚ) + (y : ℚ)) * (((x : ℚ) + (y : ℚ)).den : ℚ) =
          (((x : ℚ) + (y : ℚ)).num : ℚ) := Rat.mul_den_eq_num _
      rw [hxy]
      push_cast
      calc (((x : ℚ) + (y : ℚ)).num : ℚ) * (((x : ℚ).den : ℚ) * ((y : ℚ).den : ℚ))
          = (((x : ℚ) + (y : ℚ)) * (((x : ℚ) + (y : ℚ)).den : ℚ)) *
              (((x : ℚ).den : ℚ) * ((y : ℚ).den : ℚ)) := by rw [h3]
        _ = ((x : ℚ) * ((x : ℚ).den : ℚ) * ((y : ℚ).den : ℚ) +
              (y : ℚ) * ((y : ℚ).den : ℚ) * ((x : ℚ).den : ℚ)) *
              (((x : ℚ) + (y : ℚ)).den : ℚ) := by ring
        _ = (((x : ℚ).num : ℚ) * ((y : ℚ).den : ℚ) +
              ((y : ℚ).num : ℚ) * ((x : ℚ).den : ℚ)) *
              (((x : ℚ) + (y : ℚ)).den : ℚ) := by rw [h1, h2]
    exact_mod_cast hq
  have hdvd_rhs : (p : ℤ) ∣
      ((x + y : ratLocAtPrime p hp) : ℚ).num * (((x : ℚ).den * (y : ℚ).den : ℕ) : ℤ) := by
    rw [heq]
    exact dvd_mul_of_dvd_left (dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)) _
  have hp_int := int_prime_of_nat_prime hp
  rcases hp_int.dvd_or_dvd hdvd_rhs with hleft | hright
  · exact hleft
  · exfalso
    have hnat : p ∣ (x : ℚ).den * (y : ℚ).den := Int.natCast_dvd_natCast.mp hright
    exact (hp.dvd_mul.mp hnat).elim x.2 y.2

private theorem ratLocAtPrime_dvd_num_mul_left {p : ℕ} (hp : p.Prime)
    {x y : ratLocAtPrime p hp} (hx : (p : ℤ) ∣ (x : ℚ).num) :
    (p : ℤ) ∣ ((x * y : ratLocAtPrime p hp) : ℚ).num := by
  have heq : ((x * y : ratLocAtPrime p hp) : ℚ).num *
      (((x : ℚ).den * (y : ℚ).den : ℕ) : ℤ) =
      ((x : ℚ).num * (y : ℚ).num) * (((x * y : ratLocAtPrime p hp) : ℚ).den : ℤ) := by
    have hq : (((x * y : ratLocAtPrime p hp) : ℚ).num : ℚ) *
        ((((x : ℚ).den * (y : ℚ).den : ℕ) : ℤ) : ℚ) =
        (((x : ℚ).num * (y : ℚ).num : ℤ) : ℚ) *
          ((((x * y : ratLocAtPrime p hp) : ℚ).den : ℤ) : ℚ) := by
      have hxy : ((x * y : ratLocAtPrime p hp) : ℚ) = (x : ℚ) * (y : ℚ) := rfl
      have h1 : (x : ℚ) * ((x : ℚ).den : ℚ) = ((x : ℚ).num : ℚ) := Rat.mul_den_eq_num _
      have h2 : (y : ℚ) * ((y : ℚ).den : ℚ) = ((y : ℚ).num : ℚ) := Rat.mul_den_eq_num _
      have h3 : ((x : ℚ) * (y : ℚ)) * (((x : ℚ) * (y : ℚ)).den : ℚ) =
          (((x : ℚ) * (y : ℚ)).num : ℚ) := Rat.mul_den_eq_num _
      rw [hxy]
      push_cast
      calc (((x : ℚ) * (y : ℚ)).num : ℚ) * (((x : ℚ).den : ℚ) * ((y : ℚ).den : ℚ))
          = (((x : ℚ) * (y : ℚ)) * (((x : ℚ) * (y : ℚ)).den : ℚ)) *
              (((x : ℚ).den : ℚ) * ((y : ℚ).den : ℚ)) := by rw [h3]
        _ = (((x : ℚ) * ((x : ℚ).den : ℚ)) * ((y : ℚ) * ((y : ℚ).den : ℚ))) *
              (((x : ℚ) * (y : ℚ)).den : ℚ) := by ring
        _ = (((x : ℚ).num : ℚ) * ((y : ℚ).num : ℚ)) *
              (((x : ℚ) * (y : ℚ)).den : ℚ) := by rw [h1, h2]
    exact_mod_cast hq
  have hdvd_rhs : (p : ℤ) ∣
      ((x * y : ratLocAtPrime p hp) : ℚ).num * (((x : ℚ).den * (y : ℚ).den : ℕ) : ℤ) := by
    rw [heq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx _) _
  have hp_int := int_prime_of_nat_prime hp
  rcases hp_int.dvd_or_dvd hdvd_rhs with hleft | hright
  · exact hleft
  · exfalso
    have hnat : p ∣ (x : ℚ).den * (y : ℚ).den := Int.natCast_dvd_natCast.mp hright
    exact (hp.dvd_mul.mp hnat).elim x.2 y.2

/-- The localized ring `ratLocAtPrime p hp` is a local ring. -/
instance instIsLocalRingRatLocAtPrime {p : ℕ} (hp : p.Prime) :
    IsLocalRing (ratLocAtPrime p hp) := by
  have : Nontrivial (ratLocAtPrime p hp) := ⟨⟨0, 1, by simp⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  by_cases ha : (p : ℤ) ∣ (a : ℚ).num
  · right
    rw [isUnit_ratLocAtPrime_iff hp]
    intro h1a
    have h1 : (p : ℤ) ∣ ((1 : ratLocAtPrime p hp) : ℚ).num := by
      have heq : (1 : ratLocAtPrime p hp) = a + (1 - a) := (add_sub_cancel a 1).symm
      rw [heq]
      exact ratLocAtPrime_dvd_num_add hp ha h1a
    have h1' : p ∣ 1 := by
      have : ((p : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using h1
      exact Int.natCast_dvd_natCast.mp this
    exact hp.not_dvd_one h1'
  · left
    exact (isUnit_ratLocAtPrime_iff hp).mpr ha

/-- Characterization of the Jacobson radical of `ratLocAtPrime p hp`. -/
theorem mem_jacobson_ratLocAtPrime_iff {p : ℕ} (hp : p.Prime) {x : ratLocAtPrime p hp} :
    x ∈ Ring.jacobson (ratLocAtPrime p hp) ↔ (p : ℤ) ∣ (x : ℚ).num := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  refine ⟨fun h ↦ ?_, fun hx y ↦ ?_⟩
  · by_contra hndvd
    obtain ⟨u, hu⟩ := (isUnit_ratLocAtPrime_iff hp).mpr hndvd
    have h0 : IsUnit (0 : ratLocAtPrime p hp) := by
      have := h (-↑u⁻¹)
      have hcalc : (1 : ratLocAtPrime p hp) + x * (-↑u⁻¹) = 0 := by
        rw [← hu, mul_neg, Units.mul_inv, add_neg_cancel]
      rwa [hcalc] at this
    exact not_isUnit_zero h0
  · rw [isUnit_ratLocAtPrime_iff hp]
    intro h1xy
    have hxy : (p : ℤ) ∣ ((x * y : ratLocAtPrime p hp) : ℚ).num :=
      ratLocAtPrime_dvd_num_mul_left hp hx
    have hneg : (p : ℤ) ∣ ((-(x * y) : ratLocAtPrime p hp) : ℚ).num := by
      change (p : ℤ) ∣ (-((x * y : ratLocAtPrime p hp) : ℚ)).num
      rw [Rat.neg_num]
      exact dvd_neg.mpr hxy
    have h1 : (p : ℤ) ∣ ((1 : ratLocAtPrime p hp) : ℚ).num := by
      have heq : (1 : ratLocAtPrime p hp) = (1 + x * y) + (-(x * y)) := by ring
      rw [heq]
      exact ratLocAtPrime_dvd_num_add hp h1xy hneg
    have h1' : p ∣ 1 := by
      have : ((p : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using h1
      exact Int.natCast_dvd_natCast.mp this
    exact hp.not_dvd_one h1'

/-- The commutative subring of `ℕ → ℚ` consisting of sequences that are eventually constant with
value in `ratLocAtPrime p hp`, formalizing the construction of Example 2.25 (`main.tex:474-475`). -/
def eventuallyConstTailSubring (p : ℕ) (hp : p.Prime) : Subring (ℕ → ℚ) where
  carrier := {f : ℕ → ℚ | ∃ N : ℕ, ∃ a : ℚ, a ∈ ratLocAtPrime p hp ∧ ∀ n ≥ N, f n = a}
  zero_mem' := ⟨0, 0, (ratLocAtPrime p hp).zero_mem, fun _ _ ↦ rfl⟩
  one_mem' := ⟨0, 1, (ratLocAtPrime p hp).one_mem, fun _ _ ↦ rfl⟩
  neg_mem' := by
    rintro f ⟨N, a, ha, hf⟩
    exact ⟨N, -a, (ratLocAtPrime p hp).neg_mem ha, fun n hn ↦ by simp [hf n hn]⟩
  add_mem' := by
    rintro f g ⟨N₁, a₁, ha₁, hf⟩ ⟨N₂, a₂, ha₂, hg⟩
    refine ⟨max N₁ N₂, a₁ + a₂, (ratLocAtPrime p hp).add_mem ha₁ ha₂, fun n hn ↦ ?_⟩
    simp [hf n (le_trans (le_max_left _ _) hn), hg n (le_trans (le_max_right _ _) hn)]
  mul_mem' := by
    rintro f g ⟨N₁, a₁, ha₁, hf⟩ ⟨N₂, a₂, ha₂, hg⟩
    refine ⟨max N₁ N₂, a₁ * a₂, (ratLocAtPrime p hp).mul_mem ha₁ ha₂, fun n hn ↦ ?_⟩
    simp [hf n (le_trans (le_max_left _ _) hn), hg n (le_trans (le_max_right _ _) hn)]

/-- Membership characterization for `eventuallyConstTailSubring p hp`. -/
@[simp]
theorem mem_eventuallyConstTailSubring_iff {p : ℕ} (hp : p.Prime) {f : ℕ → ℚ} :
    f ∈ eventuallyConstTailSubring p hp ↔
      ∃ N : ℕ, ∃ a : ℚ, a ∈ ratLocAtPrime p hp ∧ ∀ n ≥ N, f n = a := by
  rfl

private noncomputable def tailVal (p : ℕ) (hp : p.Prime)
    (f : eventuallyConstTailSubring p hp) : ratLocAtPrime p hp :=
  ⟨Classical.choose (Classical.choose_spec f.2),
    (Classical.choose_spec (Classical.choose_spec f.2)).1⟩

private theorem tailVal_eventually {p : ℕ} (hp : p.Prime)
    (f : eventuallyConstTailSubring p hp) :
    ∃ N : ℕ, ∀ n ≥ N, (f : ℕ → ℚ) n = (tailVal p hp f : ℚ) :=
  ⟨Classical.choose f.2, (Classical.choose_spec (Classical.choose_spec f.2)).2⟩

private theorem tailVal_eq_of_eventually {p : ℕ} (hp : p.Prime)
    {f : eventuallyConstTailSubring p hp} {a : ratLocAtPrime p hp} {N : ℕ}
    (hf : ∀ n ≥ N, (f : ℕ → ℚ) n = (a : ℚ)) :
    tailVal p hp f = a := by
  obtain ⟨M, hM⟩ := tailVal_eventually hp f
  apply Subtype.ext
  have h1 := hM (max M N) (le_max_left M N)
  have h2 := hf (max M N) (le_max_right M N)
  exact h1.symm.trans h2

/-- The surjective ring homomorphism sending an eventually-constant sequence in
`eventuallyConstTailSubring p hp` to its eventual tail value in `ratLocAtPrime p hp`. -/
noncomputable def tailHom (p : ℕ) (hp : p.Prime) :
    eventuallyConstTailSubring p hp →+* ratLocAtPrime p hp where
  toFun := tailVal p hp
  map_one' := tailVal_eq_of_eventually hp (N := 0) (fun _ _ ↦ rfl)
  map_mul' f g := by
    obtain ⟨N₁, h₁⟩ := tailVal_eventually hp f
    obtain ⟨N₂, h₂⟩ := tailVal_eventually hp g
    refine tailVal_eq_of_eventually hp (N := max N₁ N₂) fun n hn ↦ ?_
    change (f : ℕ → ℚ) n * (g : ℕ → ℚ) n = (tailVal p hp f : ℚ) * (tailVal p hp g : ℚ)
    rw [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn)]
  map_zero' := tailVal_eq_of_eventually hp (N := 0) (fun _ _ ↦ rfl)
  map_add' f g := by
    obtain ⟨N₁, h₁⟩ := tailVal_eventually hp f
    obtain ⟨N₂, h₂⟩ := tailVal_eventually hp g
    refine tailVal_eq_of_eventually hp (N := max N₁ N₂) fun n hn ↦ ?_
    change (f : ℕ → ℚ) n + (g : ℕ → ℚ) n = (tailVal p hp f : ℚ) + (tailVal p hp g : ℚ)
    rw [h₁ n (le_trans (le_max_left _ _) hn), h₂ n (le_trans (le_max_right _ _) hn)]

/-- If `f` eventually equals `a`, then `tailHom p hp f = a`. -/
theorem tailHom_eq_of_eventually {p : ℕ} (hp : p.Prime)
    {f : eventuallyConstTailSubring p hp} {a : ratLocAtPrime p hp} {N : ℕ}
    (hf : ∀ n ≥ N, (f : ℕ → ℚ) n = (a : ℚ)) :
    tailHom p hp f = a :=
  tailVal_eq_of_eventually hp hf

/-- Every element of `eventuallyConstTailSubring p hp` eventually equals its `tailHom` image. -/
theorem exists_eventually_eq_tailHom {p : ℕ} (hp : p.Prime)
    (f : eventuallyConstTailSubring p hp) :
    ∃ N : ℕ, ∀ n ≥ N, (f : ℕ → ℚ) n = (tailHom p hp f : ℚ) :=
  tailVal_eventually hp f

/-- The tail homomorphism `tailHom p hp` is surjective. -/
theorem tailHom_surjective {p : ℕ} (hp : p.Prime) :
    Function.Surjective (tailHom p hp) := by
  intro a
  refine ⟨⟨fun _ ↦ (a : ℚ), ⟨0, (a : ℚ), a.2, fun _ _ ↦ rfl⟩⟩, ?_⟩
  exact tailHom_eq_of_eventually hp (N := 0) (fun _ _ ↦ rfl)

private def singleCoord {p : ℕ} (hp : p.Prime) (k : ℕ) (q : ℚ) :
    eventuallyConstTailSubring p hp :=
  ⟨fun n ↦ if n = k then q else 0,
    ⟨k + 1, 0, (ratLocAtPrime p hp).zero_mem, fun n hn ↦ by
      have hne : n ≠ k := by omega
      simp [hne]⟩⟩

private theorem singleCoord_apply {p : ℕ} (hp : p.Prime) (k : ℕ) (q : ℚ) (n : ℕ) :
    (singleCoord hp k q : ℕ → ℚ) n = if n = k then q else 0 := by
  rfl

private theorem singleCoord_mem_rightSocleIdeal {p : ℕ} (hp : p.Prime) (k : ℕ) (q : ℚ) :
    singleCoord hp k q ∈ rightSocleIdeal (eventuallyConstTailSubring p hp) := by
  let S := eventuallyConstTailSubring p hp
  let e : S := singleCoord hp k 1
  let M : Submodule Sᵐᵒᵖ S := Submodule.span Sᵐᵒᵖ ({e} : Set S)
  have hM_atom : IsAtom M := by
    refine ⟨?_, fun K hKM ↦ ?_⟩
    · intro hbot
      have he : e ∈ (⊥ : Submodule Sᵐᵒᵖ S) := hbot ▸ Submodule.subset_span (Set.mem_singleton e)
      have he0 : e = 0 := (Submodule.mem_bot Sᵐᵒᵖ).mp he
      have := congrArg (fun x : S ↦ (x : ℕ → ℚ) k) he0
      simp [e, singleCoord_apply] at this
    · by_contra hK0
      have hne : ∃ x ∈ K, x ≠ 0 := by
        by_contra h
        push Not at h
        exact hK0 ((Submodule.eq_bot_iff K).mpr h)
      obtain ⟨x, hxK, hx0⟩ := hne
      have hxM : x ∈ M := hKM.le hxK
      rw [Submodule.mem_span_singleton] at hxM
      obtain ⟨⟨r⟩, rfl⟩ := hxM
      have hxk_ne : (r : ℕ → ℚ) k ≠ 0 := by
        intro hr0
        apply hx0
        apply Subtype.ext
        funext n
        change (e : ℕ → ℚ) n * (r : ℕ → ℚ) n = 0
        rw [singleCoord_apply]
        split_ifs with hnk
        · subst hnk
          simp [hr0]
        · simp
      have he_eq : op (singleCoord hp k ((r : ℕ → ℚ) k)⁻¹) • (op r • e) = e := by
        apply Subtype.ext
        funext n
        change ((e : ℕ → ℚ) n * (r : ℕ → ℚ) n) *
          (singleCoord hp k ((r : ℕ → ℚ) k)⁻¹ : ℕ → ℚ) n = (e : ℕ → ℚ) n
        rw [singleCoord_apply, singleCoord_apply]
        split_ifs with hnk
        · subst hnk
          simp [mul_inv_cancel₀ hxk_ne]
        · simp
      have heK : e ∈ K := he_eq ▸ K.smul_mem (op (singleCoord hp k ((r : ℕ → ℚ) k)⁻¹)) hxK
      have hMK : M ≤ K := (Submodule.span_singleton_le_iff_mem e K).mpr heK
      exact hKM.not_ge hMK
  have hM_le : M ≤ TauCeti.socle Sᵐᵒᵖ S :=
    TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hM_atom)
  have hmem : singleCoord hp k q ∈ M := by
    have heq : op (singleCoord hp k q) • e = singleCoord hp k q := by
      apply Subtype.ext
      funext n
      change (e : ℕ → ℚ) n * (singleCoord hp k q : ℕ → ℚ) n = (singleCoord hp k q : ℕ → ℚ) n
      rw [singleCoord_apply, singleCoord_apply]
      split_ifs <;> simp
    rw [← heq]
    exact M.smul_mem (op (singleCoord hp k q)) (Submodule.subset_span (Set.mem_singleton e))
  exact mem_rightSocleIdeal_iff.mpr (hM_le hmem)

/-- The kernel of `tailHom p hp` coincides with the right socle ideal of
`eventuallyConstTailSubring p hp`. -/
theorem ker_tailHom_eq_rightSocleIdeal {p : ℕ} (hp : p.Prime) :
    RingHom.ker (tailHom p hp) = rightSocleIdeal (eventuallyConstTailSubring p hp) := by
  let S := eventuallyConstTailSubring p hp
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [RingHom.mem_ker] at hf
    obtain ⟨N, hN⟩ := exists_eventually_eq_tailHom hp f
    have hf_sum : f = ∑ k ∈ Finset.range N, singleCoord hp k ((f : ℕ → ℚ) k) := by
      apply Subtype.ext
      funext n
      have hcoe : ((∑ k ∈ Finset.range N, singleCoord hp k ((f : ℕ → ℚ) k) : S) : ℕ → ℚ) n =
          ∑ k ∈ Finset.range N, (singleCoord hp k ((f : ℕ → ℚ) k) : ℕ → ℚ) n := by
        simp
      rw [hcoe]
      by_cases hn : n < N
      · rw [Finset.sum_eq_single n]
        · simp [singleCoord_apply]
        · intro k _ hkn
          have hnk : n ≠ k := hkn.symm
          simp [singleCoord_apply, hnk]
        · intro hmem
          exact absurd (Finset.mem_range.mpr hn) hmem
      · have hge : n ≥ N := Nat.le_of_not_lt hn
        have hfn0 : (f : ℕ → ℚ) n = 0 := by
          rw [hN n hge, hf]
          rfl
        rw [hfn0, Finset.sum_eq_zero]
        intro k hk
        have hnk : n ≠ k := by
          have := Finset.mem_range.mp hk
          omega
        simp [singleCoord_apply, hnk]
    rw [hf_sum]
    exact (rightSocleIdeal S).sum_mem fun k _ ↦ singleCoord_mem_rightSocleIdeal hp k _
  · let K_sub : Submodule Sᵐᵒᵖ S :=
      { carrier := (RingHom.ker (tailHom p hp) : Set S)
        add_mem' := (RingHom.ker (tailHom p hp)).add_mem
        zero_mem' := (RingHom.ker (tailHom p hp)).zero_mem
        smul_mem' := fun r x hx ↦ by
          change tailHom p hp (x * unop r) = 0
          rw [map_mul, RingHom.mem_ker.mp hx, zero_mul] }
    refine fun x hx ↦ (?_ : TauCeti.socle Sᵐᵒᵖ S ≤ K_sub) (mem_rightSocleIdeal_iff.mp hx)
    exact TauCeti.socle_le fun M hM ↦ by
      have hM_atom : IsAtom M := isSimpleModule_iff_isAtom.mp hM
      intro f hfM
      change tailHom p hp f = 0
      by_contra hne
      obtain ⟨N, hN⟩ := exists_eventually_eq_tailHom hp f
      have ha_ne : (tailHom p hp f : ℚ) ≠ 0 := by
        intro h0
        exact hne (Subtype.ext h0)
      let g : S := op (singleCoord hp N 1) • f
      have hgM : g ∈ M := M.smul_mem (op (singleCoord hp N 1)) hfM
      have hg_ne : g ≠ 0 := by
        intro hg0
        have hval := congrArg (fun x : S ↦ (x : ℕ → ℚ) N) hg0
        change (f : ℕ → ℚ) N * (singleCoord hp N 1 : ℕ → ℚ) N = 0 at hval
        rw [hN N le_rfl, singleCoord_apply] at hval
        simp [ha_ne] at hval
      let G : Submodule Sᵐᵒᵖ S := Submodule.span Sᵐᵒᵖ ({g} : Set S)
      have hGM : G ≤ M := (Submodule.span_singleton_le_iff_mem g M).mpr hgM
      have hG_ne : G ≠ ⊥ := by
        intro hbot
        have hg0 : g ∈ (⊥ : Submodule Sᵐᵒᵖ S) :=
          hbot ▸ Submodule.subset_span (Set.mem_singleton g)
        exact hg_ne ((Submodule.mem_bot Sᵐᵒᵖ).mp hg0)
      have hG_eq : G = M := by
        by_contra hne'
        exact hG_ne (hM_atom.2 G (lt_of_le_of_ne hGM hne'))
      have hfG : f ∈ G := hG_eq ▸ hfM
      rw [Submodule.mem_span_singleton] at hfG
      obtain ⟨⟨r⟩, hrf⟩ := hfG
      have hval := congrArg (fun x : S ↦ (x : ℕ → ℚ) (N + 1)) hrf
      change ((f : ℕ → ℚ) (N + 1) * (singleCoord hp N 1 : ℕ → ℚ) (N + 1)) *
        (r : ℕ → ℚ) (N + 1) = (f : ℕ → ℚ) (N + 1) at hval
      simp [singleCoord_apply, hN (N + 1) (Nat.le_succ N)] at hval
      exact ha_ne hval.symm

/-- Membership in the right socle ideal of `eventuallyConstTailSubring p hp` is equivalent to
having zero tail value. -/
theorem mem_rightSocleIdeal_eventuallyConstTailSubring_iff {p : ℕ} (hp : p.Prime)
    {f : eventuallyConstTailSubring p hp} :
    f ∈ rightSocleIdeal (eventuallyConstTailSubring p hp) ↔ tailHom p hp f = 0 := by
  rw [← ker_tailHom_eq_rightSocleIdeal hp, RingHom.mem_ker]

private theorem mem_jacobson_equiv_iff {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) {a : A} :
    e a ∈ Ring.jacobson B ↔ a ∈ Ring.jacobson A := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right,
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have hu := h (e y)
    rw [← map_mul, ← map_one e, ← map_add] at hu
    simpa using hu.map e.symm
  · have hu := (h (e.symm y)).map e
    simpa using hu

/-- Characterization of the Zhou radical of `eventuallyConstTailSubring p hp`:
$f \in \delta(R) \iff p \mid \mathrm{num}(\mathrm{tail}(f))$. -/
theorem mem_zhouRadical_eventuallyConstTailSubring_iff {p : ℕ} (hp : p.Prime)
    {f : eventuallyConstTailSubring p hp} :
    f ∈ zhouRadical (eventuallyConstTailSubring p hp) ↔
      (p : ℤ) ∣ ((tailHom p hp f : ratLocAtPrime p hp) : ℚ).num := by
  let S := eventuallyConstTailSubring p hp
  rw [mem_zhouRadical_iff_mk_mem_jacobson_quotient_rightSocleIdeal]
  let e₁ : S ⧸ rightSocleIdeal S ≃+* S ⧸ RingHom.ker (tailHom p hp) :=
    Ideal.quotientEquivAlgOfEq ℤ (ker_tailHom_eq_rightSocleIdeal hp).symm |>.toRingEquiv
  let e₂ : S ⧸ RingHom.ker (tailHom p hp) ≃+* ratLocAtPrime p hp :=
    RingHom.quotientKerEquivOfSurjective (tailHom_surjective hp)
  let e : S ⧸ rightSocleIdeal S ≃+* ratLocAtPrime p hp := e₁.trans e₂
  have he_mk : e (Ideal.Quotient.mk (rightSocleIdeal S) f) = tailHom p hp f := rfl
  rw [← mem_jacobson_equiv_iff e, he_mk, mem_jacobson_ratLocAtPrime_iff hp]

/-- Counterexample to the $\mathbb{Z}_{(2)}$ reading of Example 2.25 (`main.tex:474-478`):
`eventuallyConstTailSubring 2 Nat.prime_two` IS $\delta$-quasipolar. -/
theorem isDeltaQuasipolar_eventuallyConstTailSubring_two :
    IsDeltaQuasipolar (eventuallyConstTailSubring 2 Nat.prime_two) := by
  intro f
  let q : ratLocAtPrime 2 Nat.prime_two := tailHom 2 Nat.prime_two f
  by_cases h2 : (2 : ℤ) ∣ (q : ℚ).num
  · refine ⟨0, IsIdempotentElem.zero, Subring.zero_mem _, ?_⟩
    rw [add_zero, mem_zhouRadical_eventuallyConstTailSubring_iff Nat.prime_two]
    exact h2
  · refine ⟨1, IsIdempotentElem.one, Subring.one_mem _, ?_⟩
    rw [mem_zhouRadical_eventuallyConstTailSubring_iff Nat.prime_two, map_add, map_one]
    have heq : ((q + 1 : ratLocAtPrime 2 Nat.prime_two) : ℚ).num * ((q : ℚ).den : ℤ) =
        ((q : ℚ).num + ((q : ℚ).den : ℤ)) *
          (((q + 1 : ratLocAtPrime 2 Nat.prime_two) : ℚ).den : ℤ) := by
      have hq : (((q + 1 : ratLocAtPrime 2 Nat.prime_two) : ℚ).num : ℚ) *
          (((q : ℚ).den : ℤ) : ℚ) =
          (((q : ℚ).num + ((q : ℚ).den : ℤ) : ℤ) : ℚ) *
            ((((q + 1 : ratLocAtPrime 2 Nat.prime_two) : ℚ).den : ℤ) : ℚ) := by
        have hq1 : ((q + 1 : ratLocAtPrime 2 Nat.prime_two) : ℚ) = (q : ℚ) + 1 := rfl
        have h1 : (q : ℚ) * ((q : ℚ).den : ℚ) = ((q : ℚ).num : ℚ) := Rat.mul_den_eq_num _
        have h3 : ((q : ℚ) + 1) * (((q : ℚ) + 1).den : ℚ) =
            (((q : ℚ) + 1).num : ℚ) := Rat.mul_den_eq_num _
        rw [hq1]
        push_cast
        calc (((q : ℚ) + 1).num : ℚ) * ((q : ℚ).den : ℚ)
            = (((q : ℚ) + 1) * (((q : ℚ) + 1).den : ℚ)) * ((q : ℚ).den : ℚ) := by rw [h3]
          _ = ((q : ℚ) * ((q : ℚ).den : ℚ) + ((q : ℚ).den : ℚ)) *
                (((q : ℚ) + 1).den : ℚ) := by ring
          _ = (((q : ℚ).num : ℚ) + ((q : ℚ).den : ℚ)) * (((q : ℚ) + 1).den : ℚ) := by rw [h1]
      exact_mod_cast hq
    have hden_odd : ¬ ((2 : ℤ) ∣ ((q : ℚ).den : ℤ)) := fun hd ↦
      q.2 (Int.natCast_dvd_natCast.mp hd)
    have hsum_even : (2 : ℤ) ∣ (q : ℚ).num + ((q : ℚ).den : ℤ) := by omega
    have hdvd_lhs : (2 : ℤ) ∣
        ((q + 1 : ratLocAtPrime 2 Nat.prime_two) : ℚ).num * ((q : ℚ).den : ℤ) := by
      rw [heq]
      exact dvd_mul_of_dvd_left hsum_even _
    rcases (int_prime_of_nat_prime Nat.prime_two).dvd_or_dvd hdvd_lhs with hleft | hright
    · exact hleft
    · exact absurd hright hden_odd

/-- For any odd prime $p$, `eventuallyConstTailSubring p hp` is not $\delta$-quasipolar. -/
theorem not_isDeltaQuasipolar_eventuallyConstTailSubring_of_ne_two {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) :
    ¬ IsDeltaQuasipolar (eventuallyConstTailSubring p hp) := by
  intro hqp
  obtain ⟨e, he_idem, _, h1e⟩ := hqp 1
  rw [mem_zhouRadical_eventuallyConstTailSubring_iff hp, map_add, map_one] at h1e
  have htail_idem : (tailHom p hp e : ℚ) * (tailHom p hp e : ℚ) = (tailHom p hp e : ℚ) := by
    have hmul : tailHom p hp e * tailHom p hp e = tailHom p hp e := by
      rw [← map_mul, he_idem.eq]
    exact congrArg Subtype.val hmul
  have h01 : (tailHom p hp e : ℚ) = 0 ∨ (tailHom p hp e : ℚ) = 1 := by
    have hfac : (tailHom p hp e : ℚ) * ((tailHom p hp e : ℚ) - 1) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  rcases h01 with h0 | h1
  · have hval : ((1 + tailHom p hp e : ratLocAtPrime p hp) : ℚ) = 1 := by
      change (1 : ℚ) + (tailHom p hp e : ℚ) = 1
      rw [h0, add_zero]
    rw [hval] at h1e
    have hp1 : p ∣ 1 := by
      have : ((p : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) := by simpa using h1e
      exact Int.natCast_dvd_natCast.mp this
    exact hp.not_dvd_one hp1
  · have hval : ((1 + tailHom p hp e : ratLocAtPrime p hp) : ℚ) = 2 := by
      change (1 : ℚ) + (tailHom p hp e : ℚ) = 2
      rw [h1]
      norm_num
    rw [hval] at h1e
    have hp2' : p ∣ 2 := by
      have : ((p : ℕ) : ℤ) ∣ ((2 : ℕ) : ℤ) := by simpa using h1e
      exact Int.natCast_dvd_natCast.mp this
    have hle := Nat.le_of_dvd (by decide) hp2'
    omega

/-- Sharp repair of Example 2.25 (`main.tex:473-478`): replacing $\mathbb{Z}_2$ by
$\mathbb{Z}_{(3)}$ yields a commutative (hence $\delta$-reversible) ring that is not
$\delta$-quasipolar. -/
theorem example_2_25_repaired_three :
    IsDeltaReversible (eventuallyConstTailSubring 3 Nat.prime_three) ∧
      ¬ IsDeltaQuasipolar (eventuallyConstTailSubring 3 Nat.prime_three) :=
  ⟨isDeltaReversible_of_commRing,
    not_isDeltaQuasipolar_eventuallyConstTailSubring_of_ne_two Nat.prime_three (by decide)⟩

/-- Elementary witness separating $\delta$-reversibility from $\delta$-quasipolarity:
$\mathbb{Z}$ is $\delta$-reversible (being commutative) and not $\delta$-quasipolar. -/
theorem isDeltaReversible_and_not_isDeltaQuasipolar_int :
    IsDeltaReversible ℤ ∧ ¬ IsDeltaQuasipolar ℤ := by
  refine ⟨isDeltaReversible_of_commRing, fun hqp ↦ ?_⟩
  obtain ⟨e, he_idem, _, h1e⟩ := hqp 1
  let M : Submodule ℤᵐᵒᵖ ℤ := Submodule.span ℤᵐᵒᵖ ({(3 : ℤ)} : Set ℤ)
  have hmemM : ∀ x : ℤ, x ∈ M ↔ (3 : ℤ) ∣ x := fun x ↦ by
    rw [Submodule.mem_span_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨k⟩, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨op k, rfl⟩
  have hM_coatom : IsCoatom M := by
    refine ⟨fun htop ↦ ?_, fun K hMK ↦ ?_⟩
    · have h1M : (1 : ℤ) ∈ M := by rw [htop]; trivial
      have h31 : (3 : ℤ) ∣ 1 := (hmemM 1).mp h1M
      omega
    · have hex : ∃ x ∈ K, x ∉ M := by
        by_contra h
        push Not at h
        exact hMK.not_ge h
      obtain ⟨x, hxK, hxM⟩ := hex
      have hndvd : ¬ ((3 : ℤ) ∣ x) := fun h ↦ hxM ((hmemM x).mpr h)
      have h3K : (3 : ℤ) ∈ K := hMK.le ((hmemM 3).mpr dvd_rfl)
      have h1K : (1 : ℤ) ∈ K := by
        have hmod : x % 3 = 1 ∨ x % 3 = 2 := by omega
        rcases hmod with hm1 | hm2
        · have heq : op (1 : ℤ) • x + op (-(x / 3)) • (3 : ℤ) = 1 := by
            change x * 1 + 3 * (-(x / 3)) = 1
            omega
          exact heq ▸ K.add_mem (K.smul_mem (op 1) hxK) (K.smul_mem (op (-(x / 3))) h3K)
        · have heq : op (-1 : ℤ) • x + op (x / 3 + 1) • (3 : ℤ) = 1 := by
            change x * (-1) + 3 * (x / 3 + 1) = 1
            omega
          exact heq ▸ K.add_mem (K.smul_mem (op (-1)) hxK) (K.smul_mem (op (x / 3 + 1)) h3K)
      rw [Submodule.eq_top_iff']
      intro r
      simpa using K.smul_mem (op r) h1K
  have hM_ess : TauCeti.IsEssential M := by
    rw [TauCeti.isEssential_iff]
    intro K hMK
    rw [Submodule.eq_bot_iff]
    intro x hxK
    have h3xM : 3 * x ∈ M := (hmemM (3 * x)).mpr ⟨x, rfl⟩
    have h3xK : 3 * x ∈ K := by
      have : op (3 : ℤ) • x = 3 * x := mul_comm x 3
      exact this ▸ K.smul_mem (op 3) hxK
    have h3x0 : 3 * x = 0 := by
      have : 3 * x ∈ (⊥ : Submodule ℤᵐᵒᵖ ℤ) := hMK ▸ ⟨h3xM, h3xK⟩
      exact (Submodule.mem_bot ℤᵐᵒᵖ).mp this
    omega
  have h3_dvd : (3 : ℤ) ∣ 1 + e :=
    (hmemM (1 + e)).mp (mem_zhouRadical_iff_forall_isCoatom_isEssential.mp h1e M hM_coatom hM_ess)
  have he_eq : e = 0 ∨ e = 1 := by
    have hfac : e * (e - 1) = 0 := by
      have := he_idem.eq
      linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases he_eq with rfl | rfl <;> omega

/-- Unconditional non-degenerate witness for `IsDeltaQuasipolar` and `IsDeltaClean` (Theorem 2.22,
Lemma 2.23, Corollary 2.24): the non-reduced ring `ZMod 4` is $\delta$-quasipolar and hence
$\delta$-clean. -/
theorem isDeltaQuasipolar_and_isDeltaClean_zmod_four :
    IsDeltaQuasipolar (ZMod 4) ∧ IsDeltaClean (ZMod 4) := by
  have h2_rad : (2 : ZMod 4) ∈ zhouRadical (ZMod 4) := by
    apply mem_zhouRadical_of_mem_jacobson
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
    intro y
    refine ⟨⟨1 + 2 * y, 1 - 2 * y, ?_, ?_⟩, rfl⟩ <;> (fin_cases y <;> decide)
  have hqp : IsDeltaQuasipolar (ZMod 4) := by
    rw [isDeltaQuasipolar_iff]
    intro a
    simp only [isDeltaSpectralIdempotent_iff]
    fin_cases a
    · exact ⟨0, IsIdempotentElem.zero, Subring.zero_mem _, by
        change (0 : ZMod 4) + 0 ∈ zhouRadical (ZMod 4)
        rw [add_zero]; exact (zhouRadical _).zero_mem⟩
    · refine ⟨1, IsIdempotentElem.one, Subring.one_mem _, ?_⟩
      change (1 : ZMod 4) + 1 ∈ zhouRadical (ZMod 4)
      have h11 : (1 : ZMod 4) + 1 = 2 := by decide
      rw [h11]
      exact h2_rad
    · refine ⟨0, IsIdempotentElem.zero, Subring.zero_mem _, ?_⟩
      change (2 : ZMod 4) + 0 ∈ zhouRadical (ZMod 4)
      rw [add_zero]
      exact h2_rad
    · refine ⟨1, IsIdempotentElem.one, Subring.one_mem _, ?_⟩
      change (3 : ZMod 4) + 1 ∈ zhouRadical (ZMod 4)
      have h31 : (3 : ZMod 4) + 1 = 0 := by decide
      rw [h31]
      exact (zhouRadical _).zero_mem
  exact ⟨hqp, isDeltaClean_of_isDeltaQuasipolar hqp⟩

end Papers.arxiv_2405_08942
