module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. G. Karthick Babu, Ranjan Bera, B. Sury,
   "Linear Congruences in several variables with congruence restrictions", arXiv:2403.01914,
   https://arxiv.org/abs/2403.01914, DOI: https://doi.org/10.1007/s00605-026-02221-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Fourier.ZMod
import TauCeti.Analysis.Fourier.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.ModEq

/-!
# Integer Preliminaries: Multivariate Convolution, Discrete Fourier Transform, and GCD/LCM

This module formalizes the foundational integer-side tools for linear congruences with
congruence restrictions under standard Lean axioms:

1. Multivariate arithmetic functions, Dirichlet convolution (`multivarConv`), unit (`multivarUnit`),
   Möbius function (`multivarMoebius`), invertibility criterion (`multivar_invertible_iff`), and
   multivariate Möbius inversion (`multivar_moebius_inversion`, `multivar_moebius_inversion_iff`).
2. Periodic and even functions modulo `r` (`IsPeriodicMod`, `IsEvenMod`), discrete Fourier
   transform (`dftMod`), Fourier inversion (`fourier_inversion_mod`), DFT of even functions in
   terms of Ramanujan sums (`dftMod_of_isEvenMod`), and binary / finite Cauchy convolution
   (`cauchyConvMod`, `finCauchyConvMod`, `dftMod_cauchyConvMod`, `dftMod_finCauchyConvMod`).
3. Elementary GCD and LCM identities for coprime moduli and families of integers
   (`gcd_mul_of_coprime`, `lcm_mul_of_coprime`, `lcm_div_gcd_eq_div_gcd`,
   `lcm_prod_div_prod_gcd`).
-/

public section

namespace Papers.arxiv_2403_01914

open scoped ArithmeticFunction.Moebius BigOperators

/-! ### Multivariate Arithmetic Functions and Möbius Inversion -/

private lemma div_mem_divisors_of_mem {m d : ℕ} (hd : d ∈ m.divisors) :
    m / d ∈ m.divisors := by
  rw [Nat.mem_divisors] at hd ⊢
  exact ⟨Nat.div_dvd_of_dvd hd.1, hd.2⟩

private lemma div_dvd_div_of_dvd {a d m : ℕ} (had : a ∣ d) (hdm : d ∣ m) :
    d / a ∣ m / a := by
  rcases had with ⟨r, rfl⟩
  rcases hdm with ⟨q, rfl⟩
  by_cases ha : a = 0
  · simp [ha]
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
    rw [Nat.mul_div_cancel_left r ha_pos, mul_assoc, Nat.mul_div_cancel_left (r * q) ha_pos]
    exact dvd_mul_right r q

private lemma sum_moebius_divisors (m : ℕ) :
    ∑ d ∈ m.divisors, (μ d : ℂ) = if m = 1 then 1 else 0 := by
  have h := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta m
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  have hsum : (∑ x ∈ m.divisorsAntidiagonal, μ x.1 * (↑ArithmeticFunction.zeta :
      ArithmeticFunction ℤ) x.2) = ∑ d ∈ m.divisors, μ d := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun x y ↦
      μ x * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hq_ne : m / d ≠ 0 := by
      have h1 := Nat.mem_divisors.mp hd
      exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h1.2) h1.1)
        (Nat.pos_of_dvd_of_pos h1.1 (Nat.pos_of_ne_zero h1.2)))
    simp [ArithmeticFunction.zeta_apply, hq_ne]
  rw [hsum] at h
  have hcast : (∑ d ∈ m.divisors, (μ d : ℂ)) = ((∑ d ∈ m.divisors, μ d : ℤ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, h]
  split_ifs <;> simp

/-- Dirichlet convolution of two multivariate arithmetic functions `f, g : (Fin n → ℕ) → ℂ`. -/
def multivarConv {n : ℕ} (f g : (Fin n → ℕ) → ℂ) (m : Fin n → ℕ) : ℂ :=
  ∑ d ∈ Fintype.piFinset (fun i ↦ (m i).divisors), f d * g (fun i ↦ m i / d i)

/-- Unfolded functional form of `multivarConv`. -/
theorem multivarConv_def {n : ℕ} (f g : (Fin n → ℕ) → ℂ) :
    multivarConv f g = fun m ↦
      ∑ d ∈ Fintype.piFinset (fun i ↦ (m i).divisors), f d * g (fun i ↦ m i / d i) := by
  rfl

/-- Pointwise evaluation of `multivarConv`. -/
theorem multivarConv_apply {n : ℕ} (f g : (Fin n → ℕ) → ℂ) (m : Fin n → ℕ) :
    multivarConv f g m =
      ∑ d ∈ Fintype.piFinset (fun i ↦ (m i).divisors), f d * g (fun i ↦ m i / d i) := by
  rfl

/-- The multiplicative identity element for multivariate Dirichlet convolution. -/
def multivarUnit {n : ℕ} (m : Fin n → ℕ) : ℂ :=
  if ∀ i, m i = 1 then 1 else 0

/-- Unfolded functional form of `multivarUnit`. -/
theorem multivarUnit_def {n : ℕ} :
    (multivarUnit : (Fin n → ℕ) → ℂ) = fun m ↦ if ∀ i, m i = 1 then 1 else 0 := by
  rfl

/-- Pointwise evaluation of `multivarUnit`. -/
@[simp]
theorem multivarUnit_apply {n : ℕ} (m : Fin n → ℕ) :
    multivarUnit m = if ∀ i, m i = 1 then 1 else 0 := by
  rfl

/-- Evaluation of `multivarUnit` at the all-ones tuple. -/
theorem multivarUnit_one {n : ℕ} : multivarUnit (fun _ : Fin n ↦ 1) = 1 := by
  simp

/-- The multivariate Möbius function `∏ i, μ (m i)`. -/
def multivarMoebius {n : ℕ} (m : Fin n → ℕ) : ℂ :=
  ∏ i, (μ (m i) : ℂ)

/-- Unfolded functional form of `multivarMoebius`. -/
theorem multivarMoebius_def {n : ℕ} :
    (multivarMoebius : (Fin n → ℕ) → ℂ) = fun m ↦ ∏ i, (μ (m i) : ℂ) := by
  rfl

/-- Pointwise evaluation of `multivarMoebius`. -/
@[simp]
theorem multivarMoebius_apply {n : ℕ} (m : Fin n → ℕ) :
    multivarMoebius m = ∏ i, (μ (m i) : ℂ) := by
  rfl

/-- Multivariate Dirichlet convolution is commutative. -/
theorem multivarConv_comm {n : ℕ} (f g : (Fin n → ℕ) → ℂ) (m : Fin n → ℕ) :
    multivarConv f g m = multivarConv g f m := by
  simp only [multivarConv_apply]
  refine Finset.sum_bij (fun d _ ↦ fun i ↦ m i / d i) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Fintype.mem_piFinset] at hd ⊢
    exact fun i ↦ div_mem_divisors_of_mem (hd i)
  · intro d₁ hd₁ d₂ hd₂ h
    rw [Fintype.mem_piFinset] at hd₁ hd₂
    funext i
    have h1 := Nat.mem_divisors.mp (hd₁ i)
    have h2 := Nat.mem_divisors.mp (hd₂ i)
    have hi : m i / d₁ i = m i / d₂ i := congrFun h i
    have := congrArg (m i / ·) hi
    rwa [Nat.div_div_self h1.1 h1.2, Nat.div_div_self h2.1 h2.2] at this
  · intro d hd
    rw [Fintype.mem_piFinset] at hd
    refine ⟨fun i ↦ m i / d i, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      exact fun i ↦ div_mem_divisors_of_mem (hd i)
    · funext i
      have h1 := Nat.mem_divisors.mp (hd i)
      exact Nat.div_div_self h1.1 h1.2
  · intro d hd
    rw [Fintype.mem_piFinset] at hd
    have hfun : (fun i ↦ m i / (m i / d i)) = d := by
      funext i
      have h1 := Nat.mem_divisors.mp (hd i)
      exact Nat.div_div_self h1.1 h1.2
    rw [hfun, mul_comm]

/-- Multivariate Dirichlet convolution is associative. -/
theorem multivarConv_assoc {n : ℕ} (f g h : (Fin n → ℕ) → ℂ) (m : Fin n → ℕ) :
    multivarConv (multivarConv f g) h m = multivarConv f (multivarConv g h) m := by
  by_cases hm : ∀ i, m i ≠ 0
  · simp only [multivarConv_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij
      (fun p _ ↦ ⟨p.2, fun i ↦ p.1 i / p.2 i⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Fintype.mem_piFinset, Nat.mem_divisors] at hp ⊢
      refine ⟨fun i ↦ ⟨dvd_trans (hp.2 i).1 (hp.1 i).1, hm i⟩, fun i ↦ ?_⟩
      have ha_ne : p.2 i ≠ 0 :=
        Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (hp.2 i).1 (Nat.pos_of_ne_zero (hp.2 i).2))
      have hne : m i / p.2 i ≠ 0 :=
        Nat.div_ne_zero_iff.mpr ⟨ha_ne, Nat.le_of_dvd (Nat.pos_of_ne_zero (hm i))
          (dvd_trans (hp.2 i).1 (hp.1 i).1)⟩
      exact ⟨div_dvd_div_of_dvd (hp.2 i).1 (hp.1 i).1, hne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sigma, Fintype.mem_piFinset, Nat.mem_divisors] at hp₁ hp₂
      cases p₁ with
      | mk d₁ a₁ =>
        cases p₂ with
        | mk d₂ a₂ =>
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          rcases heq with ⟨rfl, hdiv⟩
          congr 1
          funext i
          have h1 : d₁ i / a₁ i = d₂ i / a₁ i := congrFun hdiv i
          have hd1 : a₁ i * (d₁ i / a₁ i) = d₁ i := Nat.mul_div_cancel' (hp₁.2 i).1
          have hd2 : a₁ i * (d₂ i / a₁ i) = d₂ i := Nat.mul_div_cancel' (hp₂.2 i).1
          rw [← hd1, ← hd2, h1]
    · intro q hq
      simp only [Finset.mem_sigma, Fintype.mem_piFinset, Nat.mem_divisors] at hq
      refine ⟨⟨fun i ↦ q.1 i * q.2 i, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Fintype.mem_piFinset, Nat.mem_divisors]
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · have hmul : q.1 i * q.2 i ∣ m i := by
            have := Nat.mul_dvd_mul_left (q.1 i) (hq.2 i).1
            rwa [Nat.mul_div_cancel' (hq.1 i).1] at this
          exact ⟨hmul, hm i⟩
        · have ha_pos : 0 < q.1 i :=
            Nat.pos_of_dvd_of_pos (hq.1 i).1 (Nat.pos_of_ne_zero (hm i))
          have hb_pos : 0 < q.2 i :=
            Nat.pos_of_dvd_of_pos (hq.2 i).1 (Nat.pos_of_ne_zero (hq.2 i).2)
          exact ⟨dvd_mul_right _ _, Nat.ne_of_gt (Nat.mul_pos ha_pos hb_pos)⟩
      · refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_))
        have ha_pos : 0 < q.1 i :=
          Nat.pos_of_dvd_of_pos (hq.1 i).1 (Nat.pos_of_ne_zero (hm i))
        exact Nat.mul_div_cancel_left (q.2 i) ha_pos
    · intro p hp
      simp only [Finset.mem_sigma, Fintype.mem_piFinset, Nat.mem_divisors] at hp
      rw [mul_assoc]
      congr 2
      have hfun : (fun i ↦ m i / p.1 i) = fun i ↦ m i / p.2 i / (p.1 i / p.2 i) := by
        funext i
        rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' (hp.2 i).1]
      exact congrArg h hfun
  · push Not at hm
    rcases hm with ⟨i₀, hi₀⟩
    have hempty : Fintype.piFinset (fun i ↦ (m i).divisors) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d hd
      rw [Fintype.mem_piFinset] at hd
      have := hd i₀
      rw [hi₀, Nat.divisors_zero] at this
      exact Finset.notMem_empty _ this
    simp [multivarConv_apply, hempty]

/-- `multivarUnit` is a left identity for `multivarConv` on tuples with nonzero entries. -/
theorem multivarConv_unit_left {n : ℕ} (f : (Fin n → ℕ) → ℂ) {m : Fin n → ℕ}
    (hm : ∀ i, m i ≠ 0) : multivarConv multivarUnit f m = f m := by
  rw [multivarConv_apply]
  have hmem : (fun _ : Fin n ↦ 1) ∈ Fintype.piFinset (fun i ↦ (m i).divisors) := by
    rw [Fintype.mem_piFinset]
    exact fun i ↦ Nat.one_mem_divisors.mpr (hm i)
  rw [Finset.sum_eq_single (fun _ : Fin n ↦ 1)]
  · simp
  · intro d _ hd
    have hnot : ¬ ∀ i, d i = 1 := fun h ↦ hd (funext h)
    simp [hnot]
  · intro h
    exact absurd hmem h

/-- `multivarUnit` is a right identity for `multivarConv` on tuples with nonzero entries. -/
theorem multivarConv_unit_right {n : ℕ} (f : (Fin n → ℕ) → ℂ) {m : Fin n → ℕ}
    (hm : ∀ i, m i ≠ 0) : multivarConv f multivarUnit m = f m := by
  rw [multivarConv_comm, multivarConv_unit_left f hm]

/-- Convolution of the constant function `1` with `multivarMoebius` yields `multivarUnit`. -/
theorem multivarConv_one_moebius {n : ℕ} (m : Fin n → ℕ) :
    multivarConv (fun _ ↦ 1) multivarMoebius m = multivarUnit m := by
  rw [multivarConv_comm, multivarConv_apply]
  simp only [mul_one, multivarMoebius_apply]
  rw [← Finset.prod_univ_sum (fun i ↦ (m i).divisors) (fun _ d ↦ (μ d : ℂ))]
  simp_rw [sum_moebius_divisors]
  rw [multivarUnit_apply]
  by_cases h1 : ∀ i, m i = 1
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    push Not at h1
    rcases h1 with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Convolution of `multivarMoebius` with the constant function `1` yields `multivarUnit`. -/
theorem multivarConv_moebius_one {n : ℕ} (m : Fin n → ℕ) :
    multivarConv multivarMoebius (fun _ ↦ 1) m = multivarUnit m := by
  rw [multivarConv_comm]
  exact multivarConv_one_moebius m

private noncomputable def multivarInvAux {n : ℕ} (f : (Fin n → ℕ) → ℂ) (m : Fin n → ℕ) : ℂ :=
  if ∀ i, m i = 1 then
    (f (fun _ ↦ 1))⁻¹
  else
    -(f (fun _ ↦ 1))⁻¹ *
      ∑ d ∈ ((Fintype.piFinset (fun i ↦ (m i).divisors)).erase (fun _ ↦ 1)).attach,
        f d.1 * multivarInvAux f (fun i ↦ m i / d.1 i)
termination_by ∑ i, m i
decreasing_by
  have hd := d.2
  rw [Finset.mem_erase, Fintype.mem_piFinset] at hd
  rcases hd with ⟨hne, hdmem⟩
  have hle : ∀ i, m i / d.1 i ≤ m i := fun i ↦ Nat.div_le_self (m i) (d.1 i)
  have hex : ∃ i, m i / d.1 i < m i := by
    have : ∃ i, d.1 i ≠ 1 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    rcases this with ⟨i₀, hi₀⟩
    have hdvd := Nat.mem_divisors.mp (hdmem i₀)
    have hm_pos : 0 < m i₀ := Nat.pos_of_ne_zero hdvd.2
    have hd_pos : 0 < d.1 i₀ := Nat.pos_of_dvd_of_pos hdvd.1 hm_pos
    exact ⟨i₀, Nat.div_lt_self hm_pos (by omega)⟩
  rcases hex with ⟨i₀, hi₀⟩
  exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-- A multivariate arithmetic function has a Dirichlet inverse on positive tuples if and only if
its value at `(1, ..., 1)` is nonzero. -/
theorem multivar_invertible_iff {n : ℕ} (f : (Fin n → ℕ) → ℂ) :
    (∃ g : (Fin n → ℕ) → ℂ, ∀ m : Fin n → ℕ, (∀ i, 0 < m i) →
      multivarConv f g m = multivarUnit m) ↔ f (fun _ ↦ 1) ≠ 0 := by
  constructor
  · rintro ⟨g, hg⟩
    have h1 := hg (fun _ ↦ 1) (fun _ ↦ Nat.one_pos)
    rw [multivarConv_apply, multivarUnit_one] at h1
    have hpi : Fintype.piFinset (fun _ : Fin n ↦ (1 : ℕ).divisors) = {fun _ ↦ 1} := by
      ext d
      simp [funext_iff]
    rw [hpi, Finset.sum_singleton] at h1
    simp only [Nat.div_one] at h1
    intro hf0
    rw [hf0, zero_mul] at h1
    exact zero_ne_one h1
  · intro hf0
    refine ⟨multivarInvAux f, fun m hm ↦ ?_⟩
    rw [multivarConv_apply]
    have hmem : (fun _ : Fin n ↦ 1) ∈ Fintype.piFinset (fun i ↦ (m i).divisors) := by
      rw [Fintype.mem_piFinset]
      exact fun i ↦ Nat.one_mem_divisors.mpr (Nat.ne_of_gt (hm i))
    rw [← Finset.add_sum_erase _ _ hmem]
    simp only [Nat.div_one]
    by_cases h1 : ∀ i, m i = 1
    · have hempty :
          (Fintype.piFinset (fun i ↦ (m i).divisors)).erase (fun _ ↦ 1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        rw [Finset.mem_erase, Fintype.mem_piFinset] at hd
        apply hd.1
        funext i
        have := hd.2 i
        rw [h1 i] at this
        simpa using this
      rw [hempty, Finset.sum_empty, add_zero]
      have hval : multivarInvAux f m = (f (fun _ ↦ 1))⁻¹ := by
        rw [multivarInvAux]
        simp [h1]
      rw [hval, mul_inv_cancel₀ hf0, multivarUnit_apply, ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    · have hval : multivarInvAux f m = -(f (fun _ ↦ 1))⁻¹ *
          ∑ d ∈ (Fintype.piFinset (fun i ↦ (m i).divisors)).erase (fun _ ↦ 1),
            f d * multivarInvAux f (fun i ↦ m i / d i) := by
        conv_lhs => rw [multivarInvAux]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
        congr 1
        exact Finset.sum_attach _ (fun d ↦ f d * multivarInvAux f (fun i ↦ m i / d i))
      rw [hval, multivarUnit_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      set S := ∑ d ∈ (Fintype.piFinset (fun i ↦ (m i).divisors)).erase (fun _ ↦ 1),
        f d * multivarInvAux f (fun i ↦ m i / d i)
      calc
        f (fun _ ↦ 1) * (-(f (fun _ ↦ 1))⁻¹ * S) + S
            = -(f (fun _ ↦ 1) * (f (fun _ ↦ 1))⁻¹) * S + S := by ring
        _ = -(1 : ℂ) * S + S := by rw [mul_inv_cancel₀ hf0]
        _ = 0 := by ring

/-- Multivariate Möbius inversion formula (forward direction). -/
theorem multivar_moebius_inversion {n : ℕ} {f g : (Fin n → ℕ) → ℂ}
    (h : ∀ m : Fin n → ℕ, (∀ i, 0 < m i) →
      f m = ∑ d ∈ Fintype.piFinset (fun i ↦ (m i).divisors), g d)
    {m : Fin n → ℕ} (hm : ∀ i, 0 < m i) :
    g m = ∑ d ∈ Fintype.piFinset (fun i ↦ (m i).divisors),
      f d * ∏ i, (μ (m i / d i) : ℂ) := by
  have hm_ne : ∀ i, m i ≠ 0 := fun i ↦ Nat.ne_of_gt (hm i)
  have h1 : ∑ d ∈ Fintype.piFinset (fun i ↦ (m i).divisors),
      f d * ∏ i, (μ (m i / d i) : ℂ) =
      multivarConv (multivarConv g (fun _ ↦ 1)) multivarMoebius m := by
    rw [multivarConv_apply]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Fintype.mem_piFinset] at hd
    have hd_pos : ∀ i, 0 < d i := fun i ↦
      Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hd i)).1 (hm i)
    have hfd : f d = multivarConv g (fun _ ↦ 1) d := by
      rw [h d hd_pos, multivarConv_apply]
      simp
    rw [hfd, multivarMoebius_apply]
  rw [h1, multivarConv_assoc]
  have h2 : multivarConv g (multivarConv (fun _ ↦ 1) multivarMoebius) m =
      multivarConv g multivarUnit m := by
    rw [multivarConv_apply, multivarConv_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [multivarConv_one_moebius]
  rw [h2, multivarConv_unit_right g hm_ne]

/-- Multivariate Möbius inversion equivalence. -/
theorem multivar_moebius_inversion_iff {n : ℕ} {f g : (Fin n → ℕ) → ℂ} :
    (∀ m : Fin n → ℕ, (∀ i, 0 < m i) →
      f m = ∑ d ∈ Fintype.piFinset (fun i ↦ (m i).divisors), g d) ↔
    (∀ m : Fin n → ℕ, (∀ i, 0 < m i) →
      g m = ∑ d ∈ Fintype.piFinset (fun i ↦ (m i).divisors),
        f d * ∏ i, (μ (m i / d i) : ℂ)) := by
  constructor
  · intro h m hm
    exact multivar_moebius_inversion h hm
  · intro h m hm
    have hm_ne : ∀ i, m i ≠ 0 := fun i ↦ Nat.ne_of_gt (hm i)
    have h1 : ∑ d ∈ Fintype.piFinset (fun i ↦ (m i).divisors), g d =
        multivarConv (multivarConv f multivarMoebius) (fun _ ↦ 1) m := by
      rw [multivarConv_apply]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [Fintype.mem_piFinset] at hd
      have hd_pos : ∀ i, 0 < d i := fun i ↦
        Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hd i)).1 (hm i)
      rw [h d hd_pos, multivarConv_apply]
      simp [multivarMoebius_apply]
    rw [h1, multivarConv_assoc]
    have h2 : multivarConv f (multivarConv multivarMoebius (fun _ ↦ 1)) m =
        multivarConv f multivarUnit m := by
      rw [multivarConv_apply, multivarConv_apply]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [multivarConv_moebius_one]
    rw [h2, multivarConv_unit_right f hm_ne]

/-! ### Periodic Functions, Even Functions, DFT, and Cauchy Convolution -/

/-- A function `f : ℤ → ℂ` is periodic modulo `r` if `f (a + r) = f a` for all `a : ℤ`. -/
def IsPeriodicMod (r : ℕ) (f : ℤ → ℂ) : Prop :=
  ∀ a : ℤ, f (a + r) = f a

/-- Unfolded definition of `IsPeriodicMod`. -/
theorem isPeriodicMod_def (r : ℕ) (f : ℤ → ℂ) :
    IsPeriodicMod r f = (∀ a : ℤ, f (a + r) = f a) := by
  rfl

/-- Characterization of `IsPeriodicMod`. -/
@[simp]
theorem isPeriodicMod_iff (r : ℕ) (f : ℤ → ℂ) :
    IsPeriodicMod r f ↔ ∀ a : ℤ, f (a + r) = f a := by
  rfl

/-- Shifting an `r`-periodic function by any integer multiple of `r` preserves its value. -/
theorem IsPeriodicMod.add_mul {r : ℕ} {f : ℤ → ℂ} (hf : IsPeriodicMod r f) (a k : ℤ) :
    f (a + k * r) = f a := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have : a + ((n : ℤ) + 1) * r = (a + n * r) + r := by ring
    rw [this, hf _, ih]
  | pred n ih =>
    have : a + (-(n : ℤ) - 1) * r + r = a + (-n : ℤ) * r := by ring
    rw [← hf (a + (-(n : ℤ) - 1) * r), this, ih]

/-- An `r`-periodic function takes equal values on integers congruent modulo `r`. -/
theorem isPeriodicMod_modEq {r : ℕ} {f : ℤ → ℂ} (hf : IsPeriodicMod r f) {a b : ℤ}
    (h : a ≡ b [ZMOD r]) : f a = f b := by
  rw [Int.modEq_iff_dvd] at h
  rcases h with ⟨k, hk⟩
  have hb : b = a + k * r := by linarith
  rw [hb, hf.add_mul]

/-- An `r`-periodic function takes equal values on integers with equal images in `ZMod r`. -/
theorem IsPeriodicMod.of_zmod_eq {r : ℕ} {f : ℤ → ℂ} (hf : IsPeriodicMod r f) {a b : ℤ}
    (h : (a : ZMod r) = (b : ZMod r)) : f a = f b :=
  isPeriodicMod_modEq hf ((ZMod.intCast_eq_intCast_iff a b r).mp h)

/-- Evaluating an `r`-periodic function at `a % r` agrees with evaluating at `a`. -/
theorem IsPeriodicMod.emod {r : ℕ} {f : ℤ → ℂ} (hf : IsPeriodicMod r f) (a : ℤ) :
    f (a % r) = f a :=
  isPeriodicMod_modEq hf (Int.mod_modEq a r)

/-- Evaluating an `r`-periodic function at `((a : ZMod r).val : ℤ)` agrees with `f a`. -/
theorem IsPeriodicMod.val_intCast {r : ℕ} [NeZero r] {f : ℤ → ℂ} (hf : IsPeriodicMod r f)
    (a : ℤ) : f ((a : ZMod r).val : ℤ) = f a := by
  apply hf.of_zmod_eq
  simp

/-- A function `f : ℤ → ℂ` is even modulo `r` if `f a = f (Int.gcd a r)` for all `a : ℤ`. -/
def IsEvenMod (r : ℕ) (f : ℤ → ℂ) : Prop :=
  ∀ a : ℤ, f a = f (Int.gcd a r)

/-- Unfolded definition of `IsEvenMod`. -/
theorem isEvenMod_def (r : ℕ) (f : ℤ → ℂ) :
    IsEvenMod r f = (∀ a : ℤ, f a = f (Int.gcd a r)) := by
  rfl

/-- Characterization of `IsEvenMod`. -/
@[simp]
theorem isEvenMod_iff (r : ℕ) (f : ℤ → ℂ) :
    IsEvenMod r f ↔ ∀ a : ℤ, f a = f (Int.gcd a r) := by
  rfl

/-- Every `r`-even function is `r`-periodic. -/
theorem IsEvenMod.isPeriodicMod {r : ℕ} {f : ℤ → ℂ} (hf : IsEvenMod r f) :
    IsPeriodicMod r f := by
  intro a
  rw [hf (a + r), hf a]
  congr 1
  exact congrArg Nat.cast (Int.gcd_add_self_left (r : ℤ) a)

/-- Discrete Fourier transform of `f : ℤ → ℂ` modulo `r`. -/
noncomputable def dftMod (r : ℕ) [NeZero r] (f : ℤ → ℂ) (b : ℤ) : ℂ :=
  ∑ j : ZMod r, f (j.val : ℤ) * ZMod.stdAddChar (-(b : ZMod r) * j)

/-- Unfolded functional form of `dftMod`. -/
theorem dftMod_def (r : ℕ) [NeZero r] (f : ℤ → ℂ) :
    dftMod r f = fun (b : ℤ) ↦
      ∑ j : ZMod r, f (j.val : ℤ) * ZMod.stdAddChar (-(b : ZMod r) * j) := by
  rfl

/-- Pointwise evaluation of `dftMod`. -/
theorem dftMod_apply (r : ℕ) [NeZero r] (f : ℤ → ℂ) (b : ℤ) :
    dftMod r f b = ∑ j : ZMod r, f (j.val : ℤ) * ZMod.stdAddChar (-(b : ZMod r) * j) := by
  rfl

/-- `dftMod r f` is `r`-periodic. -/
theorem dftMod_isPeriodicMod (r : ℕ) [NeZero r] (f : ℤ → ℂ) :
    IsPeriodicMod r (dftMod r f) := by
  intro a
  simp only [dftMod_apply, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

/-- Relation between `dftMod` and `ZMod.dft`. -/
theorem dftMod_eq_zmod_dft (r : ℕ) [NeZero r] (f : ℤ → ℂ) (b : ℤ) :
    dftMod r f b = ZMod.dft (fun j : ZMod r ↦ f (j.val : ℤ)) (b : ZMod r) := by
  rw [dftMod_apply, ZMod.dft_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm, mul_comm j (b : ZMod r), neg_mul]

private lemma sum_Icc_eq_sum_zmod (r : ℕ) [NeZero r] (g : ZMod r → ℂ) :
    ∑ j ∈ Finset.Icc 1 r, g (j : ZMod r) = ∑ x : ZMod r, g x := by
  refine Finset.sum_bij (fun j _ ↦ (j : ZMod r)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_Icc] at hj₁ hj₂
    have hmod : j₁ ≡ j₂ [MOD r] := (ZMod.natCast_eq_natCast_iff j₁ j₂ r).mp heq
    rcases eq_or_lt_of_le hj₁.2 with h1 | hlt₁ <;>
      rcases eq_or_lt_of_le hj₂.2 with h2 | hlt₂
    · exact h1.trans h2.symm
    · have : j₂ % r = 0 := by
        simpa [Nat.ModEq, h1, Nat.mod_self] using hmod.symm
      rw [Nat.mod_eq_of_lt hlt₂] at this
      omega
    · have : j₁ % r = 0 := by
        simpa [Nat.ModEq, h2, Nat.mod_self] using hmod
      rw [Nat.mod_eq_of_lt hlt₁] at this
      omega
    · rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
  · intro x _
    by_cases hx : x.val = 0
    · refine ⟨r, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (NeZero.ne r), le_rfl⟩, ?_⟩
      have hx0 : x = 0 := (ZMod.val_eq_zero x).mp hx
      simp [hx0]
    · refine ⟨x.val, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hx, le_of_lt x.val_lt⟩, ?_⟩
      exact ZMod.natCast_zmod_val x

/-- For an `r`-periodic function, `dftMod` equals the sum over `1 ≤ j ≤ r`. -/
theorem dftMod_eq_sum_Icc (r : ℕ) [NeZero r] {f : ℤ → ℂ} (hf : IsPeriodicMod r f) (b : ℤ) :
    dftMod r f b =
      ∑ j ∈ Finset.Icc 1 r, f (j : ℤ) * ZMod.stdAddChar (-(b : ZMod r) * (j : ZMod r)) := by
  rw [dftMod_apply, ← sum_Icc_eq_sum_zmod r
    (fun x ↦ f (x.val : ℤ) * ZMod.stdAddChar (-(b : ZMod r) * x))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  apply hf.of_zmod_eq
  simp

/-- Discrete Fourier inversion for `r`-periodic functions. -/
theorem fourier_inversion_mod (r : ℕ) [NeZero r] {f : ℤ → ℂ} (hf : IsPeriodicMod r f) (b : ℤ) :
    f b = (r : ℂ)⁻¹ *
      ∑ j : ZMod r, dftMod r f (j.val : ℤ) * ZMod.stdAddChar ((b : ZMod r) * j) := by
  let Φ : ZMod r → ℂ := fun j ↦ f (j.val : ℤ)
  have hinv := congrFun (ZMod.dft.symm_apply_apply Φ) (b : ZMod r)
  rw [ZMod.invDFT_apply, smul_eq_mul] at hinv
  have hΦb : Φ (b : ZMod r) = f b := hf.val_intCast b
  rw [hΦb] at hinv
  rw [← hinv]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, mul_comm, mul_comm j (b : ZMod r), dftMod_eq_zmod_dft]
  simp [Φ]

/-- Evenness of the integer Ramanujan sum in its second argument. -/
theorem intRamanujanSum_gcd (m : ℕ) (a : ℤ) :
    ZMod.intRamanujanSum m (Int.gcd a m) = ZMod.intRamanujanSum m a := by
  rw [ZMod.intRamanujanSum_def, ZMod.intRamanujanSum_def]
  have hgcd : Int.gcd (Int.gcd a m : ℤ) m = Int.gcd a m := by
    rw [Int.gcd_natCast_natCast, Nat.gcd_eq_left (Int.ofNat_dvd.mp (Int.gcd_dvd_right a m))]
  rw [hgcd]

/-- If `k ∣ m`, then `c_k((a, m)) = c_k(a)`. -/
theorem intRamanujanSum_dvd_gcd {k m : ℕ} (hk : k ∣ m) (a : ℤ) :
    ZMod.intRamanujanSum k (Int.gcd a m) = ZMod.intRamanujanSum k a := by
  rw [ZMod.intRamanujanSum_def, ZMod.intRamanujanSum_def]
  have hgcd : Int.gcd (Int.gcd a m : ℤ) k = Int.gcd a k := by
    change Nat.gcd (Nat.gcd a.natAbs m) k = Nat.gcd a.natAbs k
    rw [Nat.gcd_assoc, Nat.gcd_eq_right hk]
  rw [hgcd]

/-- For every `m`, the integer Ramanujan sum `a ↦ (c_m(a) : ℂ)` is `m`-even. -/
theorem isEvenMod_intRamanujanSum (m : ℕ) :
    IsEvenMod m (fun a ↦ (ZMod.intRamanujanSum m a : ℂ)) := fun a ↦
  congrArg Int.cast (intRamanujanSum_gcd m a).symm

private lemma stdAddChar_mul_dvd {r d : ℕ} [NeZero r] (hd : d ∣ r) [NeZero (r / d)] (b : ℤ)
    (j : ℕ) :
    ZMod.stdAddChar (-(b : ZMod r) * ((d * j : ℕ) : ZMod r)) =
      ZMod.stdAddChar (-(b : ZMod (r / d)) * (j : ZMod (r / d))) := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero (NeZero.ne r))
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  have hr_eq : (r : ℂ) = ((r / d : ℕ) : ℂ) * (d : ℂ) := by
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  have h1 : (-(b : ZMod r) * ((d * j : ℕ) : ZMod r)) = ((-(b * (d * j : ℕ)) : ℤ) : ZMod r) := by
    push_cast
    ring
  have h2 : (-(b : ZMod (r / d)) * (j : ZMod (r / d))) =
      ((-(b * (j : ℕ)) : ℤ) : ZMod (r / d)) := by
    push_cast
    ring
  rw [h1, h2, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  rw [hr_eq]
  push_cast
  have hq_ne : ((r / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (r / d))
  field_simp

/-- Discrete Fourier transform of an `r`-even function in terms of integer Ramanujan sums. -/
theorem dftMod_of_isEvenMod (r : ℕ) [NeZero r] {f : ℤ → ℂ} (hf : IsEvenMod r f) (b : ℤ) :
    dftMod r f b = ∑ d ∈ r.divisors, f (d : ℤ) * (ZMod.intRamanujanSum (r / d) b : ℂ) := by
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  rw [dftMod_apply]
  have hrange :
      ∑ j : ZMod r, f (j.val : ℤ) * ZMod.stdAddChar (-(b : ZMod r) * j) =
      ∑ k ∈ Finset.range r, f (k : ℤ) * ZMod.stdAddChar (-(b : ZMod r) * (k : ZMod r)) := by
    refine Finset.sum_bij (fun j _ ↦ j.val) (fun j _ ↦ Finset.mem_range.mpr j.val_lt) ?_ ?_ ?_
    · intro j₁ _ j₂ _ h
      exact ZMod.val_injective r h
    · intro k hk
      exact ⟨(k : ZMod r), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
    · intro j _
      simp
  rw [hrange]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun k ↦ Nat.gcd k r) (t := r.divisors)
    (fun k _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k r, NeZero.ne r⟩)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdvd : d ∣ r := (Nat.mem_divisors.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hr_pos
  have hq_pos : 0 < r / d := Nat.div_pos (Nat.le_of_dvd hr_pos hdvd) hd_pos
  have : NeZero (r / d) := ⟨Nat.ne_of_gt hq_pos⟩
  rw [← ZMod.ramanujanSum_intCast_eq_intRamanujanSum, ← ZMod.ramanujanSum_neg,
    ZMod.ramanujanSum_eq_sum_coprime, Finset.mul_sum]
  refine Finset.sum_bij (fun k _ ↦ k / d) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    rcases hk with ⟨hk_lt, hgcd⟩
    have hdk : d ∣ k := hgcd ▸ Nat.gcd_dvd_left k r
    refine ⟨(Nat.div_lt_iff_lt_mul hd_pos).mpr (by rwa [Nat.div_mul_cancel hdvd]), ?_⟩
    have hmul : d * Nat.gcd (k / d) (r / d) = d := by
      rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' hdk, Nat.mul_div_cancel' hdvd, hgcd]
    exact Nat.eq_of_mul_eq_mul_left hd_pos (by simpa using hmul)
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter] at hk₁ hk₂
    have hdk₁ : d ∣ k₁ := hk₁.2 ▸ Nat.gcd_dvd_left k₁ r
    have hdk₂ : d ∣ k₂ := hk₂.2 ▸ Nat.gcd_dvd_left k₂ r
    rw [← Nat.mul_div_cancel' hdk₁, ← Nat.mul_div_cancel' hdk₂, heq]
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨d * j, ?_, Nat.mul_div_cancel_left j hd_pos⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · calc
        d * j < d * (r / d) := Nat.mul_lt_mul_of_pos_left hj.1 hd_pos
        _ = r := Nat.mul_div_cancel' hdvd
    · calc
        Nat.gcd (d * j) r = Nat.gcd (d * j) (d * (r / d)) := by rw [Nat.mul_div_cancel' hdvd]
        _ = d * Nat.gcd j (r / d) := Nat.gcd_mul_left d j (r / d)
        _ = d := by rw [hj.2, mul_one]
  · intro k hk
    rw [Finset.mem_filter] at hk
    have hdk : d ∣ k := hk.2 ▸ Nat.gcd_dvd_left k r
    have hfk : f (k : ℤ) = f (d : ℤ) := by
      rw [hf (k : ℤ), Int.gcd_natCast_natCast, hk.2]
    rw [hfk]
    congr 1
    have hchar := stdAddChar_mul_dvd hdvd b (k / d)
    rwa [Nat.mul_div_cancel' hdk] at hchar

/-- Discrete Fourier transform of an `r`-even function in terms of `ZMod.ramanujanSum`. -/
theorem dftMod_of_isEvenMod_ramanujanSum (r : ℕ) [NeZero r] {f : ℤ → ℂ} (hf : IsEvenMod r f)
    (b : ℤ) :
    dftMod r f b =
      ∑ d : r.divisors, f ((r / d.1 : ℕ) : ℤ) * ZMod.ramanujanSum d.1 (b : ZMod d.1) := by
  rw [dftMod_of_isEvenMod r hf b, ← Finset.sum_coe_sort r.divisors]
  refine Finset.sum_bij (fun d _ ↦ ⟨r / d.1, div_mem_divisors_of_mem d.2⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro d₁ _ d₂ _ heq
    have h1 := Nat.mem_divisors.mp d₁.2
    have h2 := Nat.mem_divisors.mp d₂.2
    have hval : r / d₁.1 = r / d₂.1 := congrArg Subtype.val heq
    ext
    have := congrArg (r / ·) hval
    rwa [Nat.div_div_self h1.1 h1.2, Nat.div_div_self h2.1 h2.2] at this
  · intro d _
    have hd := Nat.mem_divisors.mp d.2
    refine ⟨⟨r / d.1, div_mem_divisors_of_mem d.2⟩, Finset.mem_univ _, ?_⟩
    ext
    exact Nat.div_div_self hd.1 hd.2
  · intro d _
    have hd := Nat.mem_divisors.mp d.2
    have hdd : r / (r / d.1) = d.1 := Nat.div_div_self hd.1 hd.2
    simp only [hdd]
    congr 1
    have : NeZero (r / d.1) :=
      Nat.instNeZeroMemDivisors ⟨r / d.1, div_mem_divisors_of_mem d.2⟩
    exact (ZMod.ramanujanSum_intCast_eq_intRamanujanSum (r / d.1) b).symm

/-- Binary Cauchy convolution of two functions modulo `r`. -/
def cauchyConvMod (r : ℕ) (f g : ℤ → ℂ) (b : ℤ) : ℂ :=
  ∑ x ∈ Finset.range r, f (x : ℤ) * g (b - x)

/-- Unfolded functional form of `cauchyConvMod`. -/
theorem cauchyConvMod_def (r : ℕ) (f g : ℤ → ℂ) :
    cauchyConvMod r f g = fun b ↦ ∑ x ∈ Finset.range r, f (x : ℤ) * g (b - x) := by
  rfl

/-- Pointwise evaluation of `cauchyConvMod`. -/
theorem cauchyConvMod_apply (r : ℕ) (f g : ℤ → ℂ) (b : ℤ) :
    cauchyConvMod r f g b = ∑ x ∈ Finset.range r, f (x : ℤ) * g (b - x) := by
  rfl

/-- `cauchyConvMod` expressed as a sum over `ZMod r`. -/
theorem cauchyConvMod_eq_sum_zmod (r : ℕ) [NeZero r] (f g : ℤ → ℂ) (b : ℤ) :
    cauchyConvMod r f g b = ∑ x : ZMod r, f (x.val : ℤ) * g (b - x.val) := by
  rw [cauchyConvMod_apply]
  symm
  refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt) ?_ ?_ ?_
  · intro x₁ _ x₂ _ h
    exact ZMod.val_injective r h
  · intro k hk
    exact ⟨(k : ZMod r), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
  · intro _ _
    rfl

/-- For `r`-periodic functions, `cauchyConvMod` equals the sum over `1 ≤ x ≤ r`. -/
theorem cauchyConvMod_eq_sum_Icc (r : ℕ) [NeZero r] {f g : ℤ → ℂ} (hf : IsPeriodicMod r f)
    (hg : IsPeriodicMod r g) (b : ℤ) :
    cauchyConvMod r f g b = ∑ x ∈ Finset.Icc 1 r, f (x : ℤ) * g (b - x) := by
  rw [cauchyConvMod_eq_sum_zmod, ← sum_Icc_eq_sum_zmod r
    (fun x ↦ f (x.val : ℤ) * g (b - x.val))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hf' : f (((x : ZMod r).val : ℤ)) = f (x : ℤ) := by
    apply hf.of_zmod_eq
    simp
  have hg' : g (b - ((x : ZMod r).val : ℤ)) = g (b - (x : ℤ)) := by
    apply hg.of_zmod_eq
    simp
  rw [hf', hg']

/-- `cauchyConvMod r f g` is `r`-periodic whenever `g` is `r`-periodic. -/
theorem cauchyConvMod_isPeriodicMod (r : ℕ) (f : ℤ → ℂ) {g : ℤ → ℂ} (hg : IsPeriodicMod r g) :
    IsPeriodicMod r (cauchyConvMod r f g) := by
  intro a
  simp only [cauchyConvMod_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have : a + (r : ℤ) - (x : ℤ) = (a - x) + r := by ring
  rw [this, hg]

/-- `cauchyConvMod` is commutative for `r`-periodic functions. -/
theorem cauchyConvMod_comm (r : ℕ) [NeZero r] {f g : ℤ → ℂ} (hf : IsPeriodicMod r f)
    (hg : IsPeriodicMod r g) (b : ℤ) :
    cauchyConvMod r f g b = cauchyConvMod r g f b := by
  rw [cauchyConvMod_eq_sum_zmod, cauchyConvMod_eq_sum_zmod]
  refine Finset.sum_bij (fun x _ ↦ (b : ZMod r) - x) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro x₁ _ x₂ _ h
    exact sub_right_injective h
  · intro y _
    exact ⟨(b : ZMod r) - y, Finset.mem_univ _, sub_sub_cancel (b : ZMod r) y⟩
  · intro x _
    rw [mul_comm]
    congr 1
    · apply hg.of_zmod_eq
      simp
    · apply hf.of_zmod_eq
      simp

/-- The DFT of a binary Cauchy convolution equals the pointwise product of the DFTs. -/
theorem dftMod_cauchyConvMod (r : ℕ) [NeZero r] {f g : ℤ → ℂ} (hg : IsPeriodicMod r g) (b : ℤ) :
    dftMod r (cauchyConvMod r f g) b = dftMod r f b * dftMod r g b := by
  calc
    dftMod r (cauchyConvMod r f g) b
        = ∑ j : ZMod r, ∑ x : ZMod r,
            f (x.val : ℤ) * g ((j.val : ℤ) - (x.val : ℤ)) *
              ZMod.stdAddChar (-(b : ZMod r) * j) := by
          simp only [dftMod_apply, cauchyConvMod_eq_sum_zmod, Finset.sum_mul]
    _ = ∑ x : ZMod r, ∑ j : ZMod r,
            f (x.val : ℤ) * g ((j.val : ℤ) - (x.val : ℤ)) *
              ZMod.stdAddChar (-(b : ZMod r) * j) := Finset.sum_comm
    _ = ∑ x : ZMod r, ∑ y : ZMod r,
            f (x.val : ℤ) * ZMod.stdAddChar (-(b : ZMod r) * x) *
              (g (y.val : ℤ) * ZMod.stdAddChar (-(b : ZMod r) * y)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Equiv.sum_comp (Equiv.addLeft x)]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          change f (x.val : ℤ) * g (((x + y).val : ℤ) - (x.val : ℤ)) *
              ZMod.stdAddChar (-(b : ZMod r) * (x + y)) = _
          have hg' : g (((x + y).val : ℤ) - (x.val : ℤ)) = g (y.val : ℤ) := by
            apply hg.of_zmod_eq
            simp
          rw [hg', mul_add, ZMod.stdAddChar.map_add_eq_mul]
          ring
    _ = dftMod r f b * dftMod r g b := by
          rw [dftMod_apply, dftMod_apply, Finset.sum_mul_sum]

/-- The `n`-fold Cauchy convolution of functions `fs : Fin n → ℤ → ℂ` modulo `r`. -/
def finCauchyConvMod (r : ℕ) [NeZero r] {n : ℕ} (fs : Fin n → ℤ → ℂ) (b : ℤ) : ℂ :=
  ∑ x : Fin n → ZMod r,
    if (∑ i, x i) = (b : ZMod r) then ∏ i, fs i ((x i).val : ℤ) else 0

/-- Unfolded functional form of `finCauchyConvMod`. -/
theorem finCauchyConvMod_def (r : ℕ) [NeZero r] {n : ℕ} (fs : Fin n → ℤ → ℂ) :
    finCauchyConvMod r fs = fun (b : ℤ) ↦
      ∑ x : Fin n → ZMod r,
        if (∑ i, x i) = (b : ZMod r) then ∏ i, fs i ((x i).val : ℤ) else 0 := by
  rfl

/-- Pointwise evaluation of `finCauchyConvMod`. -/
theorem finCauchyConvMod_apply (r : ℕ) [NeZero r] {n : ℕ} (fs : Fin n → ℤ → ℂ) (b : ℤ) :
    finCauchyConvMod r fs b =
      ∑ x : Fin n → ZMod r,
        if (∑ i, x i) = (b : ZMod r) then ∏ i, fs i ((x i).val : ℤ) else 0 := by
  rfl

/-- `finCauchyConvMod r fs` is `r`-periodic. -/
theorem finCauchyConvMod_isPeriodicMod (r : ℕ) [NeZero r] {n : ℕ} (fs : Fin n → ℤ → ℂ) :
    IsPeriodicMod r (finCauchyConvMod r fs) := by
  intro a
  simp only [finCauchyConvMod_apply, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

/-- For two functions with `g` `r`-periodic, `finCauchyConvMod` agrees with `cauchyConvMod`. -/
theorem finCauchyConvMod_two (r : ℕ) [NeZero r] {f g : ℤ → ℂ} (hg : IsPeriodicMod r g) (b : ℤ) :
    finCauchyConvMod r ![f, g] b = cauchyConvMod r f g b := by
  rw [finCauchyConvMod_apply, cauchyConvMod_eq_sum_zmod]
  let e : ZMod r × ZMod r ≃ (Fin 2 → ZMod r) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        funext i
        fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ if p.1 + p.2 = (b : ZMod r) then
      f (p.1.val : ℤ) * g (p.2.val : ℤ) else 0)
    (fun x ↦ if (∑ i, x i) = (b : ZMod r) then ∏ i, ![f, g] i ((x i).val : ℤ) else 0)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single ((b : ZMod r) - x)]
    · rw [add_sub_cancel, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      congr 1
      apply hg.of_zmod_eq
      simp
    · intro y _ hy
      exact ite_eq_right_iff.mpr fun heq ↦ absurd (eq_sub_of_add_eq' heq) hy
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro p
    change (if p.1 + p.2 = (b : ZMod r) then f (p.1.val : ℤ) * g (p.2.val : ℤ) else 0) =
      if (∑ i, (![p.1, p.2] : Fin 2 → ZMod r) i) = (b : ZMod r) then
        ∏ i, ![f, g] i (((![p.1, p.2] : Fin 2 → ZMod r) i).val : ℤ)
      else 0
    simp [Fin.sum_univ_two, Fin.prod_univ_two]

private lemma addChar_map_sum {ι G R : Type*} [AddCommMonoid G] [CommMonoid R]
    (ψ : AddChar G R) (s : Finset ι) (f : ι → G) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ψ.map_zero_eq_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ψ.map_add_eq_mul, ih]

/-- The DFT of the `n`-fold Cauchy convolution equals the pointwise product of the DFTs. -/
theorem dftMod_finCauchyConvMod (r : ℕ) [NeZero r] {n : ℕ} (fs : Fin n → ℤ → ℂ) (b : ℤ) :
    dftMod r (finCauchyConvMod r fs) b = ∏ i, dftMod r (fs i) b := by
  simp only [dftMod_apply, finCauchyConvMod_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hcollapse : ∀ x : Fin n → ZMod r,
      (∑ j : ZMod r,
        (if (∑ i, x i) = ((j.val : ℤ) : ZMod r) then ∏ i, fs i ((x i).val : ℤ) else 0) *
          ZMod.stdAddChar (-(b : ZMod r) * j)) =
      ∏ i, (fs i ((x i).val : ℤ) * ZMod.stdAddChar (-(b : ZMod r) * x i)) := by
    intro x
    rw [Finset.sum_eq_single (∑ i, x i)]
    · simp only [Int.cast_natCast, ZMod.natCast_zmod_val, ↓reduceIte, Finset.mul_sum,
        addChar_map_sum, Finset.prod_mul_distrib]
    · intro j _ hj
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hj), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp_rw [hcollapse]
  exact (Fintype.prod_sum (fun i y ↦ fs i (y.val : ℤ) * ZMod.stdAddChar (-(b : ZMod r) * y))).symm

/-! ### Elementary Properties of GCD and LCM -/

/-- Multiplicativity of `Nat.gcd` in a product of coprime integers. -/
theorem gcd_mul_of_coprime {m m₁ m₂ : ℕ} (h : m₁.Coprime m₂) :
    Nat.gcd (m₁ * m₂) m = Nat.gcd m₁ m * Nat.gcd m₂ m := by
  rw [Nat.gcd_comm, Nat.Coprime.gcd_mul m h, Nat.gcd_comm m m₁, Nat.gcd_comm m m₂]

/-- Product identity for `Nat.lcm` of a coprime product with another integer. -/
theorem lcm_mul_of_coprime_mul {m m₁ m₂ : ℕ} (h : m₁.Coprime m₂) :
    Nat.lcm (m₁ * m₂) m * m = Nat.lcm m₁ m * Nat.lcm m₂ m := by
  by_cases hm : m = 0
  · simp [hm]
  · have hg_pos : 0 < Nat.gcd (m₁ * m₂) m := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hm)
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc
      Nat.gcd (m₁ * m₂) m * (Nat.lcm (m₁ * m₂) m * m)
          = (Nat.gcd (m₁ * m₂) m * Nat.lcm (m₁ * m₂) m) * m := by ring
      _ = (m₁ * m₂ * m) * m := by rw [Nat.gcd_mul_lcm]
      _ = (m₁ * m) * (m₂ * m) := by ring
      _ = (Nat.gcd m₁ m * Nat.lcm m₁ m) * (Nat.gcd m₂ m * Nat.lcm m₂ m) := by
            rw [Nat.gcd_mul_lcm, Nat.gcd_mul_lcm]
      _ = (Nat.gcd m₁ m * Nat.gcd m₂ m) * (Nat.lcm m₁ m * Nat.lcm m₂ m) := by ring
      _ = Nat.gcd (m₁ * m₂) m * (Nat.lcm m₁ m * Nat.lcm m₂ m) := by
            rw [gcd_mul_of_coprime h]

/-- Divisibility `m ∣ lcm(m₁, m) * lcm(m₂, m)` when `m₁` and `m₂` are coprime. -/
theorem dvd_lcm_mul_lcm_of_coprime {m m₁ m₂ : ℕ} (h : m₁.Coprime m₂) :
    m ∣ Nat.lcm m₁ m * Nat.lcm m₂ m :=
  ⟨Nat.lcm (m₁ * m₂) m, by rw [← lcm_mul_of_coprime_mul h, mul_comm]⟩

/-- Quotient identity for `Nat.lcm` of a coprime product with a positive integer `m`. -/
theorem lcm_mul_of_coprime {m m₁ m₂ : ℕ} (hm : 0 < m) (h : m₁.Coprime m₂) :
    Nat.lcm (m₁ * m₂) m = Nat.lcm m₁ m * Nat.lcm m₂ m / m := by
  rw [← lcm_mul_of_coprime_mul h, Nat.mul_div_cancel _ hm]

/-- For divisors `d₁, d₂` of a positive integer `m`, `lcm(m / d₁, m / d₂) = m / gcd(d₁, d₂)`. -/
theorem lcm_div_eq_div_gcd {m d₁ d₂ : ℕ} (hm : 0 < m) (h₁ : d₁ ∣ m) (h₂ : d₂ ∣ m) :
    Nat.lcm (m / d₁) (m / d₂) = m / Nat.gcd d₁ d₂ := by
  set g := Nat.gcd d₁ d₂
  have hg_dvd : g ∣ m := dvd_trans (Nat.gcd_dvd_left d₁ d₂) h₁
  have hdiv_dvd : ∀ {a b : ℕ}, a ∣ b → b ∣ m → m / b ∣ m / a := by
    intro a b hab hbm
    rcases hab with ⟨k, rfl⟩
    rcases hbm with ⟨q, hq⟩
    have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right a k) ⟨q, hq⟩) hm
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_left k a) ⟨q, hq⟩) hm
    refine ⟨k, ?_⟩
    have h1 : m / (a * k) = q := by
      rw [hq, Nat.mul_div_cancel_left q (Nat.mul_pos ha_pos hk_pos)]
    have h2 : m / a = k * q := by
      rw [hq, mul_assoc, Nat.mul_div_cancel_left (k * q) ha_pos]
    rw [h1, h2, mul_comm]
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (hdiv_dvd (Nat.gcd_dvd_left d₁ d₂) h₁)
      (hdiv_dvd (Nat.gcd_dvd_right d₁ d₂) h₂)
  · set L := Nat.lcm (m / d₁) (m / d₂)
    have hL_dvd : L ∣ m := Nat.lcm_dvd (Nat.div_dvd_of_dvd h₁) (Nat.div_dvd_of_dvd h₂)
    have hqL_dvd_d₁ : m / L ∣ d₁ := by
      have := hdiv_dvd (Nat.dvd_lcm_left (m / d₁) (m / d₂)) hL_dvd
      rwa [Nat.div_div_self h₁ (Nat.ne_of_gt hm)] at this
    have hqL_dvd_d₂ : m / L ∣ d₂ := by
      have := hdiv_dvd (Nat.dvd_lcm_right (m / d₁) (m / d₂)) hL_dvd
      rwa [Nat.div_div_self h₂ (Nat.ne_of_gt hm)] at this
    have hqL_dvd_g : m / L ∣ g := Nat.dvd_gcd hqL_dvd_d₁ hqL_dvd_d₂
    have := hdiv_dvd hqL_dvd_g hg_dvd
    rwa [Nat.div_div_self hL_dvd (Nat.ne_of_gt hm)] at this

private theorem finset_lcm_div_gcd {ι : Type*} (s : Finset ι) {m : ℕ}
    (hm : 0 < m) (a : ι → ℕ) :
    s.lcm (fun i ↦ m / Nat.gcd (a i) m) = m / Nat.gcd (s.gcd a) m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Nat.div_self hm]
  | insert x s hx ih =>
    rw [Finset.lcm_insert, Finset.gcd_insert, ih]
    change Nat.lcm (m / Nat.gcd (a x) m) (m / Nat.gcd (s.gcd a) m) =
      m / Nat.gcd (Nat.gcd (a x) (s.gcd a)) m
    rw [lcm_div_eq_div_gcd hm (Nat.gcd_dvd_right (a x) m) (Nat.gcd_dvd_right (s.gcd a) m)]
    congr 1
    rw [Nat.gcd_assoc, Nat.gcd_comm m (Nat.gcd (s.gcd a) m), Nat.gcd_assoc, Nat.gcd_self,
      Nat.gcd_assoc]

/-- LCM of `m / gcd(a i, m)` equals `m / gcd(a₁, ..., aₙ, m)` for natural numbers `a i`. -/
theorem lcm_div_gcd_eq_div_gcd_nat {n m : ℕ} (hm : 0 < m) (a : Fin n → ℕ) :
    Finset.univ.lcm (fun i ↦ m / Nat.gcd (a i) m) =
      m / Nat.gcd (Finset.univ.gcd a) m :=
  finset_lcm_div_gcd Finset.univ hm a

/-- LCM of `m / gcd(a i, m)` equals `m / gcd(a₁, ..., aₙ, m)` for integers `a i`. -/
theorem lcm_div_gcd_eq_div_gcd {n m : ℕ} (hm : 0 < m) (a : Fin n → ℤ) :
    Finset.univ.lcm (fun i ↦ m / Int.gcd (a i) m) =
      m / Nat.gcd (Finset.univ.gcd (fun i ↦ (a i).natAbs)) m :=
  lcm_div_gcd_eq_div_gcd_nat hm (fun i ↦ (a i).natAbs)

private lemma lcm_mul_mul_of_coprime {M₁ M₂ A₁ A₂ B₁ B₂ : ℕ} (hM : M₁.Coprime M₂)
    (hA₁ : A₁ ∣ M₁) (hB₁ : B₁ ∣ M₁) (hA₂ : A₂ ∣ M₂) (hB₂ : B₂ ∣ M₂) :
    Nat.lcm (A₁ * A₂) (B₁ * B₂) = Nat.lcm A₁ B₁ * Nat.lcm A₂ B₂ := by
  have hAA : A₁.Coprime A₂ := hM.coprime_dvd_left hA₁ |>.coprime_dvd_right hA₂
  have hBB : B₁.Coprime B₂ := hM.coprime_dvd_left hB₁ |>.coprime_dvd_right hB₂
  have hAB : A₁.Coprime B₂ := hM.coprime_dvd_left hA₁ |>.coprime_dvd_right hB₂
  have hBA : A₂.Coprime B₁ := hM.symm.coprime_dvd_left hA₂ |>.coprime_dvd_right hB₁
  have hgcd : Nat.gcd (A₁ * A₂) (B₁ * B₂) = Nat.gcd A₁ B₁ * Nat.gcd A₂ B₂ := by
    rw [gcd_mul_of_coprime hAA, Nat.gcd_comm A₁, gcd_mul_of_coprime hBB,
      Nat.gcd_comm B₁ A₁, Nat.gcd_comm B₂ A₁, hAB.gcd_eq_one, mul_one,
      Nat.gcd_comm A₂, gcd_mul_of_coprime hBB, Nat.gcd_comm B₁ A₂, hBA.gcd_eq_one,
      one_mul, Nat.gcd_comm B₂ A₂]
  by_cases h0 : Nat.gcd (A₁ * A₂) (B₁ * B₂) = 0
  · have h1 : A₁ * A₂ = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
    have h2 : B₁ * B₂ = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
    rcases mul_eq_zero.mp h1 with rfl | rfl <;>
      rcases mul_eq_zero.mp h2 with rfl | rfl <;> simp
  · have hg_pos : 0 < Nat.gcd (A₁ * A₂) (B₁ * B₂) := Nat.pos_of_ne_zero h0
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc
      Nat.gcd (A₁ * A₂) (B₁ * B₂) * Nat.lcm (A₁ * A₂) (B₁ * B₂)
          = (A₁ * A₂) * (B₁ * B₂) := Nat.gcd_mul_lcm _ _
      _ = (A₁ * B₁) * (A₂ * B₂) := by ring
      _ = (Nat.gcd A₁ B₁ * Nat.lcm A₁ B₁) * (Nat.gcd A₂ B₂ * Nat.lcm A₂ B₂) := by
            rw [Nat.gcd_mul_lcm, Nat.gcd_mul_lcm]
      _ = (Nat.gcd A₁ B₁ * Nat.gcd A₂ B₂) * (Nat.lcm A₁ B₁ * Nat.lcm A₂ B₂) := by ring
      _ = Nat.gcd (A₁ * A₂) (B₁ * B₂) * (Nat.lcm A₁ B₁ * Nat.lcm A₂ B₂) := by rw [hgcd]

private lemma lcm_prod_prod_of_pairwise_coprime {ι : Type*} (s : Finset ι)
    {m x y : ι → ℕ} (hcop : Pairwise (fun i₁ i₂ ↦ (m i₁).Coprime (m i₂)))
    (hx : ∀ i ∈ s, x i ∣ m i) (hy : ∀ i ∈ s, y i ∣ m i) :
    Nat.lcm (∏ i ∈ s, x i) (∏ i ∈ s, y i) = ∏ i ∈ s, Nat.lcm (x i) (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop_prod : (m a).Coprime (∏ i ∈ s, m i) :=
      Nat.Coprime.prod_right fun i hi ↦ hcop (fun h ↦ ha (h ▸ hi))
    have hxs : (∏ i ∈ s, x i) ∣ (∏ i ∈ s, m i) :=
      Finset.prod_dvd_prod_of_dvd x m (fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))
    have hys : (∏ i ∈ s, y i) ∣ (∏ i ∈ s, m i) :=
      Finset.prod_dvd_prod_of_dvd y m (fun i hi ↦ hy i (Finset.mem_insert_of_mem hi))
    rw [lcm_mul_mul_of_coprime hcop_prod (hx a (Finset.mem_insert_self a s))
      (hy a (Finset.mem_insert_self a s)) hxs hys,
      ih (fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hy i (Finset.mem_insert_of_mem hi))]

private lemma finset_lcm_prod_of_pairwise_coprime {κ ι : Type*}
    (s : Finset κ) (t : Finset ι) {m : κ → ℕ} {f : κ → ι → ℕ}
    (hcop : Pairwise (fun i₁ i₂ ↦ (m i₁).Coprime (m i₂)))
    (hf : ∀ i ∈ s, ∀ j ∈ t, f i j ∣ m i) :
    t.lcm (fun j ↦ ∏ i ∈ s, f i j) = ∏ i ∈ s, t.lcm (fun j ↦ f i j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.lcm_insert]
    have hstep :
        Nat.lcm (∏ i ∈ s, f i j) (t.lcm (fun j' ↦ ∏ i ∈ s, f i j')) =
          ∏ i ∈ s, Nat.lcm (f i j) (t.lcm (fun j' ↦ f i j')) := by
      rw [ih (fun i hi j' hj' ↦ hf i hi j' (Finset.mem_insert_of_mem hj'))]
      exact lcm_prod_prod_of_pairwise_coprime s hcop
        (fun i hi ↦ hf i hi j (Finset.mem_insert_self j t))
        (fun i hi ↦ Finset.lcm_dvd fun j' hj' ↦ hf i hi j' (Finset.mem_insert_of_mem hj'))
    change Nat.lcm (∏ i ∈ s, f i j) (t.lcm (fun j' ↦ ∏ i ∈ s, f i j')) =
      ∏ i ∈ s, (insert j t).lcm (fun j' ↦ f i j')
    rw [hstep]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.lcm_insert]
    rfl

private lemma prod_div_prod {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (h : ∀ i ∈ s, b i ∣ a i) :
    (∏ i ∈ s, a i) / (∏ i ∈ s, b i) = ∏ i ∈ s, (a i / b i) := by
  by_cases hb : ∀ i ∈ s, b i ≠ 0
  · have hprod_pos : 0 < ∏ i ∈ s, b i :=
      Finset.prod_pos fun i hi ↦ Nat.pos_of_ne_zero (hb i hi)
    apply Nat.eq_of_mul_eq_mul_right hprod_pos
    rw [Nat.div_mul_cancel (Finset.prod_dvd_prod_of_dvd b a h), ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi ↦ (Nat.div_mul_cancel (h i hi)).symm
  · push Not at hb
    rcases hb with ⟨i₀, hi₀, hb₀⟩
    have ha₀ : a i₀ = 0 := by
      have := h i₀ hi₀
      rw [hb₀] at this
      exact zero_dvd_iff.mp this
    rw [Finset.prod_eq_zero hi₀ hb₀, Nat.div_zero,
      Finset.prod_eq_zero hi₀ (by simp [ha₀, hb₀])]

/-- LCM of quotients `M / D j` for pairwise coprime moduli `m : Fin k → ℕ` and integer matrix
`a : Fin k → Fin n → ℤ`. -/
theorem lcm_prod_div_prod_gcd {k n : ℕ} (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (hcop : Pairwise (fun i₁ i₂ ↦ (m i₁).Coprime (m i₂))) (a : Fin k → Fin n → ℤ) :
    Finset.univ.lcm (fun j ↦ (∏ i, m i) / (∏ i, Int.gcd (a i j) (m i))) =
      (∏ i, m i) / ∏ i, Nat.gcd (Finset.univ.gcd (fun j ↦ (a i j).natAbs)) (m i) := by
  have hdvd : ∀ i j, Int.gcd (a i j) (m i) ∣ m i :=
    fun i j ↦ Int.ofNat_dvd.mp (Int.gcd_dvd_right (a i j) (m i))
  have hquot_lhs : ∀ j : Fin n,
      (∏ i, m i) / (∏ i, Int.gcd (a i j) (m i)) = ∏ i, (m i / Int.gcd (a i j) (m i)) :=
    fun j ↦ prod_div_prod Finset.univ m (fun i ↦ Int.gcd (a i j) (m i)) (fun i _ ↦ hdvd i j)
  have hquot_rhs :
      (∏ i, m i) / ∏ i, Nat.gcd (Finset.univ.gcd (fun j ↦ (a i j).natAbs)) (m i) =
      ∏ i, (m i / Nat.gcd (Finset.univ.gcd (fun j ↦ (a i j).natAbs)) (m i)) :=
    prod_div_prod Finset.univ m
      (fun i ↦ Nat.gcd (Finset.univ.gcd (fun j ↦ (a i j).natAbs)) (m i))
      (fun i _ ↦ Nat.gcd_dvd_right _ (m i))
  simp_rw [hquot_lhs]
  rw [hquot_rhs, finset_lcm_prod_of_pairwise_coprime Finset.univ Finset.univ hcop
    (fun i _ j _ ↦ Nat.div_dvd_of_dvd (hdvd i j))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact lcm_div_gcd_eq_div_gcd (hm i) (a i)

end Papers.arxiv_2403_01914
