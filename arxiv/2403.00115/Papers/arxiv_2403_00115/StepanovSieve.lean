module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stepanov Polynomial Method over `𝔽_p` and Turán Second-Moment Sieve

Supporting arithmetic machinery for Section 4.2 of *PosSLP and Sum of Squares* (`arXiv:2403.00115`):

- `stepanov_card_nonSquare_ge`: Stepanov polynomial method over `𝔽_p`, showing that for every
  prime `p > 500 k^2` and squarefree polynomial `h ∈ 𝔽_p[X]` of degree `k ≥ 1`, at least `p / 16`
  elements `a ∈ 𝔽_p` have `h(a)` non-square.
- `turan_sieve_card_le`: Turán second-moment sieve upper-bounding integers in `[1, B]` avoiding
  forbidden residue classes of density `≥ 1 / 16` modulo primes `p ∈ S` with `p ≤ Q`.
-/

public section

namespace Papers.arxiv_2403_00115

open Polynomial

/-! ### Section 2: Stepanov's Polynomial Method over `𝔽_p` -/

section Stepanov

private theorem derivative_X_sub_C_pow_mul {R : Type*} [CommRing R] (a : R) (n : ℕ) (G : R[X]) :
    derivative ((X - C a) ^ (n + 1) * G) =
      (X - C a) ^ n * (C ((n + 1 : ℕ) : R) * G + (X - C a) * derivative G) := by
  rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one, pow_succ, Nat.add_sub_cancel]
  simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
  ring

private theorem iterate_derivative_X_sub_C_pow_mul_eval {R : Type*} [CommRing R] (a : R) :
    ∀ (n : ℕ) (G : R[X]),
      (derivative^[n] ((X - C a) ^ n * G)).eval a = (n.factorial : R) * G.eval a := by
  intro n
  induction n with
  | zero => intro G; simp
  | succ n ih =>
    intro G
    rw [Function.iterate_succ_apply, derivative_X_sub_C_pow_mul, ih]
    simp [Nat.factorial_succ]
    ring

private theorem pow_X_sub_C_dvd_of_iterate_derivative_eval_zero {p : ℕ} [Fact p.Prime]
    {f : (ZMod p)[X]} {a : ZMod p} :
    ∀ {M : ℕ}, M ≤ p → (∀ r < M, (derivative^[r] f).eval a = 0) → (X - C a) ^ M ∣ f := by
  intro M
  induction M with
  | zero => intro _ _; simp
  | succ M ih =>
    intro hMp hvan
    have hdvdM : (X - C a) ^ M ∣ f := ih (by omega) fun r hr => hvan r (by omega)
    obtain ⟨G, rfl⟩ := hdvdM
    have hM := hvan M (Nat.lt_succ_self M)
    rw [iterate_derivative_X_sub_C_pow_mul_eval] at hM
    have hfac_ne : (M.factorial : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      have hp_prime : Nat.Prime p := Fact.out
      suffices ∀ n, n < p → ¬ p ∣ n.factorial from this M (by omega)
      intro n
      induction n with
      | zero => intro _; exact hp_prime.not_dvd_one
      | succ n ihn =>
        intro hn hd
        rw [Nat.factorial_succ] at hd
        rcases hp_prime.dvd_mul.mp hd with h1 | h2
        · exact absurd (Nat.le_of_dvd (Nat.succ_pos _) h1) (by omega)
        · exact ihn (by omega) h2
    have hGa : G.eval a = 0 := (mul_eq_zero.mp hM).resolve_left hfac_ne
    obtain ⟨H, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hGa
    refine ⟨H, ?_⟩
    rw [pow_succ, mul_assoc]

private theorem isCoprime_X_sub_C_of_ne {K : Type*} [Field K] {a b : K} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  refine ⟨C (b - a)⁻¹, C (a - b)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h1 : (b - a)⁻¹ + (a - b)⁻¹ = 0 := by
    rw [show a - b = -(b - a) by ring, inv_neg, add_neg_cancel]
  have h2 : -(b - a)⁻¹ * a - (a - b)⁻¹ * b = 1 := by
    rw [show a - b = -(b - a) by ring, inv_neg]
    field_simp [hba]
    ring
  calc C (b - a)⁻¹ * (X - C a) + C (a - b)⁻¹ * (X - C b)
      = C ((b - a)⁻¹ + (a - b)⁻¹) * X + C (-(b - a)⁻¹ * a - (a - b)⁻¹ * b) := by
        simp only [map_add, map_sub, map_mul, map_neg]; ring
    _ = 1 := by rw [h1, h2, map_zero, zero_mul, zero_add, map_one]

private theorem prod_pow_X_sub_C_dvd {K : Type*} [Field K] (S : Finset K) (M : ℕ) {f : K[X]}
    (hf : ∀ a ∈ S, (X - C a) ^ M ∣ f) : (∏ a ∈ S, (X - C a) ^ M) ∣ f := by
  refine Finset.prod_dvd_of_coprime ?_ hf
  intro a _ b _ hab
  exact (isCoprime_X_sub_C_of_ne hab).pow

private theorem derivative_X_pow_p_mul {p : ℕ} [Fact p.Prime] (j : ℕ) :
    derivative ((X : (ZMod p)[X]) ^ (p * j)) = 0 := by
  rw [derivative_X_pow]
  have hp0 : ((p * j : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [hp0, map_zero, zero_mul]

/-- Stepanov linear derivative operator `A ↦ h * A' - r * h' * A` (iterated `r` times). -/
private noncomputable def stepOpA {p : ℕ} (h : (ZMod p)[X]) : ℕ → (ZMod p)[X] →ₗ[ZMod p] (ZMod p)[X]
  | 0 => LinearMap.id
  | r + 1 =>
    let prev := stepOpA h r
    { toFun := fun A => h * derivative (prev A) - C (r : ZMod p) * derivative h * prev A
      map_add' := fun x y => by simp only [map_add]; ring
      map_smul' := fun c x => by
        rw [LinearMap.map_smul, LinearMap.map_smul]
        simp only [smul_eq_C_mul, RingHom.id_apply]
        ring }

/-- Stepanov linear derivative operator `B ↦ h * B' + (m - r) * h' * B` (iterated `r` times). -/
private noncomputable def stepOpB {p : ℕ} (h : (ZMod p)[X]) (m : ℕ) :
    ℕ → (ZMod p)[X] →ₗ[ZMod p] (ZMod p)[X]
  | 0 => LinearMap.id
  | r + 1 =>
    let prev := stepOpB h m r
    { toFun := fun B =>
        h * derivative (prev B) + C ((m : ZMod p) - (r : ZMod p)) * derivative h * prev B
      map_add' := fun x y => by simp only [map_add]; ring
      map_smul' := fun c x => by
        rw [LinearMap.map_smul, LinearMap.map_smul]
        simp only [smul_eq_C_mul, RingHom.id_apply]
        ring }

private theorem natDegree_stepOpA_le {p : ℕ} (h : (ZMod p)[X]) :
    ∀ (r D : ℕ) (A : (ZMod p)[X]), A.natDegree ≤ D →
      (stepOpA h r A).natDegree ≤ D + r * h.natDegree := by
  intro r
  induction r with
  | zero => intro D A hA; simpa [stepOpA] using hA
  | succ r ih =>
    intro D A hA
    have hprev := ih D A hA
    have hmul_eq : (r + 1) * h.natDegree = r * h.natDegree + h.natDegree := by ring
    change (h * derivative (stepOpA h r A) -
      C (r : ZMod p) * derivative h * stepOpA h r A).natDegree ≤ D + (r + 1) * h.natDegree
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have h1 := natDegree_mul_le (p := h) (q := derivative (stepOpA h r A))
      have h2 := natDegree_derivative_le (stepOpA h r A)
      omega
    · have h1 := natDegree_mul_le (p := C (r : ZMod p) * derivative h) (q := stepOpA h r A)
      have h2 := natDegree_C_mul_le (r : ZMod p) (derivative h)
      have h3 := natDegree_derivative_le h
      omega

private theorem natDegree_stepOpB_le {p : ℕ} (h : (ZMod p)[X]) (m : ℕ) :
    ∀ (r D : ℕ) (B : (ZMod p)[X]), B.natDegree ≤ D →
      (stepOpB h m r B).natDegree ≤ D + r * h.natDegree := by
  intro r
  induction r with
  | zero => intro D B hB; simpa [stepOpB] using hB
  | succ r ih =>
    intro D B hB
    have hprev := ih D B hB
    have hmul_eq : (r + 1) * h.natDegree = r * h.natDegree + h.natDegree := by ring
    change (h * derivative (stepOpB h m r B) +
      C ((m : ZMod p) - (r : ZMod p)) * derivative h * stepOpB h m r B).natDegree ≤
      D + (r + 1) * h.natDegree
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have h1 := natDegree_mul_le (p := h) (q := derivative (stepOpB h m r B))
      have h2 := natDegree_derivative_le (stepOpB h m r B)
      omega
    · have h1 := natDegree_mul_le (p := C ((m : ZMod p) - (r : ZMod p)) * derivative h)
        (q := stepOpB h m r B)
      have h2 := natDegree_C_mul_le ((m : ZMod p) - (r : ZMod p)) (derivative h)
      have h3 := natDegree_derivative_le h
      omega

private theorem stepOp_iterate_derivative {p : ℕ} [Fact p.Prime] (h : (ZMod p)[X])
    {m : ℕ} (hm : 1 ≤ m) (J : ℕ) (A B : Fin J → (ZMod p)[X]) :
    ∀ r : ℕ,
      h ^ r * derivative^[r] (∑ j : Fin J, (A j + B j * h ^ m) * X ^ (p * j.1)) =
        ∑ j : Fin J, (stepOpA h r (A j) + stepOpB h m r (B j) * h ^ m) * X ^ (p * j.1) := by
  intro r
  induction r with
  | zero => simp [stepOpA, stepOpB]
  | succ r ih =>
    set Φ := ∑ j : Fin J, (A j + B j * h ^ m) * X ^ (p * j.1)
    have hstep_lhs : h ^ (r + 1) * derivative^[r + 1] Φ =
        h * derivative (h ^ r * derivative^[r] Φ) -
          C (r : ZMod p) * derivative h * (h ^ r * derivative^[r] Φ) := by
      rw [Function.iterate_succ_apply', derivative_mul, derivative_pow]
      cases r with
      | zero => simp
      | succ r' =>
        simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_natCast,
          map_one]
        ring
    rw [hstep_lhs, ih, map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [derivative_mul, derivative_X_pow_p_mul j.1, mul_zero, add_zero, derivative_add,
      derivative_mul, derivative_pow]
    have hpow_m : h * (h ^ (m - 1) * derivative h) = derivative h * h ^ m := by
      calc h * (h ^ (m - 1) * derivative h)
          = (h * h ^ (m - 1)) * derivative h := by ring
        _ = h ^ m * derivative h := by rw [← pow_succ', Nat.sub_add_cancel hm]
        _ = derivative h * h ^ m := mul_comm _ _
    change h * ((derivative (stepOpA h r (A j)) +
        (derivative (stepOpB h m r (B j)) * h ^ m +
          stepOpB h m r (B j) * (C (m : ZMod p) * h ^ (m - 1) * derivative h))) * X ^ (p * j.1)) -
      C (r : ZMod p) * derivative h *
        ((stepOpA h r (A j) + stepOpB h m r (B j) * h ^ m) * X ^ (p * j.1)) =
      ((h * derivative (stepOpA h r (A j)) - C (r : ZMod p) * derivative h * stepOpA h r (A j)) +
        (h * derivative (stepOpB h m r (B j)) +
          C ((m : ZMod p) - (r : ZMod p)) * derivative h * stepOpB h m r (B j)) * h ^ m) *
        X ^ (p * j.1)
    have hhm : h * (stepOpB h m r (B j) * (C (m : ZMod p) * h ^ (m - 1) * derivative h)) =
        C (m : ZMod p) * derivative h * stepOpB h m r (B j) * h ^ m := by
      calc h * (stepOpB h m r (B j) * (C (m : ZMod p) * h ^ (m - 1) * derivative h))
          = C (m : ZMod p) * stepOpB h m r (B j) * (h * (h ^ (m - 1) * derivative h)) := by ring
        _ = C (m : ZMod p) * stepOpB h m r (B j) * (derivative h * h ^ m) := by rw [hpow_m]
        _ = C (m : ZMod p) * derivative h * stepOpB h m r (B j) * h ^ m := by ring
    have hsub : C ((m : ZMod p) - (r : ZMod p)) = C (m : ZMod p) - C (r : ZMod p) := map_sub _ _ _
    rw [hsub]
    linear_combination hhm * X ^ (p * j.1)

/-- Coefficient extraction for `∑ j < J, C_j(X) * X^(p*j)` when every `deg(C_j) < p`. -/
private theorem coeff_sum_mul_X_pow_p_eq_zero {p : ℕ} (_hp : 0 < p) {J : ℕ}
    (C_ : Fin J → (ZMod p)[X]) (hdeg : ∀ j, C_ j = 0 ∨ (C_ j).natDegree < p)
    (hsum : ∑ j : Fin J, C_ j * X ^ (p * j.1) = 0) : ∀ j : Fin J, C_ j = 0 := by
  intro j₀
  ext t
  rw [Polynomial.coeff_zero]
  by_cases ht : t < p
  · have hc := congrArg (fun q : (ZMod p)[X] => q.coeff (p * j₀.1 + t)) hsum
    rw [← Polynomial.lcoeff_apply, map_sum, Polynomial.coeff_zero] at hc
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_mul_X_pow'] at hc
    rw [Finset.sum_eq_single j₀] at hc
    · have hle : p * j₀.1 ≤ p * j₀.1 + t := Nat.le_add_right _ _
      simpa [hle] using hc
    · intro j _ hne
      split_ifs with hle
      · rcases hdeg j with h0 | hlt
        · simp [h0]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hne_val : j.1 ≠ j₀.1 := fun h => hne (Fin.ext h)
          have hltj : j.1 < j₀.1 := by
            by_contra hge
            have h1 : j₀.1 + 1 ≤ j.1 := by omega
            have h2 : p * j₀.1 + p ≤ p * j.1 := by nlinarith
            omega
          have : p * j.1 + p ≤ p * j₀.1 := by nlinarith
          omega
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · rcases hdeg j₀ with h0 | hlt
    · simp [h0]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Non-vanishing of `2 h (A' B - A B') + h' A B` for nonzero polynomials `A, B` of degree `< I`
when `h` is squarefree of positive degree `k` and `2 I + 1 < p`. -/
private theorem stepanov_wronskian_ne_zero {p : ℕ} [Fact p.Prime] {h A B : (ZMod p)[X]}
    (hh_deg : 1 ≤ h.natDegree) (hcop : IsCoprime h h.derivative)
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hAdeg : A.natDegree < (p - 1) / 2)
    (hBdeg : B.natDegree < (p - 1) / 2) :
    2 * h * (derivative A * B - A * derivative B) + derivative h * A * B ≠ 0 := by
  intro hzero
  have hh_nu : ¬ IsUnit h := by
    intro hu; have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  have hh0 : h ≠ 0 := by intro h0; subst h0; simp at hh_deg
  obtain ⟨q, hq_irr, hq_dvd_h⟩ := WfDvdMonoid.exists_irreducible_factor hh_nu hh0
  have hq_prime : Prime q := hq_irr.prime
  have hq_deg : 1 ≤ q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    have hq0 : q ≠ 0 := hq_irr.ne_zero
    have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : q.coeff 0 ≠ 0 := fun h => hq0 (by rw [hqC, h, map_zero])
    exact hq_irr.not_isUnit (by rw [hqC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  obtain ⟨h₀, hh_eq⟩ := hq_dvd_h
  have hq_ndvd_h' : ¬ q ∣ derivative h := by
    intro hqd
    have hu : IsUnit q := hcop.isUnit_of_dvd' ⟨h₀, hh_eq⟩ hqd
    exact hq_irr.not_isUnit hu
  have hh'_eq : derivative h = derivative q * h₀ + q * derivative h₀ := by
    rw [hh_eq, derivative_mul]
  have hq_ndvd_h0 : ¬ q ∣ h₀ := by
    intro hd
    apply hq_ndvd_h'
    rw [hh'_eq]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_right _ _)
  have hq_ndvd_q' : ¬ q ∣ derivative q := by
    intro hd
    apply hq_ndvd_h'
    rw [hh'_eq]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_right _ _)
  -- Extract exact `q`-adic valuations of `A` and `B`.
  have hex_val : ∀ F : (ZMod p)[X], F ≠ 0 →
      ∃ (e : ℕ) (F₀ : (ZMod p)[X]), F = q ^ e * F₀ ∧ ¬ q ∣ F₀ ∧ e ≤ F.natDegree := by
    intro F
    induction hn : F.natDegree using Nat.strong_induction_on generalizing F with
    | _ d ih =>
      intro hF0
      by_cases hd : q ∣ F
      · obtain ⟨F₁, rfl⟩ := hd
        have hF10 : F₁ ≠ 0 := right_ne_zero_of_mul hF0
        have hdeg_mul : (q * F₁).natDegree = q.natDegree + F₁.natDegree :=
          Polynomial.natDegree_mul hq_irr.ne_zero hF10
        obtain ⟨e, F₀, hF1eq, hnd, hele⟩ := ih F₁.natDegree (by omega) F₁ rfl hF10
        refine ⟨e + 1, F₀, ?_, hnd, by omega⟩
        rw [pow_succ', mul_assoc, ← hF1eq]
      · exact ⟨0, F, by simp, hd, Nat.zero_le _⟩
  obtain ⟨a, A₀, hAeq, hqA₀, hale⟩ := hex_val A hA0
  obtain ⟨b, B₀, hBeq, hqB₀, hble⟩ := hex_val B hB0
  have hqA' : q * derivative A =
      q ^ a * (C (a : ZMod p) * derivative q * A₀ + q * derivative A₀) := by
    rw [hAeq, derivative_mul, derivative_pow]
    cases a with
    | zero => simp
    | succ a' =>
      simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_natCast,
        map_one]
      ring
  have hqB' : q * derivative B =
      q ^ b * (C (b : ZMod p) * derivative q * B₀ + q * derivative B₀) := by
    rw [hBeq, derivative_mul, derivative_pow]
    cases b with
    | zero => simp
    | succ b' =>
      simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_natCast,
        map_one]
      ring
  have hfact : 2 * h * (derivative A * B - A * derivative B) + derivative h * A * B =
      q ^ (a + b) *
        (C ((2 * (a : ℤ) - 2 * (b : ℤ) + 1 : ℤ) : ZMod p) * derivative q * h₀ * A₀ * B₀ +
          q * (2 * h₀ * (derivative A₀ * B₀ - A₀ * derivative B₀) +
            derivative h₀ * A₀ * B₀)) := by
    have hcoeff_cast : C ((2 * (a : ℤ) - 2 * (b : ℤ) + 1 : ℤ) : ZMod p) =
        2 * C (a : ZMod p) - 2 * C (b : ZMod p) + 1 := by
      simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        Int.cast_one, map_add, map_sub, map_mul, map_ofNat, map_one]
    rw [hcoeff_cast]
    have h1 : h * (derivative A * B) = h₀ * (q * derivative A) * B := by rw [hh_eq]; ring
    have h2 : h * (A * derivative B) = h₀ * A * (q * derivative B) := by rw [hh_eq]; ring
    calc 2 * h * (derivative A * B - A * derivative B) + derivative h * A * B
        = 2 * (h * (derivative A * B)) - 2 * (h * (A * derivative B)) + derivative h * A * B := by
          ring
      _ = 2 * (h₀ * (q * derivative A) * B) - 2 * (h₀ * A * (q * derivative B)) +
            (derivative q * h₀ + q * derivative h₀) * A * B := by rw [h1, h2, hh'_eq]
      _ = q ^ (a + b) * ((2 * C (a : ZMod p) - 2 * C (b : ZMod p) + 1) *
            derivative q * h₀ * A₀ * B₀ +
            q * (2 * h₀ * (derivative A₀ * B₀ - A₀ * derivative B₀) +
              derivative h₀ * A₀ * B₀)) := by
          rw [hqA', hqB', hAeq, hBeq, pow_add]; ring
  rw [hfact] at hzero
  have hqpow_ne : q ^ (a + b) ≠ 0 := pow_ne_zero _ hq_irr.ne_zero
  have hinner : C ((2 * (a : ℤ) - 2 * (b : ℤ) + 1 : ℤ) : ZMod p) * derivative q * h₀ * A₀ * B₀ +
      q * (2 * h₀ * (derivative A₀ * B₀ - A₀ * derivative B₀) +
        derivative h₀ * A₀ * B₀) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hqpow_ne
  have hq_dvd_prod : q ∣ C ((2 * (a : ℤ) - 2 * (b : ℤ) + 1 : ℤ) : ZMod p) *
      derivative q * h₀ * A₀ * B₀ := by
    refine ⟨-(2 * h₀ * (derivative A₀ * B₀ - A₀ * derivative B₀) +
      derivative h₀ * A₀ * B₀), ?_⟩
    linear_combination hinner
  have hq_dvd_C : q ∣ C ((2 * (a : ℤ) - 2 * (b : ℤ) + 1 : ℤ) : ZMod p) := by
    rcases hq_prime.dvd_or_dvd hq_dvd_prod with h1 | hB'
    · rcases hq_prime.dvd_or_dvd h1 with h2 | hA'
      · rcases hq_prime.dvd_or_dvd h2 with h3 | hh0'
        · rcases hq_prime.dvd_or_dvd h3 with hC | hq'
          · exact hC
          · exact absurd hq' hq_ndvd_q'
        · exact absurd hh0' hq_ndvd_h0
      · exact absurd hA' hqA₀
    · exact absurd hB' hqB₀
  have hC0 : ((2 * (a : ℤ) - 2 * (b : ℤ) + 1 : ℤ) : ZMod p) = 0 := by
    by_contra hne
    have hu : IsUnit (C ((2 * (a : ℤ) - 2 * (b : ℤ) + 1 : ℤ) : ZMod p)) :=
      isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne)
    exact hq_irr.not_isUnit (isUnit_of_dvd_unit hq_dvd_C hu)
  have hdvd_p : (p : ℤ) ∣ 2 * (a : ℤ) - 2 * (b : ℤ) + 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hC0
  have hp_gt : (2 * (a : ℤ) - 2 * (b : ℤ) + 1).natAbs < p := by omega
  have hzero_int : 2 * (a : ℤ) - 2 * (b : ℤ) + 1 = 0 := by
    by_contra hne
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hdvd_p)
    simp at hle
    omega
  omega

private theorem stepanov_final_arith {p k m s0 sp sn : ℕ} (hk : 1 ≤ k) (hp : 500 * k ^ 2 < p)
    (hm : 2 * m + 1 = p) (hs0 : s0 ≤ k)
    (hsp : sp * (8 * k) ≤ (6 * k - 1) * p + (16 * k ^ 2 + 32 * k) + m * k)
    (hsum : p ≤ s0 + sp + sn) : p ≤ 16 * sn := by
  have h6k : (6 * k - 1) * p + p = 6 * k * p := by
    have : 6 * k - 1 + 1 = 6 * k := by omega
    calc (6 * k - 1) * p + p = (6 * k - 1 + 1) * p := by ring
      _ = 6 * k * p := by rw [this]
  have h1 : 2 * (8 * k * sp) ≤ 14 * k * p := by nlinarith
  have h2 : k * (8 * sp) ≤ k * (7 * p) := by nlinarith
  have h3 : 8 * sp ≤ 7 * p := Nat.le_of_mul_le_mul_left h2 (by omega)
  nlinarith

/-- **Stepanov's lower bound over `𝔽_p`**: if `p > 500 k^2` is prime and `h ∈ 𝔽_p[X]` is
squarefree of degree `k ≥ 1`, then at least `p / 16` elements `a ∈ 𝔽_p` have `h(a)` non-square. -/
theorem stepanov_card_nonSquare_ge {p : ℕ} [Fact p.Prime] {h : (ZMod p)[X]} {k : ℕ}
    (hk : 1 ≤ k) (hdeg : h.natDegree = k) (hcop : IsCoprime h h.derivative)
    (hp : 500 * k ^ 2 < p) :
    p ≤ 16 * (Finset.univ.filter fun a : ZMod p => ∀ y : ZMod p, h.eval a ≠ y * y).card := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp_gt2 : 2 < p := by nlinarith
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  let m : ℕ := (p - 1) / 2
  have hm_pos : 1 ≤ m := by omega
  have h2m : 2 * m + 1 = p := by omega
  -- Stepanov parameters: `M = 8 k`, `I = (2 k + 4) * M`, `J = 6 k`, `Deq = I + J + M * k`.
  let M : ℕ := 8 * k
  let I : ℕ := (2 * k + 4) * M
  let J : ℕ := 6 * k
  let Deq : ℕ := I + J + M * k
  have hI_val : I = 16 * k ^ 2 + 32 * k := by dsimp [I, M]; ring
  have h2I_lt_p : 2 * I + k < p := by nlinarith
  have hI_lt_m : I < m := by nlinarith
  have hM_le_p : M ≤ p := by dsimp only [M]; nlinarith
  have hdim_lt : M * Deq < 2 * I * J := by
    have h1 : M * Deq = 192 * k ^ 3 + 304 * k ^ 2 := by dsimp [M, Deq, I, J]; ring
    have h2 : 2 * I * J = 192 * k ^ 3 + 384 * k ^ 2 := by dsimp [M, I, J]; ring
    nlinarith
  -- Construct the linear map from coefficient tuples `(A, B)` to the polynomial constraints `R_r`.
  let V := (Fin J → Fin I → ZMod p) × (Fin J → Fin I → ZMod p)
  let W := Fin M → Fin Deq → ZMod p
  let mkPoly : (Fin I → ZMod p) →ₗ[ZMod p] (ZMod p)[X] :=
    { toFun := fun c => ∑ i : Fin I, C (c i) * X ^ i.1
      map_add' := fun x y => by simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun s x => by
        simp [Finset.mul_sum, Polynomial.smul_eq_C_mul, mul_assoc] }
  let L : V →ₗ[ZMod p] W :=
    { toFun := fun v r d =>
        (∑ j : Fin J, X ^ j.1 *
          (stepOpA h r.1 (mkPoly (v.1 j)) + stepOpB h m r.1 (mkPoly (v.2 j)))).coeff d.1
      map_add' := fun x y => by
        ext r d
        have hsum : ∑ j : Fin J, X ^ j.1 *
            (stepOpA h r.1 (mkPoly ((x + y).1 j)) + stepOpB h m r.1 (mkPoly ((x + y).2 j))) =
            (∑ j : Fin J, X ^ j.1 *
              (stepOpA h r.1 (mkPoly (x.1 j)) + stepOpB h m r.1 (mkPoly (x.2 j)))) +
            (∑ j : Fin J, X ^ j.1 *
              (stepOpA h r.1 (mkPoly (y.1 j)) + stepOpB h m r.1 (mkPoly (y.2 j)))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          change X ^ j.1 * (stepOpA h r.1 (mkPoly (x.1 j + y.1 j)) +
            stepOpB h m r.1 (mkPoly (x.2 j + y.2 j))) = _
          rw [map_add, map_add, map_add, map_add]
          ring
        rw [hsum, Polynomial.coeff_add]
        rfl
      map_smul' := fun s x => by
        ext r d
        have hrew : ∑ j : Fin J, X ^ j.1 *
            (stepOpA h r.1 (mkPoly ((s • x).1 j)) + stepOpB h m r.1 (mkPoly ((s • x).2 j))) =
            s • ∑ j : Fin J, X ^ j.1 *
              (stepOpA h r.1 (mkPoly (x.1 j)) + stepOpB h m r.1 (mkPoly (x.2 j))) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          change X ^ j.1 * (stepOpA h r.1 (mkPoly (s • x.1 j)) +
            stepOpB h m r.1 (mkPoly (s • x.2 j))) = _
          rw [map_smul, map_smul, map_smul, map_smul, ← smul_add, mul_smul_comm]
        rw [hrew, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
        rfl }
  have hfinV : Module.finrank (ZMod p) V = 2 * I * J := by
    have h1 : Module.finrank (ZMod p) (Fin J → Fin I → ZMod p) = J * I := by
      rw [Module.finrank_pi_fintype]
      simp
    dsimp only [V]
    rw [Module.finrank_prod, h1]
    ring
  have hfinW : Module.finrank (ZMod p) W = M * Deq := by
    dsimp only [W]
    rw [Module.finrank_pi_fintype]
    simp
  have hker_pos : 0 < Module.finrank (ZMod p) (LinearMap.ker L) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    have hrle : Module.finrank (ZMod p) (LinearMap.range L) ≤ Module.finrank (ZMod p) W :=
      Submodule.finrank_le _
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let A : Fin J → (ZMod p)[X] := fun j => mkPoly (v.1 j)
  let B : Fin J → (ZMod p)[X] := fun j => mkPoly (v.2 j)
  have hmk_deg : ∀ c : Fin I → ZMod p, (mkPoly c).natDegree ≤ I - 1 := by
    intro c
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun i _ => ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (c i) i.1).trans (by omega)
  have hmk_coeff : ∀ (c : Fin I → ZMod p) (i : Fin I), (mkPoly c).coeff i.1 = c i := by
    intro c i
    change (∑ t : Fin I, C (c t) * X ^ t.1).coeff i.1 = c i
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro t _ hne; simp [show i.1 ≠ t.1 from fun h => hne (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hAB_ne : (∃ j : Fin J, A j ≠ 0) ∨ (∃ j : Fin J, B j ≠ 0) := by
    by_contra hboth
    push Not at hboth
    apply hv_ne
    ext j i
    · have := congrArg (fun q : (ZMod p)[X] => q.coeff i.1) (hboth.1 j)
      simpa [A, hmk_coeff] using this
    · have := congrArg (fun q : (ZMod p)[X] => q.coeff i.1) (hboth.2 j)
      simpa [B, hmk_coeff] using this
  let P : (ZMod p)[X] := ∑ j : Fin J, A j * X ^ (p * j.1)
  let Q : (ZMod p)[X] := ∑ j : Fin J, B j * X ^ (p * j.1)
  let Φ : (ZMod p)[X] := ∑ j : Fin J, (A j + B j * h ^ m) * X ^ (p * j.1)
  have hΦ_eq : Φ = P + Q * h ^ m := by
    simp only [Φ, P, Q, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Step 1: Prove `Φ ≠ 0` via the Wronskian block identity.
  have hΦ_ne : Φ ≠ 0 := by
    intro hΦ0
    have hPQ_zero : P + Q * h ^ m = 0 := by rwa [← hΦ_eq]
    have hA_deg_lt : ∀ j, A j = 0 ∨ (A j).natDegree < p := fun j =>
      Or.inr (lt_of_le_of_lt (hmk_deg (v.1 j)) (by omega))
    have hB_deg_lt : ∀ j, B j = 0 ∨ (B j).natDegree < p := fun j =>
      Or.inr (lt_of_le_of_lt (hmk_deg (v.2 j)) (by omega))
    have hP_or_Q : P ≠ 0 ∨ Q ≠ 0 := by
      rcases hAB_ne with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact Or.inl fun hP0 => hj (coeff_sum_mul_X_pow_p_eq_zero hp_prime.pos A hA_deg_lt hP0 j)
      · exact Or.inr fun hQ0 => hj (coeff_sum_mul_X_pow_p_eq_zero hp_prime.pos B hB_deg_lt hQ0 j)
    have hh0 : h ≠ 0 := by intro h0; subst h0; simp at hdeg; omega
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      rw [hQ0, zero_mul, add_zero] at hPQ_zero
      rcases hP_or_Q with hP | hQ
      · exact hP hPQ_zero
      · exact hQ hQ0
    have hP_ne : P ≠ 0 := by
      intro hP0
      rw [hP0, zero_add] at hPQ_zero
      exact mul_ne_zero hQ_ne (pow_ne_zero m hh0) hPQ_zero
    -- Differentiate `P + Q * h^m = 0` to obtain `2 * h * (P' * Q - P * Q') + h' * P * Q = 0`.
    have hW_zero : 2 * h * (derivative P * Q - P * derivative Q) + derivative h * P * Q = 0 := by
      have hd := congrArg derivative hPQ_zero
      rw [derivative_add, derivative_mul, derivative_pow, derivative_zero] at hd
      have h2m_zmod : (2 : (ZMod p)[X]) * C (m : ZMod p) = -1 := by
        have hcast : (2 * (m : ZMod p) + 1 : ZMod p) = 0 := by
          have : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [h2m, ZMod.natCast_self]
          simpa using this
        have : (2 : ZMod p) * (m : ZMod p) = -1 := eq_neg_of_add_eq_zero_left hcast
        simpa [map_mul, map_ofNat, map_neg, map_one] using congrArg (C : ZMod p → (ZMod p)[X]) this
      have hhm : h * (h ^ (m - 1) * derivative h) = derivative h * h ^ m := by
        calc h * (h ^ (m - 1) * derivative h)
            = (h * h ^ (m - 1)) * derivative h := by ring
          _ = h ^ m * derivative h := by rw [← pow_succ', Nat.sub_add_cancel hm_pos]
          _ = derivative h * h ^ m := mul_comm _ _
      have h2hd : 2 * h * derivative P + (2 * h * derivative Q - derivative h * Q) * h ^ m = 0 := by
        have hstep : 2 * h * (derivative P + (derivative Q * h ^ m +
            Q * (C (m : ZMod p) * h ^ (m - 1) * derivative h))) = 0 := by rw [hd, mul_zero]
        have hterm : 2 * h * (Q * (C (m : ZMod p) * h ^ (m - 1) * derivative h)) =
            -derivative h * Q * h ^ m := by
          calc 2 * h * (Q * (C (m : ZMod p) * h ^ (m - 1) * derivative h))
              = (2 * C (m : ZMod p)) * Q * (h * (h ^ (m - 1) * derivative h)) := by ring
            _ = (-1) * Q * (derivative h * h ^ m) := by rw [h2m_zmod, hhm]
            _ = -derivative h * Q * h ^ m := by ring
        linear_combination hstep - hterm
      linear_combination Q * h2hd - (2 * h * derivative Q - derivative h * Q) * hPQ_zero
    -- Extract the top `X^(p * (jP + jQ))` block from `hW_zero`.
    have hexP : (Finset.univ.filter fun j : Fin J => A j ≠ 0).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hP_ne
      exact Finset.sum_eq_zero fun j _ => by
        have h0 : A j = 0 := by
          by_contra hne
          have : j ∈ Finset.univ.filter fun j : Fin J => A j ≠ 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this
        simp [h0]
    have hexQ : (Finset.univ.filter fun j : Fin J => B j ≠ 0).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hQ_ne
      exact Finset.sum_eq_zero fun j _ => by
        have h0 : B j = 0 := by
          by_contra hne
          have : j ∈ Finset.univ.filter fun j : Fin J => B j ≠ 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
          rw [hemp] at this; exact Finset.notMem_empty _ this
        simp [h0]
    obtain ⟨jP, hjP_mem, hjP_max⟩ :=
      Finset.exists_max_image (Finset.univ.filter fun j : Fin J => A j ≠ 0) (fun j => j.1) hexP
    obtain ⟨jQ, hjQ_mem, hjQ_max⟩ :=
      Finset.exists_max_image (Finset.univ.filter fun j : Fin J => B j ≠ 0) (fun j => j.1) hexQ
    have hAjP_ne : A jP ≠ 0 := (Finset.mem_filter.mp hjP_mem).2
    have hBjQ_ne : B jQ ≠ 0 := (Finset.mem_filter.mp hjQ_mem).2
    have hP'_eq : derivative P = ∑ j : Fin J, derivative (A j) * X ^ (p * j.1) := by
      simp only [P, map_sum, derivative_mul, derivative_X_pow_p_mul, mul_zero, add_zero]
    have hQ'_eq : derivative Q = ∑ j : Fin J, derivative (B j) * X ^ (p * j.1) := by
      simp only [Q, map_sum, derivative_mul, derivative_X_pow_p_mul, mul_zero, add_zero]
    let block : Fin (2 * J) → (ZMod p)[X] := fun r =>
      ∑ j₁ : Fin J, ∑ j₂ : Fin J,
        if j₁.1 + j₂.1 = r.1 then
          2 * h * (derivative (A j₁) * B j₂ - A j₁ * derivative (B j₂)) +
            derivative h * A j₁ * B j₂
        else 0
    have hW_blocks : ∑ r : Fin (2 * J), block r * X ^ (p * r.1) = 0 := by
      rw [← hW_zero]
      have hterm : ∀ j₁ j₂ : Fin J,
          (2 * h * (derivative (A j₁) * B j₂ - A j₁ * derivative (B j₂)) +
            derivative h * A j₁ * B j₂) * X ^ (p * (j₁.1 + j₂.1)) =
          2 * h * ((derivative (A j₁) * X ^ (p * j₁.1)) * (B j₂ * X ^ (p * j₂.1)) -
            (A j₁ * X ^ (p * j₁.1)) * (derivative (B j₂) * X ^ (p * j₂.1))) +
            derivative h * (A j₁ * X ^ (p * j₁.1)) * (B j₂ * X ^ (p * j₂.1)) := by
        intro j₁ j₂; rw [mul_add, pow_add]; ring
      have hLHS : ∑ r : Fin (2 * J), block r * X ^ (p * r.1) =
          ∑ j₁ : Fin J, ∑ j₂ : Fin J,
            (2 * h * (derivative (A j₁) * B j₂ - A j₁ * derivative (B j₂)) +
              derivative h * A j₁ * B j₂) * X ^ (p * (j₁.1 + j₂.1)) := by
        simp only [block, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ => ?_
        rw [Finset.sum_eq_single ⟨j₁.1 + j₂.1, by omega⟩]
        · simp
        · intro r _ hne; simp [show j₁.1 + j₂.1 ≠ r.1 from fun h => hne (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hLHS]
      simp_rw [hterm]
      have hsplit : ∑ j₁ : Fin J, ∑ j₂ : Fin J,
          (2 * h * ((derivative (A j₁) * X ^ (p * j₁.1)) * (B j₂ * X ^ (p * j₂.1)) -
            (A j₁ * X ^ (p * j₁.1)) * (derivative (B j₂) * X ^ (p * j₂.1))) +
            derivative h * (A j₁ * X ^ (p * j₁.1)) * (B j₂ * X ^ (p * j₂.1))) =
          2 * h * (derivative P * Q - P * derivative Q) + derivative h * P * Q := by
        have hmul1 : ∑ j₁ : Fin J, ∑ j₂ : Fin J,
            (derivative (A j₁) * X ^ (p * j₁.1)) * (B j₂ * X ^ (p * j₂.1)) = derivative P * Q := by
          rw [hP'_eq, ← Finset.sum_mul_sum]
        have hmul2 : ∑ j₁ : Fin J, ∑ j₂ : Fin J,
            (A j₁ * X ^ (p * j₁.1)) * (derivative (B j₂) * X ^ (p * j₂.1)) = P * derivative Q := by
          rw [hQ'_eq, ← Finset.sum_mul_sum]
        have hmul3 : ∑ j₁ : Fin J, ∑ j₂ : Fin J,
            (A j₁ * X ^ (p * j₁.1)) * (B j₂ * X ^ (p * j₂.1)) = P * Q := by
          rw [← Finset.sum_mul_sum]
        have hstep1 : ∑ j₁ : Fin J, ∑ j₂ : Fin J,
            (2 * h * ((derivative (A j₁) * X ^ (p * j₁.1)) * (B j₂ * X ^ (p * j₂.1)) -
              (A j₁ * X ^ (p * j₁.1)) * (derivative (B j₂) * X ^ (p * j₂.1))) +
              derivative h * (A j₁ * X ^ (p * j₁.1)) * (B j₂ * X ^ (p * j₂.1))) =
            (2 * h * (∑ j₁ : Fin J, ∑ j₂ : Fin J,
                (derivative (A j₁) * X ^ (p * j₁.1)) * (B j₂ * X ^ (p * j₂.1))) -
              2 * h * (∑ j₁ : Fin J, ∑ j₂ : Fin J,
                (A j₁ * X ^ (p * j₁.1)) * (derivative (B j₂) * X ^ (p * j₂.1)))) +
              derivative h * (∑ j₁ : Fin J, ∑ j₂ : Fin J,
                (A j₁ * X ^ (p * j₁.1)) * (B j₂ * X ^ (p * j₂.1))) := by
          simp_rw [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib,
            mul_assoc (derivative h), ← Finset.mul_sum]
        rw [hstep1, hmul1, hmul2, hmul3]
        ring
      exact hsplit
    have hblock_deg : ∀ r : Fin (2 * J), block r = 0 ∨ (block r).natDegree < p := by
      intro r
      right
      dsimp only [block]
      refine lt_of_le_of_lt ((Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j₁ _ =>
        (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j₂ _ => ?_))) h2I_lt_p
      dsimp only [Function.comp_apply]
      split_ifs
      · have hA1 : (A j₁).natDegree ≤ I - 1 := hmk_deg (v.1 j₁)
        have hB2 : (B j₂).natDegree ≤ I - 1 := hmk_deg (v.2 j₂)
        have hA1' := (natDegree_derivative_le (A j₁)).trans ((Nat.sub_le _ _).trans hA1)
        have hB2' := (natDegree_derivative_le (B j₂)).trans ((Nat.sub_le _ _).trans hB2)
        have hh' := (natDegree_derivative_le h).trans ((Nat.sub_le _ _).trans hdeg.le)
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (natDegree_mul_le).trans ?_
          have h2h : (2 * h).natDegree ≤ k := by
            rw [show (2 : (ZMod p)[X]) = C 2 by rw [map_ofNat]]
            exact (natDegree_C_mul_le 2 h).trans hdeg.le
          have hsub := (natDegree_sub_le _ _).trans (max_le
            ((natDegree_mul_le).trans (Nat.add_le_add hA1' hB2))
            ((natDegree_mul_le).trans (Nat.add_le_add hA1 hB2')))
          omega
        · have h1 := (natDegree_mul_le).trans (Nat.add_le_add
            ((natDegree_mul_le).trans (Nat.add_le_add hh' hA1)) hB2)
          omega
      · simp
    have htop := coeff_sum_mul_X_pow_p_eq_zero hp_prime.pos block hblock_deg hW_blocks
      ⟨jP.1 + jQ.1, by omega⟩
    have htop_eq : block ⟨jP.1 + jQ.1, by omega⟩ =
        2 * h * (derivative (A jP) * B jQ - A jP * derivative (B jQ)) +
          derivative h * A jP * B jQ := by
      dsimp only [block]
      rw [Finset.sum_eq_single jP]
      · rw [Finset.sum_eq_single jQ]
        · simp
        · intro j₂ _ hne
          have hne' : jP.1 + j₂.1 ≠ jP.1 + jQ.1 := fun h => hne (Fin.ext (by omega))
          simp only [hne', ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro j₁ _ hne
        refine Finset.sum_eq_zero fun j₂ _ => ?_
        split_ifs with hsum_eq
        · by_cases hj₁0 : A j₁ = 0
          · simp [hj₁0]
          · have hj₁_le : j₁.1 ≤ jP.1 :=
              hjP_max j₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁0⟩)
            have hj₁_lt : j₁.1 < jP.1 := lt_of_le_of_ne hj₁_le (fun h => hne (Fin.ext h))
            have hj₂_gt : jQ.1 < j₂.1 := by omega
            have hj₂0 : B j₂ = 0 := by
              by_contra hne2
              have := hjQ_max j₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne2⟩)
              omega
            simp [hj₂0]
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htop_eq] at htop
    exact stepanov_wronskian_ne_zero (by omega) hcop hAjP_ne hBjQ_ne
      (lt_of_le_of_lt (hmk_deg (v.1 jP)) (by omega))
      (lt_of_le_of_lt (hmk_deg (v.2 jQ)) (by omega)) htop
  -- Step 2: `Φ` vanishes to order `≥ M` at every `a ∈ S_+ = {a | h(a) ≠ 0 ∧ IsSquare (h(a))}`.
  let Spos : Finset (ZMod p) := Finset.univ.filter fun a => h.eval a ≠ 0 ∧ IsSquare (h.eval a)
  have hvan_Spos : ∀ a ∈ Spos, (X - C a) ^ M ∣ Φ := by
    intro a ha
    obtain ⟨hha_ne, ⟨y, hy⟩⟩ := (Finset.mem_filter.mp ha).2
    have hha_pow : (h.eval a) ^ m = 1 := by
      have hy0 : y ≠ 0 := fun h0 => hha_ne (by simp [hy, h0])
      rw [hy, ← sq, ← pow_mul, show 2 * m = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hy0
    have hap : a ^ p = a := ZMod.pow_card a
    refine pow_X_sub_C_dvd_of_iterate_derivative_eval_zero hM_le_p fun r hr => ?_
    have hRzero : ∑ j : Fin J, X ^ j.1 * (stepOpA h r (A j) + stepOpB h m r (B j)) = 0 := by
      ext d
      rw [Polynomial.coeff_zero]
      by_cases hd : d < Deq
      · have hker_eq := congrFun (congrFun (LinearMap.mem_ker.mp hv_ker) ⟨r, hr⟩) ⟨d, hd⟩
        simpa [L, A, B] using hker_eq
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have hrk : r * k ≤ M * k := Nat.mul_le_mul_right k hr.le
        have hI1 : 1 ≤ I := by omega
        have hJ1 : 1 ≤ J := by dsimp only [J]; omega
        have hbound_lt : (J - 1) + ((I - 1) + r * k) < d := by
          dsimp only [Deq] at hd; omega
        refine lt_of_le_of_lt ((Polynomial.natDegree_sum_le _ _).trans
          (Finset.sup_le fun j _ => ?_)) hbound_lt
        refine (natDegree_mul_le).trans ?_
        have hX : (X ^ j.1 : (ZMod p)[X]).natDegree ≤ J - 1 := by
          rw [natDegree_X_pow]; omega
        have hA := natDegree_stepOpA_le h r (I - 1) (A j) (hmk_deg (v.1 j))
        have hB := natDegree_stepOpB_le h m r (I - 1) (B j) (hmk_deg (v.2 j))
        rw [hdeg] at hA hB
        have hadd := (natDegree_add_le _ _).trans (max_le hA hB)
        omega
    have hmul_eq := congrArg (Polynomial.eval a) (stepOp_iterate_derivative h hm_pos J A B r)
    rw [eval_mul, eval_pow, ← Polynomial.coe_evalRingHom, map_sum] at hmul_eq
    have hR_eval : (∑ j : Fin J,
        (Polynomial.evalRingHom a) ((stepOpA h r (A j) + stepOpB h m r (B j) * h ^ m) *
          X ^ (p * j.1))) = 0 := by
      have h0 := congrArg (Polynomial.evalRingHom a) hRzero
      rw [map_zero, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Polynomial.coe_evalRingHom, eval_mul, eval_add, eval_pow, eval_X, hha_pow,
        mul_one, pow_mul, hap]
      ring
    rw [hR_eval] at hmul_eq
    exact (mul_eq_zero.mp hmul_eq).resolve_left (pow_ne_zero r hha_ne)
  -- Step 3: Compare `M * |Spos|` with `Φ.natDegree`.
  have hdvd_prod := prod_pow_X_sub_C_dvd Spos M hvan_Spos
  have hdeg_prod_le := Polynomial.natDegree_le_of_dvd hdvd_prod hΦ_ne
  have hdeg_prod_eq : (∏ a ∈ Spos, (X - C a) ^ M).natDegree = Spos.card * M := by
    rw [Polynomial.natDegree_prod _ _ (fun a _ => pow_ne_zero M (Polynomial.X_sub_C_ne_zero a))]
    simp [Polynomial.natDegree_pow]
  have hdeg_Φ_le : Φ.natDegree ≤ (J - 1) * p + (I - 1) + m * k := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (natDegree_mul_le).trans ?_
    have hX : (X ^ (p * j.1) : (ZMod p)[X]).natDegree ≤ (J - 1) * p := by
      rw [natDegree_X_pow]
      have hj1 : j.1 ≤ J - 1 := by omega
      exact (Nat.mul_le_mul_left p hj1).trans_eq (mul_comm _ _)
    have hA : (A j).natDegree ≤ I - 1 := hmk_deg (v.1 j)
    have hB : (B j * h ^ m).natDegree ≤ (I - 1) + m * k := by
      refine (natDegree_mul_le).trans ?_
      have hh : (h ^ m).natDegree ≤ m * k := (Polynomial.natDegree_pow_le).trans (by rw [hdeg])
      have hBj := hmk_deg (v.2 j)
      exact Nat.add_le_add hBj hh
    have hadd : (A j + B j * h ^ m).natDegree ≤ (I - 1) + m * k :=
      (natDegree_add_le _ _).trans (max_le (hA.trans (Nat.le_add_right _ _)) hB)
    exact (Nat.add_le_add hadd hX).trans_eq (by ring)
  have hSpos_bd : Spos.card * M ≤ (J - 1) * p + (I - 1) + m * k := by
    rw [← hdeg_prod_eq]; exact hdeg_prod_le.trans hdeg_Φ_le
  -- Bound roots `|Z| ≤ k` and deduce `16 * |S_-| ≥ p`.
  let Szero : Finset (ZMod p) := Finset.univ.filter fun a => h.eval a = 0
  let Sneg : Finset (ZMod p) := Finset.univ.filter fun a => ∀ y : ZMod p, h.eval a ≠ y * y
  have hSzero_le : Szero.card ≤ k := by
    have hh0 : h ≠ 0 := by intro h0; subst h0; simp at hdeg; omega
    have hsub : Szero ⊆ h.roots.toFinset := fun a ha => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hh0]
      exact (Finset.mem_filter.mp ha).2
    exact ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
      ((Polynomial.card_roots' h).trans hdeg.le)
  have huniv : Finset.univ ⊆ Szero ∪ Spos ∪ Sneg := by
    intro a _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Szero, Spos, Sneg]
    by_cases h0 : h.eval a = 0
    · exact Or.inl (Or.inl h0)
    · by_cases hsq : IsSquare (h.eval a)
      · exact Or.inl (Or.inr ⟨h0, hsq⟩)
      · exact Or.inr fun y hy => hsq ⟨y, hy⟩
  have hcard_univ : p ≤ Szero.card + Spos.card + Sneg.card := by
    have h1 := Finset.card_le_card huniv
    rw [Finset.card_univ, ZMod.card] at h1
    exact h1.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  exact stepanov_final_arith hk hp h2m hSzero_le
    (by dsimp only [M, J] at hSpos_bd; omega) hcard_univ

end Stepanov

/-! ### Section 3: Turán's Second-Moment Sieve -/

section TuranSieve

private theorem card_filter_Icc_modEq_le {B m : ℕ} (hm : 0 < m) (r : ZMod m) :
    ((Finset.Icc 1 B).filter fun t : ℕ => (t : ZMod m) = r).card ≤ B / m + 1 := by
  have hsub : (Finset.Icc 1 B).filter (fun t : ℕ => (t : ZMod m) = r) ⊆
      (Finset.range (B / m + 1)).image fun q => q * m + r.val := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    have hmod : t % m = r.val := by
      have h1 : (t % m : ℕ) = (t : ZMod m).val := by
        have : NeZero m := ⟨hm.ne'⟩
        exact (ZMod.val_natCast m t).symm
      rw [h1, ht.2]
    refine Finset.mem_image.mpr ⟨t / m, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right ht.1.2)
    · rw [← hmod, mul_comm]; exact Nat.div_add_mod t m
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private theorem card_filter_Icc_modEq_ge {B m : ℕ} (hm : 0 < m) (r : ZMod m) :
    B / m ≤ ((Finset.Icc 1 B).filter fun t : ℕ => (t : ZMod m) = r).card + 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  by_cases hq : B / m = 0
  · omega
  · have hsub : (Finset.Ico 1 (B / m)).image (fun q => q * m + r.val) ⊆
        (Finset.Icc 1 B).filter fun t : ℕ => (t : ZMod m) = r := by
      intro t ht
      obtain ⟨q, hq_mem, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.mem_Ico] at hq_mem
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hrlt : r.val < m := ZMod.val_lt r
      have hleB : q * m + r.val ≤ B := by
        have h1 : (q + 1) * m ≤ (B / m) * m := Nat.mul_le_mul_right m hq_mem.2
        have h2 : (B / m) * m ≤ B := Nat.div_mul_le_self B m
        nlinarith
      refine ⟨⟨by nlinarith, hleB⟩, ?_⟩
      simp
    have hinj : Set.InjOn (fun q : ℕ => q * m + r.val) (Finset.Ico 1 (B / m)) := by
      intro q₁ _ q₂ _ heq
      have h1 : q₁ * m = q₂ * m := Nat.add_right_cancel heq
      exact Nat.eq_of_mul_eq_mul_right hm h1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico] at hcard
    omega

private theorem card_filter_Icc_mem_le {B p : ℕ} (hp : 0 < p) (W : Finset (ZMod p)) :
    ((Finset.Icc 1 B).filter fun t : ℕ => (t : ZMod p) ∈ W).card ≤ (B / p + 1) * W.card := by
  classical
  have hbi : (Finset.Icc 1 B).filter (fun t : ℕ => (t : ZMod p) ∈ W) =
      W.biUnion fun r => (Finset.Icc 1 B).filter fun t : ℕ => (t : ZMod p) = r := by
    ext t; simp [and_comm]
  rw [hbi]
  calc (W.biUnion fun r => (Finset.Icc 1 B).filter fun t : ℕ => (t : ZMod p) = r).card
      ≤ ∑ r ∈ W, ((Finset.Icc 1 B).filter fun t : ℕ => (t : ZMod p) = r).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ W, (B / p + 1) := Finset.sum_le_sum fun r _ => card_filter_Icc_modEq_le hp r
    _ = (B / p + 1) * W.card := by simp [mul_comm]

private theorem card_filter_Icc_mem_ge {B p : ℕ} (hp : 0 < p) (W : Finset (ZMod p)) :
    (B / p) * W.card ≤
      ((Finset.Icc 1 B).filter fun t : ℕ => (t : ZMod p) ∈ W).card + W.card := by
  classical
  have hbi : (Finset.Icc 1 B).filter (fun t : ℕ => (t : ZMod p) ∈ W) =
      W.biUnion fun r => (Finset.Icc 1 B).filter fun t : ℕ => (t : ZMod p) = r := by
    ext t; simp [and_comm]
  rw [hbi, Finset.card_biUnion]
  · have hsum := Finset.sum_le_sum (s := W)
      (f := fun _ => B / p)
      (g := fun r => ((Finset.Icc 1 B).filter fun t : ℕ => (t : ZMod p) = r).card + 1)
      fun r _ => card_filter_Icc_modEq_ge hp r
    simpa [Finset.sum_add_distrib, mul_comm] using hsum
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun t h1 h2 => hne ?_
    rw [Finset.mem_filter] at h1 h2
    exact h1.2.symm.trans h2.2

private theorem card_filter_Icc_pair_le {B p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (Wp : Finset (ZMod p)) (Wq : Finset (ZMod q)) :
    ((Finset.Icc 1 B).filter fun t : ℕ => (t : ZMod p) ∈ Wp ∧ (t : ZMod q) ∈ Wq).card ≤
      (B / (p * q) + 1) * (Wp.card * Wq.card) := by
  classical
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  let e : ZMod (p * q) ≃+* ZMod p × ZMod q := ZMod.chineseRemainder hcop
  let Wpq : Finset (ZMod (p * q)) := (Wp ×ˢ Wq).image e.symm
  have hWpq_card : Wpq.card = Wp.card * Wq.card := by
    rw [Finset.card_image_of_injective _ e.symm.injective, Finset.card_product]
  have heq : (Finset.Icc 1 B).filter (fun t : ℕ => (t : ZMod p) ∈ Wp ∧ (t : ZMod q) ∈ Wq) =
      (Finset.Icc 1 B).filter fun t : ℕ => (t : ZMod (p * q)) ∈ Wpq := by
    ext t
    simp only [Finset.mem_filter, Wpq, Finset.mem_image, Finset.mem_product]
    have hcast : e (t : ZMod (p * q)) = ((t : ZMod p), (t : ZMod q)) := by
      have h := map_natCast e t
      exact h.trans (by rfl)
    constructor
    · rintro ⟨ht, hp', hq'⟩
      refine ⟨ht, ((t : ZMod p), (t : ZMod q)), ⟨hp', hq'⟩, ?_⟩
      apply e.injective
      rw [RingEquiv.apply_symm_apply]
      exact hcast.symm
    · rintro ⟨ht, ⟨a, b⟩, ⟨ha, hb⟩, he⟩
      have hab : (a, b) = ((t : ZMod p), (t : ZMod q)) := by
        rw [← hcast, ← he, RingEquiv.apply_symm_apply]
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      exact ⟨ht, ha, hb⟩
  rw [heq, ← hWpq_card]
  exact card_filter_Icc_mem_le (Nat.mul_pos hp.pos hq.pos) Wpq

/-- **Turán's second-moment sieve**: if `S` is a finite set of primes `≤ Q`, and for each `p ∈ S`
a forbidden residue set `W p ⊆ ZMod p` satisfies `p ≤ 16 * |W p|`, then the set `A ⊆ [1, B]`
avoiding `W p` for every `p ∈ S` satisfies `|A| * |S|^2 ≤ 256 * (B * |S| + 5 * |S|^2 * Q^2)`. -/
theorem turan_sieve_card_le (S : Finset ℕ) (Q B : ℕ)
    (hprime : ∀ p ∈ S, p.Prime) (hleQ : ∀ p ∈ S, p ≤ Q)
    (W : ∀ p : ℕ, Finset (ZMod p)) (hW : ∀ p ∈ S, p ≤ 16 * (W p).card) :
    ((Finset.Icc 1 B).filter fun t : ℕ => ∀ p ∈ S, (t : ZMod p) ∉ W p).card * S.card ^ 2 ≤
      256 * (B * S.card + 5 * S.card ^ 2 * Q ^ 2) := by
  classical
  by_cases hS0 : S.card = 0
  · simp [hS0]
  set A := (Finset.Icc 1 B).filter fun t : ℕ => ∀ p ∈ S, (t : ZMod p) ∉ W p
  let μ : ℕ → ℚ := fun p => ((W p).card : ℚ) / (p : ℚ)
  let M : ℚ := ∑ p ∈ S, μ p
  let Z : ℕ → ℚ := fun t => ∑ p ∈ S, if (t : ZMod p) ∈ W p then (1 : ℚ) else 0
  have hμ_ge : ∀ p ∈ S, (1 : ℚ) / 16 ≤ μ p := fun p hp => by
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (hprime p hp).pos
    have h1 : (p : ℚ) ≤ 16 * ((W p).card : ℚ) := by exact_mod_cast hW p hp
    dsimp only [μ]; rw [div_le_div_iff₀ (by norm_num) hp_pos]; linarith
  have hμ_le : ∀ p ∈ S, μ p ≤ 1 := fun p hp => by
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (hprime p hp).pos
    have hcard : (W p).card ≤ p := by
      have : NeZero p := ⟨(hprime p hp).pos.ne'⟩
      exact (Finset.card_le_univ _).trans (by rw [ZMod.card])
    dsimp only [μ]; rw [div_le_one hp_pos]; exact_mod_cast hcard
  have hM_ge : (S.card : ℚ) / 16 ≤ M := by
    calc (S.card : ℚ) / 16 = ∑ _p ∈ S, ((1 : ℚ) / 16) := by simp [div_eq_mul_inv]
      _ ≤ ∑ p ∈ S, μ p := Finset.sum_le_sum hμ_ge
  -- Lower bound: `|A| * M^2 ≤ ∑_{t ∈ Icc 1 B} (Z t - M)^2`.
  have hlow : (A.card : ℚ) * M ^ 2 ≤ ∑ t ∈ Finset.Icc 1 B, (Z t - M) ^ 2 := by
    have hsub : A ⊆ Finset.Icc 1 B := Finset.filter_subset _ _
    calc (A.card : ℚ) * M ^ 2
        = ∑ _t ∈ A, M ^ 2 := by simp
      _ = ∑ t ∈ A, (Z t - M) ^ 2 := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have hZt : Z t = 0 := Finset.sum_eq_zero fun p hp => by
            simp [(Finset.mem_filter.mp ht).2 p hp]
          rw [hZt, zero_sub, neg_sq]
      _ ≤ ∑ t ∈ Finset.Icc 1 B, (Z t - M) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  -- Upper bound by expanding `(Z t - M)^2` and swapping sums.
  let N1 : ℕ → ℚ := fun p => (((Finset.Icc 1 B).filter fun t : ℕ => (t : ZMod p) ∈ W p).card : ℚ)
  let N2 : ℕ → ℕ → ℚ := fun p q =>
    (((Finset.Icc 1 B).filter fun t : ℕ => (t : ZMod p) ∈ W p ∧ (t : ZMod q) ∈ W q).card : ℚ)
  have hN1_le : ∀ p ∈ S, N1 p ≤ (B : ℚ) * μ p + (p : ℚ) := fun p hp => by
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (hprime p hp).pos
    have h1 : N1 p ≤ ((B / p : ℕ) + 1 : ℚ) * ((W p).card : ℚ) := by
      dsimp only [N1]; exact_mod_cast card_filter_Icc_mem_le (hprime p hp).pos (W p)
    have hdiv : ((B / p : ℕ) : ℚ) ≤ (B : ℚ) / (p : ℚ) := by
      rw [le_div_iff₀ hp_pos]; exact_mod_cast Nat.div_mul_le_self B p
    have hWle : ((W p).card : ℚ) ≤ (p : ℚ) := by
      have hμ1 := hμ_le p hp
      dsimp only [μ] at hμ1; exact (div_le_one hp_pos).mp hμ1
    have hmul : ((B / p : ℕ) : ℚ) * ((W p).card : ℚ) ≤ (B : ℚ) * μ p := by
      dsimp only [μ]
      rw [mul_div_assoc']
      calc ((B / p : ℕ) : ℚ) * ((W p).card : ℚ)
          ≤ ((B : ℚ) / (p : ℚ)) * ((W p).card : ℚ) :=
            mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
        _ = (B : ℚ) * ((W p).card : ℚ) / (p : ℚ) := by ring
    linarith
  have hN1_ge : ∀ p ∈ S, (B : ℚ) * μ p - 2 * (p : ℚ) ≤ N1 p := fun p hp => by
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (hprime p hp).pos
    have h1 : ((B / p : ℕ) : ℚ) * ((W p).card : ℚ) ≤ N1 p + ((W p).card : ℚ) := by
      dsimp only [N1]; exact_mod_cast card_filter_Icc_mem_ge (hprime p hp).pos (W p)
    have hdiv : (B : ℚ) / (p : ℚ) - 1 ≤ ((B / p : ℕ) : ℚ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      have hlt : B < (B / p + 1) * p := by
        have := Nat.lt_div_mul_add (a := B) (hprime p hp).pos
        linarith
      exact_mod_cast hlt.le
    have hWle : ((W p).card : ℚ) ≤ (p : ℚ) := by
      have hμ1 := hμ_le p hp
      dsimp only [μ] at hμ1; exact (div_le_one hp_pos).mp hμ1
    have hmul : (B : ℚ) * μ p - ((W p).card : ℚ) ≤ ((B / p : ℕ) : ℚ) * ((W p).card : ℚ) := by
      calc (B : ℚ) * μ p - ((W p).card : ℚ)
          = ((B : ℚ) / (p : ℚ) - 1) * ((W p).card : ℚ) := by dsimp only [μ]; ring
        _ ≤ ((B / p : ℕ) : ℚ) * ((W p).card : ℚ) :=
            mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
    linarith
  have hN2_le : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → N2 p q ≤ (B : ℚ) * μ p * μ q + (p : ℚ) * (q : ℚ) := by
    intro p hp q hq hpq
    have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (hprime p hp).pos
    have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr (hprime q hq).pos
    have hpq_pos : (0 : ℚ) < (p : ℚ) * (q : ℚ) := mul_pos hp_pos hq_pos
    have h1 : N2 p q ≤ ((B / (p * q) : ℕ) + 1 : ℚ) * (((W p).card : ℚ) * ((W q).card : ℚ)) := by
      dsimp only [N2]
      exact_mod_cast card_filter_Icc_pair_le (hprime p hp) (hprime q hq) hpq (W p) (W q)
    have hdiv : ((B / (p * q) : ℕ) : ℚ) ≤ (B : ℚ) / ((p : ℚ) * (q : ℚ)) := by
      rw [le_div_iff₀ hpq_pos]
      exact_mod_cast Nat.div_mul_le_self B (p * q)
    have hWp : ((W p).card : ℚ) ≤ (p : ℚ) := (div_le_one hp_pos).mp (hμ_le p hp)
    have hWq : ((W q).card : ℚ) ≤ (q : ℚ) := (div_le_one hq_pos).mp (hμ_le q hq)
    have hWprod : ((W p).card : ℚ) * ((W q).card : ℚ) ≤ (p : ℚ) * (q : ℚ) :=
      mul_le_mul hWp hWq (Nat.cast_nonneg _) hp_pos.le
    have hmul : ((B / (p * q) : ℕ) : ℚ) * (((W p).card : ℚ) * ((W q).card : ℚ)) ≤
        (B : ℚ) * μ p * μ q := by
      calc ((B / (p * q) : ℕ) : ℚ) * (((W p).card : ℚ) * ((W q).card : ℚ))
          ≤ ((B : ℚ) / ((p : ℚ) * (q : ℚ))) * (((W p).card : ℚ) * ((W q).card : ℚ)) :=
            mul_le_mul_of_nonneg_right hdiv (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        _ = (B : ℚ) * μ p * μ q := by dsimp only [μ]; field_simp
    linarith
  have hexpand : ∑ t ∈ Finset.Icc 1 B, (Z t - M) ^ 2 =
      ∑ p ∈ S, ∑ q ∈ S, (N2 p q - μ p * N1 q - μ q * N1 p + μ p * μ q * (B : ℚ)) := by
    have h1 : ∀ t : ℕ, (Z t - M) ^ 2 =
        ∑ p ∈ S, ∑ q ∈ S,
          ((if (t : ZMod p) ∈ W p then (1 : ℚ) else 0) - μ p) *
            ((if (t : ZMod q) ∈ W q then (1 : ℚ) else 0) - μ q) := by
      intro t
      have hZM : Z t - M = ∑ p ∈ S, ((if (t : ZMod p) ∈ W p then (1 : ℚ) else 0) - μ p) := by
        simp [Z, M, Finset.sum_sub_distrib]
      rw [hZM, sq, Finset.sum_mul_sum]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hterm : ∀ t : ℕ,
        ((if (t : ZMod p) ∈ W p then (1 : ℚ) else 0) - μ p) *
          ((if (t : ZMod q) ∈ W q then (1 : ℚ) else 0) - μ q) =
        (if (t : ZMod p) ∈ W p ∧ (t : ZMod q) ∈ W q then (1 : ℚ) else 0) -
          μ p * (if (t : ZMod q) ∈ W q then (1 : ℚ) else 0) -
          μ q * (if (t : ZMod p) ∈ W p then (1 : ℚ) else 0) + μ p * μ q := by
      intro t
      by_cases hp' : (t : ZMod p) ∈ W p <;> by_cases hq' : (t : ZMod q) ∈ W q <;>
        simp [hp', hq'] <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [N1, N2, Finset.sum_boole, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    ring
  have hup : ∑ t ∈ Finset.Icc 1 B, (Z t - M) ^ 2 ≤
      (B : ℚ) * (S.card : ℚ) + 5 * (S.card : ℚ) ^ 2 * (Q : ℚ) ^ 2 := by
    rw [hexpand]
    have hpair : ∀ p ∈ S, ∀ q ∈ S,
        N2 p q - μ p * N1 q - μ q * N1 p + μ p * μ q * (B : ℚ) ≤
          (if p = q then (B : ℚ) else 0) + 5 * (Q : ℚ) ^ 2 := by
      intro p hp q hq
      have hpQ : (p : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hleQ p hp
      have hqQ : (q : ℚ) ≤ (Q : ℚ) := by exact_mod_cast hleQ q hq
      have hQ1 : (1 : ℚ) ≤ (Q : ℚ) := by
        have := (hprime p hp).one_lt; have := hleQ p hp; exact_mod_cast (by omega : 1 ≤ Q)
      have hμp0 : 0 ≤ μ p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hμq0 : 0 ≤ μ q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hμp1 := hμ_le p hp
      have hμq1 := hμ_le q hq
      have hNp_ge := hN1_ge p hp
      have hNq_ge := hN1_ge q hq
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte]
        have hN2_eq : N2 p p = N1 p := by simp [N2, N1]
        have hNp_le := hN1_le p hp
        have hB_nn : (0 : ℚ) ≤ (B : ℚ) := Nat.cast_nonneg B
        nlinarith [mul_le_mul_of_nonneg_left hNp_ge hμp0,
          mul_le_mul_of_nonneg_left hpQ (by positivity : (0 : ℚ) ≤ (Q : ℚ))]
      · simp only [hpq, ↓reduceIte, zero_add]
        have hN2 := hN2_le p hp q hq hpq
        have hpqQ : (p : ℚ) * (q : ℚ) ≤ (Q : ℚ) ^ 2 := by nlinarith
        have hpQ2 : (p : ℚ) ≤ (Q : ℚ) ^ 2 := by nlinarith
        have hqQ2 : (q : ℚ) ≤ (Q : ℚ) ^ 2 := by nlinarith
        have h1 : (B : ℚ) * μ p * μ q - 2 * (μ p * (q : ℚ)) ≤ μ p * N1 q := by
          have := mul_le_mul_of_nonneg_left hNq_ge hμp0; linarith
        have h2 : (B : ℚ) * μ p * μ q - 2 * (μ q * (p : ℚ)) ≤ μ q * N1 p := by
          have := mul_le_mul_of_nonneg_left hNp_ge hμq0; linarith
        have h3 : μ p * (q : ℚ) ≤ (Q : ℚ) ^ 2 := by nlinarith
        have h4 : μ q * (p : ℚ) ≤ (Q : ℚ) ^ 2 := by nlinarith
        linarith
    calc ∑ p ∈ S, ∑ q ∈ S, (N2 p q - μ p * N1 q - μ q * N1 p + μ p * μ q * (B : ℚ))
        ≤ ∑ p ∈ S, ∑ q ∈ S, ((if p = q then (B : ℚ) else 0) + 5 * (Q : ℚ) ^ 2) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair p hp q hq
      _ = (B : ℚ) * (S.card : ℚ) + 5 * (S.card : ℚ) ^ 2 * (Q : ℚ) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have hdiag : ∑ p ∈ S, ∑ q ∈ S, (if p = q then (B : ℚ) else 0) =
              (B : ℚ) * (S.card : ℚ) := by
            have : ∀ p ∈ S, ∑ q ∈ S, (if p = q then (B : ℚ) else 0) = (B : ℚ) := fun p hp => by
              rw [Finset.sum_eq_single p]
              · simp
              · intro b _ hne; simp [hne.symm]
              · intro h; exact absurd hp h
            rw [Finset.sum_congr rfl this]; simp [mul_comm]
          rw [hdiag]; ring
  have hQ_res : (A.card : ℚ) * (S.card : ℚ) ^ 2 ≤
      256 * ((B : ℚ) * (S.card : ℚ) + 5 * (S.card : ℚ) ^ 2 * (Q : ℚ) ^ 2) := by
    have hM2 : ((S.card : ℚ) / 16) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (by positivity) hM_ge 2
    have h1 : (A.card : ℚ) * ((S.card : ℚ) / 16) ^ 2 ≤
        (B : ℚ) * (S.card : ℚ) + 5 * (S.card : ℚ) ^ 2 * (Q : ℚ) ^ 2 :=
      (mul_le_mul_of_nonneg_left hM2 (Nat.cast_nonneg _)).trans (hlow.trans hup)
    linarith
  exact_mod_cast hQ_res

end TuranSieve

end Papers.arxiv_2403_00115
