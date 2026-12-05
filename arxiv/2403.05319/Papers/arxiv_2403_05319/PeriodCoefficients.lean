module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, Shannon M. Tefft, "Ducci on
   $\mathbb{Z}_m^n$ and the Maximum Length for $n$ Odd", arXiv:2403.05319,
   https://arxiv.org/abs/2403.05319. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.DucciSequence.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.DucciSequence.Coefficients
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.ModEq

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_05319.Predecessors

/-!
# Ducci Coefficient Row Sums and Period Congruences

This module formalizes the Ducci-coefficient lemmas of Lewis and Tefft, *Ducci on
$\mathbb{Z}_m^n$ and the Maximum Length for $n$ Odd* (`arXiv:2403.05319`):

1. **Row-sum identity**: `∑ i : Fin n, Ducci.coeff n r i = 2 ^ r` (`sum_coeff_eq_two_pow`).
2. **Coefficient congruences at period multiples**: for odd `n`, odd `m₁`, `l ≥ 1`,
   `m = 2 ^ l * m₁`, and any `d > Ducci.maxLen n m` with `Ducci.maxPer n m ∣ d`, there exists a
   positive odd integer `z` such that `Ducci.coeff n d 0 ≡ z * m₁ + 1 [MOD m]` and
   `Ducci.coeff n d s ≡ z * m₁ [MOD m]` for all `s ≠ 0` (`exists_odd_pos_coeff_modEq`).
   The base step `l = 1` combines the odd-modulus congruence modulo `m₁` (from
   `maxLen_eq_zero_of_odd_odd`) with the binary parity characterization modulo `2`
   (`Ducci.coeff_zmod_two_of_odd`) via the Chinese Remainder Theorem, and the inductive step
   `l → l + 1` lifts `z'` to `z = n * z' ^ 2 * m₁ + 2 * z'` using cyclic convolution
   (`Ducci.coeff_add`).

## Main declarations

* `Papers.arxiv_2403_05319.sum_coeff_eq_two_pow`
* `Papers.arxiv_2403_05319.coeff_modEq_of_odd_modulus`
* `Papers.arxiv_2403_05319.coeff_modEq_two_mul_odd`
* `Papers.arxiv_2403_05319.exists_odd_pos_coeff_modEq`

## Source correspondence

`main.tex` (`arXiv:2403.05319`, Sections 2–3):

* `main.tex:318-333`: `sum_coeff_eq_two_pow`.
* `main.tex:339-425`: `coeff_modEq_of_odd_modulus`,
  `coeff_modEq_two_mul_odd`, `exists_odd_pos_coeff_modEq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05319

open PaperLib

/-! ### Row-Sum Identity for Ducci Coefficients -/

/-- For every `n ≠ 0` and `r : ℕ`, the Ducci coefficients satisfy `∑ i : Fin n, a_{r, i} = 2 ^ r`.
-/
theorem sum_coeff_eq_two_pow (n : ℕ) [NeZero n] (r : ℕ) :
    ∑ i : Fin n, Ducci.coeff n r i = 2 ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, Finset.sum_eq_single (0 : Fin n)]
    · exact Ducci.coeff_zero_zero n
    · intro s _ hs
      exact Ducci.coeff_zero_of_ne n hs
    · intro hmem
      exact absurd (Finset.mem_univ (0 : Fin n)) hmem
  | succ r ih =>
    simp_rw [Ducci.coeff_succ, Finset.sum_add_distrib]
    have hshift : ∑ i : Fin n, Ducci.coeff n r (i - 1) = ∑ i : Fin n, Ducci.coeff n r i :=
      Fintype.sum_equiv (Equiv.subRight (1 : Fin n)) _ _ fun _ ↦ rfl
    rw [hshift, ih, ← two_mul, ← pow_succ']

/-! ### Ducci Coefficients at Multiples of the Maximal Period -/

/-- For odd `n`, odd `m₁`, and `d` divisible by `P_{m₁}(n)`, the Ducci coefficients satisfy
`a_{d, 0} ≡ 1 [MOD m₁]` and `a_{d, s} ≡ 0 [MOD m₁]` for all `s ≠ 0`. -/
theorem coeff_modEq_of_odd_modulus {n m₁ d : ℕ} [NeZero n]
    (hn : Odd n) (hm₁ : Odd m₁) (hd_dvd : Ducci.maxPer n m₁ ∣ d) :
    Ducci.coeff n d 0 ≡ 1 [MOD m₁] ∧
      ∀ s : Fin n, s ≠ 0 → Ducci.coeff n d s ≡ 0 [MOD m₁] := by
  have : NeZero m₁ := NeZero.of_pos hm₁.pos
  have hlen0 : Ducci.maxLen n m₁ = 0 := maxLen_eq_zero_of_odd_odd hn hm₁
  have hiter :
      (Ducci.step n (ZMod m₁))^[d] (Ducci.basicTuple n (ZMod m₁)) =
        Ducci.basicTuple n (ZMod m₁) := by
    have h := Ducci.iterate_eq_of_len_le_of_per_dvd (n := n) (m := m₁)
      (u := Ducci.basicTuple n (ZMod m₁)) (α := 0) (β := d)
      (by rw [← Ducci.maxLen_def, hlen0]) (by rwa [← Ducci.maxPer_def])
    simpa only [zero_add, Function.iterate_zero_apply] using h
  have hcoeff : ∀ s : Fin n,
      (Ducci.coeff n d s : ZMod m₁) = Ducci.basicTuple n (ZMod m₁) (-1 - s) := by
    intro s
    have hs : -1 - (-1 - s) = s := by abel
    calc (Ducci.coeff n d s : ZMod m₁)
        = (Ducci.coeff n d (-1 - (-1 - s)) : ZMod m₁) := by rw [hs]
      _ = (Ducci.step n (ZMod m₁))^[d] (Ducci.basicTuple n (ZMod m₁)) (-1 - s) :=
          (Ducci.iterate_step_basicTuple d (-1 - s)).symm
      _ = Ducci.basicTuple n (ZMod m₁) (-1 - s) := by rw [hiter]
  have hbt : Ducci.basicTuple n (ZMod m₁) = Pi.single (-1 : Fin n) (1 : ZMod m₁) :=
    Ducci.basicTuple_eq_single n (ZMod m₁)
  refine ⟨?_, ?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, hcoeff 0, hbt, sub_zero, Pi.single_eq_same]
  · intro s hs
    have hne : (-1 - s : Fin n) ≠ -1 := fun h ↦ hs (sub_eq_self.mp h)
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero, hcoeff s, hbt, Pi.single_eq_of_ne hne]

/-- Base step `l = 1` of the period-coefficient congruence: for odd `n`, odd `m₁`, `d > L_{2m₁}(n)`,
and `P_{2m₁}(n) ∣ d`, we have `a_{d, 0} ≡ m₁ + 1 [MOD 2 * m₁]` and
`a_{d, s} ≡ m₁ [MOD 2 * m₁]` for all `s ≠ 0`. -/
theorem coeff_modEq_two_mul_odd {n m₁ d : ℕ} [NeZero n]
    (hn : Odd n) (hm₁ : Odd m₁)
    (hd_gt : Ducci.maxLen n (2 * m₁) < d) (hd_dvd : Ducci.maxPer n (2 * m₁) ∣ d) :
    Ducci.coeff n d 0 ≡ m₁ + 1 [MOD 2 * m₁] ∧
      ∀ s : Fin n, s ≠ 0 → Ducci.coeff n d s ≡ m₁ [MOD 2 * m₁] := by
  have : NeZero m₁ := NeZero.of_pos hm₁.pos
  have : NeZero (2 * m₁) := NeZero.of_pos (Nat.mul_pos (by decide) hm₁.pos)
  have hcop : Nat.Coprime 2 m₁ := Nat.coprime_two_left.mpr hm₁
  have hd_m₁ : Ducci.maxPer n m₁ ∣ d :=
    (Ducci.maxPer_dvd_of_dvd n (dvd_mul_left m₁ 2)).trans hd_dvd
  have hd_two : Ducci.maxPer n 2 ∣ d :=
    (Ducci.maxPer_dvd_of_dvd n (dvd_mul_right 2 m₁)).trans hd_dvd
  have hd_pos : 1 ≤ d := by omega
  obtain ⟨hmod_m₁_0, hmod_m₁_s⟩ := coeff_modEq_of_odd_modulus hn hm₁ hd_m₁
  obtain ⟨hmod_2_0, hmod_2_s⟩ := Ducci.coeff_zmod_two_of_odd hn hd_pos hd_two
  obtain ⟨k, hk⟩ := hm₁
  have h2z : ((2 : ℕ) : ZMod 2) = 0 := by decide
  refine ⟨?_, ?_⟩
  · rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    refine ⟨?_, ?_⟩
    · rw [← ZMod.natCast_eq_natCast_iff, hmod_2_0, hk]
      have h2 : ((2 * k + 1 + 1 : ℕ) : ZMod 2) = 0 := by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.cast_mul, h2z, zero_mul]
      exact h2.symm
    · have hm₁_add : m₁ + 1 ≡ 1 [MOD m₁] := by
        simp [Nat.ModEq]
      exact hmod_m₁_0.trans hm₁_add.symm
  · intro s hs
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    refine ⟨?_, ?_⟩
    · rw [← ZMod.natCast_eq_natCast_iff, hmod_2_s s hs, hk]
      have h1 : ((2 * k + 1 : ℕ) : ZMod 2) = 1 := by
        rw [Nat.cast_add, Nat.cast_mul, h2z, zero_mul, zero_add, Nat.cast_one]
      exact h1.symm
    · have hm₁_zero : m₁ ≡ 0 [MOD m₁] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl m₁)
      exact (hmod_m₁_s s hs).trans hm₁_zero.symm

private theorem coeff_modEq_step {n l m₁ d z' : ℕ} [NeZero n]
    (hn : Odd n) (hm₁ : Odd m₁) (hl : 1 ≤ l)
    (hd_gt : Ducci.maxLen n (2 ^ (l + 1) * m₁) < d)
    (hd_dvd : Ducci.maxPer n (2 ^ (l + 1) * m₁) ∣ d)
    (hz' : Odd z')
    (h0' : Ducci.coeff n d 0 ≡ z' * m₁ + 1 [MOD 2 ^ l * m₁])
    (hs' : ∀ s : Fin n, s ≠ 0 → Ducci.coeff n d s ≡ z' * m₁ [MOD 2 ^ l * m₁]) :
    let z : ℕ := n * z' ^ 2 * m₁ + 2 * z'
    0 < z ∧ Odd z ∧
      Ducci.coeff n d 0 ≡ z * m₁ + 1 [MOD 2 ^ (l + 1) * m₁] ∧
      ∀ s : Fin n, s ≠ 0 → Ducci.coeff n d s ≡ z * m₁ [MOD 2 ^ (l + 1) * m₁] := by
  intro z
  have hz_odd : Odd z := by
    have hprod : Odd (n * z' ^ 2 * m₁) := (hn.mul (hz'.pow)).mul hm₁
    have heven : Even (2 * z') := ⟨z', two_mul z'⟩
    simpa [z, add_comm] using heven.add_odd hprod
  have hz_pos : 0 < z := hz_odd.pos
  set m' : ℕ := 2 ^ l * m₁
  set m : ℕ := 2 ^ (l + 1) * m₁
  have hm_eq : m = 2 * m' := by
    simp only [m, m', pow_succ]
    ring
  have hm_pos : 0 < m := Nat.mul_pos (pow_pos (by decide) _) hm₁.pos
  have : NeZero m := NeZero.of_pos hm_pos
  have h2m' : 2 * (m' : ZMod m) = 0 := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ← hm_eq, ZMod.natCast_self]
  have hm'_sq : (m' : ZMod m) * (m' : ZMod m) = 0 := by
    have h2dvd : 2 ∣ m' := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m₁
    obtain ⟨q, hq⟩ := h2dvd
    have hdvd : m ∣ m' * m' := by
      refine ⟨q, ?_⟩
      calc m' * m' = m' * (2 * q) := by rw [hq]
        _ = (2 * m') * q := by ring
        _ = m * q := by rw [hm_eq]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact hdvd
  let e : Fin n → ZMod m := fun i ↦ if i = 0 then 1 else 0
  let C : ZMod m := ((z' * m₁ : ℕ) : ZMod m)
  let δ : Fin n → ZMod m := fun i ↦ (Ducci.coeff n d i : ZMod m) - (e i + C)
  have hδ_mul : ∀ i : Fin n, ∃ t : ZMod m, δ i = (m' : ZMod m) * t := by
    intro i
    have hmod_i : Ducci.coeff n d i ≡ (if i = 0 then 1 else 0) + z' * m₁ [MOD m'] := by
      by_cases hi : i = 0
      · subst hi
        simpa [add_comm] using h0'
      · simpa [hi] using hs' i hi
    have hdiv_int : (m' : ℤ) ∣ ((Ducci.coeff n d i : ℤ) -
        (((if i = 0 then 1 else 0) + z' * m₁ : ℕ) : ℤ)) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod_i).symm
    obtain ⟨q, hq⟩ := hdiv_int
    refine ⟨(q : ZMod m), ?_⟩
    have hcast := congrArg (fun x : ℤ ↦ (x : ZMod m)) hq
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_mul, Nat.cast_add] at hcast
    have he_eq : (((if i = 0 then 1 else 0 : ℕ) : ZMod m)) = e i := by
      dsimp only [e]
      split_ifs <;> simp
    simpa [δ, C, he_eq] using hcast
  have h2δ : ∀ i : Fin n, δ i + δ i = 0 := by
    intro i
    obtain ⟨t, ht⟩ := hδ_mul i
    rw [ht, ← two_mul, ← mul_assoc, h2m', zero_mul]
  have hδδ : ∀ i j : Fin n, δ i * δ j = 0 := by
    intro i j
    obtain ⟨ti, hti⟩ := hδ_mul i
    obtain ⟨tj, htj⟩ := hδ_mul j
    calc δ i * δ j = ((m' : ZMod m) * ti) * ((m' : ZMod m) * tj) := by rw [hti, htj]
      _ = ((m' : ZMod m) * (m' : ZMod m)) * (ti * tj) := by ring
      _ = 0 * (ti * tj) := by rw [hm'_sq]
      _ = 0 := zero_mul _
  have hiter_eq :
      (Ducci.step n (ZMod m))^[d + d] (Ducci.basicTuple n (ZMod m)) =
        (Ducci.step n (ZMod m))^[d] (Ducci.basicTuple n (ZMod m)) :=
    Ducci.iterate_eq_of_len_le_of_per_dvd (by rw [← Ducci.maxLen_def]; omega)
      (by rwa [← Ducci.maxPer_def])
  have hcoeff_all : ∀ s : Fin n,
      (Ducci.coeff n d s : ZMod m) = e s + ((z * m₁ : ℕ) : ZMod m) := by
    intro s
    have h2d : (Ducci.coeff n d s : ZMod m) = (Ducci.coeff n (d + d) s : ZMod m) := by
      have hs : -1 - (-1 - s) = s := by abel
      calc (Ducci.coeff n d s : ZMod m)
          = (Ducci.coeff n d (-1 - (-1 - s)) : ZMod m) := by rw [hs]
        _ = (Ducci.step n (ZMod m))^[d] (Ducci.basicTuple n (ZMod m)) (-1 - s) :=
            (Ducci.iterate_step_basicTuple d (-1 - s)).symm
        _ = (Ducci.step n (ZMod m))^[d + d] (Ducci.basicTuple n (ZMod m)) (-1 - s) := by
            rw [hiter_eq]
        _ = (Ducci.coeff n (d + d) (-1 - (-1 - s)) : ZMod m) :=
            Ducci.iterate_step_basicTuple (d + d) (-1 - s)
        _ = (Ducci.coeff n (d + d) s : ZMod m) := by rw [hs]
    rw [h2d, Ducci.coeff_add n d d s, Nat.cast_sum]
    have hterm : ∀ i : Fin n,
        ((Ducci.coeff n d i * Ducci.coeff n d (s - i) : ℕ) : ZMod m) =
          (e i * e (s - i) + (e i * C + C * e (s - i)) + C * C) +
            ((e i * δ (s - i) + δ i * e (s - i)) + C * (δ i + δ (s - i))) := by
      intro i
      have ha1 : (Ducci.coeff n d i : ZMod m) = e i + C + δ i := by
        dsimp only [δ]; ring
      have ha2 : (Ducci.coeff n d (s - i) : ZMod m) = e (s - i) + C + δ (s - i) := by
        dsimp only [δ]; ring
      rw [Nat.cast_mul, ha1, ha2]
      have h0 : δ i * δ (s - i) = 0 := hδδ i (s - i)
      calc (e i + C + δ i) * (e (s - i) + C + δ (s - i))
          = (e i * e (s - i) + (e i * C + C * e (s - i)) + C * C) +
              ((e i * δ (s - i) + δ i * e (s - i)) + C * (δ i + δ (s - i))) +
              δ i * δ (s - i) := by ring
        _ = (e i * e (s - i) + (e i * C + C * e (s - i)) + C * C) +
              ((e i * δ (s - i) + δ i * e (s - i)) + C * (δ i + δ (s - i))) := by
            rw [h0, add_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum_ee : ∑ i : Fin n, e i * e (s - i) = e s := by
      rw [Finset.sum_eq_single (0 : Fin n)]
      · simp [e]
      · intro i _ hi
        simp [e, hi]
      · intro hmem
        exact absurd (Finset.mem_univ (0 : Fin n)) hmem
    have hsum_eC : ∑ i : Fin n, e i * C = C := by
      rw [Finset.sum_eq_single (0 : Fin n)]
      · simp [e]
      · intro i _ hi
        simp [e, hi]
      · intro hmem
        exact absurd (Finset.mem_univ (0 : Fin n)) hmem
    have hsum_Ce : ∑ i : Fin n, C * e (s - i) = C := by
      rw [Finset.sum_eq_single s]
      · simp [e]
      · intro i _ hi
        have hne : s - i ≠ 0 := sub_ne_zero.mpr hi.symm
        simp [e, hne]
      · intro hmem
        exact absurd (Finset.mem_univ s) hmem
    have hsum_CC : ∑ _i : Fin n, C * C = (n : ZMod m) * (C * C) := by
      simp
    have hsum_eδ : ∑ i : Fin n, e i * δ (s - i) = δ s := by
      rw [Finset.sum_eq_single (0 : Fin n)]
      · simp [e]
      · intro i _ hi
        simp [e, hi]
      · intro hmem
        exact absurd (Finset.mem_univ (0 : Fin n)) hmem
    have hsum_δe : ∑ i : Fin n, δ i * e (s - i) = δ s := by
      rw [Finset.sum_eq_single s]
      · simp [e]
      · intro i _ hi
        have hne : s - i ≠ 0 := sub_ne_zero.mpr hi.symm
        simp [e, hne]
      · intro hmem
        exact absurd (Finset.mem_univ s) hmem
    have hsum_δshift : ∑ i : Fin n, δ (s - i) = ∑ i : Fin n, δ i :=
      Fintype.sum_equiv (Equiv.subLeft s) _ _ fun _ ↦ rfl
    have hsum_Cδ : ∑ i : Fin n, C * (δ i + δ (s - i)) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum_δshift, ← Finset.sum_add_distrib]
      simp [h2δ]
    rw [hsum_ee, hsum_eC, hsum_Ce, hsum_CC, hsum_eδ, hsum_δe, hsum_Cδ, h2δ s, add_zero, add_zero]
    have hz_cast : ((z * m₁ : ℕ) : ZMod m) = (C + C) + (n : ZMod m) * (C * C) := by
      simp only [z, C, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    rw [hz_cast]
    ring
  refine ⟨hz_pos, hz_odd, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff, hcoeff_all 0, Nat.cast_add, Nat.cast_one]
    simp only [e, ↓reduceIte, add_comm]
  · intro s hs
    rw [← ZMod.natCast_eq_natCast_iff, hcoeff_all s]
    simp only [e, hs, ↓reduceIte, zero_add]

/-- For odd `n`, odd `m₁`, `l ≥ 1`, `m = 2 ^ l * m₁`, and any `d` satisfying `d > L_m(n)` and
`P_m(n) ∣ d`, there exists a positive odd natural number `z` such that
`a_{d, 0} ≡ z * m₁ + 1 [MOD m]` and `a_{d, s} ≡ z * m₁ [MOD m]` for all `s ≠ 0`. -/
theorem exists_odd_pos_coeff_modEq {n m l m₁ d : ℕ} [NeZero n]
    (hn : Odd n) (hm₁ : Odd m₁) (hl : 1 ≤ l) (hm : m = 2 ^ l * m₁)
    (hd_gt : Ducci.maxLen n m < d) (hd_dvd : Ducci.maxPer n m ∣ d) :
    ∃ z : ℕ, 0 < z ∧ Odd z ∧
      Ducci.coeff n d 0 ≡ z * m₁ + 1 [MOD m] ∧
      ∀ s : Fin n, s ≠ 0 → Ducci.coeff n d s ≡ z * m₁ [MOD m] := by
  subst hm
  induction l, hl using Nat.le_induction with
  | base =>
    rw [pow_one] at hd_gt hd_dvd ⊢
    obtain ⟨h0, hs⟩ := coeff_modEq_two_mul_odd hn hm₁ hd_gt hd_dvd
    exact ⟨1, Nat.one_pos, odd_one, by simpa using h0, fun s hne ↦ by simpa using hs s hne⟩
  | succ l hl ih =>
    have hm_pos : 0 < 2 ^ (l + 1) * m₁ := Nat.mul_pos (pow_pos (by decide) _) hm₁.pos
    have hm'_pos : 0 < 2 ^ l * m₁ := Nat.mul_pos (pow_pos (by decide) _) hm₁.pos
    have : NeZero (2 ^ (l + 1) * m₁) := NeZero.of_pos hm_pos
    have : NeZero (2 ^ l * m₁) := NeZero.of_pos hm'_pos
    have hdiv : 2 ^ l * m₁ ∣ 2 ^ (l + 1) * m₁ := by
      refine ⟨2, ?_⟩
      rw [pow_succ]
      ring
    have hd_gt' : Ducci.maxLen n (2 ^ l * m₁) < d :=
      lt_of_le_of_lt (Ducci.maxLen_le_of_dvd n hdiv) hd_gt
    have hd_dvd' : Ducci.maxPer n (2 ^ l * m₁) ∣ d :=
      (Ducci.maxPer_dvd_of_dvd n hdiv).trans hd_dvd
    obtain ⟨z', _, hz'_odd, h0', hs'⟩ := ih hd_gt' hd_dvd'
    exact ⟨n * z' ^ 2 * m₁ + 2 * z',
      coeff_modEq_step hn hm₁ hl hd_gt hd_dvd hz'_odd h0' hs'⟩

end Papers.arxiv_2403_05319
