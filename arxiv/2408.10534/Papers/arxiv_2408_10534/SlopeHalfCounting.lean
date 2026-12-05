module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "The Proportion of
   Irreducible p-adic Polynomials", arXiv:2408.10534, https://arxiv.org/abs/2408.10534. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Papers.arxiv_2408_10534.HaarMeasure
public import Papers.arxiv_2408_10534.QuarticHenselClaims

import Mathlib.Data.ZMod.Units

/-!
# Modular Cylinder Counting for Slope-`-1/2` Traceless Quartics

This helper module provides modular congruence lemmas, fiber cardinality lemmas over
`ZMod (p ^ m)`, and exact finite residue-class counts for the ambiguous locus and the Case 1 /
Case 2 Hensel-reducible loci used in proving `Lemma \ref{lemmaSlope0.5}` of `arXiv:2408.10534`.

## Source correspondence

* `new.tex` (`\label{sectionquartics}`, `Lemma \ref{lemmaSlope0.5}`):
  modular residue counts for ambiguous quartics (`ambigSlopeFinset`), Case 1 quartics
  (`case1Finset`), and Case 2 quartics (`case2Finset`).

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial TauCeti TauCeti.Polynomial

namespace Papers.arxiv_2408_10534

namespace SlopeHalfCounting

/-! ### 1. `PadicInt` Divisibility, Polynomial Coefficients, and Fiber Cardinality Helpers -/

section ModularHelpers

private theorem toZMod_eq_zero_iff_dvd_padic {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem toZModPow_eq_iff_pow_dvd_padic {p : ℕ} [Fact p.Prime] (m : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow m x = PadicInt.toZModPow m y ↔ (p : ℤ_[p]) ^ m ∣ (x - y) := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

private theorem pow_dvd_iff_toZModPow_eq_zero {p : ℕ} [Fact p.Prime] (m : ℕ) (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ m ∣ x ↔ PadicInt.toZModPow m x = 0 := by
  simpa using (toZModPow_eq_iff_pow_dvd_padic m x 0).symm

private theorem pow_dvd_of_pow_add_dvd_mul_padic {p : ℕ} [Fact p.Prime] (a b : ℕ) {x : ℤ_[p]}
    (h : (p : ℤ_[p]) ^ (a + b) ∣ (p : ℤ_[p]) ^ a * x) :
    (p : ℤ_[p]) ^ b ∣ x := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero a hp0)).mp h

/-- If `p ^ n ∣ x * y` in `ℤ_[p]` and `p ∤ y`, then `p ^ n ∣ x`. -/
theorem pow_dvd_of_pow_dvd_mul_not_dvd_padic {p : ℕ} [Fact p.Prime] (n : ℕ)
    {x y : ℤ_[p]} (h : (p : ℤ_[p]) ^ n ∣ x * y) (hy : ¬ (p : ℤ_[p]) ∣ y) :
    (p : ℤ_[p]) ^ n ∣ x := by
  induction n generalizing x with
  | zero => rw [pow_zero]; exact one_dvd x
  | succ n ih =>
    have hp_dvd : (p : ℤ_[p]) ∣ x * y :=
      (dvd_pow_self (p : ℤ_[p]) (Nat.succ_ne_zero n)).trans h
    rcases PadicInt.prime_p.dvd_or_dvd hp_dvd with ⟨x₁, rfl⟩ | hpy
    · have hn : (p : ℤ_[p]) ^ n ∣ x₁ * y := by
        rw [pow_succ', mul_assoc] at h
        have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
        exact (mul_dvd_mul_iff_left hp0).mp h
      rw [pow_succ']; exact mul_dvd_mul_left (p : ℤ_[p]) (ih hn)
    · exact absurd hpy hy

/-- For odd prime `p`, `p ^ (r + 1) ∣ 2 * p * (A - A')` implies `p ^ r ∣ A - A'`. -/
theorem pow_2k_add_dvd_sub_padic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (r : ℕ) {A A' : ℤ_[p]} (h : (p : ℤ_[p]) ^ (r + 1) ∣ 2 * (p : ℤ_[p]) * (A - A')) :
    (p : ℤ_[p]) ^ r ∣ (A - A') := by
  rw [show 2 * (p : ℤ_[p]) * (A - A') = (p : ℤ_[p]) * (2 * (A - A')) by ring,
    show r + 1 = 1 + r by omega] at h
  exact (isUnit_two_padicInt hp2).dvd_mul_left.mp
    (pow_dvd_of_pow_add_dvd_mul_padic 1 r (by simpa [pow_one] using h))

/-- An element of `ℤ_[p]` divisible by `p ^ k` for all `k` is zero. -/
theorem eq_zero_of_forall_pow_dvd_padic {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (h : ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ x) : x = 0 := by
  by_contra hx
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr hx)
  have hle : ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow x k).mpr (Ideal.mem_span_singleton.mpr (h k))
  linarith

private theorem map_toZModPow_of_le_poly {p : ℕ} [Fact p.Prime] {m n : ℕ} (h : m ≤ n)
    {f g : ℤ_[p][X]}
    (hcongr : f.map (PadicInt.toZModPow n) = g.map (PadicInt.toZModPow n)) :
    f.map (PadicInt.toZModPow m) = g.map (PadicInt.toZModPow m) := by
  rw [← PadicInt.zmod_cast_comp_toZModPow m n h, ← Polynomial.map_map, ← Polynomial.map_map,
    hcongr]

/-- Coefficient divisibility `p ^ k ∣ f.coeff i - g.coeff i` from polynomial congruence mod `p ^ m`.
-/
theorem dvd_coeff_sub_of_map_toZModPow_eq {p : ℕ} [Fact p.Prime] {m k : ℕ} (hk : k ≤ m)
    {f g : ℤ_[p][X]}
    (hcongr : f.map (PadicInt.toZModPow m) = g.map (PadicInt.toZModPow m)) (i : ℕ) :
    (p : ℤ_[p]) ^ k ∣ (f.coeff i - g.coeff i) := by
  have hi := congrArg (fun q : (ZMod (p ^ m))[X] ↦ q.coeff i) hcongr
  rw [coeff_map, coeff_map, toZModPow_eq_iff_pow_dvd_padic] at hi
  exact (pow_dvd_pow (p : ℤ_[p]) hk).trans hi

/-- Lower coefficients (`X^2`, `X^1`, `X^0`) of `quarticDiffSqPoly p 0 A B C`. -/
theorem coeff_quarticDiffSqPoly_zero {p : ℕ} [Fact p.Prime] (A B C : ℤ_[p]) :
    (quarticDiffSqPoly p 0 A B C).coeff 2 =
        2 * (p : ℤ_[p]) * A - (p : ℤ_[p]) ^ 2 * B ^ 2 ∧
      (quarticDiffSqPoly p 0 A B C).coeff 1 = -2 * (p : ℤ_[p]) ^ 2 * B * C ∧
      (quarticDiffSqPoly p 0 A B C).coeff 0 =
        (p : ℤ_[p]) ^ 2 * (A ^ 2 - C ^ 2) := by
  rw [quarticDiffSqPoly_eq_expanded]
  simp only [add_zero, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num <;> ring

/-- Higher coefficients (`n ≥ 3`) of `quarticDiffSqPoly p ζ A B C`. -/
theorem coeff_quarticDiffSqPoly_ge_three {p : ℕ} [Fact p.Prime] (ζ A B C : ℤ_[p])
    {n : ℕ} (hn : 3 ≤ n) :
    (quarticDiffSqPoly p ζ A B C).coeff n = if n = 4 then 1 else 0 := by
  rw [quarticDiffSqPoly_eq_expanded]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hn2 : n ≠ 2 := by omega
  simp only [hn0, hn1, hn2, ↓reduceIte, add_zero]

/-- Higher coefficients (`n ≥ 3`) of `tracelessMonicOfCoeff 4 c`. -/
theorem coeff_tracelessMonicOfCoeff_four_ge_three {R : Type*} [CommRing R]
    (c : Fin 3 → R) {n : ℕ} (hn : 3 ≤ n) :
    (tracelessMonicOfCoeff 4 c).coeff n = if n = 4 then 1 else 0 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · simp [coeff_tracelessMonicOfCoeff_sub_one (by decide : 1 ≤ 4)]
  · rcases eq_or_lt_of_le (show 4 ≤ n by omega) with rfl | hn5
    · simp [tracelessMonicOfCoeff_def, coeff_monicOfCoeff_self]
    · have hdeg : (tracelessMonicOfCoeff 4 c).natDegree ≤ 4 := by
        nontriviality R
        exact (natDegree_tracelessMonicOfCoeff 4 c).le
      rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hn5)]
      simp [show n ≠ 4 by omega]

/-- Coefficientwise characterization of `tracelessMonicOfCoeff 4 c ≡ quarticDiffSqPoly p 0 A B C
(mod p ^ m)`. -/
theorem tracelessMonicOfCoeff_four_map_eq_diffSq_iff {p : ℕ} [Fact p.Prime]
    (m : ℕ) (c : Fin 3 → ℤ_[p]) (A B C : ℤ_[p]) :
    (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow m) =
        (quarticDiffSqPoly p 0 A B C).map (PadicInt.toZModPow m) ↔
      PadicInt.toZModPow m (c 0) =
          PadicInt.toZModPow m ((p : ℤ_[p]) ^ 2 * (A ^ 2 - C ^ 2)) ∧
        PadicInt.toZModPow m (c 1) =
          PadicInt.toZModPow m (-2 * (p : ℤ_[p]) ^ 2 * B * C) ∧
        PadicInt.toZModPow m (c 2) =
          PadicInt.toZModPow m (2 * (p : ℤ_[p]) * A - (p : ℤ_[p]) ^ 2 * B ^ 2) := by
  have hc0 : (tracelessMonicOfCoeff 4 c).coeff 0 = c 0 :=
    coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨0, by decide⟩
  have hc1 : (tracelessMonicOfCoeff 4 c).coeff 1 = c 1 :=
    coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨1, by decide⟩
  have hc2 : (tracelessMonicOfCoeff 4 c).coeff 2 = c 2 :=
    coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨2, by decide⟩
  obtain ⟨hd2, hd1, hd0⟩ := coeff_quarticDiffSqPoly_zero A B C
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congrArg (fun q : (ZMod (p ^ m))[X] ↦ q.coeff 0) h
      simpa only [coeff_map, hc0, hd0] using h0
    · have h1 := congrArg (fun q : (ZMod (p ^ m))[X] ↦ q.coeff 1) h
      simpa only [coeff_map, hc1, hd1] using h1
    · have h2 := congrArg (fun q : (ZMod (p ^ m))[X] ↦ q.coeff 2) h
      simpa only [coeff_map, hc2, hd2] using h2
  · rintro ⟨h0, h1, h2⟩
    ext n
    rw [coeff_map, coeff_map]
    rcases lt_or_ge n 3 with hn3 | hn3
    · interval_cases n
      · simpa only [hc0, hd0] using h0
      · simpa only [hc1, hd1] using h1
      · simpa only [hc2, hd2] using h2
    · rw [coeff_tracelessMonicOfCoeff_four_ge_three c hn3,
        coeff_quarticDiffSqPoly_ge_three 0 A B C hn3]

/-- Coefficientwise characterization of `tracelessMonicOfCoeff 4 r` matching
`(quarticDiffSqPoly p 0 A B C).map (PadicInt.toZModPow m)`. -/
theorem tracelessMonicOfCoeff_zmod_eq_diffSq_iff {p : ℕ} [Fact p.Prime]
    (m : ℕ) (r : Fin 3 → ZMod (p ^ m)) (A B C : ℤ_[p]) :
    tracelessMonicOfCoeff 4 r =
        (quarticDiffSqPoly p 0 A B C).map (PadicInt.toZModPow m) ↔
      r 0 = PadicInt.toZModPow m ((p : ℤ_[p]) ^ 2 * (A ^ 2 - C ^ 2)) ∧
        r 1 = PadicInt.toZModPow m (-2 * (p : ℤ_[p]) ^ 2 * B * C) ∧
        r 2 = PadicInt.toZModPow m (2 * (p : ℤ_[p]) * A - (p : ℤ_[p]) ^ 2 * B ^ 2) := by
  have hsurj : ∀ i : Fin 3, ∃ x : ℤ_[p], PadicInt.toZModPow m x = r i :=
    fun i ↦ ZMod.ringHom_surjective (PadicInt.toZModPow m) (r i)
  choose c hc using hsurj
  have hmap : (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow m) =
      tracelessMonicOfCoeff 4 r := by
    rw [map_tracelessMonicOfCoeff]
    congr 1
    exact funext hc
  rw [← hmap, tracelessMonicOfCoeff_four_map_eq_diffSq_iff m c A B C]
  simp only [hc]

/-- Cancellation of `C (p ^ s)` in polynomial congruences modulo `p ^ (s + r)`. -/
theorem map_C_pow_mul_eq_iff {p : ℕ} [Fact p.Prime] (s r : ℕ) (f g : ℤ_[p][X]) :
    (C ((p : ℤ_[p]) ^ s) * f).map (PadicInt.toZModPow (s + r)) =
        (C ((p : ℤ_[p]) ^ s) * g).map (PadicInt.toZModPow (s + r)) ↔
      f.map (PadicInt.toZModPow r) = g.map (PadicInt.toZModPow r) := by
  simp only [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff, coeff_map, coeff_C_mul,
    toZModPow_eq_iff_pow_dvd_padic, ← mul_sub]
  refine forall_congr' fun i ↦ ⟨fun h ↦ pow_dvd_of_pow_add_dvd_mul_padic s r h, fun h ↦ ?_⟩
  rw [pow_add]
  exact mul_dvd_mul_left _ h

/-- An element of `ZMod (p ^ m)` (`1 ≤ m`) is a unit iff `p` does not divide its canonical rep. -/
theorem zmod_pow_isUnit_iff_not_dvd_padic {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (z : ZMod (p ^ m)) :
    IsUnit z ↔ ¬ p ∣ z.val := by
  have hp : p.Prime := Fact.out
  have hne : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < m), Nat.coprime_comm,
    hp.coprime_iff_not_dvd]

/-- For `1 ≤ m`, `p ∤ x` in `ℤ_[p]` iff `PadicInt.toZModPow m x` is a unit. -/
theorem not_dvd_padic_iff_isUnit_toZModPow {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (x : ℤ_[p]) :
    ¬ (p : ℤ_[p]) ∣ x ↔ IsUnit (PadicInt.toZModPow m x) := by
  have hp : p.Prime := Fact.out
  have hne1 : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
  have hneM : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  rw [zmod_pow_isUnit_iff_not_dvd_padic hm, ← pow_one (p : ℤ_[p]), pow_dvd_iff_toZModPow_eq_zero,
    ← PadicInt.cast_toZModPow 1 m hm x]
  set z : ZMod (p ^ m) := PadicInt.toZModPow m x
  have hcast : (ZMod.cast z : ZMod (p ^ 1)) = ((z.val : ℕ) : ZMod (p ^ 1)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [ZMod.cast_natCast (pow_dvd_pow p hm)]
  rw [hcast, ZMod.natCast_eq_zero_iff, pow_one]

/-- For `1 ≤ m`, `p ∣ x` in `ℤ_[p]` iff `(p : ZMod (p ^ m)) ∣ PadicInt.toZModPow m x`. -/
theorem dvd_padic_iff_p_dvd_toZModPow {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m)
    (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ x ↔ (p : ZMod (p ^ m)) ∣ PadicInt.toZModPow m x := by
  have hp : p.Prime := Fact.out
  have hne : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  constructor
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast]
    exact dvd_mul_right _ _
  · rintro ⟨q, hq⟩
    obtain ⟨y, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow m) q
    have hp_cast : (p : ZMod (p ^ m)) = PadicInt.toZModPow m (p : ℤ_[p]) :=
      (map_natCast (PadicInt.toZModPow m) p).symm
    rw [hp_cast, ← map_mul, toZModPow_eq_iff_pow_dvd_padic] at hq
    have hp_dvd : (p : ℤ_[p]) ∣ x - (p : ℤ_[p]) * y :=
      (dvd_pow_self (p : ℤ_[p]) (by omega : m ≠ 0)).trans hq
    simpa using dvd_add hp_dvd (dvd_mul_right (p : ℤ_[p]) y)

/-- Fiber cardinality `p ^ (n - m)` of `ZMod.castHom` from `ZMod (p ^ n)` to `ZMod (p ^ m)`. -/
theorem card_filter_castHom_eq {p m n : ℕ} [Fact p.Prime] (h : m ≤ n)
    (y : ZMod (p ^ m)) :
    ((Finset.univ : Finset (ZMod (p ^ n))).filter fun x ↦
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x = y).card = p ^ (n - m) := by
  have hp : p.Prime := Fact.out
  let f : ZMod (p ^ n) →+* ZMod (p ^ m) := ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
  let fib : ZMod (p ^ m) → Finset (ZMod (p ^ n)) := fun z ↦
    Finset.univ.filter fun x ↦ f x = z
  have hfib_eq : ∀ z : ZMod (p ^ m), (fib z).card = (fib 0).card := by
    intro z
    obtain ⟨x₀, rfl⟩ := ZMod.ringHom_surjective f z
    refine Finset.card_bij (fun x _ ↦ x - x₀) (fun x hx ↦ ?_)
      (fun a _ b _ hab ↦ sub_left_inj.mp hab) (fun x hx ↦ ?_)
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, by rw [map_sub, hx.2, sub_self]⟩
    · rw [Finset.mem_filter] at hx
      refine ⟨x + x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right x x₀⟩
      rw [map_add, hx.2, zero_add]
  have hsum : (Finset.univ : Finset (ZMod (p ^ n))).card =
      ∑ z : ZMod (p ^ m), (fib z).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [Finset.card_univ, ZMod.card, Finset.sum_congr rfl (fun z _ ↦ hfib_eq z),
    Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum
  have hpow : p ^ n = p ^ m * p ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have h0 : (fib 0).card = p ^ (n - m) :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos m) (hsum.symm.trans hpow)
  exact (hfib_eq y).trans h0

/-- Preimage cardinality `p ^ (n - m) * U.card` under `ZMod.castHom` for
`U : Finset (ZMod (p ^ m))`. -/
theorem card_filter_castHom_mem {p m n : ℕ} [Fact p.Prime] (h : m ≤ n)
    (U : Finset (ZMod (p ^ m))) :
    ((Finset.univ : Finset (ZMod (p ^ n))).filter fun x ↦
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x ∈ U).card =
      p ^ (n - m) * U.card := by
  let f : ZMod (p ^ n) →+* ZMod (p ^ m) := ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
  have hunion : ((Finset.univ : Finset (ZMod (p ^ n))).filter fun x ↦ f x ∈ U) =
      U.biUnion fun y ↦ Finset.univ.filter fun x ↦ f x = y := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hx ↦ ⟨f x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy⟩
  rw [hunion, Finset.card_biUnion]
  · change ∑ y ∈ U, ((Finset.univ : Finset (ZMod (p ^ n))).filter fun x ↦
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x = y).card = p ^ (n - m) * U.card
    simp_rw [card_filter_castHom_eq h, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro y₁ _ y₂ _ hne
    exact Finset.disjoint_left.mpr fun x h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

/-- Coordinatewise projection from `Fin 3 → ZMod (p ^ n)` to `Fin 3 → ZMod (p ^ m)` for `m ≤ n`. -/
def projPi {p m n : ℕ} (h : m ≤ n) :
    (Fin 3 → ZMod (p ^ n)) → (Fin 3 → ZMod (p ^ m)) :=
  fun r i ↦ ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (r i)

/-- Fiber cardinality `p ^ (3 * (n - m))` of `projPi` on `Fin 3 → ZMod (p ^ n)`. -/
theorem card_filter_projPi_eq {p m n : ℕ} [Fact p.Prime] (h : m ≤ n)
    (y : Fin 3 → ZMod (p ^ m)) :
    ((Finset.univ : Finset (Fin 3 → ZMod (p ^ n))).filter fun r ↦ projPi h r = y).card =
      p ^ (3 * (n - m)) := by
  have heq : ((Finset.univ : Finset (Fin 3 → ZMod (p ^ n))).filter fun r ↦ projPi h r = y) =
      Fintype.piFinset fun i : Fin 3 ↦
        (Finset.univ : Finset (ZMod (p ^ n))).filter fun x ↦
          ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x = y i := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, projPi,
      funext_iff]
  rw [heq, Fintype.card_piFinset]
  simp_rw [card_filter_castHom_eq h, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, mul_comm]

/-- Preimage cardinality `p ^ (3 * (n - m)) * S.card` under `projPi`. -/
theorem card_filter_projPi_mem {p m n : ℕ} [Fact p.Prime] (h : m ≤ n)
    (S : Finset (Fin 3 → ZMod (p ^ m))) :
    ((Finset.univ : Finset (Fin 3 → ZMod (p ^ n))).filter fun r ↦ projPi h r ∈ S).card =
      p ^ (3 * (n - m)) * S.card := by
  have hunion : ((Finset.univ : Finset (Fin 3 → ZMod (p ^ n))).filter fun r ↦ projPi h r ∈ S) =
      S.biUnion fun y ↦ Finset.univ.filter fun r ↦ projPi h r = y := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hr ↦ ⟨projPi h r, hr, rfl⟩, fun ⟨y, hy, hry⟩ ↦ hry ▸ hy⟩
  rw [hunion, Finset.card_biUnion]
  · change ∑ y ∈ S, ((Finset.univ : Finset (Fin 3 → ZMod (p ^ n))).filter fun r ↦
      projPi h r = y).card = p ^ (3 * (n - m)) * S.card
    simp_rw [card_filter_projPi_eq h, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro y₁ _ y₂ _ hne
    exact Finset.disjoint_left.mpr fun r h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

/-- Pigeonhole lift: if `projPi h` maps `S_high` into `S_low` and `S_high` achieves the full
preimage cardinality `p ^ (3 * (n - m)) * S_low.card`, then `projPi h r ∈ S_low` implies
`r ∈ S_high`. -/
theorem mem_of_projPi_mem_of_card {p m n : ℕ} [Fact p.Prime] (h : m ≤ n)
    (S_low : Finset (Fin 3 → ZMod (p ^ m))) (S_high : Finset (Fin 3 → ZMod (p ^ n)))
    (hproj : ∀ r ∈ S_high, projPi h r ∈ S_low)
    (hcard : S_high.card = p ^ (3 * (n - m)) * S_low.card)
    {r : Fin 3 → ZMod (p ^ n)} (hr : projPi h r ∈ S_low) :
    r ∈ S_high := by
  have hsub : S_high ⊆ (Finset.univ : Finset (Fin 3 → ZMod (p ^ n))).filter
      fun x ↦ projPi h x ∈ S_low :=
    fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hproj x hx⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_filter_projPi_mem h, hcard])
  exact heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩

end ModularHelpers

/-! ### 2. Ambiguous Locus, Case 1, and Case 2 Modular Cylinder Counting -/

section CaseCounting

/-- Splits `quarticDiffSqPoly p 0 A (p ^ k * b) (p ^ k * c)` into
`(X^2 + p A)^2 - p^(2k+2)(bX+c)^2`. -/
theorem quarticDiffSqPoly_split_pow {p : ℕ} [Fact p.Prime] (k : ℕ) (A b c : ℤ_[p]) :
    quarticDiffSqPoly p 0 A ((p : ℤ_[p]) ^ k * b) ((p : ℤ_[p]) ^ k * c) =
      quarticDiffSqPoly p 0 A 0 0 -
        C ((p : ℤ_[p]) ^ (2 * k + 2)) * (C b * X + C c) ^ 2 := by
  rw [quarticDiffSqPoly_def, quarticDiffSqPoly_def]
  simp only [map_zero, zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero, map_mul, map_pow, map_natCast,
    show 2 * k + 2 = 2 + k + k by omega, pow_add]
  ring

/-- Congruence `A ≡ A' (mod p ^ m)` lifts `(X^2 + p A)^2 ≡ (X^2 + p A')^2 (mod p ^ (m + 1))`. -/
theorem quarticDiffSqPoly_zero_zero_congr_of_toZModPow {p : ℕ} [Fact p.Prime]
    {m : ℕ} {A A' : ℤ_[p]} (hA : PadicInt.toZModPow m A = PadicInt.toZModPow m A') :
    (quarticDiffSqPoly p 0 A 0 0).map (PadicInt.toZModPow (m + 1)) =
      (quarticDiffSqPoly p 0 A' 0 0).map (PadicInt.toZModPow (m + 1)) := by
  rw [toZModPow_eq_iff_pow_dvd_padic] at hA
  have hpA : PadicInt.toZModPow (m + 1) ((p : ℤ_[p]) * A + 0) =
      PadicInt.toZModPow (m + 1) ((p : ℤ_[p]) * A' + 0) := by
    rw [toZModPow_eq_iff_pow_dvd_padic,
      show ((p : ℤ_[p]) * A + 0) - ((p : ℤ_[p]) * A' + 0) = (p : ℤ_[p]) * (A - A') by ring,
      pow_succ']
    exact mul_dvd_mul_left (p : ℤ_[p]) hA
  rw [quarticDiffSqPoly_def, quarticDiffSqPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X,
    Polynomial.map_C, hpA]

/-- For an odd prime `p`, `2 ∣ p - 1`. -/
theorem two_dvd_prime_sub_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : 2 ∣ p - 1 := by
  have hp : p.Prime := Fact.out
  exact even_iff_two_dvd.mp (hp.even_sub_one hp2)

/-- Arbitrary `ℤ_[p]` lift of a residue class in `ZMod (p ^ m)`. -/
noncomputable def liftZModPow (p m : ℕ) [Fact p.Prime] (a : ZMod (p ^ m)) : ℤ_[p] :=
  Classical.choose (ZMod.ringHom_surjective (PadicInt.toZModPow m) a)

/-- Reduction modulo `p ^ m` of `liftZModPow p m a` is `a`. -/
theorem toZModPow_liftZModPow {p m : ℕ} [Fact p.Prime] (a : ZMod (p ^ m)) :
    PadicInt.toZModPow m (liftZModPow p m a) = a :=
  Classical.choose_spec (ZMod.ringHom_surjective (PadicInt.toZModPow m) a)

/-- Unit residues modulo `p ^ (j - 1)` indexing the ambiguous quartic classes modulo `p ^ j`. -/
noncomputable def ambigFiberA (p j : ℕ) [Fact p.Prime] :
    Finset (ZMod (p ^ (j - 1))) :=
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (j - 1)) := ⟨pow_ne_zero (j - 1) hp.ne_zero⟩
  Finset.univ.filter IsUnit

/-- Cardinality of `ambigFiberA p j` is `p ^ (j - 2) * (p - 1)` for `2 ≤ j`. -/
theorem card_ambigFiberA {p j : ℕ} [Fact p.Prime] (hj : 2 ≤ j) :
    (ambigFiberA p j).card = p ^ (j - 2) * (p - 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (j - 1)) := ⟨pow_ne_zero (j - 1) hp.ne_zero⟩
  have h1 : 1 ≤ j - 1 := by omega
  have heq : ambigFiberA p j = (Finset.univ : Finset (ZMod (p ^ (j - 1)))).filter
      fun x ↦ ZMod.castHom (pow_dvd_pow p h1) (ZMod (p ^ 1)) x ∈
        ((Finset.univ : Finset (ZMod (p ^ 1))).erase 0) := by
    ext x
    simp only [ambigFiberA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      ne_eq, and_true, zmod_pow_isUnit_iff_not_dvd_padic h1]
    have hcast : ZMod.castHom (pow_dvd_pow p h1) (ZMod (p ^ 1)) x =
        ((x.val : ℕ) : ZMod (p ^ 1)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]
    rw [hcast, ZMod.natCast_eq_zero_iff, pow_one]
  rw [heq, card_filter_castHom_mem h1, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card, pow_one, show j - 1 - 1 = j - 2 by omega]

/-- Lower coefficient tuple modulo `p ^ j` of `(X ^ 2 + p * A) ^ 2` at `a`. -/
noncomputable def ambigCombine (p j : ℕ) [Fact p.Prime] (a : ZMod (p ^ (j - 1))) :
    Fin 3 → ZMod (p ^ j) :=
  fun i : Fin 3 ↦
    ((quarticDiffSqPoly p 0 (liftZModPow p (j - 1) a) 0 0).map
      (PadicInt.toZModPow j)).coeff (i : ℕ)

/-- Finite set of ambiguous traceless quartic coefficient tuples modulo `p ^ j`. -/
noncomputable def ambigSlopeFinset (p j : ℕ) [Fact p.Prime] :
    Finset (Fin 3 → ZMod (p ^ j)) :=
  (ambigFiberA p j).image (ambigCombine p j)

/-- Reconstructs the modular quartic polynomial associated with `ambigCombine p j a`. -/
theorem tracelessMonicOfCoeff_ambigCombine {p j : ℕ} [Fact p.Prime]
    (a : ZMod (p ^ (j - 1))) :
    tracelessMonicOfCoeff 4 (ambigCombine p j a) =
      (quarticDiffSqPoly p 0 (liftZModPow p (j - 1) a) 0 0).map (PadicInt.toZModPow j) := by
  ext n
  rcases lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · exact coeff_tracelessMonicOfCoeff_lt (n := 4) (ambigCombine p j a) ⟨0, by decide⟩
    · exact coeff_tracelessMonicOfCoeff_lt (n := 4) (ambigCombine p j a) ⟨1, by decide⟩
    · exact coeff_tracelessMonicOfCoeff_lt (n := 4) (ambigCombine p j a) ⟨2, by decide⟩
  · rw [coeff_tracelessMonicOfCoeff_four_ge_three (ambigCombine p j a) hn3,
      coeff_map, coeff_quarticDiffSqPoly_ge_three]
    · split_ifs <;> simp only [map_one, map_zero]
    · exact hn3

/-- Membership characterization of `ambigSlopeFinset p j`. -/
theorem mem_ambigSlopeFinset_iff {p j : ℕ} [Fact p.Prime] (hj : 2 ≤ j)
    (r : Fin 3 → ZMod (p ^ j)) :
    r ∈ ambigSlopeFinset p j ↔
      ∃ A : ℤ_[p], ¬ (p : ℤ_[p]) ∣ A ∧
        tracelessMonicOfCoeff 4 r =
          (quarticDiffSqPoly p 0 A 0 0).map (PadicInt.toZModPow j) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (j - 1)) := ⟨pow_ne_zero (j - 1) hp.ne_zero⟩
  have h1 : 1 ≤ j - 1 := by omega
  rw [ambigSlopeFinset, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨liftZModPow p (j - 1) a, ?_, tracelessMonicOfCoeff_ambigCombine a⟩
    rw [not_dvd_padic_iff_isUnit_toZModPow h1, toZModPow_liftZModPow]
    exact (Finset.mem_filter.mp ha).2
  · rintro ⟨A, hA_not, hpoly⟩
    let a : ZMod (p ^ (j - 1)) := PadicInt.toZModPow (j - 1) A
    have ha_mem : a ∈ ambigFiberA p j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (not_dvd_padic_iff_isUnit_toZModPow h1 A).mp hA_not⟩
    refine ⟨a, ha_mem, ?_⟩
    set A₀ := liftZModPow p (j - 1) a
    have hA_congr : PadicInt.toZModPow (j - 1) A₀ = PadicInt.toZModPow (j - 1) A :=
      toZModPow_liftZModPow a
    have hj_eq : j - 1 + 1 = j := by omega
    have h00 : (quarticDiffSqPoly p 0 A₀ 0 0).map (PadicInt.toZModPow j) =
        (quarticDiffSqPoly p 0 A 0 0).map (PadicInt.toZModPow j) := by
      rw [← hj_eq]
      exact quarticDiffSqPoly_zero_zero_congr_of_toZModPow hA_congr
    have htr : tracelessMonicOfCoeff 4 (ambigCombine p j a) = tracelessMonicOfCoeff 4 r := by
      rw [tracelessMonicOfCoeff_ambigCombine a, h00, ← hpoly]
    ext i
    have hi := congrArg (fun f : (ZMod (p ^ j))[X] ↦ f.coeff (i : ℕ)) htr
    simpa only [coeff_tracelessMonicOfCoeff_lt] using hi

/-- Cardinality of `ambigSlopeFinset p j` is `p ^ (j - 2) * (p - 1)` for odd `p` and `2 ≤ j`. -/
theorem card_ambigSlopeFinset {p j : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hj : 2 ≤ j) :
    (ambigSlopeFinset p j).card = p ^ (j - 2) * (p - 1) := by
  rw [ambigSlopeFinset, Finset.card_image_of_injOn, card_ambigFiberA hj]
  intro a₁ _ a₂ _ h
  rw [← toZModPow_liftZModPow a₁, ← toZModPow_liftZModPow a₂, toZModPow_eq_iff_pow_dvd_padic]
  set A₁ := liftZModPow p (j - 1) a₁
  set A₂ := liftZModPow p (j - 1) a₂
  have hpoly : (quarticDiffSqPoly p 0 A₁ 0 0).map (PadicInt.toZModPow j) =
      (quarticDiffSqPoly p 0 A₂ 0 0).map (PadicInt.toZModPow j) := by
    rw [← tracelessMonicOfCoeff_ambigCombine a₁, ← tracelessMonicOfCoeff_ambigCombine a₂, h]
  have hdvd := dvd_coeff_sub_of_map_toZModPow_eq le_rfl hpoly 2
  obtain ⟨hc1, _, _⟩ := coeff_quarticDiffSqPoly_zero A₁ 0 0
  obtain ⟨hc2, _, _⟩ := coeff_quarticDiffSqPoly_zero A₂ 0 0
  rw [hc1, hc2, show (j : ℕ) = (j - 1) + 1 by omega] at hdvd
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] at hdvd
  rw [show 2 * (p : ℤ_[p]) * A₁ - 2 * (p : ℤ_[p]) * A₂ =
    2 * (p : ℤ_[p]) * (A₁ - A₂) by ring] at hdvd
  exact pow_2k_add_dvd_sub_padic hp2 (j - 1) hdvd

/-- Residue pairs `(b, c)` modulo `p ^ s` with `c` a unit for Case 1 squares. -/
noncomputable def case1Pairs (p s : ℕ) [Fact p.Prime] :
    Finset (ZMod (p ^ s) × ZMod (p ^ s)) :=
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  (Finset.univ : Finset (ZMod (p ^ s))) ×ˢ
    ((Finset.univ : Finset (ZMod (p ^ s))).filter IsUnit)

/-- Image of `case1Pairs p s` under `(b, c) ↦ (C b * X + C c) ^ 2` in `(ZMod (p ^ s))[X]`. -/
noncomputable def case1QuadImage (p s : ℕ) [Fact p.Prime] :
    Finset ((ZMod (p ^ s))[X]) :=
  (case1Pairs p s).image fun x : ZMod (p ^ s) × ZMod (p ^ s) ↦ (C x.1 * X + C x.2) ^ 2

/-- Cardinality of `case1QuadImage p 1` is `p * (p - 1) / 2` for odd prime `p`. -/
theorem card_case1QuadImage_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (case1QuadImage p 1).card = p * (p - 1) / 2 :=
  card_image_linear_sq_case1_one p hp2

/-- Cardinality of `case1QuadImage p 2` is `p ^ 3 * (p - 1) / 2` for odd prime `p`. -/
theorem card_case1QuadImage_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (case1QuadImage p 2).card = p ^ 3 * (p - 1) / 2 :=
  card_image_linear_sq_case1_two p hp2

/-- Chosen `ℤ_[p] × ℤ_[p]` lift `(b, c)` for a quadratic square `q ∈ case1QuadImage p s`. -/
noncomputable def liftCase1Quad (p s : ℕ) [Fact p.Prime]
    (q : (ZMod (p ^ s))[X]) : ℤ_[p] × ℤ_[p] :=
  if h : q ∈ case1QuadImage p s then
    let x := Classical.choose (Finset.mem_image.mp h)
    let b := Classical.choose (ZMod.ringHom_surjective (PadicInt.toZModPow s) x.1)
    let c := Classical.choose (ZMod.ringHom_surjective (PadicInt.toZModPow s) x.2)
    (b, c)
  else (0, 0)

/-- Specification of `liftCase1Quad`: `c` is a `p`-adic unit and `(C b * X + C c) ^ 2` reduces
to `q`. -/
theorem liftCase1Quad_spec {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {q : (ZMod (p ^ s))[X]} (hq : q ∈ case1QuadImage p s) :
    ¬ (p : ℤ_[p]) ∣ (liftCase1Quad p s q).2 ∧
      ((C (liftCase1Quad p s q).1 * X + C (liftCase1Quad p s q).2) ^ 2).map
        (PadicInt.toZModPow s) = q := by
  dsimp only [liftCase1Quad]
  split_ifs
  set x := Classical.choose (Finset.mem_image.mp hq)
  have hx := Classical.choose_spec (Finset.mem_image.mp hq)
  have hb := Classical.choose_spec (ZMod.ringHom_surjective (PadicInt.toZModPow s) x.1)
  have hc := Classical.choose_spec (ZMod.ringHom_surjective (PadicInt.toZModPow s) x.2)
  refine ⟨?_, ?_⟩
  · rw [not_dvd_padic_iff_isUnit_toZModPow hs, hc]
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hx.1).2).2
  · simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, hb, hc]
    exact hx.2

/-- Fiber of Case 1 base parameters `A` modulo `p ^ (2 * k + 1 + s)` projecting into `U`. -/
noncomputable def case1FiberA (p k s : ℕ) [Fact p.Prime]
    (U : ZMod (p ^ 1) → Finset (ZMod (p ^ 1))) (q : (ZMod (p ^ s))[X]) :
    Finset (ZMod (p ^ (2 * k + 1 + s))) :=
  Finset.univ.filter fun a ↦
    ZMod.castHom (pow_dvd_pow p (by omega : 1 ≤ 2 * k + 1 + s)) (ZMod (p ^ 1)) a ∈
      U (PadicInt.toZModPow 1 (liftCase1Quad p s q).2)

/-- Lower coefficient tuple modulo `p ^ (2 * k + 2 + s)` of `quarticDiffSqPoly` in Case 1. -/
noncomputable def case1Combine (p k s : ℕ) [Fact p.Prime]
    (q : (ZMod (p ^ s))[X]) (a : ZMod (p ^ (2 * k + 1 + s))) :
    Fin 3 → ZMod (p ^ (2 * k + 2 + s)) :=
  fun i : Fin 3 ↦
    ((quarticDiffSqPoly p 0 (liftZModPow p (2 * k + 1 + s) a)
      ((p : ℤ_[p]) ^ k * (liftCase1Quad p s q).1)
      ((p : ℤ_[p]) ^ k * (liftCase1Quad p s q).2)).map
        (PadicInt.toZModPow (2 * k + 2 + s))).coeff (i : ℕ)

/-- Finite set of Case 1 reducible traceless quartic tuples modulo `p ^ (2 * k + 2 + s)`. -/
noncomputable def case1Finset (p k s : ℕ) [Fact p.Prime]
    (U : ZMod (p ^ 1) → Finset (ZMod (p ^ 1))) :
    Finset (Fin 3 → ZMod (p ^ (2 * k + 2 + s))) :=
  (case1QuadImage p s).biUnion fun q ↦
    (case1FiberA p k s U q).image (case1Combine p k s q)

/-- Reconstructs the modular quartic polynomial associated with `case1Combine p k s q a`. -/
theorem tracelessMonicOfCoeff_case1Combine {p k s : ℕ} [Fact p.Prime]
    (q : (ZMod (p ^ s))[X]) (a : ZMod (p ^ (2 * k + 1 + s))) :
    tracelessMonicOfCoeff 4 (case1Combine p k s q a) =
      (quarticDiffSqPoly p 0 (liftZModPow p (2 * k + 1 + s) a)
        ((p : ℤ_[p]) ^ k * (liftCase1Quad p s q).1)
        ((p : ℤ_[p]) ^ k * (liftCase1Quad p s q).2)).map
          (PadicInt.toZModPow (2 * k + 2 + s)) := by
  ext n
  rcases lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · exact coeff_tracelessMonicOfCoeff_lt (n := 4) (case1Combine p k s q a) ⟨0, by decide⟩
    · exact coeff_tracelessMonicOfCoeff_lt (n := 4) (case1Combine p k s q a) ⟨1, by decide⟩
    · exact coeff_tracelessMonicOfCoeff_lt (n := 4) (case1Combine p k s q a) ⟨2, by decide⟩
  · rw [coeff_tracelessMonicOfCoeff_four_ge_three (case1Combine p k s q a) hn3,
      coeff_map, coeff_quarticDiffSqPoly_ge_three]
    · split_ifs <;> simp only [map_one, map_zero]
    · exact hn3

/-- Membership characterization of `case1Finset p k s U`. -/
theorem mem_case1Finset_iff {p k s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    (U : ZMod (p ^ 1) → Finset (ZMod (p ^ 1)))
    (hU_sq : ∀ c₁ c₂ : ZMod (p ^ 1), c₁ ^ 2 = c₂ ^ 2 → U c₁ = U c₂)
    (r : Fin 3 → ZMod (p ^ (2 * k + 2 + s))) :
    r ∈ case1Finset p k s U ↔
      ∃ A b c : ℤ_[p], ¬ (p : ℤ_[p]) ∣ c ∧
        PadicInt.toZModPow 1 A ∈ U (PadicInt.toZModPow 1 c) ∧
        tracelessMonicOfCoeff 4 r =
          (quarticDiffSqPoly p 0 A ((p : ℤ_[p]) ^ k * b) ((p : ℤ_[p]) ^ k * c)).map
            (PadicInt.toZModPow (2 * k + 2 + s)) := by
  rw [case1Finset, Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hr⟩
    rw [Finset.mem_image] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    obtain ⟨hc_not, _⟩ := liftCase1Quad_spec hs hq
    refine ⟨liftZModPow p (2 * k + 1 + s) a, (liftCase1Quad p s q).1,
      (liftCase1Quad p s q).2, hc_not, ?_, tracelessMonicOfCoeff_case1Combine q a⟩
    rw [case1FiberA, Finset.mem_filter] at ha
    have h1 : 1 ≤ 2 * k + 1 + s := by omega
    have hcast :
        ZMod.castHom (pow_dvd_pow p h1) (ZMod (p ^ 1)) a =
          PadicInt.toZModPow 1 (liftZModPow p (2 * k + 1 + s) a) := by
      conv_lhs => rw [← toZModPow_liftZModPow a]
      rw [ZMod.castHom_apply, PadicInt.cast_toZModPow 1 (2 * k + 1 + s) h1]
    exact hcast ▸ ha.2
  · rintro ⟨A, b, c, hc_not, hA_mem, hpoly⟩
    let q : (ZMod (p ^ s))[X] :=
      (C (PadicInt.toZModPow s b) * X + C (PadicInt.toZModPow s c)) ^ 2
    have hq_mem : q ∈ case1QuadImage p s := by
      refine Finset.mem_image.mpr ⟨(PadicInt.toZModPow s b, PadicInt.toZModPow s c),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (not_dvd_padic_iff_isUnit_toZModPow hs c).mp hc_not⟩⟩, rfl⟩
    obtain ⟨_, hq_eq⟩ := liftCase1Quad_spec hs hq_mem
    set b₀ := (liftCase1Quad p s q).1
    set c₀ := (liftCase1Quad p s q).2
    have hsq1 : (PadicInt.toZModPow 1 c₀) ^ 2 = (PadicInt.toZModPow 1 c) ^ 2 := by
      have h0 : (C (PadicInt.toZModPow s b₀) * X + C (PadicInt.toZModPow s c₀)) ^ 2 = q := by
        simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_X] using hq_eq
      have hev := congrArg (fun f : (ZMod (p ^ s))[X] ↦ f.eval 0) h0
      simp only [q, eval_pow, eval_add, eval_mul, eval_C, eval_X, mul_zero, zero_add] at hev
      have hcast := congrArg (ZMod.castHom (pow_dvd_pow p hs) (ZMod (p ^ 1))) hev
      simpa only [ZMod.castHom_apply, map_pow, PadicInt.cast_toZModPow 1 s hs] using hcast
    let a : ZMod (p ^ (2 * k + 1 + s)) := PadicInt.toZModPow (2 * k + 1 + s) A
    have ha_mem : a ∈ case1FiberA p k s U q := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [a]
      rw [ZMod.castHom_apply, PadicInt.cast_toZModPow 1 (2 * k + 1 + s) (by omega),
        hU_sq (PadicInt.toZModPow 1 c₀) (PadicInt.toZModPow 1 c) hsq1]
      exact hA_mem
    refine ⟨q, hq_mem, Finset.mem_image.mpr ⟨a, ha_mem, ?_⟩⟩
    set A₀ := liftZModPow p (2 * k + 1 + s) a
    have hA_congr : PadicInt.toZModPow (2 * k + 1 + s) A₀ =
        PadicInt.toZModPow (2 * k + 1 + s) A := toZModPow_liftZModPow a
    have hbc_congr : ((C b₀ * X + C c₀) ^ 2).map (PadicInt.toZModPow s) =
        ((C b * X + C c) ^ 2).map (PadicInt.toZModPow s) := by
      rw [hq_eq]
      simp [q]
    have h2k : 2 * k + 1 + s + 1 = 2 * k + 2 + s := by omega
    have h00 : (quarticDiffSqPoly p 0 A₀ 0 0).map (PadicInt.toZModPow (2 * k + 2 + s)) =
        (quarticDiffSqPoly p 0 A 0 0).map (PadicInt.toZModPow (2 * k + 2 + s)) := by
      rw [← h2k]
      exact quarticDiffSqPoly_zero_zero_congr_of_toZModPow hA_congr
    have hpow_congr :
        (C ((p : ℤ_[p]) ^ (2 * k + 2)) * (C b₀ * X + C c₀) ^ 2).map
            (PadicInt.toZModPow (2 * k + 2 + s)) =
          (C ((p : ℤ_[p]) ^ (2 * k + 2)) * (C b * X + C c) ^ 2).map
            (PadicInt.toZModPow (2 * k + 2 + s)) :=
      (map_C_pow_mul_eq_iff (2 * k + 2) s _ _).mpr hbc_congr
    have hfull :
        (quarticDiffSqPoly p 0 A₀ ((p : ℤ_[p]) ^ k * b₀) ((p : ℤ_[p]) ^ k * c₀)).map
            (PadicInt.toZModPow (2 * k + 2 + s)) =
          (quarticDiffSqPoly p 0 A ((p : ℤ_[p]) ^ k * b) ((p : ℤ_[p]) ^ k * c)).map
            (PadicInt.toZModPow (2 * k + 2 + s)) := by
      rw [quarticDiffSqPoly_split_pow k A₀ b₀ c₀, quarticDiffSqPoly_split_pow k A b c,
        Polynomial.map_sub, Polynomial.map_sub, h00, hpow_congr]
    have htr : tracelessMonicOfCoeff 4 (case1Combine p k s q a) =
        tracelessMonicOfCoeff 4 r := by
      rw [tracelessMonicOfCoeff_case1Combine q a, hfull, ← hpoly]
    ext i
    have hi := congrArg (fun f : (ZMod (p ^ (2 * k + 2 + s)))[X] ↦ f.coeff (i : ℕ)) htr
    simpa only [coeff_tracelessMonicOfCoeff_lt] using hi

/-- Injectivity of `case1Combine p k s` on `(q, a)` for `s ∈ {1, 2}` and odd prime `p`. -/
theorem case1Combine_inj {p k s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hs : s = 1 ∨ s = 2) {q₁ q₂ : (ZMod (p ^ s))[X]}
    (hq₁ : q₁ ∈ case1QuadImage p s) (hq₂ : q₂ ∈ case1QuadImage p s)
    (a₁ : ZMod (p ^ (2 * k + 1 + s))) (a₂ : ZMod (p ^ (2 * k + 1 + s)))
    (h : case1Combine p k s q₁ a₁ = case1Combine p k s q₂ a₂) :
    q₁ = q₂ ∧ a₁ = a₂ := by
  have hs1 : 1 ≤ s := by omega
  obtain ⟨hc₁, hq₁_eq⟩ := liftCase1Quad_spec hs1 hq₁
  obtain ⟨hc₂, hq₂_eq⟩ := liftCase1Quad_spec hs1 hq₂
  set b₁ := (liftCase1Quad p s q₁).1
  set c₁ := (liftCase1Quad p s q₁).2
  set b₂ := (liftCase1Quad p s q₂).1
  set c₂ := (liftCase1Quad p s q₂).2
  set A₁ := liftZModPow p (2 * k + 1 + s) a₁
  set A₂ := liftZModPow p (2 * k + 1 + s) a₂
  have hpoly :
      (quarticDiffSqPoly p 0 A₁ ((p : ℤ_[p]) ^ k * b₁) ((p : ℤ_[p]) ^ k * c₁)).map
          (PadicInt.toZModPow (2 * k + 2 + s)) =
        (quarticDiffSqPoly p 0 A₂ ((p : ℤ_[p]) ^ k * b₂) ((p : ℤ_[p]) ^ k * c₂)).map
          (PadicInt.toZModPow (2 * k + 2 + s)) := by
    rw [← tracelessMonicOfCoeff_case1Combine q₁ a₁, ← tracelessMonicOfCoeff_case1Combine q₂ a₂, h]
  have hc₁' : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ (p : ℤ_[p]) ^ k * c₁ := by
    rintro ⟨v, hv⟩
    apply hc₁
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [pow_succ, mul_assoc] at hv
    exact ⟨v, mul_left_cancel₀ (pow_ne_zero k hp0) hv⟩
  have ha_eq : a₁ = a₂ := by
    rw [← toZModPow_liftZModPow a₁, ← toZModPow_liftZModPow a₂]
    rcases hs with rfl | rfl
    · exact (claim4_part2 hp2 (dvd_mul_right _ _) (dvd_mul_right _ _)
        (dvd_mul_right _ _) (dvd_mul_right _ _) hc₁' hpoly).1
    · exact (claim4_part1 hp2 (dvd_mul_right _ _) (dvd_mul_right _ _)
        (dvd_mul_right _ _) (dvd_mul_right _ _) hc₁' hpoly).1
  subst ha_eq
  refine ⟨?_, rfl⟩
  have h00 : (quarticDiffSqPoly p 0 A₁ 0 0).map (PadicInt.toZModPow (2 * k + 2 + s)) =
      (quarticDiffSqPoly p 0 A₂ 0 0).map (PadicInt.toZModPow (2 * k + 2 + s)) := rfl
  rw [quarticDiffSqPoly_split_pow k A₁ b₁ c₁, quarticDiffSqPoly_split_pow k A₂ b₂ c₂,
    Polynomial.map_sub, Polynomial.map_sub, h00] at hpoly
  have hpow_eq := sub_right_inj.mp hpoly
  have hbc_eq := (map_C_pow_mul_eq_iff (2 * k + 2) s _ _).mp hpow_eq
  rw [← hq₁_eq, ← hq₂_eq, hbc_eq]

/-- Cardinality of `case1Finset p k s U` for `s ∈ {1, 2}` when each unit fiber `U c₀` has size `d`.
-/
theorem card_case1Finset {p k s d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hs : s = 1 ∨ s = 2) (U : ZMod (p ^ 1) → Finset (ZMod (p ^ 1)))
    (hU_card : ∀ c₀ : ZMod (p ^ 1), IsUnit c₀ → (U c₀).card = d) :
    (case1Finset p k s U).card =
      (case1QuadImage p s).card * (p ^ (2 * k + s) * d) := by
  have hs1 : 1 ≤ s := by omega
  rw [case1Finset, Finset.card_biUnion]
  · have hfib : ∀ q ∈ case1QuadImage p s,
        ((case1FiberA p k s U q).image (case1Combine p k s q)).card =
          p ^ (2 * k + s) * d := by
      intro q hq
      rw [Finset.card_image_of_injOn]
      · rw [case1FiberA, card_filter_castHom_mem (by omega : 1 ≤ 2 * k + 1 + s),
          show 2 * k + 1 + s - 1 = 2 * k + s by omega]
        congr 1
        apply hU_card
        exact (not_dvd_padic_iff_isUnit_toZModPow le_rfl _).mp (liftCase1Quad_spec hs1 hq).1
      · intro a₁ _ a₂ _ ha
        exact (case1Combine_inj hp2 hs hq hq a₁ a₂ ha).2
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  · intro q₁ hq₁ q₂ hq₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    rintro r hr₁ hr₂
    rw [Finset.mem_image] at hr₁ hr₂
    obtain ⟨a₁, _, rfl⟩ := hr₁
    obtain ⟨a₂, _, hcomb⟩ := hr₂
    exact hne (case1Combine_inj hp2 hs hq₁ hq₂ a₁ a₂ hcomb.symm).1

/-- Scaling identity `(case1Finset p k 2 U).card = p ^ 3 * (case1Finset p k 1 U).card`. -/
theorem card_case1Finset_two_eq_cube_mul_one {p k d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (U : ZMod (p ^ 1) → Finset (ZMod (p ^ 1)))
    (hU_card : ∀ c₀ : ZMod (p ^ 1), IsUnit c₀ → (U c₀).card = d) :
    (case1Finset p k 2 U).card = p ^ 3 * (case1Finset p k 1 U).card := by
  rw [card_case1Finset hp2 (Or.inl rfl) U hU_card,
    card_case1Finset hp2 (Or.inr rfl) U hU_card,
    card_case1QuadImage_one hp2, card_case1QuadImage_two hp2]
  obtain ⟨t, ht⟩ := two_dvd_prime_sub_one hp2
  have h1 : p * (p - 1) / 2 = p * t := by
    rw [ht, show p * (2 * t) = 2 * (p * t) by ring, Nat.mul_div_cancel_left _ two_pos]
  have h2 : p ^ 3 * (p - 1) / 2 = p ^ 3 * t := by
    rw [ht, show p ^ 3 * (2 * t) = 2 * (p ^ 3 * t) by ring, Nat.mul_div_cancel_left _ two_pos]
  rw [h1, h2]
  ring

/-- Residue pairs `(b, c)` modulo `p ^ s` with `b` a unit and `p ∣ c` for Case 2 squares. -/
noncomputable def case2Pairs (p s : ℕ) [Fact p.Prime] :
    Finset (ZMod (p ^ s) × ZMod (p ^ s)) :=
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  ((Finset.univ : Finset (ZMod (p ^ s))).filter IsUnit) ×ˢ
    ((Finset.univ : Finset (ZMod (p ^ s))).filter fun y : ZMod (p ^ s) ↦ p ∣ y.val)

/-- Image of `case2Pairs p s` under `(b, c) ↦ (C b * X + C c) ^ 2` in `(ZMod (p ^ s))[X]`. -/
noncomputable def case2QuadImage (p s : ℕ) [Fact p.Prime] :
    Finset ((ZMod (p ^ s))[X]) :=
  (case2Pairs p s).image fun x : ZMod (p ^ s) × ZMod (p ^ s) ↦ (C x.1 * X + C x.2) ^ 2

/-- Cardinality of `case2QuadImage p 2` is `p ^ 2 * (p - 1) / 2` for odd prime `p`. -/
theorem card_case2QuadImage_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (case2QuadImage p 2).card = p ^ 2 * (p - 1) / 2 :=
  card_image_linear_sq_case2_two p hp2

/-- Cardinality of `case2QuadImage p 3` is `p ^ 4 * (p - 1) / 2` for odd prime `p`. -/
theorem card_case2QuadImage_three {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (case2QuadImage p 3).card = p ^ 4 * (p - 1) / 2 :=
  card_image_linear_sq_case2_three p hp2

/-- Chosen `ℤ_[p] × ℤ_[p]` lift `(b, c)` for a quadratic square `q ∈ case2QuadImage p s`. -/
noncomputable def liftCase2Quad (p s : ℕ) [Fact p.Prime]
    (q : (ZMod (p ^ s))[X]) : ℤ_[p] × ℤ_[p] :=
  if h : q ∈ case2QuadImage p s then
    let x := Classical.choose (Finset.mem_image.mp h)
    let b := Classical.choose (ZMod.ringHom_surjective (PadicInt.toZModPow s) x.1)
    let c := Classical.choose (ZMod.ringHom_surjective (PadicInt.toZModPow s) x.2)
    (b, c)
  else (0, 0)

/-- Specification of `liftCase2Quad`: `p ∤ b`, `p ∣ c`, and `(C b * X + C c) ^ 2` reduces to `q`. -/
theorem liftCase2Quad_spec {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {q : (ZMod (p ^ s))[X]} (hq : q ∈ case2QuadImage p s) :
    ¬ (p : ℤ_[p]) ∣ (liftCase2Quad p s q).1 ∧
      (p : ℤ_[p]) ∣ (liftCase2Quad p s q).2 ∧
      ((C (liftCase2Quad p s q).1 * X + C (liftCase2Quad p s q).2) ^ 2).map
        (PadicInt.toZModPow s) = q := by
  dsimp only [liftCase2Quad]
  split_ifs
  set x := Classical.choose (Finset.mem_image.mp hq)
  have hx := Classical.choose_spec (Finset.mem_image.mp hq)
  have hb := Classical.choose_spec (ZMod.ringHom_surjective (PadicInt.toZModPow s) x.1)
  have hc := Classical.choose_spec (ZMod.ringHom_surjective (PadicInt.toZModPow s) x.2)
  have hmem := Finset.mem_product.mp hx.1
  refine ⟨?_, ?_, ?_⟩
  · rw [not_dvd_padic_iff_isUnit_toZModPow hs, hb]
    exact (Finset.mem_filter.mp hmem.1).2
  · by_contra hc_not
    have hu := (not_dvd_padic_iff_isUnit_toZModPow hs _).mp hc_not
    rw [hc] at hu
    exact ((zmod_pow_isUnit_iff_not_dvd_padic hs x.2).mp hu) (Finset.mem_filter.mp hmem.2).2
  · simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, hb, hc]
    exact hx.2

/-- Unit residues `A` modulo `p ^ (2 * k + s)` indexing Case 2 base polynomials
`(X ^ 2 + p * A) ^ 2`. -/
noncomputable def case2FiberA (p k s : ℕ) [Fact p.Prime] :
    Finset (ZMod (p ^ (2 * k + s))) :=
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (2 * k + s)) := ⟨pow_ne_zero (2 * k + s) hp.ne_zero⟩
  Finset.univ.filter IsUnit

/-- Cardinality of `case2FiberA p k s` is `p ^ (2 * k + s - 1) * (p - 1)` for `1 ≤ s`. -/
theorem card_case2FiberA {p k s : ℕ} [Fact p.Prime] (hs : 1 ≤ s) :
    (case2FiberA p k s).card = p ^ (2 * k + s - 1) * (p - 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (2 * k + s)) := ⟨pow_ne_zero (2 * k + s) hp.ne_zero⟩
  have h1 : 1 ≤ 2 * k + s := by omega
  have heq : case2FiberA p k s = (Finset.univ : Finset (ZMod (p ^ (2 * k + s)))).filter
      fun x ↦ ZMod.castHom (pow_dvd_pow p h1) (ZMod (p ^ 1)) x ∈
        ((Finset.univ : Finset (ZMod (p ^ 1))).erase 0) := by
    ext x
    simp only [case2FiberA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      ne_eq, and_true, zmod_pow_isUnit_iff_not_dvd_padic h1]
    have hcast : ZMod.castHom (pow_dvd_pow p h1) (ZMod (p ^ 1)) x =
        ((x.val : ℕ) : ZMod (p ^ 1)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]
    rw [hcast, ZMod.natCast_eq_zero_iff, pow_one]
  rw [heq, card_filter_castHom_mem h1, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card, pow_one]

/-- Lower coefficient tuple modulo `p ^ (2 * k + 2 + s)` of `quarticDiffSqPoly` in Case 2. -/
noncomputable def case2Combine (p k s : ℕ) [Fact p.Prime]
    (a : ZMod (p ^ (2 * k + s))) (q : (ZMod (p ^ s))[X]) :
    Fin 3 → ZMod (p ^ (2 * k + 2 + s)) :=
  fun i : Fin 3 ↦
    ((quarticDiffSqPoly p 0 (liftZModPow p (2 * k + s) a)
      ((p : ℤ_[p]) ^ k * (liftCase2Quad p s q).1)
      ((p : ℤ_[p]) ^ k * (liftCase2Quad p s q).2)).map
        (PadicInt.toZModPow (2 * k + 2 + s))).coeff (i : ℕ)

/-- Finite set of Case 2 reducible traceless quartic tuples modulo `p ^ (2 * k + 2 + s)`. -/
noncomputable def case2Finset (p k s : ℕ) [Fact p.Prime] :
    Finset (Fin 3 → ZMod (p ^ (2 * k + 2 + s))) :=
  ((case2FiberA p k s) ×ˢ (case2QuadImage p s)).image fun aq ↦
    case2Combine p k s aq.1 aq.2

/-- Reconstructs the modular quartic polynomial associated with `case2Combine p k s a q`. -/
theorem tracelessMonicOfCoeff_case2Combine {p k s : ℕ} [Fact p.Prime]
    (a : ZMod (p ^ (2 * k + s))) (q : (ZMod (p ^ s))[X]) :
    tracelessMonicOfCoeff 4 (case2Combine p k s a q) =
      (quarticDiffSqPoly p 0 (liftZModPow p (2 * k + s) a)
        ((p : ℤ_[p]) ^ k * (liftCase2Quad p s q).1)
        ((p : ℤ_[p]) ^ k * (liftCase2Quad p s q).2)).map
          (PadicInt.toZModPow (2 * k + 2 + s)) := by
  ext n
  rcases lt_or_ge n 3 with hn3 | hn3
  · interval_cases n
    · exact coeff_tracelessMonicOfCoeff_lt (n := 4) (case2Combine p k s a q) ⟨0, by decide⟩
    · exact coeff_tracelessMonicOfCoeff_lt (n := 4) (case2Combine p k s a q) ⟨1, by decide⟩
    · exact coeff_tracelessMonicOfCoeff_lt (n := 4) (case2Combine p k s a q) ⟨2, by decide⟩
  · rw [coeff_tracelessMonicOfCoeff_four_ge_three (case2Combine p k s a q) hn3,
      coeff_map, coeff_quarticDiffSqPoly_ge_three]
    · split_ifs <;> simp only [map_one, map_zero]
    · exact hn3

/-- Membership characterization of `case2Finset p k s` for `s ∈ {2, 3}` and odd prime `p`. -/
theorem mem_case2Finset_iff {p k s : ℕ} [Fact p.Prime]
    (hs : s = 2 ∨ s = 3)
    (r : Fin 3 → ZMod (p ^ (2 * k + 2 + s))) :
    r ∈ case2Finset p k s ↔
      ∃ A B C' : ℤ_[p], ¬ (p : ℤ_[p]) ∣ A ∧
        (p : ℤ_[p]) ^ k ∣ B ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ B ∧
        (p : ℤ_[p]) ^ (k + 1) ∣ C' ∧
        tracelessMonicOfCoeff 4 r =
          (quarticDiffSqPoly p 0 A B C').map (PadicInt.toZModPow (2 * k + 2 + s)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (2 * k + s)) := ⟨pow_ne_zero (2 * k + s) hp.ne_zero⟩
  have hs1 : 1 ≤ s := by omega
  rw [case2Finset, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, q⟩, haq, rfl⟩
    rw [Finset.mem_product] at haq
    obtain ⟨hb_not, hc_dvd, _⟩ := liftCase2Quad_spec hs1 haq.2
    refine ⟨liftZModPow p (2 * k + s) a, (p : ℤ_[p]) ^ k * (liftCase2Quad p s q).1,
      (p : ℤ_[p]) ^ k * (liftCase2Quad p s q).2, ?_, dvd_mul_right _ _, ?_, ?_,
      tracelessMonicOfCoeff_case2Combine a q⟩
    · rw [not_dvd_padic_iff_isUnit_toZModPow (by omega : 1 ≤ 2 * k + s), toZModPow_liftZModPow]
      exact (Finset.mem_filter.mp haq.1).2
    · rintro ⟨v, hv⟩
      apply hb_not
      have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      rw [pow_succ, mul_assoc] at hv
      exact ⟨v, mul_left_cancel₀ (pow_ne_zero k hp0) hv⟩
    · obtain ⟨v, hv⟩ := hc_dvd
      exact ⟨v, by rw [hv, pow_succ, mul_assoc]⟩
  · rintro ⟨A, B, C', hA_not, hB_dvd, hB_not, hC_dvd, hpoly⟩
    let a : ZMod (p ^ (2 * k + s)) := PadicInt.toZModPow (2 * k + s) A
    have ha_mem : a ∈ case2FiberA p k s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (not_dvd_padic_iff_isUnit_toZModPow (by omega : 1 ≤ 2 * k + s) A).mp hA_not⟩
    set A₀ := liftZModPow p (2 * k + s) a
    have hA_congr : PadicInt.toZModPow (2 * k + s) A = PadicInt.toZModPow (2 * k + s) A₀ :=
      (toZModPow_liftZModPow a).symm
    have hex : ∃ B₁ C₁ : ℤ_[p],
        (p : ℤ_[p]) ^ k ∣ B₁ ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ B₁ ∧ (p : ℤ_[p]) ^ (k + 1) ∣ C₁ ∧
        (quarticDiffSqPoly p 0 A B C').map (PadicInt.toZModPow (2 * k + 2 + s)) =
          (quarticDiffSqPoly p 0 A₀ B₁ C₁).map (PadicInt.toZModPow (2 * k + 2 + s)) := by
      rcases hs with rfl | rfl
      · obtain ⟨_, B₁, C₁, hB₁, hB₁_not, hC₁, _, hcongr⟩ :=
          (claim5_part2 hB_dvd hB_not hC_dvd hA_congr).exists
        exact ⟨B₁, C₁, hB₁, hB₁_not, hC₁, hcongr⟩
      · obtain ⟨_, B₁, C₁, hB₁, hB₁_not, hC₁, _, hcongr⟩ :=
          (claim6_part2 hB_dvd hB_not hC_dvd hA_congr).exists
        exact ⟨B₁, C₁, hB₁, hB₁_not, hC₁, hcongr⟩
    obtain ⟨B₁, C₁, ⟨b₁, rfl⟩, hB₁_not, ⟨c₁, hC₁⟩, hcongr⟩ := hex
    have hC₁' : C₁ = (p : ℤ_[p]) ^ k * ((p : ℤ_[p]) * c₁) := by
      rw [hC₁, pow_succ, mul_assoc]
    have hb₁_not : ¬ (p : ℤ_[p]) ∣ b₁ := fun ⟨v, hv⟩ ↦
      hB₁_not ⟨v, by rw [hv, pow_succ, mul_assoc]⟩
    let q : (ZMod (p ^ s))[X] :=
      (C (PadicInt.toZModPow s b₁) * X + C (PadicInt.toZModPow s ((p : ℤ_[p]) * c₁))) ^ 2
    have hq_mem : q ∈ case2QuadImage p s := by
      have hc₁_not_unit : ¬ IsUnit (PadicInt.toZModPow s ((p : ℤ_[p]) * c₁)) :=
        fun hu ↦ ((not_dvd_padic_iff_isUnit_toZModPow hs1 _).mpr hu) (dvd_mul_right _ _)
      refine Finset.mem_image.mpr
        ⟨(PadicInt.toZModPow s b₁, PadicInt.toZModPow s ((p : ℤ_[p]) * c₁)),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (not_dvd_padic_iff_isUnit_toZModPow hs1 b₁).mp hb₁_not⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              not_not.mp ((zmod_pow_isUnit_iff_not_dvd_padic hs1 _).not.mp hc₁_not_unit)⟩⟩,
          rfl⟩
    obtain ⟨_, _, hq_eq⟩ := liftCase2Quad_spec hs1 hq_mem
    set b₀ := (liftCase2Quad p s q).1
    set c₀ := (liftCase2Quad p s q).2
    have hbc_congr : ((C b₀ * X + C c₀) ^ 2).map (PadicInt.toZModPow s) =
        ((C b₁ * X + C ((p : ℤ_[p]) * c₁)) ^ 2).map (PadicInt.toZModPow s) := by
      rw [hq_eq]
      simp [q]
    have hpow_congr :
        (C ((p : ℤ_[p]) ^ (2 * k + 2)) * (C b₀ * X + C c₀) ^ 2).map
            (PadicInt.toZModPow (2 * k + 2 + s)) =
          (C ((p : ℤ_[p]) ^ (2 * k + 2)) * (C b₁ * X + C ((p : ℤ_[p]) * c₁)) ^ 2).map
            (PadicInt.toZModPow (2 * k + 2 + s)) :=
      (map_C_pow_mul_eq_iff (2 * k + 2) s _ _).mpr hbc_congr
    have hfull :
        (quarticDiffSqPoly p 0 A₀ ((p : ℤ_[p]) ^ k * b₀) ((p : ℤ_[p]) ^ k * c₀)).map
            (PadicInt.toZModPow (2 * k + 2 + s)) =
          (quarticDiffSqPoly p 0 A₀ ((p : ℤ_[p]) ^ k * b₁) C₁).map
            (PadicInt.toZModPow (2 * k + 2 + s)) := by
      rw [hC₁', quarticDiffSqPoly_split_pow k A₀ b₀ c₀,
        quarticDiffSqPoly_split_pow k A₀ b₁ ((p : ℤ_[p]) * c₁),
        Polynomial.map_sub, Polynomial.map_sub, hpow_congr]
    refine ⟨(a, q), Finset.mem_product.mpr ⟨ha_mem, hq_mem⟩, ?_⟩
    have htr : tracelessMonicOfCoeff 4 (case2Combine p k s a q) =
        tracelessMonicOfCoeff 4 r := by
      rw [tracelessMonicOfCoeff_case2Combine a q, hfull, ← hcongr, ← hpoly]
    ext i
    have hi := congrArg (fun f : (ZMod (p ^ (2 * k + 2 + s)))[X] ↦ f.coeff (i : ℕ)) htr
    simpa only [coeff_tracelessMonicOfCoeff_lt] using hi

/-- Injectivity of `case2Combine p k s` on `(a, q)` for `s ∈ {2, 3}` and odd prime `p`. -/
theorem case2Combine_inj {p k s : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hs : s = 2 ∨ s = 3)
    {a₁ a₂ : ZMod (p ^ (2 * k + s))} (ha₁ : a₁ ∈ case2FiberA p k s) (ha₂ : a₂ ∈ case2FiberA p k s)
    {q₁ q₂ : (ZMod (p ^ s))[X]} (hq₁ : q₁ ∈ case2QuadImage p s) (hq₂ : q₂ ∈ case2QuadImage p s)
    (h : case2Combine p k s a₁ q₁ = case2Combine p k s a₂ q₂) :
    a₁ = a₂ ∧ q₁ = q₂ := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ (2 * k + s)) := ⟨pow_ne_zero (2 * k + s) hp.ne_zero⟩
  have hs1 : 1 ≤ s := by omega
  obtain ⟨hb₁_not, hc₁_dvd, hq₁_eq⟩ := liftCase2Quad_spec hs1 hq₁
  obtain ⟨hb₂_not, hc₂_dvd, hq₂_eq⟩ := liftCase2Quad_spec hs1 hq₂
  set b₁ := (liftCase2Quad p s q₁).1
  set c₁ := (liftCase2Quad p s q₁).2
  set b₂ := (liftCase2Quad p s q₂).1
  set c₂ := (liftCase2Quad p s q₂).2
  set A₁ := liftZModPow p (2 * k + s) a₁
  set A₂ := liftZModPow p (2 * k + s) a₂
  have hpoly :
      (quarticDiffSqPoly p 0 A₁ ((p : ℤ_[p]) ^ k * b₁) ((p : ℤ_[p]) ^ k * c₁)).map
          (PadicInt.toZModPow (2 * k + 2 + s)) =
        (quarticDiffSqPoly p 0 A₂ ((p : ℤ_[p]) ^ k * b₂) ((p : ℤ_[p]) ^ k * c₂)).map
          (PadicInt.toZModPow (2 * k + 2 + s)) := by
    rw [← tracelessMonicOfCoeff_case2Combine a₁ q₁, ← tracelessMonicOfCoeff_case2Combine a₂ q₂, h]
  have hB₁_not : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ (p : ℤ_[p]) ^ k * b₁ := by
    rintro ⟨v, hv⟩
    apply hb₁_not
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [pow_succ, mul_assoc] at hv
    exact ⟨v, mul_left_cancel₀ (pow_ne_zero k hp0) hv⟩
  have hC₁_dvd : (p : ℤ_[p]) ^ (k + 1) ∣ (p : ℤ_[p]) ^ k * c₁ := by
    obtain ⟨v, hv⟩ := hc₁_dvd
    exact ⟨v, by rw [hv, pow_succ, mul_assoc]⟩
  have hC₂_dvd : (p : ℤ_[p]) ^ (k + 1) ∣ (p : ℤ_[p]) ^ k * c₂ := by
    obtain ⟨v, hv⟩ := hc₂_dvd
    exact ⟨v, by rw [hv, pow_succ, mul_assoc]⟩
  have hA₁_not : ¬ (p : ℤ_[p]) ∣ A₁ :=
    (not_dvd_padic_iff_isUnit_toZModPow (by omega : 1 ≤ 2 * k + s) A₁).mpr
      (by rw [toZModPow_liftZModPow]; exact (Finset.mem_filter.mp ha₁).2)
  have hAC : ¬ (p : ℤ_[p]) ∣ (A₁ ^ 2 - ((p : ℤ_[p]) ^ k * c₁) ^ 2) := by
    intro hdvd
    apply hA₁_not
    have hC₁_sq : (p : ℤ_[p]) ∣ ((p : ℤ_[p]) ^ k * c₁) ^ 2 :=
      dvd_pow ((dvd_pow_self (p : ℤ_[p]) (Nat.succ_ne_zero k)).trans hC₁_dvd) two_ne_zero
    have hA₁_sq : (p : ℤ_[p]) ∣ A₁ ^ 2 := by simpa using dvd_add hdvd hC₁_sq
    exact PadicInt.prime_p.dvd_of_dvd_pow hA₁_sq
  have ha_eq : a₁ = a₂ := by
    rw [← toZModPow_liftZModPow a₁, ← toZModPow_liftZModPow a₂]
    rcases hs with rfl | rfl
    · exact claim5_part1 hp2 (dvd_mul_right _ _) (dvd_mul_right _ _) hB₁_not
        hC₁_dvd hC₂_dvd hAC hpoly
    · exact claim6_part1 hp2 (dvd_mul_right _ _) (dvd_mul_right _ _) hB₁_not
        hC₁_dvd hC₂_dvd hAC hpoly
  subst ha_eq
  refine ⟨rfl, ?_⟩
  have h00 : (quarticDiffSqPoly p 0 A₁ 0 0).map (PadicInt.toZModPow (2 * k + 2 + s)) =
      (quarticDiffSqPoly p 0 A₂ 0 0).map (PadicInt.toZModPow (2 * k + 2 + s)) := rfl
  rw [quarticDiffSqPoly_split_pow k A₁ b₁ c₁, quarticDiffSqPoly_split_pow k A₂ b₂ c₂,
    Polynomial.map_sub, Polynomial.map_sub, h00] at hpoly
  have hpow_eq := sub_right_inj.mp hpoly
  have hbc_eq := (map_C_pow_mul_eq_iff (2 * k + 2) s _ _).mp hpow_eq
  rw [← hq₁_eq, ← hq₂_eq, hbc_eq]

/-- Cardinality of `case2Finset p k 2` is `p ^ (2 * k + 3) * (p - 1) ^ 2 / 2` for odd `p`. -/
theorem card_case2Finset_two {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (case2Finset p k 2).card = p ^ (2 * k + 3) * (p - 1) ^ 2 / 2 := by
  rw [case2Finset, Finset.card_image_of_injOn]
  · rw [Finset.card_product, card_case2FiberA (by decide : 1 ≤ 2),
      card_case2QuadImage_two hp2]
    obtain ⟨t, ht⟩ := two_dvd_prime_sub_one hp2
    have h1 : p ^ 2 * (p - 1) / 2 = p ^ 2 * t := by
      rw [ht, show p ^ 2 * (2 * t) = 2 * (p ^ 2 * t) by ring, Nat.mul_div_cancel_left _ two_pos]
    have h2 : p ^ (2 * k + 3) * (p - 1) ^ 2 / 2 = p ^ (2 * k + 3) * (2 * t ^ 2) := by
      rw [ht, show p ^ (2 * k + 3) * (2 * t) ^ 2 = 2 * (p ^ (2 * k + 3) * (2 * t ^ 2)) by ring,
        Nat.mul_div_cancel_left _ two_pos]
    rw [h1, h2, ht, show 2 * k + 2 - 1 = 2 * k + 1 by omega,
      show 2 * k + 3 = (2 * k + 1) + 2 by omega, pow_add]
    ring
  · rintro ⟨a₁, q₁⟩ h₁ ⟨a₂, q₂⟩ h₂ hcomb
    rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := case2Combine_inj hp2 (Or.inl rfl) h₁.1 h₂.1 h₁.2 h₂.2 hcomb
    rfl

/-- Scaling identity `(case2Finset p k 3).card = p ^ 3 * (case2Finset p k 2).card`. -/
theorem card_case2Finset_three {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (case2Finset p k 3).card = p ^ 3 * (case2Finset p k 2).card := by
  rw [case2Finset, Finset.card_image_of_injOn]
  · rw [Finset.card_product, card_case2FiberA (by decide : 1 ≤ 3),
      card_case2QuadImage_three hp2, card_case2Finset_two hp2]
    obtain ⟨t, ht⟩ := two_dvd_prime_sub_one hp2
    have h1 : p ^ 4 * (p - 1) / 2 = p ^ 4 * t := by
      rw [ht, show p ^ 4 * (2 * t) = 2 * (p ^ 4 * t) by ring, Nat.mul_div_cancel_left _ two_pos]
    have h2 : p ^ (2 * k + 3) * (p - 1) ^ 2 / 2 = p ^ (2 * k + 3) * (2 * t ^ 2) := by
      rw [ht, show p ^ (2 * k + 3) * (2 * t) ^ 2 = 2 * (p ^ (2 * k + 3) * (2 * t ^ 2)) by ring,
        Nat.mul_div_cancel_left _ two_pos]
    rw [h1, h2, ht, show 2 * k + 3 - 1 = 2 * k + 2 by omega]
    ring
  · rintro ⟨a₁, q₁⟩ h₁ ⟨a₂, q₂⟩ h₂ hcomb
    rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := case2Combine_inj hp2 (Or.inr rfl) h₁.1 h₂.1 h₁.2 h₂.2 hcomb
    rfl

/-- Nonzero residue classes modulo `p` avoiding `±c₀` (used for Case 1 fibers at `k = 0`). -/
noncomputable def case1NonZeroU (p : ℕ) [Fact p.Prime] (c₀ : ZMod (p ^ 1)) :
    Finset (ZMod (p ^ 1)) :=
  (((Finset.univ : Finset (ZMod (p ^ 1))).erase 0).erase c₀).erase (-c₀)

/-- Invariance of `case1NonZeroU p c` under `c ↦ ±c`. -/
theorem case1NonZeroU_sq {p : ℕ} [Fact p.Prime] (c₁ c₂ : ZMod (p ^ 1))
    (h : c₁ ^ 2 = c₂ ^ 2) :
    case1NonZeroU p c₁ = case1NonZeroU p c₂ := by
  obtain ⟨x₁, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow 1) c₁
  obtain ⟨x₂, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow 1) c₂
  have hker : x₁ ^ 2 - x₂ ^ 2 ∈ RingHom.ker (PadicInt.toZModPow 1 : ℤ_[p] →+* ZMod (p ^ 1)) := by
    rw [RingHom.mem_ker, map_sub, map_pow, map_pow, h, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one,
    show x₁ ^ 2 - x₂ ^ 2 = (x₁ - x₂) * (x₁ + x₂) by ring] at hker
  rcases PadicInt.prime_p.dvd_or_dvd hker with hsub | hadd
  · have h1 : PadicInt.toZModPow 1 x₁ = PadicInt.toZModPow 1 x₂ := by
      rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
        Ideal.mem_span_singleton, pow_one]
      exact hsub
    rw [h1]
  · have h1 : PadicInt.toZModPow 1 x₁ = -PadicInt.toZModPow 1 x₂ :=
      eq_neg_iff_add_eq_zero.mpr (by
        rw [← map_add, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton,
          pow_one]
        exact hadd)
    rw [h1]
    ext y
    simp only [case1NonZeroU, Finset.mem_erase, Finset.mem_univ, and_true, neg_neg]
    tauto

/-- Cardinality of `case1NonZeroU p c₀` is `p - 3` for odd prime `p` and unit `c₀`. -/
theorem card_case1NonZeroU {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {c₀ : ZMod (p ^ 1)} (hc₀ : IsUnit c₀) :
    (case1NonZeroU p c₀).card = p - 3 := by
  have hp : p.Prime := Fact.out
  have : Nontrivial (ZMod (p ^ 1)) := ZMod.nontrivial_iff.mpr (by simpa using hp.ne_one)
  have hc₀_ne : c₀ ≠ 0 := hc₀.ne_zero
  have hneg_ne_zero : -c₀ ≠ 0 := neg_ne_zero.mpr hc₀_ne
  have hneg_ne : -c₀ ≠ c₀ := by
    intro h
    have h2c : (2 : ZMod (p ^ 1)) * c₀ = 0 := by
      rw [two_mul]
      exact add_eq_zero_iff_eq_neg.mpr h.symm
    have h2 : (2 : ZMod (p ^ 1)) = 0 := hc₀.mul_left_eq_zero.mp h2c
    have hdvd2 : p ^ 1 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ 1)).mp (by simpa using h2)
    rw [pow_one] at hdvd2
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd2 |>.resolve_left hp.ne_one)
  have hmem1 : c₀ ∈ (Finset.univ : Finset (ZMod (p ^ 1))).erase 0 :=
    Finset.mem_erase.mpr ⟨hc₀_ne, Finset.mem_univ _⟩
  have hmem2 : -c₀ ∈ ((Finset.univ : Finset (ZMod (p ^ 1))).erase 0).erase c₀ :=
    Finset.mem_erase.mpr ⟨hneg_ne, Finset.mem_erase.mpr ⟨hneg_ne_zero, Finset.mem_univ _⟩⟩
  rw [case1NonZeroU, Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, pow_one]
  omega

/-- Membership characterization of `case1NonZeroU` in terms of `p ∤ A` and `p ∤ A ^ 2 - c ^ 2`. -/
theorem mem_case1NonZeroU_iff {p : ℕ} [Fact p.Prime] (A c : ℤ_[p]) :
    PadicInt.toZModPow 1 A ∈ case1NonZeroU p (PadicInt.toZModPow 1 c) ↔
      ¬ (p : ℤ_[p]) ∣ A ∧ ¬ (p : ℤ_[p]) ∣ (A ^ 2 - c ^ 2) := by
  rw [case1NonZeroU, Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
  simp only [Finset.mem_univ, and_true, ne_eq]
  have h0 : ¬ PadicInt.toZModPow 1 A = 0 ↔ ¬ (p : ℤ_[p]) ∣ A := not_congr (by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one])
  have hsub : ¬ PadicInt.toZModPow 1 A = PadicInt.toZModPow 1 c ↔ ¬ (p : ℤ_[p]) ∣ (A - c) :=
    not_congr (by
      rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
        Ideal.mem_span_singleton, pow_one])
  have hadd : ¬ PadicInt.toZModPow 1 A = -PadicInt.toZModPow 1 c ↔ ¬ (p : ℤ_[p]) ∣ (A + c) :=
    not_congr (by
      rw [← add_eq_zero_iff_eq_neg, ← map_add, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
        Ideal.mem_span_singleton, pow_one])
  rw [h0, hsub, hadd, show A ^ 2 - c ^ 2 = (A - c) * (A + c) by ring]
  constructor
  · rintro ⟨hna, hns, hn0⟩
    refine ⟨hn0, fun hdvd ↦ ?_⟩
    rcases PadicInt.prime_p.dvd_or_dvd hdvd with h | h
    · exact hns h
    · exact hna h
  · rintro ⟨hn0, hnmul⟩
    exact ⟨fun h ↦ hnmul (dvd_mul_of_dvd_right h _),
      fun h ↦ hnmul (dvd_mul_of_dvd_left h _), hn0⟩

/-- Full set of nonzero residue classes modulo `p` (used for Case 1 fibers at `k ≥ 1`). -/
noncomputable def case1UnitU (p : ℕ) [Fact p.Prime] (_ : ZMod (p ^ 1)) :
    Finset (ZMod (p ^ 1)) :=
  (Finset.univ : Finset (ZMod (p ^ 1))).erase 0

/-- Cardinality of `case1UnitU p c₀` is `p - 1`. -/
theorem card_case1UnitU {p : ℕ} [Fact p.Prime] (c₀ : ZMod (p ^ 1)) :
    (case1UnitU p c₀).card = p - 1 := by
  rw [case1UnitU, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
    pow_one]

/-- Membership characterization of `case1UnitU` in terms of `p ∤ A`. -/
theorem mem_case1UnitU_iff {p : ℕ} [Fact p.Prime] (A : ℤ_[p]) (c₀ : ZMod (p ^ 1)) :
    PadicInt.toZModPow 1 A ∈ case1UnitU p c₀ ↔ ¬ (p : ℤ_[p]) ∣ A := by
  rw [case1UnitU, Finset.mem_erase, ne_eq]
  simp only [Finset.mem_univ, and_true]
  exact not_congr (by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one])

end CaseCounting

end SlopeHalfCounting

end Papers.arxiv_2408_10534
