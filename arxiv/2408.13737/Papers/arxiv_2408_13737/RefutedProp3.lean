module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Chatterjee, Sonika Dhillon, "Special
   values of derivatives of certain $L$-functions", arXiv:2408.13737,
   https://arxiv.org/abs/2408.13737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13737.DirichletNonvanishing

import PaperLib.NumberTheory.Cyclotomic.SineProduct
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Even

/-!
# Refutation of Pei–Feng's Cyclotomic Unit Independence Criterion

This module formalizes the refutation of Pei–Feng's cyclotomic unit independence equivalence in
Chatterjee and Dhillon (`arXiv:2408.13737`). All declarations lie strictly inside
`namespace Papers.arxiv_2408_13737` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `exists_even_intChar_deriv_LFunction_zero`, `not_peiFengCondI_II_IV_of_not_dvd_four`: shared
  even integer-character generator (for multiples of `17` or `28`) and divisibility obstruction.
- `satisfiesPeiFengProp3_84`, `not_prop3CyclotomicUnitsIndependent_84`: backward counterexample at
  `m = 84` (`PeiFengCondIV 84` holds, yet the cyclotomic units are multiplicatively dependent).
- `satisfiesPeiFengProp3_204`, `not_prop3CyclotomicUnitsIndependent_204`: backward counterexample
  at `m = 204` (`PeiFengCondIV 204` holds, yet the cyclotomic units are dependent).
- `not_satisfiesPeiFengProp3_21`, `prop3CyclotomicUnitsIndependent_21`: forward counterexample at
  `m = 21` (none of the five conditions hold, yet the cyclotomic units are independent).
- `prop3_refuted`, `nonvacuity_prop3_cond_IV`: refutation of the forward implication, backward
  implication, and equivalence on composite `m ≢ 2 (mod 4)`, plus non-vacuity witnesses at
  `m = 84` and `m = 204`.

## Source correspondence

- **Proposition 2.2 (`\label{prop3}`, `main.tex:373-412`)**: Pei–Feng's claimed necessary and
  sufficient conditions `(I)`–`(V)` for multiplicative independence of the cyclotomic units
  `{(1 - ζ_m^h)/(1 - ζ_m) | (h, m) = 1, 2 ≤ h < m/2}` on composite `m ≢ 2 (mod 4)`.

## Formalization Notes

- **Proposition 2.2 (`\label{prop3}`, `main.tex:373-412`) is false in both directions**:
  - **Backward failures (`m = 84`, Condition `(IV, 1)`, and `m = 204`, Condition `(IV, 2)`)**:
    `PeiFengCondIV` holds at both `m = 84` and `m = 204`, yet even quadratic characters induced
    from moduli `28` and `17` satisfy `L'(0, χ) = 0` (via `χ(3) = 1` and `(2/17) = 1`), producing
    explicit multiplicative dependencies among the cyclotomic units.
  - **Forward failure (`m = 21`)**: `21 = 3 * 7` fails all five conditions (since
    `3 ≡ 7 ≡ 3 (mod 4)`, `(III, 1)` requires both to be semi-primitive, whereas `3^3 ≡ -1 ≢ 1`
    modulo `7` gives `3` order `6 = φ(7)`, so `3` is primitive rather than semi-primitive mod `7`,
    while `7 ≡ 1 (mod 3)` has order `1 = φ(3)/2` and is semi-primitive mod `3`), yet every
    nontrivial even Dirichlet character modulo `21` has `L'(0, χ) ≠ 0`, making the cyclotomic
    units multiplicatively independent.
-/

public section

namespace Papers.arxiv_2408_13737

/-! ### 1. Cyclotomic Unit Norm and Character Helpers -/

private lemma halfCoprimeSet_eq_insert_openHalfCoprimeSet {q : ℕ} (hq : 3 ≤ q) :
    halfCoprimeSet q = insert 1 (openHalfCoprimeSet q) := by
  rw [halfCoprimeSet_eq_Ico hq]; ext a
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, mem_openHalfCoprimeSet,
    natCast_lt_half_iff]
  refine ⟨fun ⟨⟨ha1, ha_lt⟩, hc⟩ ↦ (eq_or_lt_of_le ha1).elim (fun h ↦ Or.inl h.symm)
    fun h ↦ Or.inr ⟨h, ha_lt, hc⟩, ?_⟩
  rintro (rfl | ⟨ha1, ha_lt, hc⟩)
  · exact ⟨⟨le_rfl, by omega⟩, Nat.coprime_one_left q⟩
  · exact ⟨⟨ha1.le, ha_lt⟩, hc⟩

private lemma one_notMem_openHalfCoprimeSet (q : ℕ) : 1 ∉ openHalfCoprimeSet q := by
  simp [mem_openHalfCoprimeSet]

private lemma openHalf_bounds {q a : ℕ} (ha : a ∈ openHalfCoprimeSet q) : 0 < a ∧ a < q := by
  have hm := mem_openHalfCoprimeSet.mp ha; have h2a := natCast_lt_half_iff.mp hm.2.1; omega

private lemma not_isPrimePow_of_mul_coprime (a b : ℕ) {q : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hcop : a.Coprime b) (hab : a * b = q) : ¬ IsPrimePow q := by
  rintro ⟨p, k, hp_prime, _, hpk⟩; have hp : p.Prime := Nat.prime_iff.mpr hp_prime
  have hdvd : ∀ c : ℕ, 1 < c → c ∣ p ^ k → p ∣ c := fun c hc hcp ↦ by
    rcases (Nat.dvd_prime_pow hp).mp hcp with ⟨_ | i, _, hi⟩
    · simp at hi; omega
    · exact hi ▸ dvd_pow_self p (Nat.succ_ne_zero i)
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd
    (hdvd a ha ⟨b, by rw [hab, hpk]⟩) (hdvd b hb ⟨a, by rw [mul_comm, hab, hpk]⟩))

private lemma coprime_sub_self_nt {q a : ℕ} (haq : a ≤ q) (hcop : a.Coprime q) :
    (q - a).Coprime q := by
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  refine Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (q - a) q))
  have hdvd : (q - a).gcd q ∣ (q - a) + a := by
    rw [Nat.sub_add_cancel haq]; exact Nat.gcd_dvd_right (q - a) q
  exact (Nat.dvd_add_right (Nat.gcd_dvd_left (q - a) q)).mp hdvd

private lemma sum_openHalfCoprimeSet_dirichletChar_eq_neg_one {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (heven : χ.Even) (hne : χ ≠ 1) :
    ∑ a ∈ openHalfCoprimeSet q, χ a = -1 := by
  classical
  let f : Bool × ℕ → ZMod q := fun p ↦ if p.1 then (p.2 : ZMod q) else -(p.2 : ZMod q)
  have hbij : ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ halfCoprimeSet q, χ (f p) =
      ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, χ x := by
    refine Finset.sum_bij (fun p _ ↦ f p) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
      (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    · have hu : IsUnit (p.2 : ZMod q) :=
        (ZMod.isUnit_iff_coprime p.2 q).mpr (mem_halfCoprimeSet.mp (Finset.mem_product.mp hp).2).2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases p with ⟨_ | _, a⟩ <;> [exact hu.neg; exact hu]
    · have h1 := mem_halfCoprimeSet.mp (Finset.mem_product.mp hp₁).2
      have h2 := mem_halfCoprimeSet.mp (Finset.mem_product.mp hp₂).2
      have hval_eq : ∀ a b : ℕ, a < q → b < q → (a : ZMod q) = (b : ZMod q) → a = b :=
        fun a b ha hb h ↦ by
          have hv := congr_arg ZMod.val h
          rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
      have hnot_opp : ∀ a b : ℕ, 1 ≤ a → a ≤ q / 2 → a.Coprime q → 1 ≤ b → b ≤ q / 2 →
          (a : ZMod q) ≠ -(b : ZMod q) := fun a b ha1 ha2 hac hb1 hb2 h ↦ by
        obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (a + b) q).mp
          (show ((a + b : ℕ) : ZMod q) = 0 by push_cast; rw [h, neg_add_cancel])
        have hk1 : k = 1 := by nlinarith [show a + b ≤ q by omega]
        subst hk1; rw [mul_one] at hk
        have ha1' : a = 1 := Nat.dvd_one.mp (hac.symm ▸ Nat.dvd_gcd ⟨2, by omega⟩ dvd_rfl)
        omega
      rcases p₁ with ⟨_ | _, a₁⟩ <;> rcases p₂ with ⟨_ | _, a₂⟩
      · exact Prod.ext rfl (hval_eq _ _ (by omega) (by omega) (neg_inj.mp heq))
      · exact absurd heq.symm (hnot_opp a₂ a₁ h2.1 h2.2.1 h2.2.2 h1.1 h1.2.1)
      · exact absurd heq (hnot_opp a₁ a₂ h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1)
      · exact Prod.ext rfl (hval_eq _ _ (by omega) (by omega) heq)
    · have hx_u : IsUnit x := (Finset.mem_filter.mp hx).2
      have hne0 : x ≠ 0 := fun h0 ↦
        let _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
        zero_ne_one (isUnit_zero_iff.mp (h0 ▸ hx_u))
      have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦
        hne0 (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])
      have hx_lt : x.val < q := ZMod.val_lt x
      have hx_cop : x.val.Coprime q :=
        (ZMod.isUnit_iff_coprime x.val q).mp ((ZMod.natCast_zmod_val x).symm ▸ hx_u)
      by_cases hle : x.val ≤ q / 2
      · exact ⟨(true, x.val), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          mem_halfCoprimeSet.mpr ⟨hx_pos, hle, hx_cop⟩⟩, ZMod.natCast_zmod_val x⟩
      · refine ⟨(false, q - x.val), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          mem_halfCoprimeSet.mpr ⟨by omega, by omega, coprime_sub_self_nt hx_lt.le hx_cop⟩⟩, ?_⟩
        dsimp only [f]; simp [Nat.cast_sub hx_lt.le]
  have hprod : ∑ p ∈ (Finset.univ : Finset Bool) ×ˢ halfCoprimeSet q, χ (f p) =
      2 * ∑ a ∈ halfCoprimeSet q, χ a := by
    have hev : ∀ x : ZMod q, χ (-x) = χ x := heven.to_fun
    rw [Finset.sum_product, Fintype.sum_bool]
    simp only [f, ↓reduceIte, Bool.false_eq_true, hev, two_mul]
  have hunit_sum : ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, χ x = 0 := by
    rw [Finset.sum_filter]; trans ∑ x : ZMod q, χ x
    · exact Finset.sum_congr rfl fun x _ ↦ by
        split_ifs with hx <;> [rfl; exact (χ.map_nonunit hx).symm]
    · exact χ.sum_eq_zero_of_ne_one hne
  have hhalf0 : ∑ a ∈ halfCoprimeSet q, χ a = 0 :=
    (mul_eq_zero.mp (by rw [← hprod, hbij, hunit_sum])).resolve_left two_ne_zero
  rw [halfCoprimeSet_eq_insert_openHalfCoprimeSet hq,
    Finset.sum_insert (one_notMem_openHalfCoprimeSet q), Nat.cast_one, map_one] at hhalf0
  linear_combination hhalf0

private lemma cyclotomicUnitRatio_pow_two_mul {q s : ℕ} (hq : 3 ≤ q) :
    cyclotomicUnitRatio q s ^ (2 * q) = ((‖cyclotomicUnitRatio q s‖ : ℝ) : ℂ) ^ (2 * q) := by
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : ∀ k : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I / q) ^ k) ^ (2 * q) =
      (-1 : ℂ) ^ q * ((2 * Real.sin (k * Real.pi / q) : ℝ) : ℂ) ^ (2 * q) := fun k ↦ by
    let θ : ℝ := k * Real.pi / q
    have hdiff : Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I) =
        2 * Complex.I * (Real.sin θ : ℂ) := by
      rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg]
      push_cast; ring
    have h1 : 1 - Complex.exp (2 * Real.pi * Complex.I / q) ^ k =
        Complex.exp ((θ : ℂ) * Complex.I) * (-Complex.I) *
          ((2 * Real.sin (k * Real.pi / q) : ℝ) : ℂ) := by
      rw [← Complex.exp_nat_mul, show (k : ℂ) * (2 * Real.pi * Complex.I / q) =
          (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I by dsimp only [θ]; push_cast; ring,
        Complex.exp_add]
      have hmul_inv :
          Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add, show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by ring,
          Complex.exp_zero]
      calc 1 - Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)
        _ = -Complex.exp ((θ : ℂ) * Complex.I) *
              (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)) := by
            rw [mul_sub, ← hmul_inv]; ring
        _ = Complex.exp ((θ : ℂ) * Complex.I) * (-Complex.I) *
              ((2 * Real.sin (k * Real.pi / q) : ℝ) : ℂ) := by
            rw [hdiff]; dsimp only [θ]; push_cast; ring
    have hexp_pow : Complex.exp ((θ : ℂ) * Complex.I) ^ (2 * q) = 1 := by
      rw [← Complex.exp_nat_mul, show ((2 * q : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
          (k : ℤ) * (2 * Real.pi * Complex.I) by dsimp only [θ]; push_cast; field_simp [hqC]]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hI_pow : (-Complex.I) ^ (2 * q) = (-1 : ℂ) ^ q := by
      rw [pow_mul]; congr 1; calc (-Complex.I) ^ 2 = Complex.I * Complex.I := by ring
        _ = -1 := Complex.I_mul_I
    rw [h1, mul_pow, mul_pow, hexp_pow, one_mul, hI_pow]
  have hfac1 := hfac 1; rw [pow_one] at hfac1
  rw [cyclotomicUnitRatio_def, div_pow, hfac s, hfac1,
    mul_div_mul_left _ _ (pow_ne_zero q (by norm_num))]
  have hnorm_sq : ∀ k : ℕ, ((2 * Real.sin (k * Real.pi / q) : ℝ) : ℂ) ^ (2 * q) =
      ((‖1 - Complex.exp (2 * Real.pi * Complex.I / q) ^ k‖ : ℝ) : ℂ) ^ (2 * q) := fun k ↦ by
    have harg : 1 - Complex.exp (2 * Real.pi * Complex.I / q) ^ k =
        1 - Complex.exp (((2 * k * Real.pi / q : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring
    rw [harg, Complex.norm_one_sub_exp_mul_I,
      show 2 * (k : ℝ) * Real.pi / q / 2 = k * Real.pi / q by ring,
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, mul_pow, mul_pow, (even_two_mul q).pow_abs]
  rw [hnorm_sq s, hnorm_sq 1, pow_one, ← div_pow, ← Complex.ofReal_div, ← norm_div,
    ← cyclotomicUnitRatio_def]

private lemma norm_cyclotomicUnitRatio {q s : ℕ} (hq : 3 ≤ q) (hs0 : 0 < s) (hsq : s < q) :
    ‖cyclotomicUnitRatio q s‖ =
      (2 * Real.sin (s * Real.pi / q)) / (2 * Real.sin (Real.pi / q)) := by
  rw [cyclotomicUnitRatio_def, norm_div,
    show Complex.exp (2 * Real.pi * Complex.I / q) ^ s =
      Complex.exp (2 * Real.pi * Complex.I * s / q) by rw [← Complex.exp_nat_mul]; congr 1; ring,
    Complex.norm_one_sub_exp_two_pi_mul_I_div (by omega) hs0 hsq]
  have hn1 := Complex.norm_one_sub_exp_two_pi_mul_I_div (by omega) zero_lt_one (by omega : 1 < q)
  simp only [Nat.cast_one, mul_one, one_mul] at hn1; rw [hn1]

private lemma norm_cyclotomicUnitRatio_pos {q s : ℕ} (hq : 3 ≤ q) (hs0 : 0 < s) (hsq : s < q) :
    0 < ‖cyclotomicUnitRatio q s‖ := by
  rw [norm_cyclotomicUnitRatio hq hs0 hsq]
  exact div_pos (Real.two_mul_sin_mul_pi_div_pos hs0 hsq)
    (by simpa using Real.two_mul_sin_mul_pi_div_pos (q := q) zero_lt_one (by omega : 1 < q))

private lemma sum_mul_log_norm_cyclotomicUnitRatio {q : ℕ} (hq : 3 ≤ q) (hnp : ¬ IsPrimePow q)
    (w : openHalfCoprimeSet q → ℝ) :
    ∑ s : openHalfCoprimeSet q, w s * Real.log ‖cyclotomicUnitRatio q s.1‖ =
      ∑ s : openHalfCoprimeSet q,
        (w s + ∑ t : openHalfCoprimeSet q, w t) *
          Real.log (2 * Real.sin (s.1 * Real.pi / q)) := by
  have hlog1 : Real.log (2 * Real.sin (Real.pi / q)) =
      -∑ s : openHalfCoprimeSet q, Real.log (2 * Real.sin (s.1 * Real.pi / q)) := by
    have hsum_ico := Real.sum_log_two_mul_sin_coprime_Ico hq hnp
    rw [← halfCoprimeSet_eq_Ico hq, halfCoprimeSet_eq_insert_openHalfCoprimeSet hq,
      Finset.sum_insert (one_notMem_openHalfCoprimeSet q), Nat.cast_one, one_mul,
      ← Finset.sum_coe_sort] at hsum_ico
    linarith
  have hcongr : ∑ s : openHalfCoprimeSet q, w s * Real.log ‖cyclotomicUnitRatio q s.1‖ =
      ∑ s : openHalfCoprimeSet q, w s *
        (Real.log (2 * Real.sin (s.1 * Real.pi / q)) -
          Real.log (2 * Real.sin (Real.pi / q))) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsb := openHalf_bounds s.2
    have hs_pos := Real.two_mul_sin_mul_pi_div_pos (q := q) hsb.1 hsb.2
    have h1_pos := Real.two_mul_sin_mul_pi_div_pos (q := q) zero_lt_one (by omega : 1 < q)
    simp only [Nat.cast_one, one_mul] at h1_pos
    rw [norm_cyclotomicUnitRatio hq hsb.1 hsb.2, Real.log_div hs_pos.ne' h1_pos.ne']
  rw [hcongr]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hlog1, mul_neg, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-! ### 2. Concrete Quadratic Characters (`M = 17, 28`) and Refutation Helpers -/

private lemma changeLevel_intChar_props {q M : ℕ} [NeZero q] (hMq : M ∣ q)
    (χ : DirichletCharacter ℤ M) (heven : χ.Even) :
    let Φ : DirichletCharacter ℂ q :=
      DirichletCharacter.changeLevel hMq (χ.ringHomComp (Int.castRingHom ℂ))
    Φ.Even ∧ IsDirichletType (Φ : ZMod q → ℂ) ∧ IsAlgebraicValued (Φ : ZMod q → ℂ) ∧
      (∀ {a : ℕ}, a.Coprime q → Φ a = ((χ a : ℤ) : ℂ)) := by
  let χℂ : DirichletCharacter ℂ M := χ.ringHomComp (Int.castRingHom ℂ)
  let Φ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel hMq χℂ
  have hχℂ_even : χℂ.Even := by
    rw [DirichletCharacter.Even, MulChar.ringHomComp_apply]
    change ((χ (-1 : ZMod M) : ℤ) : ℂ) = 1; rw [heven, Int.cast_one]
  refine ⟨(DirichletCharacter.even_changeLevel_iff hMq χℂ).mpr hχℂ_even,
    IsDirichletType.of_dirichletCharacter Φ, isAlgebraicValued_iff.mpr fun x ↦ ?_,
    fun {a} ha ↦ ?_⟩
  · by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      have hu : Φ (u : ZMod q) = ((χ (ZMod.cast (u : ZMod q)) : ℤ) : ℂ) := by
        simp [Φ, χℂ, DirichletCharacter.changeLevel_eq_cast_of_dvd]
      rw [hu]; exact isAlgebraic_intCast _
    · rw [Φ.map_nonunit hx]; exact isAlgebraic_zero
  · simpa [Φ, χℂ] using
      DirichletCharacter.changeLevel_eq_cast_of_dvd' χℂ hMq (Nat.isCoprime_iff_coprime.mpr ha)

private lemma prop3_refute_of_char {q M : ℕ} [NeZero q] [NeZero M] (hq : 3 ≤ q)
    (hnp : ¬ IsPrimePow q) (hMq : M ∣ q) (χ : DirichletCharacter ℤ M) (heven : χ.Even)
    (hne : χ ≠ 1) (hp : ∃ p ∈ q.primeFactors, χ p = 1)
    (ha_wit : ∃ a ∈ openHalfCoprimeSet q, χ a ≠ 1) :
    ¬ Prop3CyclotomicUnitsIndependent q := by
  let χℂ : DirichletCharacter ℂ M := χ.ringHomComp (Int.castRingHom ℂ)
  let Φ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel hMq χℂ
  obtain ⟨hΦ_even, hΦ_dir, _, hΦ_apply⟩ := changeLevel_intChar_props hMq χ heven
  have hχℂ_even : χℂ.Even := (DirichletCharacter.even_changeLevel_iff hMq χℂ).mp hΦ_even
  have hχℂ_ne : χℂ ≠ 1 := (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr hne
  have hΦ_deriv : deriv (ZMod.LFunction (Φ : ZMod q → ℂ)) 0 = 0 := by
    change deriv (DirichletCharacter.LFunction (DirichletCharacter.changeLevel hMq χℂ)) 0 = 0
    rw [DirichletCharacter.deriv_LFunction_zero_changeLevel hMq hχℂ_ne hχℂ_even]
    obtain ⟨p, hp_mem, hp1⟩ := hp
    rw [Finset.prod_eq_zero hp_mem (by simp [χℂ, hp1]), mul_zero]
  obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := ha_wit
  have ha₀_cop : a₀.Coprime q := (mem_openHalfCoprimeSet.mp ha₀_mem).2.2
  have hΦ_nonconst : ¬ IsConstOnUnits (Φ : ZMod q → ℂ) := by
    intro hconst; rcases isConstOnUnits_iff.mp hconst with ⟨c, hc⟩
    have hc1 := hc 1 isUnit_one; have hca := hc a₀ ((ZMod.isUnit_iff_coprime a₀ q).mpr ha₀_cop)
    rw [map_one] at hc1; rw [hΦ_apply ha₀_cop, ← hc1] at hca
    exact ha₀_ne (by exact_mod_cast hca)
  intro hindep
  have hΦ_ne1 : Φ ≠ 1 := fun h1 ↦ hΦ_nonconst (isConstOnUnits_iff.mpr
    ⟨1, fun x hx ↦ by rw [h1]; exact MulChar.one_apply hx⟩)
  have hsum_neg1 := sum_openHalfCoprimeSet_dirichletChar_eq_neg_one hq hΦ_even hΦ_ne1
  have hsum_w : ∑ s : openHalfCoprimeSet q, -(χ s.1 : ℤ) = 1 := by
    have hC : ((∑ s : openHalfCoprimeSet q, -(χ s.1 : ℤ) : ℤ) : ℂ) = (1 : ℂ) := by
      push_cast
      have hcongr : ∑ s : openHalfCoprimeSet q, ((χ s.1 : ℤ) : ℂ) =
          ∑ s ∈ openHalfCoprimeSet q, Φ s := by
        rw [← Finset.sum_coe_sort (openHalfCoprimeSet q) (fun s ↦ Φ s)]
        exact Finset.sum_congr rfl fun s _ ↦ (hΦ_apply (mem_openHalfCoprimeSet.mp s.2).2.2).symm
      rw [Finset.sum_neg_distrib, hcongr, hsum_neg1, neg_neg]
    exact_mod_cast hC
  let w : openHalfCoprimeSet q → ℤ := fun s ↦ -(χ s.1)
  let e : openHalfCoprimeSet q → ℤ := fun s ↦ 2 * (q : ℤ) * w s
  have hsum_wR : ∑ s : openHalfCoprimeSet q, (w s : ℝ) = 1 := by exact_mod_cast hsum_w
  have hlog_eq_0 : ∑ s : openHalfCoprimeSet q,
      (w s : ℝ) * Real.log ‖cyclotomicUnitRatio q s.1‖ = 0 := by
    rw [sum_mul_log_norm_cyclotomicUnitRatio hq hnp, hsum_wR]
    have h8eq21 := eq_8eq21 hq hnp hΦ_even.to_fun hΦ_dir
    change deriv (ZMod.LFunction (Φ : ZMod q → ℂ)) 0 = _ at h8eq21
    rw [hΦ_deriv, eq_comm, neg_eq_zero, ← Finset.sum_coe_sort] at h8eq21
    have hre := congr_arg Complex.re h8eq21; rw [Complex.zero_re, Complex.re_sum] at hre
    have hneg : ∑ s : openHalfCoprimeSet q,
        -(((Φ s.1 - Φ 1) * Real.log (2 * Real.sin (s.1 * Real.pi / q))).re) = 0 := by
      rw [Finset.sum_neg_distrib, hre, neg_zero]
    refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ ?_) hneg
    dsimp only [w]; rw [hΦ_apply (mem_openHalfCoprimeSet.mp s.2).2.2, map_one]; push_cast
    simp only [Complex.mul_re, Complex.sub_re, Complex.intCast_re, Complex.one_re,
      Complex.ofReal_re, Complex.sub_im, Complex.intCast_im, Complex.one_im, sub_self,
      Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hprod_norm : ∏ s : openHalfCoprimeSet q, ‖cyclotomicUnitRatio q s.1‖ ^ w s = 1 := by
    refine Real.log_injOn_pos (Finset.prod_pos fun s _ ↦ zpow_pos (norm_cyclotomicUnitRatio_pos
      hq (openHalf_bounds s.2).1 (openHalf_bounds s.2).2) _) zero_lt_one ?_
    have hne_zpow : ∀ s ∈ (Finset.univ : Finset (openHalfCoprimeSet q)),
        ‖cyclotomicUnitRatio q s.1‖ ^ w s ≠ 0 := fun s _ ↦ (zpow_pos
      (norm_cyclotomicUnitRatio_pos hq (openHalf_bounds s.2).1 (openHalf_bounds s.2).2) _).ne'
    rw [Real.log_prod hne_zpow, Real.log_one]; simpa [Real.log_zpow] using hlog_eq_0
  have hprod_cyc : ∏ s : openHalfCoprimeSet q, cyclotomicUnitRatio q s.1 ^ e s = 1 := by
    have hcongr : ∀ s : openHalfCoprimeSet q,
        cyclotomicUnitRatio q s.1 ^ e s =
          (((‖cyclotomicUnitRatio q s.1‖ ^ w s : ℝ) : ℂ) ^ (2 * q)) := fun s ↦ by
      dsimp only [e]
      calc cyclotomicUnitRatio q s.1 ^ (2 * (q : ℤ) * w s)
        _ = (cyclotomicUnitRatio q s.1 ^ ((2 * q : ℕ) : ℤ)) ^ w s := by
            rw [← zpow_mul, show (2 : ℤ) * q * w s = ((2 * q : ℕ) : ℤ) * w s by push_cast; ring]
        _ = (((‖cyclotomicUnitRatio q s.1‖ : ℝ) : ℂ) ^ (2 * q)) ^ w s := by
            rw [zpow_natCast, cyclotomicUnitRatio_pow_two_mul hq]
        _ = (((‖cyclotomicUnitRatio q s.1‖ ^ w s : ℝ) : ℂ)) ^ (2 * q) := by
            rw [← zpow_natCast, ← zpow_mul, mul_comm ((2 * q : ℕ) : ℤ) (w s), zpow_mul,
              zpow_natCast, Complex.ofReal_zpow]
    simp_rw [hcongr, Finset.prod_pow, ← Complex.ofReal_prod, hprod_norm, Complex.ofReal_one,
      one_pow]
  have he_a0 := prop3CyclotomicUnitsIndependent_iff.mp hindep e hprod_cyc ⟨a₀, ha₀_mem⟩
  have hw0 : w ⟨a₀, ha₀_mem⟩ = 0 :=
    (mul_eq_zero.mp he_a0).resolve_left (mul_ne_zero two_ne_zero (by omega))
  have hw0' : χ (a₀ : ℤ) = 0 := by simpa [w] using neg_eq_zero.mp hw0
  exact ((χ.apply_ne_zero_iff (a₀ : ℤ)).mpr
    (Nat.isCoprime_iff_coprime.mpr (ha₀_cop.coprime_dvd_right hMq))) hw0'

private lemma orderOf_unitOfCoprime_eq {a n d : ℕ} (hd : 0 < d) (hcop : a.Coprime n)
    (hd1 : (a : ZMod n) ^ d = 1) (hlt : ∀ m ∈ Finset.Ico 1 d, (a : ZMod n) ^ m ≠ 1) :
    orderOf (ZMod.unitOfCoprime a hcop) = d := by
  rw [orderOf_eq_iff hd]
  exact ⟨by ext; simpa [ZMod.coe_unitOfCoprime] using hd1, fun m hm hm0 hpow ↦
    hlt m (Finset.mem_Ico.mpr ⟨hm0, hm⟩)
      (by simpa [Units.ext_iff, ZMod.coe_unitOfCoprime] using hpow)⟩

private lemma isPrim_of_ord (n q d : ℕ) (hd : 0 < d) (hcop : n.Coprime q) (hqt : q.totient = d)
    (hd1 : (n : ZMod q) ^ d = 1) (hlt : ∀ m ∈ Finset.Ico 1 d, (n : ZMod q) ^ m ≠ 1) :
    IsPrimitiveRootMod n q :=
  isPrimitiveRootMod_iff.mpr ⟨hcop, hqt ▸ orderOf_unitOfCoprime_eq hd hcop hd1 hlt⟩

private lemma isSemi_of_ord (n q d : ℕ) (hd : 0 < d) (hcop : n.Coprime q)
    (hqt : q.totient = 2 * d) (hd1 : (n : ZMod q) ^ d = 1)
    (hlt : ∀ m ∈ Finset.Ico 1 d, (n : ZMod q) ^ m ≠ 1) : IsSemiPrimitiveRootMod n q := by
  rw [isSemiPrimitiveRootMod_def]
  exact ⟨hcop, by rw [hqt, orderOf_unitOfCoprime_eq hd hcop hd1 hlt]⟩

private noncomputable def char17Int : DirichletCharacter ℤ 17 :=
  have : Fact (Nat.Prime 17) := ⟨by decide⟩; quadraticChar (ZMod 17)

private lemma char17Int_props :
    char17Int.Even ∧ char17Int ≠ 1 ∧ char17Int (2 : ZMod 17) = 1 ∧
      char17Int (5 : ZMod 17) = -1 := by
  have hm1_ne : (-1 : ZMod 17) ≠ 0 := by decide
  have hm1_sq : IsSquare (-1 : ZMod 17) := by decide
  have h2_ne : (2 : ZMod 17) ≠ 0 := by decide
  have h2_sq : IsSquare (2 : ZMod 17) := by decide
  have h5_nsq : ¬ IsSquare (5 : ZMod 17) := by decide
  have h5_u : IsUnit (5 : ZMod 17) := by decide
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hev : char17Int.Even := (quadraticChar_one_iff_isSquare hm1_ne).mpr hm1_sq
  have h2 : char17Int (2 : ZMod 17) = 1 := (quadraticChar_one_iff_isSquare h2_ne).mpr h2_sq
  have h5 : char17Int (5 : ZMod 17) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr h5_nsq
  have hne : char17Int ≠ 1 := fun h1 ↦ by
    have h5' := congr_fun (congr_arg DFunLike.coe h1) (5 : ZMod 17)
    rw [MulChar.one_apply h5_u, h5] at h5'; norm_num at h5'
  exact ⟨hev, hne, h2, h5⟩

private noncomputable def char28Int : DirichletCharacter ℤ 28 :=
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  DirichletCharacter.changeLevel (by decide : 4 ∣ 28) ZMod.χ₄ *
    DirichletCharacter.changeLevel (by decide : 7 ∣ 28) (quadraticChar (ZMod 7))

private lemma changeLevel_nat {d q : ℕ} (hd : d ∣ q)
    (ψ : DirichletCharacter ℤ d) {n : ℕ} (hn : n.Coprime q) :
    DirichletCharacter.changeLevel hd ψ n = ψ n := by
  simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd
    (Nat.isCoprime_iff_coprime.mpr hn)

private lemma char28Int_props :
    char28Int.Even ∧ char28Int ≠ 1 ∧ char28Int (3 : ZMod 28) = 1 ∧
      char28Int (5 : ZMod 28) = -1 := by
  have hm1_nsq : ¬ IsSquare (-1 : ZMod 7) := by decide
  have h3_nsq : ¬ IsSquare (3 : ZMod 7) := by decide
  have h5_nsq : ¬ IsSquare (5 : ZMod 7) := by decide
  have h5_u : IsUnit (5 : ZMod 28) := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hev : char28Int.Even := by
    rw [DirichletCharacter.Even, char28Int, MulChar.mul_apply,
      DirichletCharacter.changeLevel_apply_neg_one, DirichletCharacter.changeLevel_apply_neg_one,
      quadraticChar_neg_one_iff_not_isSquare.mpr hm1_nsq, show ZMod.χ₄ (-1 : ZMod 4) = -1 by decide]
    norm_num
  have h3 : char28Int (3 : ZMod 28) = 1 := by
    change char28Int ((3 : ℕ) : ZMod 28) = 1; dsimp only [char28Int]
    rw [MulChar.mul_apply, changeLevel_nat _ _ (by decide), changeLevel_nat _ _ (by decide),
      show ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 by decide, show ((3 : ℕ) : ZMod 7) = 3 from rfl,
      quadraticChar_neg_one_iff_not_isSquare.mpr h3_nsq]
    norm_num
  have h5 : char28Int (5 : ZMod 28) = -1 := by
    change char28Int ((5 : ℕ) : ZMod 28) = -1; dsimp only [char28Int]
    rw [MulChar.mul_apply, changeLevel_nat _ _ (by decide), changeLevel_nat _ _ (by decide),
      show ZMod.χ₄ ((5 : ℕ) : ZMod 4) = 1 by decide, show ((5 : ℕ) : ZMod 7) = 5 from rfl,
      quadraticChar_neg_one_iff_not_isSquare.mpr h5_nsq]
    norm_num
  have hne : char28Int ≠ 1 := fun h1 ↦ by
    have h5' := congr_fun (congr_arg DFunLike.coe h1) (5 : ZMod 28)
    rw [MulChar.one_apply h5_u, h5] at h5'; norm_num at h5'
  exact ⟨hev, hne, h3, h5⟩

private lemma exists_even_intChar_deriv_LFunction_zero_aux {q M p : ℕ} [NeZero q] [NeZero M]
    (hq : 3 ≤ q) (hMq : M ∣ q) (hp : p.Prime) (hpq : p ∣ q) (h5cop : Nat.Coprime 5 q)
    (ψ : DirichletCharacter ℤ M) (hev : ψ.Even) (hne : ψ ≠ 1) (hp1 : ψ (p : ZMod M) = 1)
    (h5 : ψ (5 : ZMod M) = -1) :
    ∃ χ : DirichletCharacter ℤ q, χ.Even ∧ χ ≠ 1 ∧ χ 5 = -1 ∧
      deriv (ZMod.LFunction (fun x : ZMod q ↦ ((χ x : ℤ) : ℂ))) 0 = 0 := by
  let χ : DirichletCharacter ℤ q := DirichletCharacter.changeLevel hMq ψ
  have hχ_even : χ.Even := by
    rw [DirichletCharacter.Even, DirichletCharacter.changeLevel_apply_neg_one]; exact hev
  have hχ5 : χ 5 = -1 := by
    change χ (5 : ℕ) = -1
    rw [changeLevel_nat hMq ψ h5cop]; exact h5
  have hχ_ne1 : χ ≠ 1 := fun h1 ↦ by
    have h5' : χ 5 = (1 : DirichletCharacter ℤ q) 5 := congr_arg (· 5) h1
    have h5u : IsUnit (5 : ZMod q) := by
      simpa using (ZMod.isUnit_iff_coprime 5 q).mpr h5cop
    rw [hχ5, MulChar.one_apply h5u] at h5'
    norm_num at h5'
  let ψℂ : DirichletCharacter ℂ M := ψ.ringHomComp (Int.castRingHom ℂ)
  let Φℂ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel hMq ψℂ
  have hfun : (fun x : ZMod q ↦ ((χ x : ℤ) : ℂ)) = (Φℂ : ZMod q → ℂ) := by
    ext x; by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      simp [χ, Φℂ, ψℂ, DirichletCharacter.changeLevel_eq_cast_of_dvd]
    · simp [χ.map_nonunit hx, Φℂ.map_nonunit hx]
  have hψℂ_even : ψℂ.Even := by
    rw [DirichletCharacter.Even, MulChar.ringHomComp_apply]
    change ((ψ (-1 : ZMod M) : ℤ) : ℂ) = 1; rw [hev, Int.cast_one]
  have hψℂ_ne : ψℂ ≠ 1 := (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr hne
  have hderiv : deriv (ZMod.LFunction (fun x : ZMod q ↦ ((χ x : ℤ) : ℂ))) 0 = 0 := by
    rw [hfun]
    change deriv (DirichletCharacter.LFunction (DirichletCharacter.changeLevel hMq ψℂ)) 0 = 0
    rw [DirichletCharacter.deriv_LFunction_zero_changeLevel hMq hψℂ_ne hψℂ_even]
    have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩
    rw [Finset.prod_eq_zero hp_mem (by simp [ψℂ, hp1]), mul_zero]
  exact ⟨χ, hχ_even, hχ_ne1, hχ5, hderiv⟩

/-- Shared integer-character counterexample generator for multiples of `17` (with `2 ∣ q`) and
multiples of `28` (with `3 ∣ q`): yields an even nontrivial `χ : DirichletCharacter ℤ q` with
`χ 5 = -1` and `L'(0, χ) = 0`. -/
theorem exists_even_intChar_deriv_LFunction_zero {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (hdiv : (17 ∣ q ∧ 2 ∣ q ∧ Nat.Coprime 5 q) ∨ (28 ∣ q ∧ 3 ∣ q ∧ Nat.Coprime 5 q)) :
    ∃ χ : DirichletCharacter ℤ q, χ.Even ∧ χ ≠ 1 ∧ χ 5 = -1 ∧
      deriv (ZMod.LFunction (fun x : ZMod q ↦ ((χ x : ℤ) : ℂ))) 0 = 0 := by
  rcases hdiv with ⟨h17, h2, h5cop⟩ | ⟨h28, h3, h5cop⟩
  · exact exists_even_intChar_deriv_LFunction_zero_aux hq h17 (by decide) h2 h5cop char17Int
      char17Int_props.1 char17Int_props.2.1 char17Int_props.2.2.1 char17Int_props.2.2.2
  · exact exists_even_intChar_deriv_LFunction_zero_aux hq h28 (by decide) h3 h5cop char28Int
      char28Int_props.1 char28Int_props.2.1 char28Int_props.2.2.1 char28Int_props.2.2.2

/-- If `¬ 4 ∣ m`, then `PeiFengCondI m`, `PeiFengCondII m`, and `PeiFengCondIV m` cannot hold. -/
theorem not_peiFengCondI_II_IV_of_not_dvd_four {m : ℕ} (hm4 : ¬ 4 ∣ m) :
    ¬ PeiFengCondI m ∧ ¬ PeiFengCondII m ∧ ¬ PeiFengCondIV m := by
  refine ⟨?_, ?_, ?_⟩
  · rw [peiFengCondI_iff]; rintro ⟨p₁, α₁, _, _, _, hm, _⟩; exact hm4 ⟨p₁ ^ α₁, hm⟩
  · rw [peiFengCondII_iff]; rintro ⟨α₀, p₁, α₁, hα₀, _, _, _, hm, _⟩
    exact hm4 (dvd_trans (dvd_trans (by decide : 4 ∣ 8) (pow_dvd_pow 2 hα₀)) ⟨p₁ ^ α₁, hm⟩)
  · rw [peiFengCondIV_iff]; rintro ⟨p₁, p₂, α₁, α₂, _, _, _, _, _, _, _, hm, _⟩
    exact hm4 ⟨p₁ ^ α₁ * p₂ ^ α₂, by rw [hm, mul_assoc]⟩

/-! ### 3. Refutation of the Pei–Feng Equivalence at `m = 84`, `m = 204`, and `m = 21` -/

private lemma peiFengCondIV_84 : PeiFengCondIV 84 := by
  rw [peiFengCondIV_iff]
  refine ⟨3, 7, 1, 1, by decide, by decide, by decide, by decide, by decide, le_rfl, le_rfl,
    by norm_num, by decide, Or.inl ⟨by decide, by decide, ?_, ?_⟩⟩
  · exact Or.inl ⟨isPrim_of_ord 2 (3 ^ 1) 2 (by omega) (by decide) (by decide) (by decide)
        (by decide),
      isSemi_of_ord 2 (7 ^ 1) 3 (by omega) (by decide) (by decide) (by decide) (by decide)⟩
  · exact Or.inl ⟨isPrim_of_ord 3 (2 * 7 ^ 1) 6 (by omega) (by decide) (by decide) (by decide)
        (by decide),
      isSemi_of_ord 7 (2 * 3 ^ 1) 1 (by omega) (by decide) (by decide) (by decide) (by decide)⟩

/-- At `m = 84`, the fourth Pei–Feng condition (`PeiFengCondIV 84`, hence
`SatisfiesPeiFengProp3 84`) holds via `p₁ = 3`, `p₂ = 7`, `α₁ = α₂ = 1`. -/
theorem satisfiesPeiFengProp3_84 : SatisfiesPeiFengProp3 84 :=
  satisfiesPeiFengProp3_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl peiFengCondIV_84))))

/-- At `m = 84`, the cyclotomic units `{(1 - ζ_84^h)/(1 - ζ_84) | 2 ≤ h < 42, (h,84)=1}` are
multiplicatively dependent. -/
theorem not_prop3CyclotomicUnitsIndependent_84 : ¬ Prop3CyclotomicUnitsIndependent 84 :=
  prop3_refute_of_char (q := 84) (M := 28) (by omega)
    (not_isPrimePow_of_mul_coprime 3 28 (by omega) (by omega) (by decide) (by norm_num))
    (by decide) char28Int char28Int_props.1 char28Int_props.2.1
    ⟨3, Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩,
      by simpa using char28Int_props.2.2.1⟩
    ⟨5, mem_openHalfCoprimeSet.mpr ⟨by omega, natCast_lt_half_iff.mpr (by omega), by decide⟩,
      by change char28Int (5 : ZMod 28) ≠ 1; rw [char28Int_props.2.2.2]; norm_num⟩

private lemma peiFengCondIV_204 : PeiFengCondIV 204 := by
  rw [peiFengCondIV_iff]
  refine ⟨17, 3, 1, 1, by decide, by decide, by decide, by decide, by decide, le_rfl, le_rfl,
    by norm_num, by decide, Or.inr ⟨by decide, by decide, ?_, ?_, ?_⟩⟩
  · exact isPrim_of_ord 2 (3 ^ 1) 2 (by omega) (by decide) (by decide) (by decide) (by decide)
  · exact isPrim_of_ord 17 (3 ^ 1) 2 (by omega) (by decide) (by decide) (by decide) (by decide)
  · exact isPrim_of_ord 3 (17 ^ 1) 16 (by omega) (by decide) (by decide) (by decide) (by decide)

/-- At `m = 204`, the fourth Pei–Feng condition (`PeiFengCondIV 204`, hence
`SatisfiesPeiFengProp3 204`) holds via `p₁ = 17`, `p₂ = 3`, `α₁ = α₂ = 1`. -/
theorem satisfiesPeiFengProp3_204 : SatisfiesPeiFengProp3 204 :=
  satisfiesPeiFengProp3_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl peiFengCondIV_204))))

/-- At `m = 204`, the cyclotomic units `{(1 - ζ_204^h)/(1 - ζ_204) | 2 ≤ h < 102, (h,204)=1}` are
multiplicatively dependent. -/
theorem not_prop3CyclotomicUnitsIndependent_204 : ¬ Prop3CyclotomicUnitsIndependent 204 :=
  prop3_refute_of_char (q := 204) (M := 17) (by omega)
    (not_isPrimePow_of_mul_coprime 4 51 (by omega) (by omega) (by decide) (by norm_num))
    (by decide) char17Int char17Int_props.1 char17Int_props.2.1
    ⟨2, Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩,
      by simpa using char17Int_props.2.2.1⟩
    ⟨5, mem_openHalfCoprimeSet.mpr ⟨by omega, natCast_lt_half_iff.mpr (by omega), by decide⟩,
      by change char17Int (5 : ZMod 17) ≠ 1; rw [char17Int_props.2.2.2]; norm_num⟩

/-- At `m = 21`, none of Pei–Feng's five arithmetic conditions hold (`3` is not a semi-primitive
root modulo `7`). -/
theorem not_satisfiesPeiFengProp3_21 : ¬ SatisfiesPeiFengProp3 21 := by
  have hI_II_IV := not_peiFengCondI_II_IV_of_not_dvd_four (by decide : ¬ 4 ∣ 21)
  have hnot_semi : ¬ IsSemiPrimitiveRootMod 3 (7 ^ 1) := by
    rw [isSemiPrimitiveRootMod_def]; rintro ⟨hcop, ho⟩
    have htot : Nat.totient (7 ^ 1) = 6 := by decide
    have ho3 : orderOf (ZMod.unitOfCoprime 3 hcop) = 3 := by rw [htot] at ho; omega
    have hval3 : ((ZMod.unitOfCoprime 3 hcop ^ 3 : (ZMod (7 ^ 1))ˣ) : ZMod (7 ^ 1)) = 1 := by
      nth_rw 2 [← ho3]
      rw [pow_orderOf_eq_one]; rfl
    simp only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] at hval3
    exact (by decide : (3 : ZMod (7 ^ 1)) ^ 3 ≠ 1) hval3
  have hdvd21 : ∀ p α : ℕ, p.Prime → 1 ≤ α → p ^ α ∣ 21 → p = 3 ∨ p = 7 := fun p α hp hα hd ↦
    have hp21 : p ∣ 21 := (dvd_pow_self p (by omega)).trans hd
    (by decide : ∀ p ≤ 21, p.Prime → p ∣ 21 → p = 3 ∨ p = 7) p (Nat.le_of_dvd (by decide) hp21)
      hp hp21
  rw [satisfiesPeiFengProp3_iff]; rintro (hI | hII | hIII | hIV | hV)
  · exact hI_II_IV.1 hI
  · exact hI_II_IV.2.1 hII
  · rw [peiFengCondIII_iff] at hIII
    rcases hIII with ⟨p₁, p₂, α₁, α₂, hp₁, _, hp₂, _, hne, hα₁, hα₂, hm, hcond⟩
    rcases hdvd21 p₁ α₁ hp₁ hα₁ ⟨p₂ ^ α₂, hm⟩ with rfl | rfl <;>
      rcases hdvd21 p₂ α₂ hp₂ hα₂ ⟨_, by rw [hm, mul_comm]⟩ with rfl | rfl
    · exact hne rfl
    · have ha1 : α₁ = 1 := by_contra fun h ↦
        (by decide : ¬ 9 ∣ 21) (hm ▸ dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega : 2 ≤ α₁)) _)
      have ha2 : α₂ = 1 := by_contra fun h ↦
        (by decide : ¬ 49 ∣ 21) (hm ▸ dvd_mul_of_dvd_right (pow_dvd_pow 7 (by omega : 2 ≤ α₂)) _)
      subst ha1; subst ha2
      rcases hcond with ⟨_, _, hsemi, _⟩ | ⟨hnot, _⟩
      · exact hnot_semi hsemi
      · exact hnot ⟨rfl, rfl⟩
    · have ha1 : α₁ = 1 := by_contra fun h ↦
        (by decide : ¬ 49 ∣ 21) (hm ▸ dvd_mul_of_dvd_left (pow_dvd_pow 7 (by omega : 2 ≤ α₁)) _)
      have ha2 : α₂ = 1 := by_contra fun h ↦
        (by decide : ¬ 9 ∣ 21) (hm ▸ dvd_mul_of_dvd_right (pow_dvd_pow 3 (by omega : 2 ≤ α₂)) _)
      subst ha1; subst ha2
      rcases hcond with ⟨_, _, _, hsemi⟩ | ⟨hnot, _⟩
      · exact hnot_semi hsemi
      · exact hnot ⟨rfl, rfl⟩
    · exact hne rfl
  · exact hI_II_IV.2.2 hIV
  · rw [peiFengCondV_iff] at hV
    rcases hV with ⟨p₁, p₂, p₃, α₁, α₂, α₃, hp₁, _, hp₂, _, hp₃, _, h12, h13, h23,
      hα₁, hα₂, hα₃, hm, _⟩
    rcases hdvd21 p₁ α₁ hp₁ hα₁ ⟨p₂ ^ α₂ * p₃ ^ α₃, by rw [hm, mul_assoc]⟩ with h1 | h1 <;>
      rcases hdvd21 p₂ α₂ hp₂ hα₂ ⟨p₁ ^ α₁ * p₃ ^ α₃, by rw [hm]; ring⟩ with h2 | h2 <;>
      rcases hdvd21 p₃ α₃ hp₃ hα₃ ⟨p₁ ^ α₁ * p₂ ^ α₂, by rw [hm]; ring⟩ with h3 | h3 <;> omega

/-- At `m = 21`, the cyclotomic units `{(1 - ζ_21^h)/(1 - ζ_21) | 2 ≤ h < 10.5, (h,21)=1}` are
multiplicatively independent. -/
theorem prop3CyclotomicUnitsIndependent_21 : Prop3CyclotomicUnitsIndependent 21 := by
  have hnp21 : ¬ IsPrimePow 21 :=
    not_isPrimePow_of_mul_coprime 3 7 (by omega) (by omega) (by decide) (by norm_num)
  have hli := linearIndependent_rat_log_two_log_two_mul_sin_openHalf_21.comp
    Option.some (Option.some_injective _)
  refine prop3CyclotomicUnitsIndependent_iff.mpr fun e hprod ↦ ?_
  have hnorm_prod : ∏ s : openHalfCoprimeSet 21, ‖cyclotomicUnitRatio 21 s.1‖ ^ e s = 1 := by
    simpa [norm_prod, norm_zpow] using congr_arg norm hprod
  have hlog_prod : ∑ s : openHalfCoprimeSet 21,
      (e s : ℝ) * Real.log ‖cyclotomicUnitRatio 21 s.1‖ = 0 := by
    have hne : ∀ s ∈ (Finset.univ : Finset (openHalfCoprimeSet 21)),
        ‖cyclotomicUnitRatio 21 s.1‖ ^ e s ≠ 0 := fun s _ ↦
      (zpow_pos (norm_cyclotomicUnitRatio_pos (by omega) (openHalf_bounds s.2).1
        (openHalf_bounds s.2).2) _).ne'
    have hl := congr_arg Real.log hnorm_prod
    rw [Real.log_prod hne, Real.log_one] at hl; simpa [Real.log_zpow] using hl
  let S : ℤ := ∑ s : openHalfCoprimeSet 21, e s
  rw [sum_mul_log_norm_cyclotomicUnitRatio (by omega) hnp21] at hlog_prod
  have hlog_rel : ∑ s : openHalfCoprimeSet 21,
      (e s + S : ℚ) • Real.log (2 * Real.sin (s.1 * Real.pi / 21)) = 0 := by
    simpa [S, Rat.smul_def, Int.cast_sum] using hlog_prod
  have he_eq : ∀ s : openHalfCoprimeSet 21, e s = -S := fun s ↦ by
    exact_mod_cast eq_neg_of_add_eq_zero_left
      (Fintype.linearIndependent_iff.mp hli (fun s ↦ (e s + S : ℚ)) hlog_rel s)
  have hS_sum : S = ∑ s : openHalfCoprimeSet 21, -S := by
    dsimp only [S]; exact Finset.sum_congr rfl fun s _ ↦ he_eq s
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hS_sum
  have hcard_pos : 0 < (openHalfCoprimeSet 21).card := Finset.card_pos.mpr
    ⟨2, mem_openHalfCoprimeSet.mpr ⟨by omega, natCast_lt_half_iff.mpr (by omega), by decide⟩⟩
  have hS0 : S = 0 := by nlinarith
  intro h; rw [he_eq h, hS0, neg_zero]

/-- Refutation of the Pei–Feng cyclotomic unit independence equivalence on composite integers
`m ≢ 2 (mod 4)`: the forward implication fails at `m = 21`, the backward implication fails at
`m = 84` (and `m = 204`), and the biconditional fails. -/
theorem prop3_refuted :
    (¬ ∀ m : ℕ, 1 < m → ¬ m.Prime → m % 4 ≠ 2 →
      (Prop3CyclotomicUnitsIndependent m → SatisfiesPeiFengProp3 m)) ∧
    (¬ ∀ m : ℕ, 1 < m → ¬ m.Prime → m % 4 ≠ 2 →
      (SatisfiesPeiFengProp3 m → Prop3CyclotomicUnitsIndependent m)) ∧
    (¬ ∀ m : ℕ, 1 < m → ¬ m.Prime → m % 4 ≠ 2 →
      (Prop3CyclotomicUnitsIndependent m ↔ SatisfiesPeiFengProp3 m)) :=
  ⟨fun hall ↦ not_satisfiesPeiFengProp3_21
      (hall 21 (by omega) (by decide) (by omega) prop3CyclotomicUnitsIndependent_21),
    fun hall ↦ not_prop3CyclotomicUnitsIndependent_84
      (hall 84 (by omega) (by decide) (by omega) satisfiesPeiFengProp3_84),
    fun hall ↦ not_satisfiesPeiFengProp3_21
      ((hall 21 (by omega) (by decide) (by omega)).mp prop3CyclotomicUnitsIndependent_21)⟩

/-- Non-vacuity witness for `PeiFengCondIV`: both `m = 84` and `m = 204` satisfy every standing
composite-modulus hypothesis and admit nonzero even Dirichlet-type algebraic-valued functions. -/
theorem nonvacuity_prop3_cond_IV :
    (1 < 84 ∧ ¬ Nat.Prime 84 ∧ 84 % 4 ≠ 2 ∧ ¬ IsPrimePow 84 ∧ PeiFengCondIV 84 ∧
      SatisfiesPeiFengProp3 84 ∧
      ∃ Φ : ZMod 84 → ℂ, Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧ Φ 1 ≠ 0) ∧
    (1 < 204 ∧ ¬ Nat.Prime 204 ∧ 204 % 4 ≠ 2 ∧ ¬ IsPrimePow 204 ∧ PeiFengCondIV 204 ∧
      SatisfiesPeiFengProp3 204 ∧
      ∃ Φ : ZMod 204 → ℂ, Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧ Φ 1 ≠ 0) := by
  have h84 := changeLevel_intChar_props (q := 84) (M := 28) (by decide) char28Int char28Int_props.1
  have h204 :=
    changeLevel_intChar_props (q := 204) (M := 17) (by decide) char17Int char17Int_props.1
  exact ⟨⟨by omega, fun hp ↦ absurd (hp.eq_one_or_self_of_dvd 2 (by norm_num)) (by norm_num),
      by omega, not_isPrimePow_of_mul_coprime 3 28 (by omega) (by omega) (by decide) (by norm_num),
      peiFengCondIV_84, satisfiesPeiFengProp3_84, _, h84.1.to_fun, h84.2.1, h84.2.2.1,
      by rw [map_one]; exact one_ne_zero⟩,
    ⟨by omega, fun hp ↦ absurd (hp.eq_one_or_self_of_dvd 2 (by norm_num)) (by norm_num),
      by omega, not_isPrimePow_of_mul_coprime 4 51 (by omega) (by omega) (by decide) (by norm_num),
      peiFengCondIV_204, satisfiesPeiFengProp3_204, _, h204.1.to_fun, h204.2.1, h204.2.2.1,
      by rw [map_one]; exact one_ne_zero⟩⟩

end Papers.arxiv_2408_13737
