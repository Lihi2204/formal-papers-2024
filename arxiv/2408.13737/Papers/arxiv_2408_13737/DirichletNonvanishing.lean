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

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2408_13737.Defs

import PaperLib.NumberTheory.Cyclotomic.SineProduct
import PaperLib.NumberTheory.Transcendental.Baker
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Niven
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.Transcendental.AlgebraicLogs

/-!
# Derivative Reductions, Dirichlet Non-Vanishing Engine, and Non-Prime-Power Moduli

This module formalizes the coprime half-interval derivative reductions, cyclotomic sine-product
identity, Galois-shift and character-orthogonality `ℚ`-linear independence engine, and valid
non-prime-power instances of the `L'(0, Φ)` classification for Chatterjee and Dhillon
(`arXiv:2408.13737`).

## Main declarations

- `eq_8eq17`, `eq_8eq18_q_ge_three`, `eq_8eq20`, `eq_8eq21`, `eq_8eq21_sub`,
  `counterexample_8eq21_sign`: coprime-sum reduction, cyclotomic sine-product identity, strict
  half-interval difference formula, and `q = 12` sign counterexample.
- `linearIndependent_rat_log_two_log_two_mul_sin_openHalf_of_nonvanishing`,
  `linearIndependent_rat_log_two_mul_sin_openHalf_of_nonvanishing`,
  `linearIndependent_rat_log_two_log_two_mul_sin_openHalf_21`: `ℚ`-linear independence of
  log-sines from non-vanishing of `L'(0, χ)` for nontrivial even Dirichlet characters `χ`.
- `thm1_of_dirichlet_nonvanishing`, `thm1_valid_moduli`: general non-vanishing classification
  criterion and valid non-prime-power instances at `q = 12, 15, 21`.

## Source correspondence

- Section 3.1 `\eqref{8eq17}`–`\eqref{8eq21}` (`main.tex:448-473`): `eq_8eq17` (`\eqref{8eq17}`,
  `main.tex:448-451`), `eq_8eq18_q_ge_three` (`\eqref{8eq18}`, `main.tex:456-458`), `eq_8eq20`
  (`\eqref{8eq20}`, `main.tex:467-469`), and `eq_8eq21`, `eq_8eq21_sub`, `counterexample_8eq21_sign`
  (`\eqref{8eq21}`, `main.tex:471-473`).
- Theorem 1.2 `\label{THM1}` (`main.tex:246-255`) and Corollary 1.3 (`main.tex:257-259`): valid
  non-prime-power instances at `q = 12, 15, 21` in `thm1_valid_moduli` via
  `thm1_of_dirichlet_nonvanishing`.

## Formalization Notes

- `\eqref{8eq21}` (`main.tex:472`) omits the leading minus sign in
  `L'(0, f) = -∑_{2 ≤ a < q/2, (a, q)=1} (f(a) - f(1)) log(2 sin(aπ / q))`; this positive-sign
  formula is refuted at `q = 12` by `counterexample_8eq21_sign` (`Φ = 1_{±5}`) and proved with the
  minus sign in `eq_8eq21`. (The `q = 2` boundary of `\eqref{8eq19}` at `main.tex:460-462` is
  addressed in `Defs.lean`.)

All declarations lie strictly inside `namespace Papers.arxiv_2408_13737` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2408_13737

/-! ### 1. Coprime Half-Interval Reductions and Cyclotomic Sine Product -/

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

private lemma coprime_sub_self_nt {q a : ℕ} (haq : a ≤ q) (hcop : a.Coprime q) :
    (q - a).Coprime q := by
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  refine Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (q - a) q))
  have hdvd : (q - a).gcd q ∣ (q - a) + a := by
    rw [Nat.sub_add_cancel haq]; exact Nat.gcd_dvd_right (q - a) q
  exact (Nat.dvd_add_right (Nat.gcd_dvd_left (q - a) q)).mp hdvd

private lemma not_isPrimePow_of_mul_coprime (a b : ℕ) {q : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hcop : a.Coprime b) (hab : a * b = q) : ¬ IsPrimePow q := by
  rintro ⟨p, k, hp_prime, _, hpk⟩; have hp : p.Prime := Nat.prime_iff.mpr hp_prime
  have hdvd : ∀ c : ℕ, 1 < c → c ∣ p ^ k → p ∣ c := fun c hc hcp ↦ by
    rcases (Nat.dvd_prime_pow hp).mp hcp with ⟨_ | i, _, hi⟩
    · simp at hi; omega
    · exact hi ▸ dvd_pow_self p (Nat.succ_ne_zero i)
  exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd
    (hdvd a ha ⟨b, by rw [hab, hpk]⟩) (hdvd b hb ⟨a, by rw [mul_comm, hab, hpk]⟩))

/-- Restriction of the Lerch derivative formula at `s = 0` to residues coprime to `q` for any
Dirichlet-type `Φ : ZMod q → ℂ` (`q ≥ 1`). -/
theorem eq_8eq17 {q : ℕ} [NeZero q] {Φ : ZMod q → ℂ} (hdir : IsDirichletType Φ) :
    deriv (ZMod.LFunction Φ) 0 =
      -Real.log q *
          ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), Φ a * (1 / 2 - (a : ℂ) / q) +
        ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          Φ a *
            (((Real.log (Real.Gamma ((a : ℝ) / q)) -
              Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) := by
  rw [eq_8eq7]
  have hfilter : ∀ g : ℕ → ℂ,
      ∑ a ∈ Finset.Icc 1 q, Φ a * g a =
        ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), Φ a * g a := fun g ↦ by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · rfl
    · rw [hdir.apply_eq_zero_of_not_coprime ha, zero_mul]
  rw [hfilter, hfilter]

/-- Gamma-reflection reduction for `L'(0, Φ)` when `q ≥ 3` and `Φ` is even and Dirichlet-type,
expressing the half-interval sum via `log π - log(sin(aπ / q))`. -/
theorem eq_8eq18_q_ge_three {q : ℕ} [NeZero q] (hq : 3 ≤ q) {Φ : ZMod q → ℂ} (heven : Φ.Even)
    (hdir : IsDirichletType Φ) :
    deriv (ZMod.LFunction Φ) 0 =
      ∑ a ∈ halfCoprimeSet q,
          Φ a * (((Real.log Real.pi - Real.log (Real.sin (a * Real.pi / q)) : ℝ) : ℂ)) -
        Real.log (2 * Real.pi) * ∑ a ∈ halfCoprimeSet q, Φ a := by
  rw [eq_8eq8_q_ge_three hq heven hdir]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have ha_mem := mem_halfCoprimeSet.mp ha
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have ha_lt_q : a < q := by omega
  have hx_pos : 0 < (a : ℝ) / q := div_pos (by exact_mod_cast ha_mem.1) hq_pos
  have hx_lt_one : (a : ℝ) / q < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast ha_lt_q)
  have hsin_pos : 0 < Real.sin (Real.pi * ((a : ℝ) / q)) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx_pos) (by nlinarith [Real.pi_pos])
  have hg1 : 0 < Real.Gamma ((a : ℝ) / q) := Real.Gamma_pos_of_pos hx_pos
  have hg2 : 0 < Real.Gamma (1 - (a : ℝ) / q) := Real.Gamma_pos_of_pos (sub_pos.mpr hx_lt_one)
  have hlog : Real.log (Real.Gamma ((a : ℝ) / q)) + Real.log (Real.Gamma (1 - (a : ℝ) / q)) =
      Real.log Real.pi - Real.log (Real.sin ((a : ℝ) * Real.pi / q)) := by
    rw [← Real.log_mul hg1.ne' hg2.ne', Real.Gamma_mul_Gamma_one_sub ((a : ℝ) / q),
      Real.log_div Real.pi_ne_zero hsin_pos.ne',
      show Real.pi * ((a : ℝ) / q) = a * Real.pi / q by ring]
  rw [hlog]

/-- Cyclotomic sine-product identity: `2 ^ φ(q) * ∏_{(k, q) = 1, 1 ≤ k ≤ q - 1} sin(kπ / q) = 1`
whenever `q ≥ 3` is not a prime power. -/
theorem eq_8eq20 {q : ℕ} (hq : 3 ≤ q) (hnp : ¬ IsPrimePow q) :
    (2 : ℝ) ^ q.totient *
      ∏ k ∈ (Finset.Icc 1 (q - 1)).filter (Nat.Coprime · q), Real.sin (k * Real.pi / q) = 1 := by
  have hset : (Finset.Icc 1 (q - 1)).filter (Nat.Coprime · q) =
      (Finset.Ioo 0 q).filter (Nat.Coprime · q) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo]; omega
  rw [hset]; exact Real.two_pow_totient_mul_prod_sin_coprime_eq_one (by omega) hnp

/-- Strict half-interval derivative formula: for non-prime-power `q ≥ 3` and even Dirichlet-type
`Φ`, `L'(0, Φ) = -∑_{a ∈ openHalfCoprimeSet q} (Φ a - Φ 1) log(2 sin(aπ / q))`. -/
theorem eq_8eq21 {q : ℕ} [NeZero q] (hq : 3 ≤ q) (hnp : ¬ IsPrimePow q) {Φ : ZMod q → ℂ}
    (heven : Φ.Even) (hdir : IsDirichletType Φ) :
    deriv (ZMod.LFunction Φ) 0 = -∑ a ∈ openHalfCoprimeSet q,
      (Φ a - Φ 1) * Real.log (2 * Real.sin (a * Real.pi / q)) := by
  rw [eq_8eq9_q_ge_three hq heven hdir, halfCoprimeSet_eq_insert_openHalfCoprimeSet hq,
    Finset.sum_insert (one_notMem_openHalfCoprimeSet q)]
  simp only [Nat.cast_one, one_mul]
  have hsum_log : ∑ a ∈ halfCoprimeSet q, Real.log (2 * Real.sin (a * Real.pi / q)) = 0 :=
    halfCoprimeSet_eq_Ico hq ▸ Real.sum_log_two_mul_sin_coprime_Ico hq hnp
  rw [halfCoprimeSet_eq_insert_openHalfCoprimeSet hq,
    Finset.sum_insert (one_notMem_openHalfCoprimeSet q), Nat.cast_one, one_mul] at hsum_log
  have hlog1 : (Real.log (2 * Real.sin (Real.pi / q)) : ℂ) =
      -∑ a ∈ openHalfCoprimeSet q, (Real.log (2 * Real.sin (a * Real.pi / q)) : ℂ) := by
    have hC := congr_arg (Complex.ofReal : ℝ → ℂ) hsum_log
    rw [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_zero] at hC; linear_combination hC
  rw [hlog1]; simp only [mul_neg, sub_mul, Finset.mul_sum, Finset.sum_sub_distrib]; ring

/-- Difference form of the strict half-interval derivative formula for non-prime-power `q ≥ 3`:
`L'(0, Φ) = ∑_{a ∈ openHalfCoprimeSet q} (Φ 1 - Φ a) log(2 sin(aπ / q))`. -/
theorem eq_8eq21_sub {q : ℕ} [NeZero q] (hq : 3 ≤ q) (hnp : ¬ IsPrimePow q) {Φ : ZMod q → ℂ}
    (heven : Φ.Even) (hdir : IsDirichletType Φ) :
    deriv (ZMod.LFunction Φ) 0 = ∑ a ∈ openHalfCoprimeSet q,
      (Φ 1 - Φ a) * Real.log (2 * Real.sin (a * Real.pi / q)) := by
  rw [eq_8eq21 hq hnp heven hdir, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Counterexample at `q = 12` showing that the unnegated strict half-interval difference sum does
not equal `L'(0, Φ)`: for `Φ = 1_{±5}`, which is even, Dirichlet-type, and algebraic-valued,
`L'(0, Φ) = -log(2 sin(5π / 12)) ≠ +log(2 sin(5π / 12))`. -/
theorem counterexample_8eq21_sign :
    ∃ Φ : ZMod 12 → ℂ, Φ.Even ∧ IsDirichletType Φ ∧ IsAlgebraicValued Φ ∧
      deriv (ZMod.LFunction Φ) 0 ≠ ∑ a ∈ openHalfCoprimeSet 12,
        (Φ a - Φ 1) * Real.log (2 * Real.sin (a * Real.pi / 12)) := by
  classical
  let Φ : ZMod 12 → ℂ := fun x ↦ if x = 5 ∨ x = -5 then 1 else 0
  have heven : Φ.Even := fun x ↦ by
    have hev : (-x = 5 ∨ -x = -5) ↔ (x = 5 ∨ x = -5) := by
      rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg, or_comm]
    simp only [Φ, hev]
  have hdir : IsDirichletType Φ := isDirichletType_iff.mpr fun x hx ↦
    ite_eq_right_iff.mpr fun h ↦ by rcases h with rfl | rfl <;> exact absurd (by decide) hx
  have halg : IsAlgebraicValued Φ := isAlgebraicValued_iff.mpr fun x ↦ by
    dsimp only [Φ]; split_ifs <;> [exact isAlgebraic_one; exact isAlgebraic_zero]
  have hnp12 : ¬ IsPrimePow 12 :=
    not_isPrimePow_of_mul_coprime 3 4 (by omega) (by omega) (by decide) (by norm_num)
  have hopen12 : openHalfCoprimeSet 12 = {5} := by rw [openHalfCoprimeSet_def]; decide
  have hΦ1 : Φ 1 = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  have hΦ5 : Φ (5 : ℕ) = 1 := ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
  have hderiv := eq_8eq21 (q := 12) (by omega) hnp12 heven hdir
  rw [hopen12, Finset.sum_singleton, hΦ1, hΦ5, sub_zero, one_mul] at hderiv
  refine ⟨Φ, heven, hdir, halg, ?_⟩
  rw [hopen12, Finset.sum_singleton, hΦ1, hΦ5, sub_zero, one_mul, hderiv]
  have hsin_gt : (1 : ℝ) / 2 < Real.sin ((5 : ℕ) * Real.pi / 12) := by
    have hlt := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by push_cast; linarith [Real.pi_pos]⟩
      (by push_cast; linarith [Real.pi_pos] : Real.pi / 6 < ((5 : ℕ) : ℝ) * Real.pi / 12)
    rwa [Real.sin_pi_div_six] at hlt
  have hlog_pos : 0 < Real.log (2 * Real.sin ((5 : ℕ) * Real.pi / 12)) := Real.log_pos (by linarith)
  intro heq; have hre := congr_arg Complex.re heq
  simp only [Complex.neg_re, Complex.ofReal_re] at hre; linarith

/-! ### 2. Dirichlet Non-Vanishing Engine for `ℚ`-Linear Independence of Log-Sines -/

private lemma sum_zmod_char_mul {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (g : ZMod N → ℂ) : ∑ x : ZMod N, χ x * g x = ∑ u : (ZMod N)ˣ, χ u * g u := by
  classical
  calc ∑ x : ZMod N, χ x * g x
    _ = ∑ x ∈ Finset.univ.filter IsUnit, χ x * g x := by
        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun x _ ↦ by
          split_ifs with hx <;> [rfl; rw [χ.map_nonunit hx, zero_mul]]
    _ = ∑ u : (ZMod N)ˣ, χ u * g u :=
        Finset.sum_bij (fun x hx ↦ (Finset.mem_filter.mp hx).2.unit)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using congr_arg Units.val h)
          (fun u _ ↦ ⟨(u : ZMod N), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩, by simp⟩)
          (fun _ _ ↦ rfl)

private noncomputable def zmodSymmHalfOpenLift {q : ℕ}
    (f : openHalfCoprimeSet q → ℚ) (x : ZMod q) : ℚ :=
  ∑ a : openHalfCoprimeSet q, if min x.val (q - x.val) = a.1 then f a else 0

private lemma zmodSymmHalfOpenLift_even {q : ℕ} [NeZero q] (f : openHalfCoprimeSet q → ℚ)
    (x : ZMod q) : zmodSymmHalfOpenLift f (-x) = zmodSymmHalfOpenLift f x := by
  have hk_eq : min (-x).val (q - (-x).val) = min x.val (q - x.val) := by
    by_cases hx : x = 0
    · subst hx; simp
    · rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
        Nat.sub_sub_self (ZMod.val_lt x).le, min_comm]
  simp only [zmodSymmHalfOpenLift, hk_eq]

private lemma zmodSymmHalfOpenLift_apply_mem {q : ℕ} (f : openHalfCoprimeSet q → ℚ)
    {a : ℕ} (ha : a ∈ openHalfCoprimeSet q) : zmodSymmHalfOpenLift f (a : ZMod q) = f ⟨a, ha⟩ := by
  have ha_lt_half := natCast_lt_half_iff.mp (mem_openHalfCoprimeSet.mp ha).2.1
  have hk_eq : min (a : ZMod q).val (q - (a : ZMod q).val) = a := by
    rw [ZMod.val_natCast_of_lt (by omega), min_eq_left (by omega)]
  dsimp only [zmodSymmHalfOpenLift]; rw [hk_eq, Finset.sum_eq_single ⟨a, ha⟩]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  · intro b _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hne
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma zmodSymmHalfOpenLift_one {q : ℕ} (hq : 3 ≤ q) (f : openHalfCoprimeSet q → ℚ) :
    zmodSymmHalfOpenLift f (1 : ZMod q) = 0 := by
  have : Fact (1 < q) := ⟨by omega⟩
  have hk1 : min (1 : ZMod q).val (q - (1 : ZMod q).val) = 1 := by rw [ZMod.val_one q]; omega
  dsimp only [zmodSymmHalfOpenLift]; rw [hk1]
  exact Finset.sum_eq_zero fun a _ ↦
    ite_eq_right_iff.mpr fun h ↦ by have := (mem_openHalfCoprimeSet.mp a.2).1; omega

private lemma eq_zero_of_forall_char_sum_eq_zero {N : ℕ} [NeZero N] (m : ZMod N → ℚ)
    (hchar : ∀ χ : DirichletCharacter ℂ N, ∑ u : (ZMod N)ˣ, χ u * (m u : ℂ) = 0)
    {a : ℕ} (ha : a.Coprime N) : m a = 0 := by
  classical
  let aᵤ : (ZMod N)ˣ := ZMod.unitOfCoprime a ha
  have hsum :
      ∑ χ : DirichletCharacter ℂ N, χ (aᵤ : ZMod N)⁻¹ * ∑ x : ZMod N, χ x * (m x : ℂ) = 0 :=
    Finset.sum_eq_zero fun χ _ ↦ by
      rw [sum_zmod_char_mul χ (fun x ↦ (m x : ℂ)), hchar χ, mul_zero]
  simp_rw [Finset.mul_sum] at hsum; rw [Finset.sum_comm] at hsum
  have hinner : ∀ x : ZMod N,
      ∑ χ : DirichletCharacter ℂ N, χ (aᵤ : ZMod N)⁻¹ * (χ x * (m x : ℂ)) =
        (if (aᵤ : ZMod N) = x then (N.totient : ℂ) else 0) * (m x : ℂ) := fun x ↦ by
    rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ aᵤ.isUnit x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ _ ↦ by ring
  simp_rw [hinner] at hsum
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hsum
  rw [ZMod.coe_unitOfCoprime] at hsum
  exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos N)).ne'))

private lemma sum_units_char_mul_eq_zero_of_nonvanishing {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (hchar : ∀ χ : DirichletCharacter ℂ q,
      χ.Even → χ ≠ 1 → deriv (DirichletCharacter.LFunction χ) 0 ≠ 0)
    (m : ZMod q → ℚ) (hm_even : ∀ x : ZMod q, m (-x) = m x)
    (hsum : ∑ a ∈ halfCoprimeSet q, (m a : ℝ) * Real.log (2 * Real.sin (a * Real.pi / q)) = 0)
    (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) :
    ∑ u : (ZMod q)ˣ, χ u * (m u : ℂ) = 0 := by
  rcases χ.even_or_odd with hEven | hOdd
  · have hshift : ∀ b : (ZMod q)ˣ, ∑ a ∈ halfCoprimeSet q,
        (m ((b : ZMod q) * a) : ℂ) * (Real.log (2 * Real.sin (a * Real.pi / q)) : ℂ) = 0 := by
      have h0 : (0 : ℚ) * Real.log 2 + ∑ a ∈ (Finset.Icc 1 (q / 2)).filter (Nat.Coprime · q),
          (m a : ℝ) * Real.log (2 * Real.sin (a * Real.pi / q)) = 0 := by
        simpa [halfCoprimeSet_def] using hsum
      intro b
      have hb := Real.sum_rat_mul_log_two_mul_sin_galois_shift hq 0 m hm_even h0 b
      simp only [Rat.cast_zero, zero_mul, zero_add, ← halfCoprimeSet_def] at hb
      simpa [Complex.ofReal_sum] using congr_arg Complex.ofReal hb
    have hweighted : ∑ a ∈ halfCoprimeSet q, ∑ b : (ZMod q)ˣ,
        χ b * (m ((b : ZMod q) * a) : ℂ) *
          (Real.log (2 * Real.sin (a * Real.pi / q)) : ℂ) = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hb0 := congr_arg (χ b * ·) (hshift b); rw [mul_zero, Finset.mul_sum] at hb0
      convert hb0 using 2 with a _; ring
    have hfactor : ∑ a ∈ halfCoprimeSet q, ∑ b : (ZMod q)ˣ,
          χ b * (m ((b : ZMod q) * a) : ℂ) *
            (Real.log (2 * Real.sin (a * Real.pi / q)) : ℂ) =
          (∑ u : (ZMod q)ˣ, χ u * (m u : ℂ)) *
            ∑ a ∈ halfCoprimeSet q, χ⁻¹ a * (Real.log (2 * Real.sin (a * Real.pi / q)) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_cop : a.Coprime q := (mem_halfCoprimeSet.mp ha).2.2
      let aᵤ : (ZMod q)ˣ := ZMod.unitOfCoprime a ha_cop
      have hinner : ∑ b : (ZMod q)ˣ, χ b * (m ((b : ZMod q) * a) : ℂ) =
          χ⁻¹ a * ∑ u : (ZMod q)ˣ, χ u * (m u : ℂ) := by
        rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.mulRight aᵤ) _ _ fun b ↦ ?_
        have haᵤ_val : (aᵤ : ZMod q) = (a : ZMod q) := ZMod.coe_unitOfCoprime a ha_cop
        have hχ_eq : χ b = χ⁻¹ a * χ ((b : ZMod q) * (aᵤ : ZMod q)) := by
          rw [← haᵤ_val, map_mul, mul_left_comm, ← MulChar.mul_apply, inv_mul_cancel,
            MulChar.one_apply aᵤ.isUnit, mul_one]
        rw [Equiv.coe_mulRight, Units.val_mul, haᵤ_val, hχ_eq, haᵤ_val]; ring
      rw [← Finset.sum_mul, hinner]; ring
    rw [hfactor] at hweighted
    have heven' : χ⁻¹.Even := (DirichletCharacter.even_inv_iff χ).mpr hEven
    have hL_eq : ∑ a ∈ halfCoprimeSet q,
        χ⁻¹ a * (Real.log (2 * Real.sin (a * Real.pi / q)) : ℂ) =
        -deriv (DirichletCharacter.LFunction χ⁻¹) 0 := by
      rw [DirichletCharacter.deriv_LFunction_zero_of_even hq heven', halfCoprimeSet_def, neg_neg]
    rw [hL_eq] at hweighted
    exact (mul_eq_zero.mp hweighted).resolve_right
      (neg_ne_zero.mpr (hchar χ⁻¹ heven' (inv_ne_one.mpr hχ1)))
  · have hneg : ∑ u : (ZMod q)ˣ, χ u * (m u : ℂ) = -∑ u : (ZMod q)ˣ, χ u * (m u : ℂ) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.neg (ZMod q)ˣ) _ _ fun u ↦ ?_
      change χ u * (m u : ℂ) =
        -(χ ((-u : (ZMod q)ˣ) : ZMod q) * (m ((-u : (ZMod q)ˣ) : ZMod q) : ℂ))
      rw [Units.val_neg, hOdd.eval_neg, hm_even, neg_mul, neg_neg]
    exact mul_left_cancel₀ (two_ne_zero' ℂ) (by linear_combination hneg)

/-- If `q ≥ 3` is not a prime power and `L'(0, χ) ≠ 0` for every nontrivial even Dirichlet
character `χ` modulo `q`, then `log 2` together with `{log(2 sin(aπ/q)) | a ∈ openHalfCoprimeSet q}`
is linearly independent over `ℚ`. -/
theorem linearIndependent_rat_log_two_log_two_mul_sin_openHalf_of_nonvanishing
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) (hnp : ¬ IsPrimePow q)
    (hchar : ∀ χ : DirichletCharacter ℂ q,
      χ.Even → χ ≠ 1 → deriv (DirichletCharacter.LFunction χ) 0 ≠ 0) :
    LinearIndependent ℚ
      (fun o : Option (openHalfCoprimeSet q) ↦
        Option.elim o (Real.log 2) (fun a ↦ Real.log (2 * Real.sin (a.1 * Real.pi / q)))) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg o ↦ ?_
  rw [Fintype.sum_option] at hg
  simp only [Option.elim_none, Option.elim_some, Rat.smul_def] at hg
  let c₀ : ℚ := g none; let f : openHalfCoprimeSet q → ℚ := fun a ↦ g (some a)
  let m : ZMod q → ℚ := zmodSymmHalfOpenLift f
  have hm_even : ∀ x : ZMod q, m (-x) = m x := zmodSymmHalfOpenLift_even f
  have hm1 : m 1 = 0 := zmodSymmHalfOpenLift_one hq f
  have hm_sum : (c₀ : ℝ) * Real.log 2 +
      ∑ a ∈ halfCoprimeSet q, (m a : ℝ) * Real.log (2 * Real.sin (a * Real.pi / q)) = 0 := by
    rw [halfCoprimeSet_eq_insert_openHalfCoprimeSet hq,
      Finset.sum_insert (one_notMem_openHalfCoprimeSet q), Nat.cast_one, hm1, Rat.cast_zero,
      zero_mul, zero_add, ← Finset.sum_coe_sort]
    have hcongr : ∑ a : openHalfCoprimeSet q,
        (m a.1 : ℝ) * Real.log (2 * Real.sin (a.1 * Real.pi / q)) =
        ∑ a : openHalfCoprimeSet q, (f a : ℝ) * Real.log (2 * Real.sin (a.1 * Real.pi / q)) :=
      Finset.sum_congr rfl fun a _ ↦ by dsimp only [m]; rw [zmodSymmHalfOpenLift_apply_mem f a.2]
    rwa [hcongr]
  have hc₀_zero : c₀ = 0 := by
    have hshift : ∀ b : (ZMod q)ˣ, (c₀ : ℝ) * Real.log 2 + ∑ a ∈ halfCoprimeSet q,
          (m ((b : ZMod q) * a) : ℝ) * Real.log (2 * Real.sin (a * Real.pi / q)) = 0 := by
      have hm_sum' : (c₀ : ℝ) * Real.log 2 +
          ∑ a ∈ (Finset.Icc 1 (q / 2)).filter (Nat.Coprime · q),
            (m a : ℝ) * Real.log (2 * Real.sin (a * Real.pi / q)) = 0 := by
        simpa [halfCoprimeSet_def] using hm_sum
      intro b; simpa [halfCoprimeSet_def] using
        Real.sum_rat_mul_log_two_mul_sin_galois_shift hq c₀ m hm_even hm_sum' b
    have htot := Finset.sum_eq_zero fun b (_ : b ∈ (Finset.univ : Finset (ZMod q)ˣ)) ↦ hshift b
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
      nsmul_eq_mul, Finset.sum_comm] at htot
    have hinner : ∑ a ∈ halfCoprimeSet q, ∑ b : (ZMod q)ˣ,
          (m ((b : ZMod q) * a) : ℝ) * Real.log (2 * Real.sin (a * Real.pi / q)) =
          ((∑ v : (ZMod q)ˣ, m v : ℚ) : ℝ) *
            ∑ a ∈ halfCoprimeSet q, Real.log (2 * Real.sin (a * Real.pi / q)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [← Finset.sum_mul, Rat.cast_sum]; congr 1
      refine Fintype.sum_equiv
        (Equiv.mulRight (ZMod.unitOfCoprime a (mem_halfCoprimeSet.mp ha).2.2)) _ _ fun b ↦ ?_
      rw [Equiv.coe_mulRight, Units.val_mul, ZMod.coe_unitOfCoprime]
    have hlog_sum : ∑ a ∈ halfCoprimeSet q, Real.log (2 * Real.sin (a * Real.pi / q)) = 0 :=
      halfCoprimeSet_eq_Ico hq ▸ Real.sum_log_two_mul_sin_coprime_Ico hq hnp
    rw [hinner, hlog_sum, mul_zero, add_zero] at htot
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp htot).resolve_left
      (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'))).resolve_right
      (Real.log_pos one_lt_two).ne')
  have hsum_half :
      ∑ a ∈ halfCoprimeSet q, (m a : ℝ) * Real.log (2 * Real.sin (a * Real.pi / q)) = 0 := by
    rwa [hc₀_zero, Rat.cast_zero, zero_mul, zero_add] at hm_sum
  have hchar_ne : ∀ χ : DirichletCharacter ℂ q,
      χ ≠ 1 → ∑ u : (ZMod q)ˣ, χ u * (m u : ℂ) = 0 :=
    sum_units_char_mul_eq_zero_of_nonvanishing hq hchar m hm_even hsum_half
  have hchar_all : ∀ χ : DirichletCharacter ℂ q, ∑ u : (ZMod q)ˣ, χ u * (m u : ℂ) = 0 := by
    have htriv_sum : ∑ u : (ZMod q)ˣ, (m u : ℂ) = 0 := by
      have horth : ∑ χ : DirichletCharacter ℂ q,
          ∑ u : (ZMod q)ˣ, χ u * (m u : ℂ) = (m (1 : ZMod q) : ℂ) * (q.totient : ℂ) := by
        rw [Finset.sum_comm]
        have hinner : ∀ u : (ZMod q)ˣ, ∑ χ : DirichletCharacter ℂ q, χ u * (m u : ℂ) =
              (if (1 : ZMod q) = u then (q.totient : ℂ) else 0) * (m u : ℂ) := fun u ↦ by
          rw [← Finset.sum_mul]; congr 1
          simpa using DirichletCharacter.sum_char_inv_mul_char_eq ℂ isUnit_one (u : ZMod q)
        simp_rw [hinner]; rw [Finset.sum_eq_single (1 : (ZMod q)ˣ)]
        · simp [mul_comm]
        · intro u _ hu; simp [show (1 : ZMod q) ≠ u from fun h ↦ hu (Units.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hleft : ∑ χ : DirichletCharacter ℂ q, ∑ u : (ZMod q)ˣ, χ u * (m u : ℂ) =
          ∑ u : (ZMod q)ˣ, (m u : ℂ) := by
        rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
        · simp
        · intro χ _ hχ1; exact hchar_ne χ hχ1
        · intro h; exact absurd (Finset.mem_univ _) h
      rwa [hleft, hm1, Rat.cast_zero, zero_mul] at horth
    intro χ; by_cases hχ1 : χ = 1
    · subst hχ1; simpa using htriv_sum
    · exact hchar_ne χ hχ1
  cases o with
  | none => exact hc₀_zero
  | some a =>
    have hma := eq_zero_of_forall_char_sum_eq_zero m hchar_all (mem_openHalfCoprimeSet.mp a.2).2.2
    dsimp only [m] at hma; rwa [zmodSymmHalfOpenLift_apply_mem f a.2] at hma

/-- Under the hypotheses of
`linearIndependent_rat_log_two_log_two_mul_sin_openHalf_of_nonvanishing`, the strict half-interval
values `log(2 sin(aπ/q))` (`a ∈ openHalfCoprimeSet q`) are `ℚ`-linearly independent. -/
theorem linearIndependent_rat_log_two_mul_sin_openHalf_of_nonvanishing
    {q : ℕ} [NeZero q] (hq : 3 ≤ q) (hnp : ¬ IsPrimePow q)
    (hchar : ∀ χ : DirichletCharacter ℂ q,
      χ.Even → χ ≠ 1 → deriv (DirichletCharacter.LFunction χ) 0 ≠ 0) :
    LinearIndependent ℚ
      (fun a : openHalfCoprimeSet q ↦ Real.log (2 * Real.sin (a.1 * Real.pi / q))) :=
  (linearIndependent_rat_log_two_log_two_mul_sin_openHalf_of_nonvanishing hq hnp hchar).comp
    Option.some (Option.some_injective _)

/-! ### 3. General Criterion and Valid Non-Prime-Power Moduli (`q = 12, 15, 21`) -/

private lemma log_two_mul_sin_mem_algebraicLogs (q a : ℕ) :
    (Real.log (2 * Real.sin (a * Real.pi / q)) : ℂ) ∈ TauCeti.algebraicLogs := by
  have hint : IsIntegral ℤ (2 * Real.sin (a * Real.pi / q)) := by
    rw [show (2 * Real.sin (a * Real.pi / q) : ℝ) =
      2 * Real.sin ((((a : ℚ) / (q : ℚ) : ℚ) : ℝ) * Real.pi) by push_cast; ring_nf]
    exact Real.isIntegral_two_mul_sin_rat_mul_pi ((a : ℚ) / (q : ℚ))
  exact TauCeti.ofReal_log_mem_algebraicLogs
    (IsIntegral.tower_top (R := ℤ) (A := ℚ) (B := ℝ) hint).isAlgebraic

/-- General non-vanishing classification criterion: for any non-prime-power modulus `q ≥ 3`
such that `L'(0, χ) ≠ 0` for every nontrivial even Dirichlet character `χ` of modulus `q`, and
every even Dirichlet-type algebraic-valued function `Φ : ZMod q → ℂ`, `L'(0, Φ) = 0` iff
`IsConstOnUnits Φ` and `Transcendental ℚ (L'(0, Φ))` iff `¬ IsConstOnUnits Φ`. -/
theorem thm1_of_dirichlet_nonvanishing {q : ℕ} [NeZero q] (hq : 3 ≤ q) (hnp : ¬ IsPrimePow q)
    (hchar : ∀ χ : DirichletCharacter ℂ q,
      χ.Even → χ ≠ 1 → deriv (DirichletCharacter.LFunction χ) 0 ≠ 0)
    {Φ : ZMod q → ℂ} (heven : Φ.Even) (hdir : IsDirichletType Φ) (halg : IsAlgebraicValued Φ) :
    (deriv (ZMod.LFunction Φ) 0 = 0 ↔ IsConstOnUnits Φ) ∧
      (Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) ↔ ¬ IsConstOnUnits Φ) := by
  have hli_rat : LinearIndependent ℚ
      (fun a : openHalfCoprimeSet q ↦ (Real.log (2 * Real.sin (a.1 * Real.pi / q)) : ℂ)) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg a ↦ ?_
    have hre : ∑ i : openHalfCoprimeSet q,
        (g i : ℝ) * Real.log (2 * Real.sin (i.1 * Real.pi / q)) = 0 := by
      simpa [Rat.smul_def, Complex.re_sum] using congr_arg Complex.re hg
    exact Fintype.linearIndependent_iff.mp
      (linearIndependent_rat_log_two_mul_sin_openHalf_of_nonvanishing hq hnp hchar)
      g (by simpa [Rat.smul_def] using hre) a
  have hconst : IsConstOnUnits Φ → deriv (ZMod.LFunction Φ) 0 = 0 := fun hc ↦ by
    rcases isConstOnUnits_iff.mp hc with ⟨c, hcx⟩
    rw [eq_8eq21 hq hnp heven hdir, neg_eq_zero]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [hcx a ((ZMod.isUnit_iff_coprime a q).mpr (mem_openHalfCoprimeSet.mp ha).2.2),
      hcx 1 isUnit_one, sub_self, zero_mul]
  have htr : ¬ IsConstOnUnits Φ → Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) := fun hnc ↦ by
    have hex : ∃ a : openHalfCoprimeSet q, Φ a.1 - Φ 1 ≠ 0 := by
      by_contra hall; push Not at hall
      refine hnc (isConstOnUnits_iff.mpr ⟨Φ 1, fun x hx ↦ ?_⟩)
      have hcop_x : x.val.Coprime q :=
        (ZMod.isUnit_iff_coprime x.val q).mp ((ZMod.natCast_zmod_val x).symm ▸ hx)
      have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, Nat.coprime_zero_left] at hcop_x; omega
      have hx_lt : x.val < q := ZMod.val_lt x
      let k := min x.val (q - x.val)
      have hk_cop : k.Coprime q := by
        by_cases hle : x.val ≤ q - x.val
        · simpa [k, min_eq_left hle] using hcop_x
        · simpa [k, min_eq_right (le_of_not_ge hle)] using coprime_sub_self_nt hx_lt.le hcop_x
      have hk_mem : k ∈ halfCoprimeSet q := mem_halfCoprimeSet.mpr ⟨by omega, by omega, hk_cop⟩
      have hΦ_k : Φ x = Φ k := by
        by_cases hle : x.val ≤ q - x.val
        · rw [show k = x.val from min_eq_left hle, ZMod.natCast_zmod_val]
        · rw [show k = q - x.val from min_eq_right (le_of_not_ge hle),
            Nat.cast_sub hx_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val, heven x]
      rw [hΦ_k]; rw [halfCoprimeSet_eq_insert_openHalfCoprimeSet hq, Finset.mem_insert] at hk_mem
      rcases hk_mem with hk1 | hk_open
      · rw [hk1, Nat.cast_one]
      · exact sub_eq_zero.mp (hall ⟨k, hk_open⟩)
    obtain ⟨a, ha⟩ := hex
    have ht := TauCeti.transcendental_sum_mul_of_linearIndependent_algebraicLogs
      (l := fun s : openHalfCoprimeSet q ↦ (Real.log (2 * Real.sin (s.1 * Real.pi / q)) : ℂ))
      (β := fun s : openHalfCoprimeSet q ↦ Φ s.1 - Φ 1)
      (fun s ↦ log_two_mul_sin_mem_algebraicLogs q s.1) hli_rat
      (fun s ↦ (isAlgebraicValued_iff.mp halg s.1).sub (isAlgebraicValued_iff.mp halg 1))
      ⟨a, ha⟩
    have h8 : deriv (ZMod.LFunction Φ) 0 =
        -(∑ s : openHalfCoprimeSet q,
          (Φ s.1 - Φ 1) * (Real.log (2 * Real.sin (s.1 * Real.pi / q)) : ℂ)) := by
      rw [eq_8eq21 hq hnp heven hdir, ← Finset.sum_coe_sort]
    rw [h8]
    exact fun halg_neg ↦ ht (by simpa using halg_neg.neg)
  exact ⟨⟨fun h0 ↦ by_contra fun hnc ↦ htr hnc (by rw [h0]; exact isAlgebraic_zero), hconst⟩,
    ⟨fun h ht ↦ h (by rw [hconst ht]; exact isAlgebraic_zero), htr⟩⟩

private lemma even_char_eq_one_of_small {M : ℕ} [NeZero M]
    (hM : M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 6) (ψ : DirichletCharacter ℂ M) (hev : ψ.Even) :
    ψ = 1 := by
  have hpm : ∀ u : (ZMod M)ˣ, (u : ZMod M) = 1 ∨ (u : ZMod M) = -1 := by
    rcases hM with rfl | rfl | rfl | rfl <;> decide
  ext u; rw [MulChar.one_apply_coe]
  rcases hpm u with h | h <;> rw [h] <;> [exact map_one _; exact hev]

private lemma char_eq_one_of_three_mod {M : ℕ} [NeZero M] (hM : M = 5 ∨ M = 7)
    (ψ : DirichletCharacter ℂ M) (h3 : ψ (3 : ZMod M) = 1) : ψ = 1 := by
  rcases hM with rfl | rfl
  · ext u; obtain ⟨k, hk⟩ :=
      (by decide : ∀ v : (ZMod 5)ˣ, ∃ k : Fin 4, (v : ZMod 5) = (3 : ZMod 5) ^ (k : ℕ)) u
    rw [MulChar.one_apply_coe, hk, map_pow, h3, one_pow]
  · ext u; obtain ⟨k, hk⟩ :=
      (by decide : ∀ v : (ZMod 7)ˣ, ∃ k : Fin 6, (v : ZMod 7) = (3 : ZMod 7) ^ (k : ℕ)) u
    rw [MulChar.one_apply_coe, hk, map_pow, h3, one_pow]

private lemma dirichlet_nonvanishing_of_small {N : ℕ} [NeZero N] (hN3 : 3 ≤ N)
    (hdvd_cases : ∀ p : ℕ, p.Prime → p ∣ N → ∀ M : ℕ, [NeZero M] → 1 < M → M ∣ N → ¬ p ∣ M →
      ∀ ψ : DirichletCharacter ℂ M, ψ.Even → ψ (p : ZMod M) = 1 → ψ = 1)
    (χ : DirichletCharacter ℂ N) (heven : χ.Even) (hne : χ ≠ 1) :
    deriv (DirichletCharacter.LFunction χ) 0 ≠ 0 := by
  rw [DirichletCharacter.deriv_LFunction_zero_ne_zero_iff_of_even (by omega) heven]
  refine Or.inr ⟨hne, fun p hp h1 ↦ ?_⟩
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hM1 : χ.conductor ≠ 1 := mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hne
  have hM_pos : 0 < χ.conductor := NeZero.pos χ.conductor
  have hχ₀_ne : χ.primitiveCharacter ≠ 1 := fun h ↦
    hne (by rw [← χ.changeLevel_primitiveCharacter, h, DirichletCharacter.changeLevel_one])
  have hχ₀_even : χ.primitiveCharacter.Even :=
    (DirichletCharacter.even_changeLevel_iff χ.conductor_dvd_level _).mp
      (χ.changeLevel_primitiveCharacter.symm ▸ heven)
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hnd : ¬ p ∣ χ.conductor := fun hd ↦ by
    have hnot : ¬ IsCoprime (p : ℤ) (χ.conductor : ℤ) := fun hc ↦ hp_pr.not_dvd_one
      (Int.ofNat_dvd_left.mp (hc.dvd_of_dvd_mul_left
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) 1)))
    have h0 : χ.primitiveCharacter (p : ZMod χ.conductor) = 0 := by
      simpa using (χ.primitiveCharacter.apply_eq_zero_iff (p : ℤ)).mpr hnot
    exact one_ne_zero (h1.symm.trans h0)
  exact hχ₀_ne (hdvd_cases p hp_pr (Nat.dvd_of_mem_primeFactors hp) χ.conductor (by omega)
    χ.conductor_dvd_level hnd χ.primitiveCharacter hχ₀_even h1)

private lemma dirichlet_nonvanishing_12 (χ : DirichletCharacter ℂ 12)
    (heven : χ.Even) (hne : χ ≠ 1) : deriv (DirichletCharacter.LFunction χ) 0 ≠ 0 := by
  refine dirichlet_nonvanishing_of_small (by omega)
    (fun p hpr hpd M _ hM1 hMdvd hnd ψ hev _ ↦ ?_) χ heven hne
  have hp_cases := (by decide : ∀ p ≤ 12, p.Prime → p ∣ 12 → p = 2 ∨ p = 3)
    p (Nat.le_of_dvd (by decide) hpd) hpr hpd
  have hM_cases :=
    (by decide : ∀ M ≤ 12, 1 < M → M ∣ 12 → M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 6 ∨ M = 12)
    M (Nat.le_of_dvd (by decide) hMdvd) hM1 hMdvd
  rcases hM_cases with rfl | rfl | rfl | rfl | rfl
  · exact even_char_eq_one_of_small (Or.inl rfl) ψ hev
  · exact even_char_eq_one_of_small (Or.inr (Or.inl rfl)) ψ hev
  · exact even_char_eq_one_of_small (Or.inr (Or.inr (Or.inl rfl))) ψ hev
  · exact even_char_eq_one_of_small (Or.inr (Or.inr (Or.inr rfl))) ψ hev
  · rcases hp_cases with rfl | rfl <;> exact absurd (by decide) hnd

private lemma dirichlet_nonvanishing_three_mul_prime {q : ℕ} [NeZero q] (hq : q = 15 ∨ q = 21)
    (χ : DirichletCharacter ℂ q) (heven : χ.Even) (hne : χ ≠ 1) :
    deriv (DirichletCharacter.LFunction χ) 0 ≠ 0 := by
  rcases hq with rfl | rfl
  · refine dirichlet_nonvanishing_of_small (by omega)
      (fun p hpr hpd M _ hM1 hMdvd hnd ψ hev h1 ↦ ?_) χ heven hne
    have hp := (by decide : ∀ p ≤ 15, p.Prime → p ∣ 15 → p = 3 ∨ p = 5)
      p (Nat.le_of_dvd (by decide) hpd) hpr hpd
    have hM := (by decide : ∀ M ≤ 15, 1 < M → M ∣ 15 → M = 3 ∨ M = 5 ∨ M = 15)
      M (Nat.le_of_dvd (by decide) hMdvd) hM1 hMdvd
    rcases hM with rfl | rfl | rfl
    · exact even_char_eq_one_of_small (Or.inr (Or.inl rfl)) ψ hev
    · rcases hp with rfl | rfl <;>
        [exact char_eq_one_of_three_mod (Or.inl rfl) ψ h1; exact absurd (by decide) hnd]
    · rcases hp with rfl | rfl <;> exact absurd (by decide) hnd
  · refine dirichlet_nonvanishing_of_small (by omega)
      (fun p hpr hpd M _ hM1 hMdvd hnd ψ hev h1 ↦ ?_) χ heven hne
    have hp := (by decide : ∀ p ≤ 21, p.Prime → p ∣ 21 → p = 3 ∨ p = 7)
      p (Nat.le_of_dvd (by decide) hpd) hpr hpd
    have hM := (by decide : ∀ M ≤ 21, 1 < M → M ∣ 21 → M = 3 ∨ M = 7 ∨ M = 21)
      M (Nat.le_of_dvd (by decide) hMdvd) hM1 hMdvd
    rcases hM with rfl | rfl | rfl
    · exact even_char_eq_one_of_small (Or.inr (Or.inl rfl)) ψ hev
    · rcases hp with rfl | rfl <;>
        [exact char_eq_one_of_three_mod (Or.inr rfl) ψ h1; exact absurd (by decide) hnd]
    · rcases hp with rfl | rfl <;> exact absurd (by decide) hnd

/-- Linear independence over `ℚ` of `log 2` together with
`{log(2 sin(aπ/21)) | a ∈ openHalfCoprimeSet 21}`, obtained from non-vanishing of `L'(0, χ)` for
nontrivial even Dirichlet characters modulo `21`. -/
theorem linearIndependent_rat_log_two_log_two_mul_sin_openHalf_21 :
    LinearIndependent ℚ
      (fun o : Option (openHalfCoprimeSet 21) ↦
        Option.elim o (Real.log 2) (fun a ↦ Real.log (2 * Real.sin (a.1 * Real.pi / 21)))) :=
  linearIndependent_rat_log_two_log_two_mul_sin_openHalf_of_nonvanishing (q := 21) (by omega)
    (not_isPrimePow_of_mul_coprime 3 7 (by omega) (by omega) (by decide) (by norm_num))
    (dirichlet_nonvanishing_three_mul_prime (Or.inr rfl))

/-- Explicit non-prime-power instances of the `L'(0, Φ)` vanishing and transcendence
characterizations at `q = 12`, `q = 15`, and `q = 21` for even Dirichlet-type algebraic-valued
functions. -/
theorem thm1_valid_moduli :
    (∀ Φ : ZMod 12 → ℂ, Φ.Even → IsDirichletType Φ → IsAlgebraicValued Φ →
      (deriv (ZMod.LFunction Φ) 0 = 0 ↔ IsConstOnUnits Φ) ∧
      (Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) ↔ ¬ IsConstOnUnits Φ)) ∧
    (∀ Φ : ZMod 15 → ℂ, Φ.Even → IsDirichletType Φ → IsAlgebraicValued Φ →
      (deriv (ZMod.LFunction Φ) 0 = 0 ↔ IsConstOnUnits Φ) ∧
      (Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) ↔ ¬ IsConstOnUnits Φ)) ∧
    (∀ Φ : ZMod 21 → ℂ, Φ.Even → IsDirichletType Φ → IsAlgebraicValued Φ →
      (deriv (ZMod.LFunction Φ) 0 = 0 ↔ IsConstOnUnits Φ) ∧
      (Transcendental ℚ (deriv (ZMod.LFunction Φ) 0) ↔ ¬ IsConstOnUnits Φ)) :=
  ⟨fun _ hev hdir halg ↦ thm1_of_dirichlet_nonvanishing (by omega)
      (not_isPrimePow_of_mul_coprime 3 4 (by omega) (by omega) (by decide) (by norm_num))
      dirichlet_nonvanishing_12 hev hdir halg,
    fun _ hev hdir halg ↦ thm1_of_dirichlet_nonvanishing (by omega)
      (not_isPrimePow_of_mul_coprime 3 5 (by omega) (by omega) (by decide) (by norm_num))
      (dirichlet_nonvanishing_three_mul_prime (Or.inl rfl)) hev hdir halg,
    fun _ hev hdir halg ↦ thm1_of_dirichlet_nonvanishing (by omega)
      (not_isPrimePow_of_mul_coprime 3 7 (by omega) (by omega) (by decide) (by norm_num))
      (dirichlet_nonvanishing_three_mul_prime (Or.inr rfl)) hev hdir halg⟩

end Papers.arxiv_2408_13737
