module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Busenhart, "Geometric Aspects to
   Diophantine Equations of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings", arXiv:2411.00649,
   https://arxiv.org/abs/2411.00649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_00649.SpecialPrimes

import Mathlib.RingTheory.Int.Basic

/-!
# Elementary Congruence Bounds for Positive Primitive Solutions (Attachment)

This module formalizes Section 6 (*Attachment*) of Chris Busenhart, *Geometric Aspects to
Diophantine Equations of the Form $x^2 + zxy + y^2 = M$ and $z$-Rings* (`arXiv:2411.00649v1`),
under standard Lean axioms.

All three statements in Section 6 are proved using elementary integer determinant identities and
congruence arguments (`lem_trinity_divisability`, `coro_z_eq_three_sol_neg_one`, `lemma_associate`,
and `not_sq_dvd_two_pm_of_isIrregularElem`), without appealing to the primality of irreducible
divisors of irregular elements in $\mathbb{Z}[i_z]$.

## Main declarations

- `Papers.«arxiv-2411.00649».lem_represent_p_neg_p`: for a prime $p \in \mathbb{Z}$ represented by
  $x^2 + zxy + y^2$, $-p$ is also represented if and only if $z \in \{-3, 3\}$.
- `Papers.«arxiv-2411.00649».prop_mod_sol`: for $z \ge 0$, $k \ge 1$, and an irregular non-special
  prime $p$ in `ZRing z`, $x^2 + zxy + y^2 = p^k$ admits at most one unordered positive primitive
  solution pair.
- `Papers.«arxiv-2411.00649».prop_mod_sol_prod`: for $z \ge 0$, $n \ge 1$, exponents $k_i \ge 1$,
  and irregular non-special primes $p_i$ in `ZRing z`, $x^2 + zxy + y^2 = \prod_{i=1}^n p_i^{k_i}$
  admits at most $2^{n-1}$ unordered positive primitive solution pairs.

## Source correspondence

- Section 6, `\label{lem_represent_p_-p}` (lines 3638–3663): `lem_represent_p_neg_p`.
- Section 6, `\label{prop_mod_sol}` (lines 3665–3703): `prop_mod_sol`.
- Section 6, final Proposition (lines 3707–3727): `prop_mod_sol_prod`.
-/

public section

namespace Papers.arxiv_2411_00649

open scoped QuadraticAlgebra

/-! ### Simultaneous representability of $p$ and $-p$ (`lem_represent_p_neg_p`) -/

/-- If a prime $p \in \mathbb{Z}$ is represented by $x^2 + zxy + y^2$ over $\mathbb{Z}$, then $-p$
is represented by $x^2 + zxy + y^2$ if and only if $z \in \{-3, 3\}$. -/
theorem lem_represent_p_neg_p {z p : ℤ} (hp : Prime p) (hrep : IsRepresented z p) :
    IsRepresented z (-p) ↔ z = -3 ∨ z = 3 := by
  refine ⟨fun hrep_neg ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨α, hα⟩ := isRepresented_iff.mp hrep
    obtain ⟨β, hβ⟩ := isRepresented_iff.mp hrep_neg
    have ha : α.re ^ 2 + z * α.re * α.im + α.im ^ 2 = p := by rw [← zRing_norm_eq, hα]
    have hb : β.re ^ 2 + z * β.re * β.im + β.im ^ 2 = -p := by rw [← zRing_norm_eq, hβ]
    have hid : (α.re * β.im - α.im * β.re) * (α.re * β.re - α.im * β.im) =
        p * (α.re * α.im + β.re * β.im) := by
      linear_combination β.re * β.im * ha - α.re * α.im * hb
    have hstep : ∀ γ : ZRing z, γ.norm = -p ^ 2 → p ∣ γ.re → z = -3 ∨ z = 3 :=
      fun γ hγ_norm hγ_re ↦ by
        have hdvd : (p : ZRing z) ∣ γ :=
          lem_trinity_divisability.1 γ hp
            (Or.inr (Or.inl ⟨hγ_re, ⟨-p, by linear_combination hγ_norm⟩⟩))
        obtain ⟨ε, hε⟩ := hdvd
        have hε_norm : ε.norm = -1 := by
          have hmul : -p ^ 2 = p ^ 2 * ε.norm := by
            rw [← hγ_norm, hε, Nz_lemma_mul, norm_intCast_zRing]
          exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) (by linarith)
        exact (coro_z_eq_three_sol_neg_one.1 z).mp (isRepresented_iff.mpr ⟨ε, hε_norm⟩)
    rcases hp.dvd_or_dvd ⟨α.re * α.im + β.re * β.im, hid⟩ with hdvd_ad | hdvd_ac
    · refine hstep (α * mirrorConj β) ?_ ?_
      · rw [Nz_lemma_mul, norm_mirrorConj, hα, hβ]; ring
      · rw [zRing_mul_re, re_mirrorConj, im_mirrorConj]; exact hdvd_ad
    · refine hstep (α * β) ?_ ?_
      · rw [Nz_lemma_mul, hα, hβ]; ring
      · rw [zRing_mul_re]; exact hdvd_ac
  · exact (coro_z_eq_three_sol_neg_one.2 z (by simpa using hz) p).mp hrep

/-! ### Elementary determinant and congruence helpers for positive primitive solutions -/

private theorem isPrimSolution_of_isPosPrimSolution {z M : ℤ} {α : ZRing z}
    (hα : IsPosPrimSolution z M α) : IsPrimSolution z M α := by
  obtain ⟨hnorm, _, _, hcop⟩ := isPosPrimSolution_iff.mp hα
  exact isPrimSolution_iff.mpr ⟨hnorm, hcop⟩

private theorem isPosPrimSolution_mirrorConj {z M : ℤ} {α : ZRing z}
    (hα : IsPosPrimSolution z M α) : IsPosPrimSolution z M (mirrorConj α) := by
  obtain ⟨hnorm, hre, him, hcop⟩ := isPosPrimSolution_iff.mp hα
  exact isPosPrimSolution_iff.mpr
    ⟨by rw [norm_mirrorConj, hnorm], by rw [re_mirrorConj]; exact him,
      by rw [im_mirrorConj]; exact hre, by rw [re_mirrorConj, im_mirrorConj]; exact hcop.symm⟩

private theorem pos_and_sq_lt_of_isPosPrimSolution {z M : ℤ} (hz : 0 ≤ z) (hM1 : M ≠ 1)
    {α : ZRing z} (hα : IsPosPrimSolution z M α) :
    2 ≤ M ∧ 0 < α.re ∧ 0 < α.im ∧ α.re ^ 2 < M ∧ α.im ^ 2 < M := by
  obtain ⟨hnorm, hre, him, hcop⟩ := isPosPrimSolution_iff.mp hα
  have hnorm_eq : α.re ^ 2 + z * α.re * α.im + α.im ^ 2 = M := by rw [← zRing_norm_eq, hnorm]
  have hre_pos : 0 < α.re := by
    rcases eq_or_lt_of_le hre with h0 | hpos
    · exfalso
      rw [← h0] at hcop hnorm_eq
      rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp hcop) with him1 | him_neg1
      · rw [him1] at hnorm_eq; exact hM1 (by omega)
      · omega
    · exact hpos
  have him_pos : 0 < α.im := by
    rcases eq_or_lt_of_le him with h0 | hpos
    · exfalso
      rw [← h0] at hcop hnorm_eq
      rcases Int.isUnit_iff.mp (isCoprime_zero_right.mp hcop) with hre1 | hre_neg1
      · rw [hre1] at hnorm_eq; exact hM1 (by omega)
      · omega
    · exact hpos
  have hmid : 0 ≤ z * α.re * α.im := mul_nonneg (mul_nonneg hz hre) him
  have hre_sq : 1 ≤ α.re ^ 2 := by nlinarith
  have him_sq : 1 ≤ α.im ^ 2 := by nlinarith
  exact ⟨by omega, hre_pos, him_pos, by omega, by omega⟩

private theorem det_prod_eq_mul_diff {z M : ℤ} {α β : ZRing z}
    (hα : α.norm = M) (hβ : β.norm = M) :
    (α.re * β.re - α.im * β.im) * (α.im * β.re - α.re * β.im) =
      M * (α.re * α.im - β.re * β.im) := by
  have ha : α.re ^ 2 + z * α.re * α.im + α.im ^ 2 = M := by rw [← zRing_norm_eq, hα]
  have hb : β.re ^ 2 + z * β.re * β.im + β.im ^ 2 = M := by rw [← zRing_norm_eq, hβ]
  linear_combination α.re * α.im * hb - β.re * β.im * ha

private theorem eq_zero_of_dvd_of_abs_lt {M x : ℤ} (hM : 0 < M) (hdvd : M ∣ x) (hlt : |x| < M) :
    x = 0 := by
  obtain ⟨t, rfl⟩ := hdvd
  by_contra hx0
  have ht0 : t ≠ 0 := right_ne_zero_of_mul hx0
  have ht1 : 1 ≤ |t| := Int.one_le_abs ht0
  rw [abs_mul, abs_of_pos hM] at hlt
  nlinarith

private theorem solPair_eq_of_dvd_re_sub {z M : ℤ} (hz : 0 ≤ z) (hM1 : M ≠ 1)
    {α β : ZRing z} (hα : IsPosPrimSolution z M α) (hβ : IsPosPrimSolution z M β)
    (hdvd : M ∣ α.re * β.re - α.im * β.im) :
    solPair α = solPair β := by
  obtain ⟨hM2, ha_pos, hb_pos, ha_sq, hb_sq⟩ := pos_and_sq_lt_of_isPosPrimSolution hz hM1 hα
  obtain ⟨_, hc_pos, hd_pos, hc_sq, hd_sq⟩ := pos_and_sq_lt_of_isPosPrimSolution hz hM1 hβ
  have hnorm_α : α.norm = M := (isPosPrimSolution_iff.mp hα).1
  have hnorm_β : β.norm = M := (isPosPrimSolution_iff.mp hβ).1
  have habs_lt : |α.re * β.re - α.im * β.im| < M := by
    refine abs_lt.mpr ⟨?_, ?_⟩
    · nlinarith [sq_nonneg (α.im - β.im), mul_pos ha_pos hc_pos]
    · nlinarith [sq_nonneg (α.re - β.re), mul_pos hb_pos hd_pos]
  have hac_bd : α.re * β.re - α.im * β.im = 0 :=
    eq_zero_of_dvd_of_abs_lt (by omega) hdvd habs_lt
  have hprod := det_prod_eq_mul_diff hnorm_α hnorm_β
  rw [hac_bd, zero_mul] at hprod
  have hab_cd : α.re * α.im - β.re * β.im = 0 :=
    (mul_eq_zero.mp hprod.symm).resolve_left (by omega)
  have ha_eq : α.re ^ 2 + z * α.re * α.im + α.im ^ 2 = M := by rw [← zRing_norm_eq, hnorm_α]
  have hb_eq : β.re ^ 2 + z * β.re * β.im + β.im ^ 2 = M := by rw [← zRing_norm_eq, hnorm_β]
  have hquad : (α.im ^ 2 - β.re ^ 2) * (α.im ^ 2 - β.im ^ 2) = 0 := by
    linear_combination α.im ^ 2 * ha_eq - α.im ^ 2 * hb_eq -
      (α.re * α.im + β.re * β.im + z * α.im ^ 2) * hab_cd
  rw [solPair_eq_iff]
  rcases mul_eq_zero.mp hquad with hbc | hbd
  · right
    have hbc_eq : α.im = β.re := by nlinarith
    have had_eq : α.re = β.im := by nlinarith
    ext
    · rw [re_mirrorConj, hbc_eq]
    · rw [im_mirrorConj, had_eq]
  · left
    have hbd_eq : α.im = β.im := by nlinarith
    have hac_eq : α.re = β.re := by nlinarith
    ext
    · exact hac_eq.symm
    · exact hbd_eq.symm

private theorem solPair_eq_of_dvd {z M : ℤ} (hz : 0 ≤ z) (hM1 : M ≠ 1)
    {α β : ZRing z} (hα : IsPosPrimSolution z M α) (hβ : IsPosPrimSolution z M β)
    (hdvd : M ∣ α.re * β.re - α.im * β.im ∨ M ∣ α.im * β.re - α.re * β.im) :
    solPair α = solPair β := by
  rcases hdvd with hd₁ | hd₂
  · exact solPair_eq_of_dvd_re_sub hz hM1 hα hβ hd₁
  · rw [← solPair_mirrorConj α]
    exact solPair_eq_of_dvd_re_sub hz hM1 (isPosPrimSolution_mirrorConj hα) hβ
      (by simpa only [re_mirrorConj, im_mirrorConj] using hd₂)

private theorem pow_dvd_right_of_prime_not_dvd {q x : ℤ} (hq : Prime q) (hx : ¬(q ∣ x)) :
    ∀ {m : ℕ} {y : ℤ}, q ^ m ∣ x * y → q ^ m ∣ y
  | 0, _, _ => by simp
  | m + 1, y, ⟨w, hw⟩ => by
    have hqy : q ∣ y := (hq.dvd_or_dvd ⟨q ^ m * w, by rw [hw]; ring⟩).resolve_left hx
    obtain ⟨y', rfl⟩ := hqy
    have hm : q ^ m ∣ x * y' := ⟨w, mul_left_cancel₀ hq.ne_zero (by linear_combination hw)⟩
    obtain ⟨u, hu⟩ := pow_dvd_right_of_prime_not_dvd hq hx hm
    exact ⟨u, by rw [hu]; ring⟩

private theorem not_dvd_coords_of_isPrimSolution {z M q : ℤ} {α : ZRing z}
    (hq : Prime q) (hqM : q ∣ M) (hα : IsPrimSolution z M α) :
    ¬(q ∣ α.re) ∧ ¬(q ∣ α.im) := by
  obtain ⟨hnorm, hcop⟩ := isPrimSolution_iff.mp hα
  have hnorm_eq : α.re ^ 2 + z * α.re * α.im + α.im ^ 2 = M := by rw [← zRing_norm_eq, hnorm]
  refine ⟨fun hre ↦ ?_, fun him ↦ ?_⟩
  · have him2 : q ∣ α.im ^ 2 := by
      have heq : α.im ^ 2 = M - α.re * (α.re + z * α.im) := by linear_combination hnorm_eq
      rw [heq]
      exact dvd_sub hqM (dvd_mul_of_dvd_left hre _)
    exact hq.not_isUnit (hcop.isUnit_of_dvd' hre (hq.dvd_of_dvd_pow him2))
  · have hre2 : q ∣ α.re ^ 2 := by
      have heq : α.re ^ 2 = M - α.im * (z * α.re + α.im) := by linear_combination hnorm_eq
      rw [heq]
      exact dvd_sub hqM (dvd_mul_of_dvd_left him _)
    exact hq.not_isUnit (hcop.isUnit_of_dvd' (hq.dvd_of_dvd_pow hre2) him)

private theorem dvd_coord_sub_or_add_of_dvd_both {z M q : ℤ} {α β : ZRing z}
    (hq : Prime q) (hqM : q ∣ M) (hβ : IsPrimSolution z M β)
    (hd₁ : q ∣ α.re * β.re - α.im * β.im) (hd₂ : q ∣ α.im * β.re - α.re * β.im) :
    q ∣ α.re - α.im ∨ q ∣ α.re + α.im := by
  obtain ⟨hnot_c, _⟩ := not_dvd_coords_of_isPrimSolution hq hqM hβ
  have hdvd_mul : q ∣ β.re * ((α.re - α.im) * (α.re + α.im)) := by
    have heq : β.re * ((α.re - α.im) * (α.re + α.im)) =
        α.re * (α.re * β.re - α.im * β.im) - α.im * (α.im * β.re - α.re * β.im) := by ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_right hd₁ _) (dvd_mul_of_dvd_right hd₂ _)
  exact hq.dvd_or_dvd ((hq.dvd_or_dvd hdvd_mul).resolve_left hnot_c)

private theorem prime_pow_dvd_dichotomy {z M p₀ q : ℤ} {e : ℕ} {α β : ZRing z}
    (hp₀ : IsIrregularElem z p₀) (hns₀ : ¬IsSpecialElem z p₀) (hsign : p₀ = q ∨ p₀ = -q)
    (he : 1 ≤ e) (hqe_M : q ^ e ∣ M)
    (hα : IsPrimSolution z M α) (hβ : IsPrimSolution z M β) :
    q ^ e ∣ α.re * β.re - α.im * β.im ∨ q ^ e ∣ α.im * β.re - α.re * β.im := by
  have hq_irr : IsIrregularElem z q := by
    rcases hsign with rfl | hneg
    · exact hp₀
    · rw [show q = -p₀ by omega]
      exact isIrregularElem_neg_iff.mpr hp₀
  have hq : Prime q := (isIrregularElem_iff.mp hq_irr).1
  have hqM : q ∣ M := dvd_trans (dvd_pow_self q (by omega)) hqe_M
  obtain ⟨hnot_a, hnot_b⟩ := not_dvd_coords_of_isPrimSolution hq hqM hα
  have hnot_ab : ¬(q ∣ α.re * α.im) := fun h ↦ (hq.dvd_or_dvd h).elim hnot_a hnot_b
  have hnorm_α : α.norm = M := (isPrimSolution_iff.mp hα).1
  have hnorm_β : β.norm = M := (isPrimSolution_iff.mp hβ).1
  have ha_eq : α.re ^ 2 + z * α.re * α.im + α.im ^ 2 = M := by rw [← zRing_norm_eq, hnorm_α]
  have hdvd_prod : q ^ e ∣ (α.re * β.re - α.im * β.im) * (α.im * β.re - α.re * β.im) :=
    dvd_trans hqe_M ⟨α.re * α.im - β.re * β.im, det_prod_eq_mul_diff hnorm_α hnorm_β⟩
  have hfrom_not_both :
      ¬(q ∣ α.re * β.re - α.im * β.im ∧ q ∣ α.im * β.re - α.re * β.im) →
      q ^ e ∣ α.re * β.re - α.im * β.im ∨ q ^ e ∣ α.im * β.re - α.re * β.im := by
    intro hnot_both
    by_cases hd₁ : q ∣ α.re * β.re - α.im * β.im
    · have hnd₂ : ¬(q ∣ α.im * β.re - α.re * β.im) := fun hd₂ ↦ hnot_both ⟨hd₁, hd₂⟩
      have hdvd_prod' : q ^ e ∣ (α.im * β.re - α.re * β.im) * (α.re * β.re - α.im * β.im) := by
        rwa [mul_comm]
      exact Or.inl (pow_dvd_right_of_prime_not_dvd hq hnd₂ hdvd_prod')
    · exact Or.inr (pow_dvd_right_of_prime_not_dvd hq hd₁ hdvd_prod)
  by_cases hrep₀ : IsRepresented z p₀
  · refine hfrom_not_both fun ⟨hd₁, hd₂⟩ ↦ ?_
    have hnot_pm₀ : ¬(p₀ ∣ 2 - z ∨ p₀ ∣ 2 + z) :=
      mt (lemma_associate (isTypeIElem_iff.mpr ⟨hp₀, hrep₀⟩)).mpr hns₀
    have hnot_pm : ¬(q ∣ 2 - z ∨ q ∣ 2 + z) := by
      rcases hsign with rfl | rfl
      · exact hnot_pm₀
      · simpa only [neg_dvd] using hnot_pm₀
    rcases dvd_coord_sub_or_add_of_dvd_both hq hqM hβ hd₁ hd₂ with hsub | hadd
    · have hdvd_ab : q ∣ α.re * α.im * (2 + z) := by
        have heq : α.re * α.im * (2 + z) = M - (α.re - α.im) ^ 2 := by linear_combination ha_eq
        rw [heq]
        exact dvd_sub hqM (dvd_pow hsub (by decide))
      exact hnot_pm (Or.inr ((hq.dvd_or_dvd hdvd_ab).resolve_left hnot_ab))
    · have hdvd_ab : q ∣ α.re * α.im * (2 - z) := by
        have heq : α.re * α.im * (2 - z) = (α.re + α.im) ^ 2 - M := by linear_combination -ha_eq
        rw [heq]
        exact dvd_sub (dvd_pow hadd (by decide)) hqM
      exact hnot_pm (Or.inl ((hq.dvd_or_dvd hdvd_ab).resolve_left hnot_ab))
  · rcases eq_or_lt_of_le he with rfl | he2
    · rw [pow_one] at hdvd_prod ⊢
      exact hq.dvd_or_dvd hdvd_prod
    · refine hfrom_not_both fun ⟨hd₁, hd₂⟩ ↦ ?_
      have hq2_M : q ^ 2 ∣ M := dvd_trans (pow_dvd_pow q he2) hqe_M
      obtain ⟨hnsq_add, hnsq_sub⟩ := not_sq_dvd_two_pm_of_isIrregularElem hq_irr
      rcases dvd_coord_sub_or_add_of_dvd_both hq hqM hβ hd₁ hd₂ with hsub | hadd
      · have hdvd_ab : q ^ 2 ∣ α.re * α.im * (2 + z) := by
          have heq : α.re * α.im * (2 + z) = M - (α.re - α.im) ^ 2 := by linear_combination ha_eq
          rw [heq]
          exact dvd_sub hq2_M (pow_dvd_pow_of_dvd hsub 2)
        exact hnsq_add (pow_dvd_right_of_prime_not_dvd hq hnot_ab hdvd_ab)
      · have hdvd_ab : q ^ 2 ∣ α.re * α.im * (2 - z) := by
          have heq : α.re * α.im * (2 - z) = (α.re + α.im) ^ 2 - M := by linear_combination -ha_eq
          rw [heq]
          exact dvd_sub (pow_dvd_pow_of_dvd hadd 2) hq2_M
        exact hnsq_sub (pow_dvd_right_of_prime_not_dvd hq hnot_ab hdvd_ab)

/-! ### Uniqueness for powers of an irregular non-special prime (`prop_mod_sol`) -/

/-- For $z \ge 0$, $k \ge 1$, and an irregular non-special prime $p$ in `ZRing z`, there is at most
one unordered positive primitive solution pair to $x^2 + zxy + y^2 = p^k$. -/
theorem prop_mod_sol {z p : ℤ} {k : ℕ} (hz : 0 ≤ z) (hk : 1 ≤ k)
    (hp : IsIrregularElem z p) (hns : ¬IsSpecialElem z p) :
    (posPrimSolPairs z (p ^ k)).ncard ≤ 1 := by
  by_cases hM0 : 0 ≤ p ^ k
  · refine (Set.ncard_le_one (finite_posPrimSolPairs hz hM0)).mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
    obtain ⟨α, hα, rfl⟩ := mem_posPrimSolPairs_iff.mp hu₁
    obtain ⟨β, hβ, rfl⟩ := mem_posPrimSolPairs_iff.mp hu₂
    have hp_prime : Prime p := (isIrregularElem_iff.mp hp).1
    have hM1 : p ^ k ≠ 1 :=
      fun h1 ↦ hp_prime.not_isUnit (isUnit_of_dvd_one (h1 ▸ dvd_pow_self p (by omega)))
    have hdich := prime_pow_dvd_dichotomy hp hns (Or.inl rfl) hk dvd_rfl
      (isPrimSolution_of_isPosPrimSolution hα) (isPrimSolution_of_isPosPrimSolution hβ)
    exact solPair_eq_of_dvd hz hM1 hα hβ hdich
  · have hemp : posPrimSolPairs z (p ^ k) = ∅ := by
      ext u
      simp only [mem_posPrimSolPairs_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨α, hα, _⟩
      obtain ⟨hnorm, hre, him, _⟩ := isPosPrimSolution_iff.mp hα
      rw [zRing_norm_eq] at hnorm
      exact hM0 (by nlinarith [sq_nonneg α.re, sq_nonneg α.im, mul_nonneg (mul_nonneg hz hre) him])
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le 1

/-! ### Bound $2^{n-1}$ for products of irregular non-special prime powers (`prop_mod_sol_prod`) -/

private theorem natAbs_prod_finset {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih]

private theorem prod_pow_eq_prod_distinct_natAbs {n : ℕ} (p : Fin n → ℤ) (k : Fin n → ℕ)
    (hnonneg : 0 ≤ ∏ i : Fin n, p i ^ k i) :
    ∏ i : Fin n, p i ^ k i =
      ∏ q ∈ Finset.univ.image (fun i : Fin n ↦ (p i).natAbs),
        (q : ℤ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (p i).natAbs = q), k i) := by
  let g : Fin n → ℕ := fun i ↦ (p i).natAbs
  have hnatAbs :
      (∏ i : Fin n, p i ^ k i).natAbs =
        ∏ q ∈ Finset.univ.image g,
          q ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ g i = q), k i) := by
    rw [natAbs_prod_finset]
    simp only [Int.natAbs_pow]
    rw [← Finset.prod_fiberwise_of_maps_to (g := g)
      (fun i _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ i))]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    have hcongr :
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ g i = q), g i ^ k i =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ g i = q), q ^ k i :=
      Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.prod_pow_eq_pow_sum]
  calc ∏ i : Fin n, p i ^ k i
      = ((∏ i : Fin n, p i ^ k i).natAbs : ℤ) := (Int.natAbs_of_nonneg hnonneg).symm
    _ = ((∏ q ∈ Finset.univ.image g,
          q ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ g i = q), k i) : ℕ) : ℤ) := by
          rw [hnatAbs]
    _ = ∏ q ∈ Finset.univ.image g,
          (q : ℤ) ^ (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ g i = q), k i) := by
          push_cast; rfl

private theorem cross_dvd_of_same_branch {z r : ℤ} {e : ℕ} {α γ₁ γ₂ : ZRing z}
    (hr : Prime r) (hnot_a : ¬(r ∣ α.re))
    (hsame :
      (r ^ e ∣ α.re * γ₁.re - α.im * γ₁.im ∧ r ^ e ∣ α.re * γ₂.re - α.im * γ₂.im) ∨
      (r ^ e ∣ α.im * γ₁.re - α.re * γ₁.im ∧ r ^ e ∣ α.im * γ₂.re - α.re * γ₂.im)) :
    r ^ e ∣ γ₁.im * γ₂.re - γ₁.re * γ₂.im := by
  rcases hsame with ⟨hd₁, hd₂⟩ | ⟨hd₁, hd₂⟩
  · have hdvd_a : r ^ e ∣ α.re * (γ₁.im * γ₂.re - γ₁.re * γ₂.im) := by
      have heq : α.re * (γ₁.im * γ₂.re - γ₁.re * γ₂.im) =
          γ₁.im * (α.re * γ₂.re - α.im * γ₂.im) -
          γ₂.im * (α.re * γ₁.re - α.im * γ₁.im) := by ring
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right hd₂ _) (dvd_mul_of_dvd_right hd₁ _)
    exact pow_dvd_right_of_prime_not_dvd hr hnot_a hdvd_a
  · have hdvd_a : r ^ e ∣ α.re * (γ₁.im * γ₂.re - γ₁.re * γ₂.im) := by
      have heq : α.re * (γ₁.im * γ₂.re - γ₁.re * γ₂.im) =
          γ₁.re * (α.im * γ₂.re - α.re * γ₂.im) -
          γ₂.re * (α.im * γ₁.re - α.re * γ₁.im) := by ring
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right hd₂ _) (dvd_mul_of_dvd_right hd₁ _)
    exact pow_dvd_right_of_prime_not_dvd hr hnot_a hdvd_a

/-- For $z \ge 0$, $n \ge 1$, exponents $k_i \ge 1$, and irregular non-special primes $p_i$ in
`ZRing z`, there are at most $2^{n-1}$ unordered positive primitive solution pairs to
$x^2 + zxy + y^2 = \prod_{i=1}^n p_i^{k_i}$. -/
theorem prop_mod_sol_prod {z : ℤ} {n : ℕ} {p : Fin n → ℤ} {k : Fin n → ℕ}
    (hz : 0 ≤ z) (hn : 1 ≤ n) (hk : ∀ i, 1 ≤ k i)
    (hp : ∀ i, IsIrregularElem z (p i)) (hns : ∀ i, ¬IsSpecialElem z (p i)) :
    (posPrimSolPairs z (∏ i : Fin n, p i ^ k i)).ncard ≤ 2 ^ (n - 1) := by
  classical
  set M : ℤ := ∏ i : Fin n, p i ^ k i
  by_cases hne : (posPrimSolPairs z M).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    obtain ⟨α, hα, _⟩ := mem_posPrimSolPairs_iff.mp hu₀
    let i₀ : Fin n := ⟨0, hn⟩
    have hM1 : M ≠ 1 := fun h1 ↦
      (isIrregularElem_iff.mp (hp i₀)).1.not_isUnit
        (isUnit_of_dvd_one
          (h1 ▸ dvd_trans (dvd_pow_self _ (by have := hk i₀; omega))
            (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀))))
    obtain ⟨hM2, _, _, _, _⟩ := pos_and_sq_lt_of_isPosPrimSolution hz hM1 hα
    have hM_nonneg : 0 ≤ M := by omega
    have hα_prim : IsPrimSolution z M α := isPrimSolution_of_isPosPrimSolution hα
    let S : Finset ℕ := Finset.univ.image (fun i : Fin n ↦ (p i).natAbs)
    let E : ℕ → ℕ := fun q ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (p i).natAbs = q), k i
    have hS_le : S.card ≤ n := Finset.card_image_le.trans (by rw [Finset.card_fin])
    have hS_nonempty : S.Nonempty :=
      ⟨(p i₀).natAbs, Finset.mem_image_of_mem (fun i : Fin n ↦ (p i).natAbs) (Finset.mem_univ i₀)⟩
    have hM_eq : M = ∏ q ∈ S, (q : ℤ) ^ E q := prod_pow_eq_prod_distinct_natAbs p k hM_nonneg
    have hS_info : ∀ q ∈ S, Nat.Prime q ∧ Prime (q : ℤ) ∧ 1 ≤ E q ∧ (q : ℤ) ^ E q ∣ M ∧
        (∀ γ : ZRing z, IsPrimSolution z M γ →
          (q : ℤ) ^ E q ∣ α.re * γ.re - α.im * γ.im ∨
          (q : ℤ) ^ E q ∣ α.im * γ.re - α.re * γ.im) := by
      intro q hq
      obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hq
      have hpi_prime : Prime (p i) := (isIrregularElem_iff.mp (hp i)).1
      have hq_nat : Nat.Prime q := hi_eq ▸ Int.prime_iff_natAbs_prime.mp hpi_prime
      have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_nat
      have he_ge1 : 1 ≤ E q := by
        have hi_mem : i ∈ Finset.univ.filter (fun j : Fin n ↦ (p j).natAbs = q) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_eq⟩
        exact (hk i).trans (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) hi_mem)
      have hqe_M : (q : ℤ) ^ E q ∣ M := hM_eq ▸ Finset.dvd_prod_of_mem _ hq
      have hsign : p i = (q : ℤ) ∨ p i = -(q : ℤ) := hi_eq ▸ Int.natAbs_eq (p i)
      exact ⟨hq_nat, hq_int, he_ge1, hqe_M,
        fun γ hγ ↦ prime_pow_dvd_dichotomy (hp i) (hns i) hsign he_ge1 hqe_M hα_prim hγ⟩
    let q₀ : ℕ := hS_nonempty.choose
    have hq₀ : q₀ ∈ S := hS_nonempty.choose_spec
    let S' : Finset ℕ := S.erase q₀
    have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hq₀
    let rawRep (u : posPrimSolPairs z M) : ZRing z := (mem_posPrimSolPairs_iff.mp u.2).choose
    have hrawRep (u : posPrimSolPairs z M) :
        IsPosPrimSolution z M (rawRep u) ∧ solPair (rawRep u) = u.1 :=
      (mem_posPrimSolPairs_iff.mp u.2).choose_spec
    let normRep (u : posPrimSolPairs z M) : ZRing z :=
      if (q₀ : ℤ) ^ E q₀ ∣ α.re * (rawRep u).re - α.im * (rawRep u).im then
        rawRep u
      else
        mirrorConj (rawRep u)
    have hnormRep (u : posPrimSolPairs z M) :
        IsPosPrimSolution z M (normRep u) ∧ solPair (normRep u) = u.1 ∧
        (q₀ : ℤ) ^ E q₀ ∣ α.re * (normRep u).re - α.im * (normRep u).im := by
      dsimp only [normRep]
      split_ifs with hdiv
      · exact ⟨(hrawRep u).1, (hrawRep u).2, hdiv⟩
      · have hdich := (hS_info q₀ hq₀).2.2.2.2 (rawRep u)
          (isPrimSolution_of_isPosPrimSolution (hrawRep u).1)
        have hd₂ : (q₀ : ℤ) ^ E q₀ ∣ α.im * (rawRep u).re - α.re * (rawRep u).im :=
          hdich.resolve_left hdiv
        refine ⟨isPosPrimSolution_mirrorConj (hrawRep u).1,
          (solPair_mirrorConj (rawRep u)).trans (hrawRep u).2, ?_⟩
        rw [re_mirrorConj, im_mirrorConj,
          show α.re * (rawRep u).im - α.im * (rawRep u).re =
            -(α.im * (rawRep u).re - α.re * (rawRep u).im) by ring]
        exact dvd_neg.mpr hd₂
    let sig (u : posPrimSolPairs z M) : S' → Bool :=
      fun r ↦ decide ((r.1 : ℤ) ^ E r.1 ∣ α.re * (normRep u).re - α.im * (normRep u).im)
    have hsig_inj : Function.Injective sig := by
      intro u₁ u₂ hsig
      let γ₁ : ZRing z := normRep u₁
      let γ₂ : ZRing z := normRep u₂
      obtain ⟨hγ₁, hpair₁, hq₀_1⟩ := hnormRep u₁
      obtain ⟨hγ₂, hpair₂, hq₀_2⟩ := hnormRep u₂
      have hcross_all : ∀ q ∈ S, (q : ℤ) ^ E q ∣ γ₁.im * γ₂.re - γ₁.re * γ₂.im := by
        intro q hq
        obtain ⟨_, hq_int, he_ge1, hqe_M, hdich_fn⟩ := hS_info q hq
        have hqM : (q : ℤ) ∣ M := dvd_trans (dvd_pow_self _ (by omega)) hqe_M
        have hnot_a : ¬((q : ℤ) ∣ α.re) := (not_dvd_coords_of_isPrimSolution hq_int hqM hα_prim).1
        refine cross_dvd_of_same_branch hq_int hnot_a ?_
        by_cases hqq₀ : q = q₀
        · subst hqq₀
          exact Or.inl ⟨hq₀_1, hq₀_2⟩
        · have hq' : q ∈ S' := Finset.mem_erase.mpr ⟨hqq₀, hq⟩
          have heq_b : sig u₁ ⟨q, hq'⟩ = sig u₂ ⟨q, hq'⟩ := congrFun hsig ⟨q, hq'⟩
          dsimp only [sig] at heq_b
          by_cases hb1 : (q : ℤ) ^ E q ∣ α.re * γ₁.re - α.im * γ₁.im
          · exact Or.inl ⟨hb1, of_decide_eq_true ((decide_eq_true hb1).symm.trans heq_b).symm⟩
          · have hnb2 : ¬((q : ℤ) ^ E q ∣ α.re * γ₂.re - α.im * γ₂.im) :=
              of_decide_eq_false ((decide_eq_false hb1).symm.trans heq_b).symm
            exact Or.inr
              ⟨(hdich_fn γ₁ (isPrimSolution_of_isPosPrimSolution hγ₁)).resolve_left hb1,
               (hdich_fn γ₂ (isPrimSolution_of_isPosPrimSolution hγ₂)).resolve_left hnb2⟩
      have hdvd_M : M ∣ γ₁.im * γ₂.re - γ₁.re * γ₂.im := by
        rw [hM_eq]
        refine Finset.prod_dvd_of_coprime ?_ hcross_all
        intro q hq r hr hne_qr
        have hcop_nat : Nat.Coprime (q ^ E q) (r ^ E r) :=
          ((Nat.coprime_primes (hS_info q hq).1 (hS_info r hr).1).mpr hne_qr).pow (E q) (E r)
        simpa only [Nat.cast_pow] using Nat.isCoprime_iff_coprime.mpr hcop_nat
      have hpair_eq : solPair γ₁ = solPair γ₂ :=
        solPair_eq_of_dvd hz hM1 hγ₁ hγ₂ (Or.inr hdvd_M)
      exact Subtype.ext (hpair₁.symm.trans (hpair_eq.trans hpair₂))
    have hfin : (posPrimSolPairs z M).Finite := finite_posPrimSolPairs hz hM_nonneg
    calc (posPrimSolPairs z M).ncard
        = Nat.card (posPrimSolPairs z M) := Set.ncard_def _
      _ = @Fintype.card (posPrimSolPairs z M) hfin.fintype :=
            @Nat.card_eq_fintype_card (posPrimSolPairs z M) hfin.fintype
      _ ≤ Fintype.card (S' → Bool) :=
            @Fintype.card_le_of_injective _ _ hfin.fintype _ sig hsig_inj
      _ = 2 ^ S'.card := by simp
      _ = 2 ^ (S.card - 1) := by rw [hS'_card]
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hS_le 1)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le _

end Papers.arxiv_2411_00649
